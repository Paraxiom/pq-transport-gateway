//! The helper that gives WireGuard its preshared key, and renews it.
//!
//! WireGuard is not post-quantum by itself. Its handshake keeps one slot for
//! that: an optional preshared key, mixed in last. This helper runs beside
//! the gateway at two sites. Site A draws a 32 byte key and sends it to site
//! B through a relayed connection, a new one for each key, so each key
//! travels under its own ML-KEM exchange. Each end then gives the key to its
//! own WireGuard. The gateway's protocol does not change: the helper is a
//! client of the relay like any other.
//!
//! # A round
//!
//! Four messages, one JSON line each, inside the relay's session:
//!
//! ```text
//!   A -> B   {"v":1,"r":R,"t":"psk","k":"<32 bytes, base64>"}
//!   B -> A   {"v":1,"r":R,"t":"ack","tag":"<8 hex digits>"}
//!   A -> B   {"v":1,"r":R,"t":"commit"}
//!            B gives the key to its WireGuard
//!   B -> A   {"v":1,"r":R,"t":"applied"}      (or "failed")
//!            A gives the key to its WireGuard, last
//! ```
//!
//! WireGuard holds ONE preshared key per peer. If the two ends hold
//! different keys, the next handshake fails, and 180 s after the last good
//! one the tunnel refuses data. So the order above is the point of this
//! module, and it is stated and proved for a model in
//! `lean/PQTGProofs/WireGuardKey.lean`:
//!
//! - whatever is lost, times out or fails, A never holds a newer key than B
//!   (`a_never_ahead`): A applies only after B's "applied" for that round;
//! - one round with nothing lost puts the two ends in step from any state
//!   (`clean_round_repairs`): so a round runs at start, and a failed round
//!   is tried again;
//! - a difference of 54 s or less is never seen by the traffic
//!   (`short_difference_unseen`): so a failed round is tried again within
//!   seconds, see [`RETRY_DELAYS`];
//! - when B has applied and A has not, A still holds the key it drew: it
//!   finishes alone, without a new round ([`Initiator::must_apply`]).
//!
//! [`Initiator`] and [`Responder`] are the two ends of a round with no input
//! or output of their own: `tests/wgkey_model.rs` runs them against a
//! transcription of the Lean model. [`renew`] and [`serve`] put sockets,
//! clocks and WireGuard around them.
//!
//! # Giving the key to WireGuard
//!
//! By a command of the operator's choice, with the key in base64 on its
//! standard input and never on its command line ([`ApplyCommand`]). On the
//! machine that runs WireGuard:
//!
//! ```text
//!   wg set wg0 peer <public key> preshared-key /dev/stdin
//! ```
//!
//! # What is not here
//!
//! - Site B cannot ask for a round. If B's WireGuard restarts with an older
//!   key, the two ends differ until A's next round, at most one period later.
//! - If the relay stays out of reach for more than 54 s while B is ahead,
//!   the traffic sees it: WireGuard refuses data until a round gets through.
//! - Round numbers come from site A's clock, in milliseconds. If that clock
//!   goes back across a restart of A's helper, B refuses A's rounds until the
//!   clock has caught up, or until B's helper restarts.
//! - One peer per helper.
//! - Anyone who can open a connection to B's helper can give B a key. B's
//!   helper must listen where only the relay server reaches it: the loopback
//!   address. The secrecy and the origin of the key in transit are the
//!   relay's: `formal/pqwg-handoff.vp` and `formal/pqwg-joined.vp`.

use anyhow::{anyhow, bail, Context, Result};
use base64::{engine::general_purpose::STANDARD as B64, Engine as _};
use rand::RngCore;
use serde::{Deserialize, Serialize};
use sha3::{Digest, Sha3_256};
use std::fmt;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use zeroize::{Zeroize, Zeroizing};

/// A WireGuard preshared key is 32 bytes.
pub const KEY_LEN: usize = 32;
/// The version every message carries.
pub const WIRE_VERSION: u8 = 1;
/// No message is longer than this, newline included.
pub const MAX_LINE: usize = 256;
/// Domain of the tag, so that it is a hash of nothing else.
const TAG_DOMAIN: &[u8] = b"pqtg-wgkey-tag-v1";

/// How long the initiator waits to reach its local relay.
pub const CONNECT_TIMEOUT: Duration = Duration::from_secs(3);
/// How long either end waits for the other's next message.
pub const READ_TIMEOUT: Duration = Duration::from_secs(5);
/// How long the command that gives the key to WireGuard may take. Shorter
/// than [`READ_TIMEOUT`]: B applies while A waits for its "applied".
pub const APPLY_TIMEOUT: Duration = Duration::from_secs(4);
/// The wait before each new try after a failed one; the last value repeats.
pub const RETRY_DELAYS: [Duration; 3] = [
    Duration::from_secs(2),
    Duration::from_secs(4),
    Duration::from_secs(8),
];
/// The longest difference between the two ends that WireGuard's traffic
/// never sees, in seconds (`short_difference_unseen` in the Lean file).
pub const UNSEEN_DIFFERENCE_S: u64 = 54;

/// A preshared key. Cleared when dropped; never printed.
pub struct Key([u8; KEY_LEN]);

impl Key {
    /// A new key from the operating system's random source. If the source
    /// fails there is no key: nothing of a failed draw is used.
    pub fn random() -> Result<Self> {
        let mut k = [0u8; KEY_LEN];
        if let Err(e) = rand::rngs::OsRng.try_fill_bytes(&mut k) {
            k.zeroize();
            return Err(anyhow!(
                "the operating system's random source gave no key: {e}"
            ));
        }
        Ok(Key(k))
    }

    /// From bytes, for tests and known answers.
    pub fn from_bytes(bytes: [u8; KEY_LEN]) -> Self {
        Key(bytes)
    }

    /// From the base64 text WireGuard uses.
    pub fn from_base64(text: &str) -> Result<Self> {
        let mut raw = Zeroizing::new(
            B64.decode(text.as_bytes())
                .map_err(|_| anyhow!("the key is not base64"))?,
        );
        if raw.len() != KEY_LEN {
            bail!("the key is not {KEY_LEN} bytes");
        }
        let mut k = [0u8; KEY_LEN];
        k.copy_from_slice(&raw);
        raw.zeroize();
        Ok(Key(k))
    }

    /// The base64 text WireGuard reads. Cleared when dropped.
    pub fn to_base64(&self) -> Zeroizing<String> {
        Zeroizing::new(B64.encode(self.0))
    }

    /// Eight hex digits that both ends can log to see that they hold the same
    /// key: the first 32 bits of SHA3-256 over a domain and the key. It
    /// narrows a 256 bit random key by at most 32 bits.
    pub fn tag(&self) -> String {
        let mut h = Sha3_256::new();
        h.update(TAG_DOMAIN);
        h.update(self.0);
        let d = h.finalize();
        d[..4].iter().map(|b| format!("{b:02x}")).collect()
    }
}

impl Drop for Key {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl fmt::Debug for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Key(..)")
    }
}

/// One message of a round.
pub enum Msg {
    /// A to B: the key of round `r`.
    Psk { r: u64, key: Key },
    /// B to A: the tag of the key B received.
    Ack { r: u64, tag: String },
    /// A to B: the tag was right, apply.
    Commit { r: u64 },
    /// B to A: B's WireGuard holds the key of round `r`.
    Applied { r: u64 },
    /// B to A: B could not give the key to its WireGuard.
    Failed { r: u64 },
}

impl fmt::Debug for Msg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Msg::Psk { r, .. } => write!(f, "psk of round {r}"),
            Msg::Ack { r, tag } => write!(f, "ack of round {r} with tag {tag}"),
            Msg::Commit { r } => write!(f, "commit of round {r}"),
            Msg::Applied { r } => write!(f, "applied of round {r}"),
            Msg::Failed { r } => write!(f, "failed of round {r}"),
        }
    }
}

/// The line as it travels. Every field is named; an unknown field is refused.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Line {
    v: u8,
    r: u64,
    t: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    k: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    tag: Option<String>,
}

impl Msg {
    /// The round this message belongs to.
    pub fn round(&self) -> u64 {
        match self {
            Msg::Psk { r, .. }
            | Msg::Ack { r, .. }
            | Msg::Commit { r }
            | Msg::Applied { r }
            | Msg::Failed { r } => *r,
        }
    }

    /// The line to send, newline included. Cleared when dropped, since the
    /// first message of a round carries the key.
    pub fn encode(&self) -> Zeroizing<String> {
        let (t, k, tag) = match self {
            Msg::Psk { key, .. } => ("psk", Some(key.to_base64()), None),
            Msg::Ack { tag, .. } => ("ack", None, Some(tag.clone())),
            Msg::Commit { .. } => ("commit", None, None),
            Msg::Applied { .. } => ("applied", None, None),
            Msg::Failed { .. } => ("failed", None, None),
        };
        let mut line = Line {
            v: WIRE_VERSION,
            r: self.round(),
            t: t.to_string(),
            k: k.map(|z| z.to_string()),
            tag,
        };
        let mut text = Zeroizing::new(
            serde_json::to_string(&line).expect("a line of plain fields always serializes"),
        );
        if let Some(k) = line.k.as_mut() {
            k.zeroize();
        }
        text.push('\n');
        text
    }

    /// Reads one line. Refuses another version, an unknown kind, an unknown
    /// field, a field that does not belong to the kind, a key that is not 32
    /// bytes, and a tag that is not eight hex digits.
    pub fn decode(line: &str) -> Result<Self> {
        if line.len() > MAX_LINE {
            bail!("a line of more than {MAX_LINE} bytes");
        }
        let mut l: Line =
            serde_json::from_str(line.trim_end()).map_err(|_| anyhow!("not a message"))?;
        let parsed = Self::from_line(&l);
        if let Some(k) = l.k.as_mut() {
            k.zeroize();
        }
        parsed
    }

    fn from_line(l: &Line) -> Result<Self> {
        if l.v != WIRE_VERSION {
            bail!("version {} is not {WIRE_VERSION}", l.v);
        }
        let r = l.r;
        match (l.t.as_str(), &l.k, &l.tag) {
            ("psk", Some(k), None) => Ok(Msg::Psk {
                r,
                key: Key::from_base64(k)?,
            }),
            ("ack", None, Some(tag)) => {
                if tag.len() != 8 || !tag.bytes().all(|b| b.is_ascii_hexdigit()) {
                    bail!("a tag is eight hex digits");
                }
                Ok(Msg::Ack {
                    r,
                    tag: tag.to_ascii_lowercase(),
                })
            }
            ("commit", None, None) => Ok(Msg::Commit { r }),
            ("applied", None, None) => Ok(Msg::Applied { r }),
            ("failed", None, None) => Ok(Msg::Failed { r }),
            _ => bail!("a message of no known kind, or with a field of another kind"),
        }
    }
}

// ── The two ends of a round, with no input or output of their own ───────────

enum IStage {
    /// No round in progress.
    Idle,
    /// The key is sent; waiting for B's tag.
    AwaitAck,
    /// "commit" is sent; waiting for B's "applied".
    AwaitApplied,
    /// B holds the key of this round. A must give it to its own WireGuard.
    Told,
}

/// Site A: draws the key, applies it last.
pub struct Initiator {
    round: u64,
    stage: IStage,
    key: Option<Key>,
}

impl Default for Initiator {
    fn default() -> Self {
        Self::new()
    }
}

impl Initiator {
    pub fn new() -> Self {
        Initiator {
            round: 0,
            stage: IStage::Idle,
            key: None,
        }
    }

    /// The round A is in; 0 before the first.
    pub fn round(&self) -> u64 {
        self.round
    }

    /// Starts round `r` with `key` and returns the message to send. `r` must
    /// be above every earlier round. Whatever was in progress is dropped: a
    /// new round repairs any state.
    pub fn start(&mut self, r: u64, key: Key) -> Result<Msg> {
        if r <= self.round {
            bail!("round {r} is not above round {}", self.round);
        }
        let first = Msg::Psk { r, key: Key(key.0) };
        self.round = r;
        self.key = Some(key);
        self.stage = IStage::AwaitAck;
        Ok(first)
    }

    /// Takes B's next message. Returns the message to send back, if any. On
    /// an error the round is abandoned.
    pub fn receive(&mut self, m: &Msg) -> Result<Option<Msg>> {
        let out = self.step(m);
        if out.is_err() {
            self.abandon();
        }
        out
    }

    fn step(&mut self, m: &Msg) -> Result<Option<Msg>> {
        if m.round() != self.round {
            bail!("{m:?} while in round {}", self.round);
        }
        match (&self.stage, m) {
            (IStage::AwaitAck, Msg::Ack { tag, .. }) => {
                let mine = self.key.as_ref().map(Key::tag).unwrap_or_default();
                if *tag != mine {
                    bail!("the other end's tag differs");
                }
                self.stage = IStage::AwaitApplied;
                Ok(Some(Msg::Commit { r: self.round }))
            }
            (IStage::AwaitApplied, Msg::Applied { .. }) => {
                self.stage = IStage::Told;
                Ok(None)
            }
            (IStage::AwaitApplied, Msg::Failed { .. }) => {
                bail!("the other end could not give the key to its WireGuard")
            }
            _ => bail!("{m:?} out of turn"),
        }
    }

    /// The key A must give to its own WireGuard now: B has said it holds it.
    /// It stays here until [`Initiator::applied`], whatever fails meanwhile,
    /// so that A can finish alone.
    pub fn must_apply(&self) -> Option<&Key> {
        match self.stage {
            IStage::Told => self.key.as_ref(),
            _ => None,
        }
    }

    /// A's WireGuard took the key of [`Initiator::must_apply`].
    pub fn applied(&mut self) {
        if matches!(self.stage, IStage::Told) {
            self.stage = IStage::Idle;
            self.key = None;
        }
    }

    /// A timeout, a closed connection, a refused message. The round is
    /// dropped, unless B already holds its key: then the key is kept.
    pub fn abandon(&mut self) {
        if !matches!(self.stage, IStage::Told) {
            self.stage = IStage::Idle;
            self.key = None;
        }
    }
}

enum RStage {
    Idle,
    /// The tag is sent; waiting for A's "commit".
    AwaitCommit,
    /// "commit" came. B must give the key to its WireGuard.
    Applying,
}

/// What site B must do after a message.
pub enum RDo {
    /// Send this back.
    Send(Msg),
    /// Give [`Responder::must_apply`] to WireGuard, then call
    /// [`Responder::applied`] or [`Responder::apply_failed`].
    Apply,
}

/// Site B: applies first, one round at a time, in rising order.
pub struct Responder {
    /// The highest round whose key B's WireGuard took.
    last: u64,
    round: u64,
    stage: RStage,
    key: Option<Key>,
}

impl Default for Responder {
    fn default() -> Self {
        Self::new()
    }
}

impl Responder {
    pub fn new() -> Self {
        Responder {
            last: 0,
            round: 0,
            stage: RStage::Idle,
            key: None,
        }
    }

    /// The highest round whose key B's WireGuard took; 0 before the first.
    pub fn last_applied(&self) -> u64 {
        self.last
    }

    /// Takes A's next message. On an error the round is dropped.
    pub fn receive(&mut self, m: Msg) -> Result<RDo> {
        let out = self.step(m);
        if out.is_err() {
            self.reset();
        }
        out
    }

    fn step(&mut self, m: Msg) -> Result<RDo> {
        match (&self.stage, m) {
            (RStage::Idle, Msg::Psk { r, key }) => {
                if r <= self.last {
                    bail!(
                        "round {r} is not above round {}, already applied",
                        self.last
                    );
                }
                let tag = key.tag();
                self.round = r;
                self.key = Some(key);
                self.stage = RStage::AwaitCommit;
                Ok(RDo::Send(Msg::Ack { r, tag }))
            }
            (RStage::AwaitCommit, Msg::Commit { r }) if r == self.round => {
                self.stage = RStage::Applying;
                Ok(RDo::Apply)
            }
            (_, m) => bail!("{m:?} out of turn"),
        }
    }

    /// The key B must give to its WireGuard now.
    pub fn must_apply(&self) -> Option<&Key> {
        match self.stage {
            RStage::Applying => self.key.as_ref(),
            _ => None,
        }
    }

    /// B's WireGuard took the key. Returns the "applied" to send.
    pub fn applied(&mut self) -> Option<Msg> {
        if !matches!(self.stage, RStage::Applying) {
            return None;
        }
        self.last = self.round;
        let r = self.round;
        self.reset();
        Some(Msg::Applied { r })
    }

    /// B's WireGuard did not take the key. Returns the "failed" to send.
    pub fn apply_failed(&mut self) -> Option<Msg> {
        if !matches!(self.stage, RStage::Applying) {
            return None;
        }
        let r = self.round;
        self.reset();
        Some(Msg::Failed { r })
    }

    /// The connection ended. Whatever round was in progress is dropped.
    pub fn reset(&mut self) {
        self.stage = RStage::Idle;
        self.key = None;
    }
}

// ── Giving the key to WireGuard ─────────────────────────────────────────────

/// Something that gives a key to a WireGuard. `Ok` means WireGuard took it.
pub trait Apply {
    fn apply(&self, key: &Key) -> Result<()>;
}

/// A command that receives the key in base64, with a newline, on its
/// standard input. The key is never on the command line. Its standard
/// output is discarded; its standard error is this program's.
pub struct ApplyCommand {
    argv: Vec<String>,
    timeout: Duration,
}

impl ApplyCommand {
    pub fn new(argv: Vec<String>) -> Result<Self> {
        if argv.is_empty() {
            bail!("the command that gives the key to WireGuard is empty");
        }
        Ok(ApplyCommand {
            argv,
            timeout: APPLY_TIMEOUT,
        })
    }

    pub fn with_timeout(mut self, timeout: Duration) -> Self {
        self.timeout = timeout;
        self
    }
}

impl Apply for ApplyCommand {
    fn apply(&self, key: &Key) -> Result<()> {
        let mut child = Command::new(&self.argv[0])
            .args(&self.argv[1..])
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            // What the command says when it fails goes where this program's
            // own errors go, for whoever looks into a failure.
            .stderr(Stdio::inherit())
            .spawn()
            .with_context(|| format!("cannot start {:?}", self.argv[0]))?;
        // One short write: it goes through whole, or not at all when the
        // command has already closed its input. In that second case the
        // command cannot have the key, whatever it says when it ends. (A
        // command that leaves its input open, never reads it and ends with 0
        // is not caught: ending with 0 is its word that WireGuard took the
        // key.)
        let handed_over = {
            let mut stdin = child.stdin.take().context("the command has no input")?;
            let mut text = key.to_base64();
            text.push('\n');
            stdin.write_all(text.as_bytes()).is_ok()
        };
        let end = Instant::now() + self.timeout;
        loop {
            if let Some(status) = child.try_wait()? {
                if !handed_over {
                    bail!("{:?} closed its input before the key", self.argv[0]);
                }
                if status.success() {
                    return Ok(());
                }
                bail!("{:?} ended with {status}", self.argv[0]);
            }
            if Instant::now() >= end {
                let _ = child.kill();
                let _ = child.wait();
                bail!(
                    "{:?} did not end within {} ms",
                    self.argv[0],
                    self.timeout.as_millis()
                );
            }
            std::thread::sleep(Duration::from_millis(10));
        }
    }
}

// ── The log: one JSON line per event, never a key ───────────────────────────

/// Where the helper writes what it did.
pub struct Log(Mutex<Box<dyn Write + Send>>);

/// One event. `tag` identifies a key without revealing it.
#[derive(Serialize, Default)]
pub struct Event<'a> {
    pub role: &'a str,
    pub event: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub round: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tag: Option<String>,
    /// The whole round, from the first byte to this end's WireGuard.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub took_ms: Option<u64>,
    /// This end's own step: the command that gives the key to WireGuard.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub apply_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub step: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub why: Option<String>,
}

impl Log {
    pub fn to(w: Box<dyn Write + Send>) -> Self {
        Log(Mutex::new(w))
    }

    pub fn write(&self, e: &Event<'_>) {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default();
        let mut v = serde_json::to_value(e).unwrap_or_default();
        if let Some(o) = v.as_object_mut() {
            o.insert("t".into(), serde_json::json!(now.as_secs_f64()));
            o.insert(
                "at".into(),
                serde_json::json!(
                    chrono::Utc::now().to_rfc3339_opts(chrono::SecondsFormat::Secs, true)
                ),
            );
        }
        if let Ok(mut w) = self.0.lock() {
            let _ = writeln!(w, "{v}");
            let _ = w.flush();
        }
    }
}

/// Whole milliseconds since `t`.
fn ms_since(t: Instant) -> u64 {
    u64::try_from(t.elapsed().as_millis()).unwrap_or(u64::MAX)
}

// ── Sockets ─────────────────────────────────────────────────────────────────

fn send(stream: &mut TcpStream, m: &Msg) -> Result<()> {
    stream.write_all(m.encode().as_bytes())?;
    stream.flush()?;
    Ok(())
}

/// Reads one message, within [`READ_TIMEOUT`] for the whole of it. Byte by
/// byte, into a buffer that never grows and is cleared afterwards: a line can
/// carry the key, and there are four short lines a round.
fn recv(stream: &mut TcpStream) -> Result<Msg> {
    let end = Instant::now() + READ_TIMEOUT;
    let mut buf = Zeroizing::new(Vec::with_capacity(MAX_LINE));
    let mut byte = [0u8; 1];
    loop {
        let left = end
            .checked_duration_since(Instant::now())
            .filter(|d| !d.is_zero())
            .context("no message in time")?;
        stream.set_read_timeout(Some(left))?;
        match stream.read(&mut byte) {
            Ok(0) => bail!("the connection closed"),
            Ok(_) => {}
            Err(e)
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut
                ) =>
            {
                bail!("no message in time")
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e.into()),
        }
        buf.push(byte[0]);
        if byte[0] == b'\n' {
            break;
        }
        if buf.len() >= MAX_LINE {
            byte.zeroize();
            bail!("a line with no end within {MAX_LINE} bytes");
        }
    }
    byte.zeroize();
    let text = std::str::from_utf8(&buf).map_err(|_| anyhow!("not a message"))?;
    Msg::decode(text)
}

fn timeouts(stream: &TcpStream) -> Result<()> {
    stream.set_write_timeout(Some(READ_TIMEOUT))?;
    stream.set_nodelay(true)?;
    Ok(())
}

// ── Site B ──────────────────────────────────────────────────────────────────

/// Serves rounds on `listener`, one at a time, in the order they arrive.
/// Returns after `rounds` connections when given, and never otherwise.
pub fn serve(
    listener: &TcpListener,
    apply: &dyn Apply,
    log: &Log,
    rounds: Option<u64>,
) -> Result<()> {
    let mut b = Responder::new();
    log.write(&Event {
        role: "responder",
        event: "listening",
        ..Default::default()
    });
    for (served, conn) in (1u64..).zip(listener.incoming()) {
        match conn {
            Ok(stream) => serve_one(&mut b, stream, apply, log),
            Err(e) => log.write(&Event {
                role: "responder",
                event: "failed",
                step: Some("accept"),
                why: Some(e.to_string()),
                ..Default::default()
            }),
        }
        b.reset();
        if rounds.is_some_and(|n| served >= n) {
            break;
        }
    }
    Ok(())
}

fn serve_one(b: &mut Responder, stream: TcpStream, apply: &dyn Apply, log: &Log) {
    let mut step = "the key";
    let mut round = None;
    let out = (|| -> Result<(String, u64)> {
        let mut stream = stream;
        timeouts(&stream)?;
        let first = recv(&mut stream)?;
        round = Some(first.round());
        match b.receive(first)? {
            RDo::Send(ack) => send(&mut stream, &ack)?,
            RDo::Apply => bail!("apply before commit"),
        }
        step = "commit";
        match b.receive(recv(&mut stream)?)? {
            RDo::Apply => {}
            RDo::Send(_) => bail!("a second key in one round"),
        }
        step = "apply here";
        let key = b.must_apply().context("no key to apply")?;
        let tag = key.tag();
        let t = Instant::now();
        let applied = apply.apply(key);
        let apply_ms = ms_since(t);
        match applied {
            Ok(()) => {
                if let Some(m) = b.applied() {
                    // If this does not reach A, A runs a new round.
                    let _ = send(&mut stream, &m);
                }
                Ok((tag, apply_ms))
            }
            Err(e) => {
                if let Some(m) = b.apply_failed() {
                    let _ = send(&mut stream, &m);
                }
                Err(e)
            }
        }
    })();
    match out {
        Ok((tag, apply_ms)) => log.write(&Event {
            role: "responder",
            event: "applied",
            round,
            tag: Some(tag),
            apply_ms: Some(apply_ms),
            ..Default::default()
        }),
        Err(e) => log.write(&Event {
            role: "responder",
            event: "failed",
            round,
            step: Some(step),
            why: Some(e.to_string()),
            ..Default::default()
        }),
    }
}

// ── Site A ──────────────────────────────────────────────────────────────────

/// How site A renews.
pub struct Renew {
    /// The local relay client that leads to site B's helper.
    pub relay: String,
    /// The time from one round to the next.
    pub every: Duration,
    /// Stop after this many rounds in step; never when `None`.
    pub rounds: Option<u64>,
    /// The wait before each new try after a failed one; the last repeats.
    pub retry: Vec<Duration>,
}

impl Renew {
    pub fn new(relay: impl Into<String>) -> Self {
        Renew {
            relay: relay.into(),
            every: Duration::from_secs(60),
            rounds: None,
            retry: RETRY_DELAYS.to_vec(),
        }
    }
}

/// A round number above `prev` that also rises across restarts: the clock in
/// milliseconds, or `prev + 1` if the clock stood still or went back.
pub fn next_round(prev: u64) -> u64 {
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0);
    now.max(prev.saturating_add(1))
}

/// Runs rounds from site A: one at start, then one every `every`. A failed
/// try is tried again after the waits of `retry`, and the key that B already
/// holds is applied without a new round.
pub fn renew(opts: &Renew, apply: &dyn Apply, log: &Log) -> Result<()> {
    if opts.retry.is_empty() {
        bail!("no retry delay");
    }
    let mut a = Initiator::new();
    let mut done = 0u64;
    loop {
        let started = Instant::now();
        let mut tries = 0usize;
        loop {
            match attempt(&mut a, &opts.relay, apply, log) {
                Ok(()) => break,
                Err(()) => {
                    let wait = opts.retry[tries.min(opts.retry.len() - 1)];
                    tries += 1;
                    std::thread::sleep(wait);
                }
            }
        }
        done += 1;
        if opts.rounds.is_some_and(|n| done >= n) {
            return Ok(());
        }
        if let Some(rest) = opts.every.checked_sub(started.elapsed()) {
            std::thread::sleep(rest);
        }
    }
}

/// One try: A's own step if B already holds the key, a whole round if not.
/// Logs what happened. `Err` means try again.
fn attempt(
    a: &mut Initiator,
    relay: &str,
    apply: &dyn Apply,
    log: &Log,
) -> std::result::Result<(), ()> {
    let t0 = Instant::now();
    let mut step = "apply here, after the other end applied";
    let alone = a.must_apply().is_some();
    let out = (|| -> Result<(String, u64)> {
        if !alone {
            step = "draw the key";
            let key = Key::random()?;
            let first = a.start(next_round(a.round()), key)?;
            step = "connect";
            let addr = relay
                .to_socket_addrs()?
                .next()
                .with_context(|| format!("{relay} is not an address"))?;
            let mut stream = TcpStream::connect_timeout(&addr, CONNECT_TIMEOUT)?;
            timeouts(&stream)?;
            step = "the key";
            send(&mut stream, &first)?;
            let commit = a
                .receive(&recv(&mut stream)?)?
                .context("no commit to send")?;
            step = "commit";
            send(&mut stream, &commit)?;
            a.receive(&recv(&mut stream)?)?;
            step = "apply here, after the other end applied";
        }
        let key = a.must_apply().context("no key to apply")?;
        let tag = key.tag();
        let t = Instant::now();
        apply.apply(key)?;
        Ok((tag, ms_since(t)))
    })();
    match out {
        Ok((tag, apply_ms)) => {
            a.applied();
            log.write(&Event {
                role: "initiator",
                event: if alone { "applied alone" } else { "applied" },
                round: Some(a.round()),
                tag: Some(tag),
                took_ms: Some(ms_since(t0)),
                apply_ms: Some(apply_ms),
                ..Default::default()
            });
            Ok(())
        }
        Err(e) => {
            a.abandon();
            log.write(&Event {
                role: "initiator",
                event: "failed",
                round: Some(a.round()),
                step: Some(step),
                why: Some(e.to_string()),
                ..Default::default()
            });
            Err(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(n: u8) -> Key {
        Key::from_bytes([n; KEY_LEN])
    }

    #[test]
    fn the_tag_is_a_known_answer_and_eight_hex_digits() {
        // The first four bytes of SHA3-256 over "pqtg-wgkey-tag-v1" and 32
        // bytes of 0x01, worked out with another implementation (Python's
        // hashlib) on 9 December 2026.
        assert_eq!(key(1).tag(), "060a8cc0");
        assert_ne!(key(1).tag(), key(2).tag());
        let drawn = Key::random().unwrap();
        assert_eq!(drawn.tag().len(), 8);
        assert_ne!(drawn.tag(), Key::random().unwrap().tag());
    }

    #[test]
    fn a_key_is_never_printed() {
        let k = key(0x41);
        assert_eq!(format!("{k:?}"), "Key(..)");
        let m = Msg::Psk {
            r: 7,
            key: key(0x41),
        };
        let shown = format!("{m:?}");
        assert!(!shown.contains(&*k.to_base64()), "{shown}");
        assert_eq!(shown, "psk of round 7");
    }

    #[test]
    fn every_message_survives_the_wire() {
        let all = [
            Msg::Psk { r: 3, key: key(9) },
            Msg::Ack {
                r: 3,
                tag: key(9).tag(),
            },
            Msg::Commit { r: 3 },
            Msg::Applied { r: 3 },
            Msg::Failed { r: 3 },
        ];
        for m in &all {
            let line = m.encode();
            assert!(line.ends_with('\n') && line.len() <= MAX_LINE);
            let back = Msg::decode(&line).unwrap();
            assert_eq!(format!("{back:?}"), format!("{m:?}"));
            if let (Msg::Psk { key: a, .. }, Msg::Psk { key: b, .. }) = (m, &back) {
                assert_eq!(a.tag(), b.tag());
            }
        }
    }

    #[test]
    fn lines_that_are_not_messages_are_refused() {
        let k = key(9).to_base64().to_string();
        let bad = [
            String::new(),
            "{}".into(),
            r#"{"v":2,"r":1,"t":"commit"}"#.into(),
            r#"{"v":1,"r":1,"t":"go"}"#.into(),
            r#"{"v":1,"r":1,"t":"commit","x":1}"#.into(),
            format!(r#"{{"v":1,"r":1,"t":"commit","k":"{k}"}}"#),
            r#"{"v":1,"r":1,"t":"psk"}"#.into(),
            r#"{"v":1,"r":1,"t":"psk","k":"AAAA"}"#.into(),
            r#"{"v":1,"r":1,"t":"psk","k":"not base64 !"}"#.into(),
            r#"{"v":1,"r":1,"t":"ack","tag":"xyz"}"#.into(),
            r#"{"v":1,"r":1,"t":"ack","tag":"0123456g"}"#.into(),
            r#"{"v":1,"r":-1,"t":"commit"}"#.into(),
            format!(r#"{{"v":1,"r":1,"t":"commit"}}{}"#, " ".repeat(MAX_LINE)),
        ];
        for line in &bad {
            assert!(Msg::decode(line).is_err(), "accepted: {line:?}");
        }
        assert!(Msg::decode(r#"{"v":1,"r":1,"t":"commit"}"#).is_ok());
    }

    /// A whole round, and what each end holds at each moment.
    #[test]
    fn a_round_in_order() {
        let (mut a, mut b) = (Initiator::new(), Responder::new());
        let first = a.start(5, key(1)).unwrap();
        assert!(a.must_apply().is_none());
        let RDo::Send(ack) = b.receive(first).unwrap() else {
            panic!("no ack")
        };
        assert!(b.must_apply().is_none());
        let commit = a.receive(&ack).unwrap().expect("a commit");
        assert!(a.must_apply().is_none(), "A applies only after B's applied");
        assert!(matches!(b.receive(commit).unwrap(), RDo::Apply));
        assert_eq!(b.must_apply().unwrap().tag(), key(1).tag());
        let told = b.applied().unwrap();
        assert_eq!(b.last_applied(), 5);
        assert!(a.receive(&told).unwrap().is_none());
        assert_eq!(a.must_apply().unwrap().tag(), key(1).tag());
        a.applied();
        assert!(a.must_apply().is_none());
    }

    #[test]
    fn a_keeps_the_key_b_holds_until_its_own_step_succeeds() {
        let (mut a, mut b) = (Initiator::new(), Responder::new());
        let RDo::Send(ack) = b.receive(a.start(1, key(1)).unwrap()).unwrap() else {
            panic!()
        };
        let commit = a.receive(&ack).unwrap().unwrap();
        b.receive(commit).unwrap();
        a.receive(&b.applied().unwrap()).unwrap();
        // A's own step fails, the connection closes, a timeout fires:
        a.abandon();
        a.abandon();
        assert_eq!(a.must_apply().unwrap().tag(), key(1).tag());
        a.applied();
        assert!(a.must_apply().is_none());
    }

    #[test]
    fn a_round_abandoned_before_bs_applied_leaves_nothing_to_apply() {
        let mut a = Initiator::new();
        a.start(1, key(1)).unwrap();
        a.abandon();
        assert!(a.must_apply().is_none());
        // an "applied" for it, arriving late, is refused
        assert!(a.receive(&Msg::Applied { r: 1 }).is_err());
        assert!(a.must_apply().is_none());
    }

    #[test]
    fn the_initiator_refuses_what_is_out_of_turn() {
        let mut a = Initiator::new();
        assert!(a.start(0, key(1)).is_err(), "rounds start above 0");
        a.start(4, key(1)).unwrap();
        assert!(a.start(4, key(2)).is_err(), "rounds rise");
        let mut a = Initiator::new();
        a.start(4, key(1)).unwrap();
        assert!(
            a.receive(&Msg::Applied { r: 4 }).is_err(),
            "applied before commit"
        );
        let mut a = Initiator::new();
        a.start(4, key(1)).unwrap();
        assert!(
            a.receive(&Msg::Ack {
                r: 4,
                tag: key(2).tag()
            })
            .is_err(),
            "another key's tag"
        );
        let mut a = Initiator::new();
        a.start(4, key(1)).unwrap();
        assert!(
            a.receive(&Msg::Ack {
                r: 3,
                tag: key(1).tag()
            })
            .is_err(),
            "another round"
        );
        let mut a = Initiator::new();
        a.start(4, key(1)).unwrap();
        a.receive(&Msg::Ack {
            r: 4,
            tag: key(1).tag(),
        })
        .unwrap();
        assert!(a.receive(&Msg::Failed { r: 4 }).is_err());
        assert!(a.must_apply().is_none());
    }

    #[test]
    fn the_responder_refuses_what_is_out_of_turn() {
        let mut b = Responder::new();
        assert!(
            b.receive(Msg::Commit { r: 1 }).is_err(),
            "commit with no key"
        );
        b.receive(Msg::Psk { r: 2, key: key(1) }).unwrap();
        assert!(
            b.receive(Msg::Commit { r: 3 }).is_err(),
            "commit of another round"
        );
        assert!(b.must_apply().is_none());
        b.receive(Msg::Psk { r: 2, key: key(1) }).unwrap();
        b.receive(Msg::Commit { r: 2 }).unwrap();
        b.applied().unwrap();
        assert!(
            b.receive(Msg::Psk { r: 2, key: key(2) }).is_err(),
            "the same round again"
        );
        assert!(
            b.receive(Msg::Psk { r: 1, key: key(2) }).is_err(),
            "an older round"
        );
        assert!(b.receive(Msg::Psk { r: 3, key: key(2) }).is_ok());
        // a failed apply moves nothing
        b.receive(Msg::Commit { r: 3 }).unwrap();
        assert!(matches!(b.apply_failed(), Some(Msg::Failed { r: 3 })));
        assert_eq!(b.last_applied(), 2);
        assert!(b.applied().is_none());
    }

    /// The rule the Lean file gives: a failed round is tried again soon
    /// enough. Three tries at a whole round, each at its longest (the time
    /// to write a line to a local socket is not counted), the two waits
    /// between them, then A's own step, end within the difference WireGuard's
    /// traffic never sees. A relay out of reach for longer is seen.
    #[test]
    fn three_tries_at_their_longest_fit_the_bound() {
        let round = CONNECT_TIMEOUT + READ_TIMEOUT + READ_TIMEOUT;
        let worst = round * 3 + RETRY_DELAYS[0] + RETRY_DELAYS[1] + APPLY_TIMEOUT;
        assert!(
            worst.as_secs() <= UNSEEN_DIFFERENCE_S,
            "{} s is more than {UNSEEN_DIFFERENCE_S} s",
            worst.as_secs()
        );
        assert!(APPLY_TIMEOUT < READ_TIMEOUT, "B applies while A waits");
    }

    #[test]
    fn round_numbers_rise() {
        let a = next_round(0);
        assert!(a > 1_700_000_000_000, "the clock in milliseconds");
        assert_eq!(next_round(u64::MAX - 1), u64::MAX);
        assert!(next_round(a) > a);
    }

    #[cfg(unix)]
    #[test]
    fn the_command_gets_the_key_on_its_input_and_not_on_its_command_line() {
        let dir = std::env::temp_dir().join(format!("wgkey-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let got = dir.join("got");
        let cmd = ApplyCommand::new(vec![
            "/bin/sh".into(),
            "-c".into(),
            format!("cat > {}", got.display()),
        ])
        .unwrap();
        cmd.apply(&key(7)).unwrap();
        let text = std::fs::read_to_string(&got).unwrap();
        assert_eq!(text, format!("{}\n", key(7).to_base64().as_str()));
        assert!(!cmd.argv.iter().any(|a| a.contains(&*key(7).to_base64())));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_command_that_fails_or_hangs_is_a_failed_apply() {
        let fails =
            ApplyCommand::new(vec!["/bin/sh".into(), "-c".into(), "exit 3".into()]).unwrap();
        assert!(fails.apply(&key(1)).is_err());
        let hangs = ApplyCommand::new(vec!["/bin/sh".into(), "-c".into(), "exec sleep 30".into()])
            .unwrap()
            .with_timeout(Duration::from_millis(200));
        let t = Instant::now();
        assert!(hangs.apply(&key(1)).is_err());
        assert!(t.elapsed() < Duration::from_secs(5));
        assert!(ApplyCommand::new(vec![]).is_err());
        assert!(ApplyCommand::new(vec!["/no/such/program".into()])
            .unwrap()
            .apply(&key(1))
            .is_err());
    }
}
