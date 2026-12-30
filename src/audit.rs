//! Audit logging for security compliance.
//!
//! One JSON line per control-plane event. Each gateway run starts a
//! *segment* with a random 32-byte `log_id`, and the lines of a segment form
//! a hash chain over their exact bytes as written (without the newline):
//!
//! ```text
//! h_start = H(D[audit/v1/genesis], [log_id])
//! h_seq   = H(D[audit/v1/entry],   [h_prev, line_bytes])
//! ```
//!
//! A `checkpoint` line carries a signature over
//! `H(D[audit/v1/checkpoint], [log_id, be64(through_seq), h_through_seq])`.
//! The first line of a segment (`segment_start`) records
//! `H(D[audit/v1/tail], [line])` of the line before it in the file, which
//! links the segment to whatever the file already held. [`verify_log_with`]
//! (`--verify-audit-log`) checks all of it. Vectors:
//! `tests/vectors/audit-v1.json`.
//!
//! **Which key signs a segment** ([`CheckpointSigner`]). One key signs every
//! checkpoint of a segment, and the segment's first line names it:
//!
//! - the audit key of the key store, SLH-DSA-SHAKE-256s, category 5
//!   (`"audit_key": {"alg", "public"}`; a signature is 29,792 bytes, a
//!   checkpoint line about 40 KB). The verifier is given the key's
//!   fingerprint, as `--print-keys` prints it, computes the fingerprint of
//!   the public key the log carries, and accepts the segment only when the
//!   two are the same;
//! - or, where no audit key exists, the SLH-DSA-SHAKE-128f key of the
//!   gateway's persisted identity, category 1 (`"slh_dsa_vk"`, as before:
//!   such a segment is byte for byte what earlier versions wrote). The
//!   verifier is given that key, from `proxy.pub`.
//!
//! The chain, the checkpoint message and the vectors are the same for both.
//! A verifier of an earlier version refuses a segment signed by an audit
//! key: it finds no `slh_dsa_vk` that matches its own.
//!
//! A `signing_fault` line (`src/signing.rs`) is chained like any other event
//! but asks for no checkpoint, and no checkpoint follows it in its segment:
//! the process that wrote it makes no further signature and stops. The
//! format and the verifier are unchanged by it.
//!
//! What this does not cover (`docs/THREAT-MODEL.md` S4, T9): the signing key
//! is a file on the same host, so whoever controls the host can re-sign a
//! forged log; events after the last checkpoint stay unsigned until the next
//! one; and removing the end of the file, its last checkpoint included,
//! leaves nothing to detect unless checkpoints were copied elsewhere.

use crate::crypto::PqKeyExchange;
use crate::kdf::{self, AUDIT_V1_CHECKPOINT, AUDIT_V1_ENTRY, AUDIT_V1_GENESIS, AUDIT_V1_TAIL};
use crate::keystore::{self, KeyAlg, KeyStore, Role, StoredKey};
use crate::signing::{self, SignSite};
use anyhow::{anyhow, bail, Result};
use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use chrono::{DateTime, Utc};
use serde::Serialize;
use serde_json::{json, Value};
use std::fs::{File, OpenOptions};
use std::io::{BufRead, Read, Seek, SeekFrom, Write};
use std::net::SocketAddr;
use std::path::Path;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};
use std::time::Duration;
use tokio::sync::Notify;

/// Format tag written in every `segment_start`.
pub const FORMAT: &str = "pqtg-audit-v1";

const SEGMENT_START: &str = "segment_start";
const CHECKPOINT: &str = "checkpoint";
/// Written by [`AuditLog::record_signing_fault`] only (`src/signing.rs`).
/// To [`verify_log`] it is an ordinary event line.
const SIGNING_FAULT: &str = "signing_fault";
/// What a checkpoint signed by an identity's key says of its algorithm.
const SIGNATURE_ALG: &str = "slh-dsa-shake128f";
/// The algorithm of an audit key: the one the audit role takes
/// (`keystore::Role::takes`).
const AUDIT_KEY_ALG: KeyAlg = KeyAlg::SlhDsaShake256s;

static AUDIT_LOG: OnceLock<Arc<AuditLog>> = OnceLock::new();

/// An audit key of an open key store, by its fingerprint. The store holds
/// the key; this asks it for signatures. Made by [`choose_audit_key`].
#[derive(Clone)]
pub struct AuditKey {
    store: Arc<KeyStore>,
    fingerprint: [u8; 32],
}

impl AuditKey {
    fn key(&self) -> &StoredKey {
        // `choose_audit_key` found it there, and a store behind an `Arc`
        // loses no key.
        self.store
            .find(Role::Audit, AUDIT_KEY_ALG, &self.fingerprint)
            .expect("the audit key is in its store")
    }

    /// The key's fingerprint as it is printed and as a verifier is given it.
    pub fn printed_fingerprint(&self) -> String {
        self.key().printed_fingerprint()
    }

    /// The last second the key is valid (seconds since 1970-01-01 00:00:00
    /// UTC).
    pub fn not_after(&self) -> u64 {
        self.key().not_after
    }
}

impl std::fmt::Debug for AuditKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "AuditKey({})", self.printed_fingerprint())
    }
}

/// Which audit key of a key store signs at a given time.
#[derive(Debug)]
pub enum AuditKeyChoice {
    /// The one the key store's rule picks: made first among those that have
    /// not ended (`KeyStore::signer`).
    Current(AuditKey),
    /// Every audit key of the store has ended. This is the one that ended
    /// last. It still signs: a log signed by a key past its date is worth
    /// more than a log that is not signed, or signed at a lower category. The
    /// caller says so where the operator reads it.
    Ended(AuditKey),
    /// The store holds no audit key.
    None,
}

/// The audit key of `store` that signs a segment opened at `now` (seconds
/// since 1970-01-01 00:00:00 UTC). It is chosen once, when the log is opened,
/// and signs for the whole run.
pub fn choose_audit_key(store: &Arc<KeyStore>, now: u64) -> AuditKeyChoice {
    let pick = |key: &StoredKey| AuditKey {
        store: Arc::clone(store),
        fingerprint: key.fingerprint,
    };
    if let Some(key) = store.signer(Role::Audit, AUDIT_KEY_ALG, now) {
        AuditKeyChoice::Current(pick(key))
    } else if let Some(key) = store.last_ended(Role::Audit, AUDIT_KEY_ALG, now) {
        AuditKeyChoice::Ended(pick(key))
    } else {
        AuditKeyChoice::None
    }
}

/// What signs the checkpoints of a segment.
#[derive(Clone, Debug)]
pub enum CheckpointSigner {
    /// The SLH-DSA-SHAKE-128f key of the gateway's identity: category 1.
    Identity(Arc<PqKeyExchange>),
    /// An audit key of the key store, SLH-DSA-SHAKE-256s: category 5.
    AuditKey(AuditKey),
}

impl CheckpointSigner {
    /// Sign `msg`, through the one place PQTG signs, as an audit checkpoint.
    fn sign(&self, msg: &[u8]) -> Result<Vec<u8>> {
        match self {
            Self::Identity(identity) => identity.sign_hash_based(msg),
            Self::AuditKey(key) => {
                signing::sign(key.key().handle(), msg, SignSite::AuditCheckpoint)
            }
        }
    }

    /// The algorithm's name as a checkpoint line gives it.
    fn algorithm(&self) -> &'static str {
        match self {
            Self::Identity(_) => SIGNATURE_ALG,
            Self::AuditKey(_) => AUDIT_KEY_ALG.name(),
        }
    }
}

/// Start of a segment's chain.
pub fn chain_genesis(log_id: &[u8; 32]) -> [u8; 32] {
    kdf::hash(&AUDIT_V1_GENESIS, &[log_id.as_slice()])
}

/// Chain step over one line, as written and without its newline.
pub fn chain_entry(prev: &[u8; 32], line: &[u8]) -> [u8; 32] {
    kdf::hash(&AUDIT_V1_ENTRY, &[prev.as_slice(), line])
}

/// The 32 bytes a checkpoint signs.
pub fn checkpoint_message(log_id: &[u8; 32], through_seq: u64, head: &[u8; 32]) -> [u8; 32] {
    kdf::hash(
        &AUDIT_V1_CHECKPOINT,
        &[
            log_id.as_slice(),
            &through_seq.to_be_bytes(),
            head.as_slice(),
        ],
    )
}

/// What a `segment_start` records about the line before it.
pub fn tail_hash(line: &[u8]) -> [u8; 32] {
    kdf::hash(&AUDIT_V1_TAIL, &[line])
}

#[derive(Serialize)]
struct AuditEntry<'a> {
    seq: u64,
    timestamp: DateTime<Utc>,
    event_type: &'a str,
    details: Value,
}

/// An open audit log: appends chained lines and writes checkpoints.
pub struct AuditLog {
    state: Mutex<State>,
    signer: Option<CheckpointSigner>,
    checkpoint_every: u64,
    wake: Notify,
}

struct State {
    out: File,
    log_id: [u8; 32],
    head: [u8; 32],
    next_seq: u64,
    /// Lines other than checkpoints written in this segment.
    events: u64,
    /// `events` as of the last checkpoint written.
    events_signed: u64,
    /// Set by a signing fault: no checkpoint is taken or written in this
    /// segment from then on.
    sealed: bool,
}

/// What the next checkpoint covers: taken under the lock, signed outside it.
pub struct Snapshot {
    log_id: [u8; 32],
    through_seq: u64,
    head: [u8; 32],
    events: u64,
}

impl AuditLog {
    /// Open (or create) the log at `path` and start a new segment. With a
    /// signer, checkpoints are signed by its SLH-DSA key; without one the
    /// segment is hash-chained only and marked `"signed": false`.
    // Kept for library users and the tests; the binary opens through
    // `init_with`.
    #[allow(dead_code)]
    pub fn open(
        path: &Path,
        signer: Option<Arc<PqKeyExchange>>,
        checkpoint_every: u64,
    ) -> Result<Arc<Self>> {
        Self::open_with(
            path,
            signer.map(CheckpointSigner::Identity),
            checkpoint_every,
        )
    }

    /// [`AuditLog::open`], with the signer given as an identity or as an
    /// audit key of the key store ([`CheckpointSigner`]). The segment's first
    /// line names the key that signs it.
    pub fn open_with(
        path: &Path,
        signer: Option<CheckpointSigner>,
        checkpoint_every: u64,
    ) -> Result<Arc<Self>> {
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent)?;
        }
        let mut out = OpenOptions::new()
            .create(true)
            .read(true)
            .append(true)
            .open(path)?;
        let prev_line = last_line(&mut out)?;

        let mut log_id = [0u8; 32];
        crate::provider::current().fill_random(&mut log_id)?;
        let log = Arc::new(Self {
            state: Mutex::new(State {
                out,
                log_id,
                head: chain_genesis(&log_id),
                next_seq: 0,
                events: 0,
                events_signed: 0,
                sealed: false,
            }),
            checkpoint_every: checkpoint_every.max(1),
            wake: Notify::new(),
            signer,
        });
        let mut details = json!({
            "format": FORMAT,
            "log_id": hex(&log_id),
            "prev_tail": prev_line.map(|l| hex(&tail_hash(&l))),
            "signed": log.signer.is_some(),
            "slh_dsa_vk": match &log.signer {
                Some(CheckpointSigner::Identity(identity)) => {
                    Some(hex(identity.slh_dsa_pk_bytes()))
                }
                _ => None,
            },
            "version": env!("CARGO_PKG_VERSION"),
        });
        // A segment signed by an audit key names it. One signed by an
        // identity's key has no such field: its first line is what earlier
        // versions wrote.
        if let Some(CheckpointSigner::AuditKey(key)) = &log.signer {
            details["audit_key"] = json!({
                "alg": AUDIT_KEY_ALG.name(),
                "public": hex(&key.key().public),
            });
        }
        log.append(SEGMENT_START, details)?;
        Ok(log)
    }

    /// Append one event. `segment_start`, `checkpoint` and `signing_fault`
    /// are reserved.
    pub fn record(&self, event_type: &str, details: Value) -> Result<()> {
        if event_type == SEGMENT_START || event_type == CHECKPOINT || event_type == SIGNING_FAULT {
            bail!("audit event type {event_type} is reserved");
        }
        self.append(event_type, details)
    }

    /// Append a `signing_fault` event (`src/signing.rs`) and take no
    /// checkpoint in this segment from then on. The line is chained like any
    /// other, written, flushed and synced to disk, but it wakes no
    /// checkpointer, and no checkpoint follows it: a checkpoint is an
    /// SLH-DSA signature, and a process that has just seen a signing fault
    /// makes none. The line stays after the segment's last checkpoint, where
    /// [`verify_log`] counts it as an event nothing signs yet.
    pub fn record_signing_fault(&self, details: Value) -> Result<()> {
        let mut st = self.lock();
        st.sealed = true;
        Self::write_line(&mut st, SIGNING_FAULT, details)?;
        st.events += 1;
        st.out.sync_data()?;
        Ok(())
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Write one chained line, under the lock the caller holds.
    fn write_line(st: &mut State, event_type: &str, details: Value) -> Result<()> {
        let entry = AuditEntry {
            seq: st.next_seq,
            timestamp: Utc::now(),
            event_type,
            details,
        };
        let mut line = serde_json::to_vec(&entry)?;
        let head = chain_entry(&st.head, &line);
        line.push(b'\n');
        st.out.write_all(&line)?;
        st.out.flush()?;

        st.head = head;
        st.next_seq += 1;
        Ok(())
    }

    fn append(&self, event_type: &str, details: Value) -> Result<()> {
        let mut st = self.lock();
        Self::write_line(&mut st, event_type, details)?;
        st.events += 1;
        if self.signer.is_some()
            && !st.sealed
            && st.events - st.events_signed >= self.checkpoint_every
        {
            self.wake.notify_one();
        }
        Ok(())
    }

    /// The checkpoint to sign next, or `None` if the log is unsigned, no
    /// event arrived since the last checkpoint (an idle gateway writes none),
    /// or a signing fault sealed the segment.
    pub fn snapshot(&self) -> Option<Snapshot> {
        self.snapshot_at_least(1)
    }

    /// [`AuditLog::snapshot`], but `None` until at least `unsigned` events
    /// are unsigned.
    fn snapshot_at_least(&self, unsigned: u64) -> Option<Snapshot> {
        self.signer.as_ref()?;
        let st = self.lock();
        if st.events - st.events_signed < unsigned.max(1) || st.sealed {
            return None;
        }
        Some(Snapshot {
            log_id: st.log_id,
            through_seq: st.next_seq.checked_sub(1)?,
            head: st.head,
            events: st.events,
        })
    }

    fn write_checkpoint(&self, snap: &Snapshot, signature: &[u8]) -> Result<()> {
        let mut st = self.lock();
        if st.sealed {
            bail!("no audit checkpoint is written after a signing fault");
        }
        Self::write_line(
            &mut st,
            CHECKPOINT,
            json!({
                "through_seq": snap.through_seq,
                "chain_head": hex(&snap.head),
                "alg": self
                    .signer
                    .as_ref()
                    .map_or(SIGNATURE_ALG, CheckpointSigner::algorithm),
                "signature": B64.encode(signature),
            }),
        )?;
        st.events_signed = st.events_signed.max(snap.events);
        Ok(())
    }

    /// Test only: did an event ask the checkpointer for a checkpoint since
    /// the last call? `notify_one` with no task waiting stores a permit,
    /// which `notified()` takes at once; with none stored it waits.
    #[cfg(test)]
    pub(crate) async fn checkpoint_requested(&self) -> bool {
        tokio::time::timeout(Duration::from_millis(50), self.wake.notified())
            .await
            .is_ok()
    }

    /// Test only: a stalled disk. A thread takes the log's lock and never
    /// gives it back, so every later write waits for good. Returns once the
    /// lock is held.
    #[cfg(test)]
    pub(crate) fn stall_for_test(self: &Arc<Self>) {
        let log = Arc::clone(self);
        let (held, wait) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _state = log.lock();
            let _ = held.send(());
            loop {
                std::thread::park();
            }
        });
        wait.recv().expect("the stalling thread holds the lock");
    }

    /// Sign and append a checkpoint now if any event is unsigned; returns
    /// whether one was written. Blocks for one SLH-DSA signature (about a
    /// second and more with an audit key), so async code uses
    /// [`AuditLog::spawn_checkpointer`] instead.
    // The binary only uses the background checkpointer; tests and library
    // users call this.
    #[allow(dead_code)]
    pub fn checkpoint_now(&self) -> Result<bool> {
        let Some(snap) = self.snapshot() else {
            return Ok(false);
        };
        let signer = self.signer.as_ref().expect("a snapshot implies a signer");
        let msg = checkpoint_message(&snap.log_id, snap.through_seq, &snap.head);
        let sig = signer.sign(&msg)?;
        self.write_checkpoint(&snap, &sig)?;
        Ok(true)
    }

    /// Write checkpoints in the background: every `every`, or as soon as
    /// `checkpoint_every` events are unsigned. Signing runs on the blocking
    /// pool, never under the log's lock. `None` for an unsigned log.
    pub fn spawn_checkpointer(
        self: &Arc<Self>,
        every: Duration,
    ) -> Option<tokio::task::JoinHandle<()>> {
        let signer = self.signer.clone()?;
        let log = Arc::clone(self);
        Some(tokio::spawn(async move {
            let mut tick = tokio::time::interval(every);
            tick.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
            loop {
                // A wake-up by an event signs only once `checkpoint_every`
                // events are unsigned. An event logged while a checkpoint is
                // being signed asks again, since the signed count moves only
                // once the checkpoint is written, and `notify_one` keeps the
                // request; signing on it would add a checkpoint for just the
                // few events logged meanwhile (GitHub issue 12's load run).
                let unsigned = tokio::select! {
                    _ = tick.tick() => 1,
                    _ = log.wake.notified() => log.checkpoint_every,
                };
                let Some(snap) = log.snapshot_at_least(unsigned) else {
                    continue;
                };
                let msg = checkpoint_message(&snap.log_id, snap.through_seq, &snap.head);
                let signer = signer.clone();
                match tokio::task::spawn_blocking(move || signer.sign(&msg)).await {
                    Ok(Ok(sig)) => {
                        if let Err(e) = log.write_checkpoint(&snap, &sig) {
                            eprintln!("Failed to write audit checkpoint: {e}");
                        }
                    }
                    Ok(Err(e)) => eprintln!("Failed to sign audit checkpoint: {e}"),
                    Err(e) => eprintln!("Audit checkpoint signing task failed: {e}"),
                }
            }
        }))
    }
}

/// The last line of `file` (without its newline), or `None` if it is empty.
/// A file that does not end with a newline (a write cut short) gets one, so
/// the next line starts cleanly; the partial line counts as the last line.
fn last_line(file: &mut File) -> Result<Option<Vec<u8>>> {
    const CHUNK: u64 = 64 * 1024;
    let len = file.seek(SeekFrom::End(0))?;
    if len == 0 {
        return Ok(None);
    }
    let mut last = [0u8; 1];
    file.seek(SeekFrom::Start(len - 1))?;
    file.read_exact(&mut last)?;
    let ends_with_newline = last[0] == b'\n';
    let end = if ends_with_newline { len - 1 } else { len };

    // Checkpoint lines run to ~23 KB, so search backwards in chunks rather
    // than reading the whole file.
    let mut start = 0;
    let mut cursor = end;
    while cursor > 0 {
        let n = CHUNK.min(cursor);
        cursor -= n;
        let mut chunk = vec![0u8; n as usize];
        file.seek(SeekFrom::Start(cursor))?;
        file.read_exact(&mut chunk)?;
        if let Some(i) = chunk.iter().rposition(|&b| b == b'\n') {
            start = cursor + i as u64 + 1;
            break;
        }
    }
    let mut line = vec![0u8; (end - start) as usize];
    file.seek(SeekFrom::Start(start))?;
    file.read_exact(&mut line)?;
    if !ends_with_newline {
        file.write_all(b"\n")?;
    }
    Ok(Some(line))
}

/// Start the audit log at `path`, hash-chained but unsigned.
// Kept for library users; the binary calls `init_signed`.
#[allow(dead_code)]
pub fn init(path: &str) -> Result<()> {
    init_signed(path, None, 1).map(|_| ())
}

/// Start the audit log at `path`, signed by an identity's key when one is
/// given. With `signer`, call [`AuditLog::spawn_checkpointer`] on the result
/// to have checkpoints written.
// Kept for library users; the binary calls `init_with`.
#[allow(dead_code)]
pub fn init_signed(
    path: &str,
    signer: Option<Arc<PqKeyExchange>>,
    checkpoint_every: u64,
) -> Result<Arc<AuditLog>> {
    init_with(
        path,
        signer.map(CheckpointSigner::Identity),
        checkpoint_every,
    )
}

/// [`init_signed`], with the signer given as an identity or as an audit key
/// of the key store ([`CheckpointSigner`]).
pub fn init_with(
    path: &str,
    signer: Option<CheckpointSigner>,
    checkpoint_every: u64,
) -> Result<Arc<AuditLog>> {
    let log = AuditLog::open_with(Path::new(path), signer, checkpoint_every)?;
    AUDIT_LOG
        .set(Arc::clone(&log))
        .map_err(|_| anyhow!("the audit log is already initialised"))?;
    Ok(log)
}

pub fn log_startup(config: &crate::config::Config) {
    write_entry(
        "startup",
        serde_json::json!({
            "version": env!("CARGO_PKG_VERSION"),
            "listen_address": config.proxy.listen.to_string(),
            "pq_algorithm": &config.security.pq_algorithm,
            "sig_algorithm": &config.security.sig_algorithm,
        }),
    );
}

pub fn log_connection(peer: &SocketAddr) {
    write_entry(
        "connection",
        serde_json::json!({
            "peer_address": peer.to_string(),
        }),
    );
}

pub fn log_key_request(peer: &SocketAddr, key_id: &str, size: usize) {
    write_entry(
        "key_request",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "key_id": key_id,
            "size": size,
        }),
    );
}

pub fn log_qkd_key_used(peer: &SocketAddr, key_id: &str) {
    write_entry(
        "qkd_key_used",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "qkd_key_id": key_id,
        }),
    );
}

/// What is recorded of a tunnel that opened.
pub struct TunnelOpened<'a> {
    /// The client: under `relay-7` its identity fingerprint, the one of the
    /// allow-list; under wire 4.0 its name in the clients' file.
    pub client: &'a str,
    /// The tunnel's handshake: `relay-7` or `4.0`.
    pub wire: &'a str,
    /// The suite, under wire 4.0. `relay-7` has no choice of one.
    pub suite: Option<&'a str>,
    /// What the handshake exchanged keys with and was signed with.
    pub key_exchange: &'a str,
    pub signature: &'a str,
}

/// The tunnel (relay mode, server side): a client was admitted and its
/// tunnel to the backend is open. Written only by a gateway that also
/// serves a tunnel: a standalone relay opens no audit log.
pub fn log_tunnel_open(peer: &SocketAddr, opened: &TunnelOpened<'_>) {
    write_entry(
        "tunnel_open",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "client": opened.client,
            "wire": opened.wire,
            "suite": opened.suite,
            "key_exchange": opened.key_exchange,
            "signature": opened.signature,
        }),
    );
}

/// A tunnel closed: the bytes it carried each way when it ended in order,
/// or why it ended. The bytes are counts of what was carried, never the
/// content: the tunnel does not read what it carries.
pub fn log_tunnel_closed(
    peer: &SocketAddr,
    client: &str,
    carried: Option<(u64, u64)>,
    error: Option<&str>,
) {
    write_entry(
        "tunnel_closed",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "client": client,
            "bytes_to_client": carried.map(|c| c.0),
            "bytes_from_client": carried.map(|c| c.1),
            "error": error,
        }),
    );
}

/// The tunnel refused a connection before any tunnel formed: a client that
/// is not in the allow-list, a hello that does not verify, a backend that
/// does not answer.
pub fn log_tunnel_refused(peer: &SocketAddr, reason: &str) {
    write_entry(
        "tunnel_refused",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "reason": reason,
        }),
    );
}

pub fn log_auth_failure(peer: &SocketAddr, reason: &str) {
    write_entry(
        "auth_failure",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "reason": reason,
        }),
    );
}

/// A client went over one of its per-minute limits (`src/ratelimit.rs`):
/// `what` is "handshakes" or "key requests". The handshake was refused, or
/// the session ended.
pub fn log_rate_limited(peer: &SocketAddr, client_key: &str, what: &str, per_minute: usize) {
    write_entry(
        "rate_limited",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "client_key": client_key,
            "what": what,
            "limit_per_minute": per_minute,
        }),
    );
}

/// A session of wire 4.0 was agreed: who the client is by its registered
/// name, the suite chosen and whether a QKD key is in the session's keys.
/// The console (`src/console.rs`) reads these lines; no key, no secret.
pub fn log_session(
    peer: &SocketAddr,
    client: &str,
    wire: &str,
    suite: &str,
    key_mode: &str,
    hello_bytes: (usize, usize),
) {
    write_entry(
        "session",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "client": client,
            "wire": wire,
            "suite": suite,
            "key_mode": key_mode,
            "client_hello_bytes": hello_bytes.0,
            "server_hello_bytes": hello_bytes.1,
        }),
    );
}

/// A key was delivered in a session: its identifier and its length, and
/// the length of the sealed message that carried it. Never the key.
pub fn log_key_delivered(peer: &SocketAddr, key_id: &str, key_bytes: usize, frame_bytes: usize) {
    write_entry(
        "key_delivered",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "key_id": key_id,
            "key_bytes": key_bytes,
            "frame_bytes": frame_bytes,
        }),
    );
}

/// Wire 4.0 is on at this start: the install's identifier and the
/// fingerprints of the handshake keys that sign, as clients pin them.
pub fn log_wire4_ready(install_id: &str, handshake_keys: &[String]) {
    write_entry(
        "wire4_ready",
        serde_json::json!({
            "install_id": install_id,
            "handshake_keys": handshake_keys,
        }),
    );
}

/// Something an operator should look at now, as opposed to a refusal the
/// gateway handled. `kind` names it (`sae_drained`, `qkd_key_unavailable`);
/// `details` says what and for whom. An alert on `"event_type":"alarm"` in
/// this log catches every one.
pub fn log_alarm(kind: &str, mut details: Value) {
    if let Value::Object(map) = &mut details {
        map.insert("kind".to_string(), Value::String(kind.to_string()));
    }
    write_entry("alarm", details);
}

/// Audit-log helper for unexpected internal errors. Currently called only
/// from rare paths; `#[allow(dead_code)]` because the bin's hot path goes
/// through `tracing::error!` instead.
#[allow(dead_code)]
pub fn log_error(context: &str, error: &str) {
    write_entry(
        "error",
        serde_json::json!({
            "context": context,
            "error": error,
        }),
    );
}

/// Record a signing fault in the audit log the binary started, if any
/// (`src/signing.rs`; a standalone relay starts none). No checkpoint follows
/// it (see [`AuditLog::record_signing_fault`]). The process is about to stop,
/// so a failure is only reported, on standard error. `src/signing.rs` waits
/// a bounded time for this call: on a stalled disk the process exits without
/// it, and the line can then be missing or cut short.
pub fn log_signing_fault(details: Value) {
    if let Some(log) = AUDIT_LOG.get() {
        if let Err(e) = log.record_signing_fault(details) {
            eprintln!("Failed to write the signing fault to the audit log: {e}");
        }
    }
}

/// Record who the gateway lets in, as it read its allowed-keys file at this
/// start (`policy::loaded_record`). One `policy_loaded` line per start,
/// chained and covered by the next checkpoint like any other event.
pub fn log_policy_loaded(details: Value) {
    write_entry("policy_loaded", details);
}

/// An order of the root was put in force (`src/suite_order.rs`): its serial,
/// the suite to move to, the suites retired and the two moments. A refused
/// order is an alarm, `suite_order_refused`.
pub fn log_suite_order(details: Value) {
    write_entry("suite_order", details);
}

/// A tunnel moved to another suite without closing (the switch of suite
/// inside an open tunnel, `src/tunnel_switch.rs`): from then on both its
/// directions are under keys that took the secret of a handshake under the
/// new suite. `order` is the serial of the order of the root that made the
/// gateway ask, when one did. A switch asked by an order that does not take
/// place is an alarm, `tunnel_switch_failed`.
pub fn log_tunnel_switch(peer: &SocketAddr, moved: &TunnelSwitched<'_>) {
    write_entry(
        "tunnel_switch",
        serde_json::json!({
            "peer_address": peer.to_string(),
            "client": moved.client,
            "from_suite": moved.from,
            "suite": moved.to,
            "key_exchange": moved.key_exchange,
            "signature": moved.signature,
            "order": moved.order,
        }),
    );
}

/// What [`log_tunnel_switch`] records.
pub struct TunnelSwitched<'a> {
    /// The client's name in the clients' file.
    pub client: &'a str,
    /// The suite the tunnel was on, and the one it is on.
    pub from: &'a str,
    pub to: &'a str,
    /// What the handshake of the switch exchanged keys with and was signed
    /// with.
    pub key_exchange: &'a str,
    pub signature: &'a str,
    /// The serial of the order of the root that asked for it, if one did.
    pub order: Option<u64>,
}

fn write_entry(event_type: &str, details: Value) {
    if let Some(log) = AUDIT_LOG.get() {
        if let Err(e) = log.record(event_type, details) {
            eprintln!("Failed to write audit log: {e}");
        }
    }
}

/// Result of [`verify_log`].
#[derive(Debug, Default)]
pub struct VerifyReport {
    /// Lines before the first segment written in the older, unchained
    /// format: there is nothing to verify.
    pub legacy_lines: u64,
    /// Lines with a `seq` but no `segment_start` before them: the start of
    /// their run is missing (a copy made by `copytruncate`, or a cut file),
    /// so they cannot be verified.
    pub unanchored_lines: u64,
    pub segments: Vec<SegmentReport>,
    /// Every check that failed. Empty means no check failed, which is not the
    /// same as verified: see [`VerifyReport::verdict`].
    pub problems: Vec<String>,
}

/// The bottom line of a [`VerifyReport`].
#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    /// No check failed and every segment has a verified checkpoint.
    Verified,
    /// No check failed, but part of the log could not be verified:
    /// [`VerifyReport::unverified`] says which.
    NotVerified,
    /// A check failed: [`VerifyReport::problems`].
    Failed,
}

impl VerifyReport {
    pub fn verdict(&self) -> Verdict {
        if !self.problems.is_empty() {
            Verdict::Failed
        } else if !self.unverified().is_empty() {
            Verdict::NotVerified
        } else {
            Verdict::Verified
        }
    }

    /// How many segments an identity's key signs, at category 1. The rule
    /// for records that must last is category 5: such a segment verifies,
    /// and a report says how many there are.
    pub fn signed_at_category_1(&self) -> usize {
        self.segments
            .iter()
            .filter(|s| s.signer == SegmentSigner::Identity)
            .count()
    }

    /// The parts of the log nothing verifies. A chain without a signature
    /// proves nothing: anyone who can write the file can rebuild it.
    pub fn unverified(&self) -> Vec<String> {
        let mut out = Vec::new();
        if self.segments.is_empty() {
            out.push("the log has no segment in the signed format".to_string());
        }
        if self.unanchored_lines > 0 {
            out.push(format!(
                "{} line(s) at the start belong to a run whose first line is missing \
                 (copied with copytruncate, or cut)",
                self.unanchored_lines
            ));
        }
        for (i, seg) in self.segments.iter().enumerate() {
            if !seg.signed {
                out.push(format!(
                    "segment {} (line {}) was written without a signing key: \
                     chained, not signed",
                    i + 1,
                    seg.first_line
                ));
            } else if seg.checkpoints == 0 {
                out.push(format!(
                    "segment {} (line {}) has no verified checkpoint",
                    i + 1,
                    seg.first_line
                ));
            }
        }
        out
    }
}

/// What a segment's first line says of the key that signs it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SegmentSigner {
    /// Chained, not signed.
    Unsigned,
    /// The SLH-DSA-SHAKE-128f key of a gateway's identity: category 1.
    Identity,
    /// An audit key, SLH-DSA-SHAKE-256s: category 5. Its fingerprint is
    /// computed by the verifier from the public key the segment carries.
    AuditKey { fingerprint: String },
    /// The first line names an audit key that cannot be read.
    Unreadable,
}

impl SegmentSigner {
    /// In words, for a report.
    pub fn describe(&self) -> String {
        match self {
            Self::Unsigned => "not signed".to_owned(),
            Self::Identity => {
                "signed with an identity's SLH-DSA-SHAKE-128f key (category 1)".to_owned()
            }
            Self::AuditKey { fingerprint } => {
                format!("signed with the audit key {fingerprint} (category 5)")
            }
            Self::Unreadable => "signed with a key that cannot be read".to_owned(),
        }
    }
}

/// The keys a verifier of the audit log trusts. A segment verifies only
/// under one of them.
#[derive(Clone, Debug, Default)]
pub struct TrustedKeys {
    /// The SLH-DSA-SHAKE-128f verification key of the gateway's identity:
    /// the last 32 bytes of `proxy.pub`.
    pub identity_slh_dsa_vk: Option<Vec<u8>>,
    /// The fingerprints of the audit keys: what `--print-keys` prints after
    /// `slh-dsa-shake-256s:SHA3-256:`, as 32 bytes
    /// (`keystore::parse_fingerprint`).
    pub audit_keys: Vec<[u8; 32]>,
}

#[derive(Debug)]
pub struct SegmentReport {
    /// 1-based line number of the segment's `segment_start`.
    pub first_line: u64,
    pub log_id: String,
    /// Whether the gateway had a signing key for this segment.
    pub signed: bool,
    /// Which key the segment says signs it.
    pub signer: SegmentSigner,
    /// Lines in the segment, checkpoints included.
    pub lines: u64,
    /// Checkpoints whose signature verified.
    pub checkpoints: u64,
    /// Highest seq covered by a verified checkpoint.
    pub signed_through: Option<u64>,
    /// Events (not checkpoints) after `signed_through`: nothing signs them yet.
    pub unsigned_events: u64,
    /// Line at which the chain stopped matching; nothing after it is checked.
    pub broken_at: Option<u64>,
}

/// The key a segment's checkpoints are checked under: the one its first
/// line names, once it is found among the keys the verifier trusts.
enum SegmentKey {
    /// Not signed, or signed by a key the verifier does not trust or cannot
    /// read: no checkpoint of the segment verifies.
    None,
    /// The trusted SLH-DSA-SHAKE-128f verification key of an identity.
    Identity(Vec<u8>),
    /// The audit public key the segment carries, whose fingerprint is one
    /// the verifier trusts.
    Audit(Vec<u8>),
}

struct Segment {
    report: SegmentReport,
    log_id: [u8; 32],
    head: [u8; 32],
    heads: Vec<[u8; 32]>,
    is_checkpoint: Vec<bool>,
    key: SegmentKey,
}

impl Segment {
    fn finish(mut self) -> SegmentReport {
        let from = self.report.signed_through.map_or(0, |s| s + 1) as usize;
        self.report.unsigned_events = self
            .is_checkpoint
            .iter()
            .skip(from)
            .filter(|c| !**c)
            .count() as u64;
        self.report
    }
}

/// Check an audit log against the gateway's SLH-DSA-Shake128f verification
/// key (the last 32 bytes of `proxy.pub`) and no audit key: a segment signed
/// by an audit key is then a failed check. `Err` only for read errors; every
/// failed check goes into [`VerifyReport::problems`], and
/// [`VerifyReport::verdict`] gives the bottom line.
// Kept for library users; the binary calls `verify_log_with`.
#[allow(dead_code)]
pub fn verify_log<R: BufRead>(reader: R, slh_dsa_vk: &[u8]) -> Result<VerifyReport> {
    verify_log_with(
        reader,
        &TrustedKeys {
            identity_slh_dsa_vk: Some(slh_dsa_vk.to_vec()),
            audit_keys: Vec::new(),
        },
    )
}

/// Check an audit log against the keys in `trusted`: an identity's
/// SLH-DSA-SHAKE-128f key, the fingerprints of audit keys, or both. Each
/// segment names the key that signs it; it verifies only when that key is one
/// of `trusted`. `Err` only for read errors; every failed check goes into
/// [`VerifyReport::problems`], and [`VerifyReport::verdict`] gives the bottom
/// line.
pub fn verify_log_with<R: BufRead>(reader: R, trusted: &TrustedKeys) -> Result<VerifyReport> {
    let mut report = VerifyReport::default();
    let mut current: Option<Segment> = None;
    let mut prev_line: Option<Vec<u8>> = None;

    for (index, line) in reader.split(b'\n').enumerate() {
        let line = line?;
        let n = index as u64 + 1;
        let value: Option<Value> = serde_json::from_slice(&line).ok();
        let event = value
            .as_ref()
            .and_then(|v| v.get("event_type"))
            .and_then(Value::as_str);
        let details = value.as_ref().and_then(|v| v.get("details"));

        let starts_segment = event == Some(SEGMENT_START)
            && details
                .and_then(|d| d.get("format"))
                .and_then(Value::as_str)
                == Some(FORMAT);
        if starts_segment {
            if let Some(done) = current.take() {
                report.segments.push(done.finish());
            }
            let d = details.expect("checked above");
            let expected_tail = prev_line.as_deref().map(|l| hex(&tail_hash(l)));
            let recorded_tail = d
                .get("prev_tail")
                .and_then(Value::as_str)
                .map(str::to_owned);
            if recorded_tail != expected_tail {
                report.problems.push(format!(
                    "line {n}: the segment does not match the line before it: \
                     lines before line {n} were changed or removed"
                ));
            }
            let signed = d.get("signed").and_then(Value::as_bool).unwrap_or(false);
            let (signer, key) = segment_key(d, signed, trusted, n, &mut report.problems);
            match d.get("log_id").and_then(Value::as_str).and_then(unhex32) {
                Some(log_id) => {
                    current = Some(Segment {
                        report: SegmentReport {
                            first_line: n,
                            log_id: hex(&log_id),
                            signed,
                            signer,
                            lines: 0,
                            checkpoints: 0,
                            signed_through: None,
                            unsigned_events: 0,
                            broken_at: None,
                        },
                        log_id,
                        head: chain_genesis(&log_id),
                        heads: Vec::new(),
                        is_checkpoint: Vec::new(),
                        key,
                    });
                }
                None => report
                    .problems
                    .push(format!("line {n}: segment_start has no valid log_id")),
            }
        }

        let Some(seg) = current.as_mut() else {
            if !starts_segment {
                if value.as_ref().and_then(|v| v.get("seq")).is_some() {
                    report.unanchored_lines += 1;
                } else {
                    report.legacy_lines += 1;
                }
            }
            prev_line = Some(line);
            continue;
        };
        seg.report.lines += 1;
        if seg.report.broken_at.is_none() {
            check_line(seg, n, &line, value.as_ref(), event, &mut report.problems);
        }
        prev_line = Some(line);
    }
    if let Some(done) = current.take() {
        report.segments.push(done.finish());
    }
    Ok(report)
}

/// Read from the details `d` of a `segment_start` which key signs the
/// segment, and look for it among the keys the verifier trusts. A key that
/// is named and not trusted, or that cannot be read, is a failed check, and
/// no checkpoint of the segment then verifies.
fn segment_key(
    d: &Value,
    signed: bool,
    trusted: &TrustedKeys,
    n: u64,
    problems: &mut Vec<String>,
) -> (SegmentSigner, SegmentKey) {
    if !signed {
        return (SegmentSigner::Unsigned, SegmentKey::None);
    }
    let identity_vk = d.get("slh_dsa_vk").and_then(Value::as_str);
    let Some(audit) = d.get("audit_key").filter(|v| !v.is_null()) else {
        // Signed by an identity's key, as every segment was before the
        // audit key existed.
        let key = match trusted.identity_slh_dsa_vk.as_deref() {
            Some(vk) if identity_vk == Some(hex(vk).as_str()) => SegmentKey::Identity(vk.to_vec()),
            Some(_) => {
                problems.push(format!(
                    "line {n}: the segment was signed by a different key than the one given"
                ));
                SegmentKey::None
            }
            None => {
                problems.push(format!(
                    "line {n}: the segment was signed by an identity's key, and no identity \
                     key was given"
                ));
                SegmentKey::None
            }
        };
        return (SegmentSigner::Identity, key);
    };
    let read = read_audit_key(audit).and_then(|public| {
        keystore::fingerprint(AUDIT_KEY_ALG, &public)
            .map(|print| (public, print))
            .map_err(|e| e.to_string())
    });
    let (public, print) = match read {
        Ok(read) => read,
        Err(why) => {
            problems.push(format!(
                "line {n}: the segment's audit key cannot be read: {why}"
            ));
            return (SegmentSigner::Unreadable, SegmentKey::None);
        }
    };
    let printed = keystore::format_fingerprint(AUDIT_KEY_ALG, &print);
    let signer = SegmentSigner::AuditKey {
        fingerprint: printed.clone(),
    };
    if identity_vk.is_some() {
        problems.push(format!(
            "line {n}: the segment names two signing keys, an identity's and an audit key"
        ));
        return (signer, SegmentKey::None);
    }
    if !trusted.audit_keys.contains(&print) {
        problems.push(format!(
            "line {n}: the segment was signed by an audit key that is not among those given: \
             {printed}"
        ));
        return (signer, SegmentKey::None);
    }
    (signer, SegmentKey::Audit(public))
}

/// The public key of the audit key a `segment_start` names: its algorithm
/// must be the audit role's, and its key that algorithm's length, in
/// lowercase hexadecimal.
fn read_audit_key(audit: &Value) -> std::result::Result<Vec<u8>, String> {
    let alg = audit.get("alg").and_then(Value::as_str);
    if alg != Some(AUDIT_KEY_ALG.name()) {
        return Err(format!(
            "its algorithm is {}, and an audit key is {}",
            alg.map_or("not given".to_owned(), |a| format!("{a:?}")),
            AUDIT_KEY_ALG.name()
        ));
    }
    let len = AUDIT_KEY_ALG.public_len();
    audit
        .get("public")
        .and_then(Value::as_str)
        .and_then(|s| unhex(s, len))
        .ok_or_else(|| format!("its public key is not {len} bytes in lowercase hexadecimal"))
}

fn check_line(
    seg: &mut Segment,
    n: u64,
    line: &[u8],
    value: Option<&Value>,
    event: Option<&str>,
    problems: &mut Vec<String>,
) {
    let expected_seq = seg.heads.len() as u64;
    let seq = value.and_then(|v| v.get("seq")).and_then(Value::as_u64);
    if seq != Some(expected_seq) {
        problems.push(format!(
            "line {n}: expected seq {expected_seq} in segment {}, found {}: \
             a line was removed, inserted, moved or damaged",
            short(&seg.report.log_id),
            seq.map_or("none".to_string(), |s| s.to_string()),
        ));
        seg.report.broken_at = Some(n);
        return;
    }
    seg.head = chain_entry(&seg.head, line);
    seg.heads.push(seg.head);
    let is_checkpoint = event == Some(CHECKPOINT);
    seg.is_checkpoint.push(is_checkpoint);
    if !is_checkpoint {
        return;
    }

    let d = value.and_then(|v| v.get("details"));
    let through = d.and_then(|d| d.get("through_seq")).and_then(Value::as_u64);
    let head = d
        .and_then(|d| d.get("chain_head"))
        .and_then(Value::as_str)
        .and_then(unhex32);
    let sig = d
        .and_then(|d| d.get("signature"))
        .and_then(Value::as_str)
        .and_then(|s| B64.decode(s).ok());
    let (Some(through), Some(head), Some(sig)) = (through, head, sig) else {
        problems.push(format!("line {n}: malformed checkpoint"));
        return;
    };
    if !seg.report.signed {
        problems.push(format!("line {n}: checkpoint in a segment marked unsigned"));
        return;
    }
    if through >= expected_seq || seg.heads[through as usize] != head {
        problems.push(format!(
            "line {n}: checkpoint does not match the log: a line at or before seq {through} \
             of segment {} was changed",
            short(&seg.report.log_id),
        ));
        seg.report.broken_at = Some(n);
        return;
    }
    let msg = checkpoint_message(&seg.log_id, through, &head);
    let valid = match &seg.key {
        SegmentKey::None => false,
        SegmentKey::Identity(vk) => PqKeyExchange::verify_slh_dsa(&msg, &sig, vk).unwrap_or(false),
        SegmentKey::Audit(public) => {
            // The line says which algorithm signed it. In a segment signed by
            // an audit key it is that key's, and nothing else is tried.
            let named = d.and_then(|d| d.get("alg")).and_then(Value::as_str);
            if named != Some(AUDIT_KEY_ALG.name()) {
                problems.push(format!(
                    "line {n}: the checkpoint names the algorithm {} in a segment signed with {}",
                    named.map_or("none".to_owned(), |a| format!("{a:?}")),
                    AUDIT_KEY_ALG.name()
                ));
                return;
            }
            crate::provider::current()
                .verify(AUDIT_KEY_ALG.sign_algorithm(), public, &msg, &sig)
                .unwrap_or(false)
        }
    };
    if !valid {
        problems.push(format!(
            "line {n}: checkpoint signature does not verify with the key given"
        ));
        return;
    }
    seg.report.checkpoints += 1;
    seg.report.signed_through = Some(
        seg.report
            .signed_through
            .map_or(through, |s| s.max(through)),
    );
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex32(s: &str) -> Option<[u8; 32]> {
    if s.len() != 64 || !s.is_ascii() {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(out)
}

/// `len` bytes from exactly `2 * len` lowercase hexadecimal characters.
fn unhex(s: &str, len: usize) -> Option<Vec<u8>> {
    let digit = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let bytes = s.as_bytes();
    if bytes.len() != 2 * len {
        return None;
    }
    bytes
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| Some(digit(pair[0])? << 4 | digit(pair[1])?))
        .collect()
}

fn short(log_id_hex: &str) -> &str {
    &log_id_hex[..log_id_hex.len().min(12)]
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::BufReader;
    use std::path::PathBuf;

    fn temp_log() -> PathBuf {
        std::env::temp_dir().join(format!("pqtg-audit-{}.log", uuid::Uuid::new_v4()))
    }

    fn verify(path: &Path, key: &PqKeyExchange) -> VerifyReport {
        let file = File::open(path).unwrap();
        verify_log(BufReader::new(file), key.slh_dsa_pk_bytes()).unwrap()
    }

    fn lines(path: &Path) -> Vec<String> {
        std::fs::read_to_string(path)
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect()
    }

    fn write_lines(path: &Path, lines: &[String]) {
        let mut s = lines.join("\n");
        s.push('\n');
        std::fs::write(path, s).unwrap();
    }

    fn event(log: &AuditLog, i: u64) {
        log.record(
            "connection",
            json!({ "peer_address": format!("10.0.0.{i}:4000") }),
        )
        .unwrap();
    }

    /// A signed log: segment_start, three events, a checkpoint, two more events.
    fn signed_log() -> (PathBuf, Arc<PqKeyExchange>) {
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1000).unwrap();
        for i in 0..3 {
            event(&log, i);
        }
        assert!(log.checkpoint_now().unwrap());
        event(&log, 3);
        event(&log, 4);
        (path, key)
    }

    fn checkpoint_line(seq: u64, through: u64, head: &[u8; 32], sig: &[u8]) -> String {
        serde_json::to_string(&json!({
            "seq": seq,
            "timestamp": "2026-10-29T12:00:00Z",
            "event_type": "checkpoint",
            "details": {
                "through_seq": through,
                "chain_head": hex(head),
                "alg": SIGNATURE_ALG,
                "signature": B64.encode(sig),
            },
        }))
        .unwrap()
    }

    #[test]
    fn signed_log_verifies_and_reports_the_unsigned_tail() {
        let (path, key) = signed_log();
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.verdict(), Verdict::Verified);
        assert_eq!(r.legacy_lines, 0);
        assert_eq!(r.segments.len(), 1);
        let s = &r.segments[0];
        assert!(s.signed);
        assert_eq!(s.lines, 7);
        assert_eq!(s.checkpoints, 1);
        assert_eq!(s.signed_through, Some(3));
        assert_eq!(s.unsigned_events, 2, "the two events after the checkpoint");
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn idle_log_writes_no_second_checkpoint() {
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(key), 1000).unwrap();
        event(&log, 1);
        assert!(log.checkpoint_now().unwrap());
        assert!(
            !log.checkpoint_now().unwrap(),
            "no new event, no checkpoint"
        );
        assert!(!log.checkpoint_now().unwrap());
        assert_eq!(checkpoint_count(&path), 1);
        std::fs::remove_file(path).ok();
    }

    fn checkpoint_count(path: &Path) -> usize {
        lines(path)
            .iter()
            .filter(|l| l.contains("\"checkpoint\""))
            .count()
    }

    /// Signing is slow in unoptimised test builds, so wait for the result
    /// instead of assuming a duration.
    async fn wait_for_checkpoints(path: &Path, n: usize) {
        let deadline = tokio::time::Instant::now() + Duration::from_secs(60);
        while checkpoint_count(path) < n {
            assert!(
                tokio::time::Instant::now() < deadline,
                "no checkpoint {n} within 60 s"
            );
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
    }

    #[tokio::test]
    async fn background_checkpointer_signs_once_then_stays_idle() {
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1000).unwrap();
        event(&log, 1);
        let task = log.spawn_checkpointer(Duration::from_millis(20)).unwrap();
        wait_for_checkpoints(&path, 1).await;
        // Fifteen more ticks with nothing new to sign.
        tokio::time::sleep(Duration::from_millis(300)).await;
        task.abort();
        assert_eq!(
            checkpoint_count(&path),
            1,
            "one checkpoint, then nothing while idle"
        );
        assert!(verify(&path, &key).problems.is_empty());
        std::fs::remove_file(path).ok();
    }

    #[tokio::test]
    async fn reaching_the_event_count_wakes_the_checkpointer() {
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(Arc::clone(&key)), 3).unwrap();
        // An hour-long interval: its first tick fires at once and covers
        // segment_start; only the event count can cause the second checkpoint.
        let task = log.spawn_checkpointer(Duration::from_secs(3600)).unwrap();
        wait_for_checkpoints(&path, 1).await;
        for i in 0..3 {
            event(&log, i);
        }
        wait_for_checkpoints(&path, 2).await;
        task.abort();
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.segments[0].checkpoints, 2);
        assert_eq!(r.segments[0].unsigned_events, 0);
        std::fs::remove_file(path).ok();
    }

    /// GitHub issue 12's load run on the Kria: every checkpoint the event
    /// count triggered was followed 0.41 s later by a second one, for the 8
    /// to 11 events logged while the first was signed. An event logged
    /// during a signature still asks for a checkpoint, since the signed
    /// count moves only once the checkpoint is written; the checkpointer
    /// signs on that request only once `checkpoint_every` events are
    /// unsigned again.
    #[tokio::test]
    async fn an_event_during_a_signature_waits_for_the_next_count() {
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(Arc::clone(&key)), 3).unwrap();
        // An hour-long interval: its first tick fires at once and covers
        // segment_start; after that only the event count can sign.
        let task = log.spawn_checkpointer(Duration::from_secs(3600)).unwrap();
        wait_for_checkpoints(&path, 1).await;

        let asked = tokio::time::Instant::now();
        for i in 0..3 {
            event(&log, i);
        }
        // Let the checkpointer take the three, then log a fourth while it
        // signs: an unoptimised build signs for far longer than this pause.
        tokio::time::sleep(Duration::from_millis(20)).await;
        event(&log, 3);
        wait_for_checkpoints(&path, 2).await;
        let signing = asked.elapsed();
        let second: Value = serde_json::from_str(&lines(&path)[6]).unwrap();
        assert_eq!(
            second["event_type"], "checkpoint",
            "the fourth event (seq 5) was logged before this checkpoint was written"
        );
        assert_eq!(
            second["details"]["through_seq"], 4,
            "and after its snapshot was taken"
        );

        // Before the fix, a third checkpoint followed one signature later.
        tokio::time::sleep(signing * 2).await;
        assert_eq!(
            checkpoint_count(&path),
            2,
            "no checkpoint for the one event logged meanwhile"
        );

        // The count still triggers the next one.
        event(&log, 4);
        event(&log, 5);
        wait_for_checkpoints(&path, 3).await;
        task.abort();
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.segments[0].checkpoints, 3);
        assert_eq!(r.segments[0].unsigned_events, 0);
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn edited_line_is_detected() {
        let (path, key) = signed_log();
        let mut l = lines(&path);
        l[2] = l[2].replace("10.0.0.1", "10.0.0.9");
        write_lines(&path, &l);
        let r = verify(&path, &key);
        assert!(
            r.problems
                .iter()
                .any(|p| p.contains("checkpoint does not match")),
            "{:?}",
            r.problems
        );
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn removed_line_is_detected() {
        let (path, key) = signed_log();
        let mut l = lines(&path);
        l.remove(2);
        write_lines(&path, &l);
        let r = verify(&path, &key);
        assert!(
            r.problems.iter().any(|p| p.contains("expected seq")),
            "{:?}",
            r.problems
        );
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn reordered_lines_are_detected() {
        let (path, key) = signed_log();
        let mut l = lines(&path);
        l.swap(1, 2);
        write_lines(&path, &l);
        assert!(!verify(&path, &key).problems.is_empty());
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn inserted_line_is_detected() {
        let (path, key) = signed_log();
        let mut l = lines(&path);
        let forged = l[2].replace("10.0.0.1", "10.0.0.66");
        l.insert(2, forged);
        write_lines(&path, &l);
        assert!(!verify(&path, &key).problems.is_empty());
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn wrong_key_is_detected() {
        let (path, _) = signed_log();
        let other = PqKeyExchange::new().unwrap();
        let r = verify(&path, &other);
        assert!(
            r.problems.iter().any(|p| p.contains("different key")),
            "{:?}",
            r.problems
        );
        assert_eq!(r.segments[0].checkpoints, 0);
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn forged_signature_is_detected() {
        let (path, key) = signed_log();
        let mut l = lines(&path);
        let mut v: Value = serde_json::from_str(&l[4]).unwrap();
        let mut sig = B64
            .decode(v["details"]["signature"].as_str().unwrap())
            .unwrap();
        sig[100] ^= 1;
        v["details"]["signature"] = json!(B64.encode(sig));
        l[4] = serde_json::to_string(&v).unwrap();
        write_lines(&path, &l);
        let r = verify(&path, &key);
        assert!(
            r.problems
                .iter()
                .any(|p| p.contains("signature does not verify")),
            "{:?}",
            r.problems
        );
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn checkpoint_signed_for_another_log_is_detected() {
        // A genuine signature by the right key, over the right seq and chain
        // head, but for a different log_id: the signed message binds log_id.
        let (path, key) = signed_log();
        let l = lines(&path);
        let log_id = unhex32(
            serde_json::from_str::<Value>(&l[0]).unwrap()["details"]["log_id"]
                .as_str()
                .unwrap(),
        )
        .unwrap();
        let mut head = chain_genesis(&log_id);
        for line in &l {
            head = chain_entry(&head, line.as_bytes());
        }
        let through = l.len() as u64 - 1;
        let other_id = [7u8; 32];
        let sig = key
            .sign_hash_based(&checkpoint_message(&other_id, through, &head))
            .unwrap();
        let mut forged = l.clone();
        forged.push(checkpoint_line(l.len() as u64, through, &head, &sig));
        write_lines(&path, &forged);
        let r = verify(&path, &key);
        assert!(
            r.problems
                .iter()
                .any(|p| p.contains("signature does not verify")),
            "{:?}",
            r.problems
        );
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn legacy_prefix_is_counted_and_linked() {
        let path = temp_log();
        std::fs::write(
            &path,
            "{\"timestamp\":\"2026-01-01T00:00:00Z\",\"event_type\":\"startup\",\"details\":{}}\n\
             {\"timestamp\":\"2026-01-01T00:00:01Z\",\"event_type\":\"connection\",\"details\":{}}\n",
        )
        .unwrap();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1000).unwrap();
        event(&log, 1);
        log.checkpoint_now().unwrap();
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.legacy_lines, 2);
        assert_eq!(r.segments.len(), 1);

        // Changing the old line right before the segment breaks the link.
        let mut l = lines(&path);
        l[1] = l[1].replace("00:00:01", "00:00:02");
        write_lines(&path, &l);
        let r = verify(&path, &key);
        assert!(
            r.problems
                .iter()
                .any(|p| p.contains("does not match the line before")),
            "{:?}",
            r.problems
        );
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn second_run_links_to_the_first() {
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        {
            let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1000).unwrap();
            event(&log, 1);
            log.checkpoint_now().unwrap();
            event(&log, 2);
        }
        {
            let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1000).unwrap();
            event(&log, 3);
            log.checkpoint_now().unwrap();
        }
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.segments.len(), 2);
        assert_eq!(
            r.segments[0].unsigned_events, 1,
            "event 2 was never checkpointed"
        );

        // Dropping the first run's unsigned last event is caught by the link.
        let mut l = lines(&path);
        let i = l.iter().position(|x| x.contains("10.0.0.2")).unwrap();
        l.remove(i);
        write_lines(&path, &l);
        let r = verify(&path, &key);
        assert!(
            r.problems
                .iter()
                .any(|p| p.contains("does not match the line before")),
            "{:?}",
            r.problems
        );
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn unsigned_log_is_chained_but_not_verified() {
        let path = temp_log();
        let log = AuditLog::open(&path, None, 1000).unwrap();
        event(&log, 1);
        assert!(!log.checkpoint_now().unwrap());
        assert!(log.spawn_checkpointer(Duration::from_secs(1)).is_none());
        let key = PqKeyExchange::new().unwrap();
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert!(!r.segments[0].signed);
        assert_eq!(r.segments[0].checkpoints, 0);
        assert_eq!(
            r.verdict(),
            Verdict::NotVerified,
            "a chain alone proves nothing"
        );
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn cut_short_last_line_gets_a_newline() {
        let path = temp_log();
        std::fs::write(&path, "{\"event_type\":\"startup\"").unwrap();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1000).unwrap();
        event(&log, 1);
        log.checkpoint_now().unwrap();
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.legacy_lines, 1);
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn stripped_checkpoints_are_not_verified() {
        // Without the key nobody can forge a checkpoint, but anyone can drop
        // the checkpoints, renumber and rewrite the rest: the chain is not
        // keyed. That must not read as verified.
        let (path, key) = signed_log();
        let rewritten: Vec<String> = lines(&path)
            .iter()
            .map(|l| serde_json::from_str::<Value>(l).unwrap())
            .filter(|v| v["event_type"] != "checkpoint")
            .enumerate()
            .map(|(i, mut v)| {
                v["seq"] = json!(i);
                serde_json::to_string(&v)
                    .unwrap()
                    .replace("10.0.0.1", "10.0.0.9")
            })
            .collect();
        write_lines(&path, &rewritten);
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.verdict(), Verdict::NotVerified);
        assert!(r.unverified()[0].contains("no verified checkpoint"));
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn unsigned_last_run_is_not_verified() {
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        {
            let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1000).unwrap();
            event(&log, 1);
            log.checkpoint_now().unwrap();
        }
        {
            let log = AuditLog::open(&path, None, 1000).unwrap();
            event(&log, 2);
        }
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.verdict(), Verdict::NotVerified);
        assert!(r.unverified()[0].contains("segment 2"));
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn file_starting_mid_run_is_not_verified() {
        // What copytruncate leaves in the rotated-away copy's successor.
        let (path, key) = signed_log();
        let l = lines(&path);
        write_lines(&path, &l[2..]);
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.unanchored_lines, 5);
        assert_eq!(r.legacy_lines, 0);
        assert!(r.segments.is_empty());
        assert_eq!(r.verdict(), Verdict::NotVerified);
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn reserved_event_types_are_refused() {
        let path = temp_log();
        let log = AuditLog::open(&path, None, 1000).unwrap();
        assert!(log.record("checkpoint", json!({})).is_err());
        assert!(log.record("segment_start", json!({})).is_err());
        assert!(log.record("signing_fault", json!({})).is_err());
        std::fs::remove_file(path).ok();
    }

    /// The fault line is written and chained but asks for no checkpoint,
    /// and the segment takes none after it, even with events that would.
    #[tokio::test]
    async fn a_signing_fault_requests_no_checkpoint_and_none_follows_it() {
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1).unwrap();
        assert!(
            log.checkpoint_requested().await,
            "positive control: segment_start asks for a checkpoint at checkpoint_every = 1"
        );
        event(&log, 1);
        assert!(log.checkpoint_requested().await, "and so does an event");
        assert!(log.checkpoint_now().unwrap());

        log.record_signing_fault(json!({ "role": "relay server" }))
            .unwrap();
        assert!(
            !log.checkpoint_requested().await,
            "the fault line asks for none"
        );
        assert!(log.snapshot().is_none());
        assert!(!log.checkpoint_now().unwrap());
        event(&log, 2);
        assert!(
            !log.checkpoint_requested().await,
            "nor does an event after it"
        );
        assert!(!log.checkpoint_now().unwrap());

        let l = lines(&path);
        assert_eq!(checkpoint_count(&path), 1);
        let fault: Value = serde_json::from_str(&l[l.len() - 2]).unwrap();
        assert_eq!(fault["event_type"], "signing_fault");
        assert_eq!(fault["seq"], 3);
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.verdict(), Verdict::Verified);
        assert_eq!(r.segments[0].unsigned_events, 2);
        std::fs::remove_file(path).ok();
    }

    /// `--verify-audit-log` reads the new event like any other: the vectors
    /// and the format are unchanged. Editing it after the fact still breaks
    /// the chain, which the next segment's link shows.
    #[test]
    fn the_verifier_reads_a_signing_fault_as_an_ordinary_event() {
        let (path, key) = signed_log();
        {
            let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1000).unwrap();
            event(&log, 9);
            log.checkpoint_now().unwrap();
            log.record_signing_fault(json!({ "role": "gateway" }))
                .unwrap();
        }
        let r = verify(&path, &key);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.verdict(), Verdict::Verified);
        assert_eq!(r.segments.len(), 2);
        assert_eq!(r.segments[1].unsigned_events, 1, "the fault line");

        // A later run links to the fault line; changing it shows.
        {
            let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1000).unwrap();
            event(&log, 10);
            log.checkpoint_now().unwrap();
        }
        let mut l = lines(&path);
        let i = l.iter().position(|x| x.contains("signing_fault")).unwrap();
        l[i] = l[i].replace("gateway", "relay client");
        write_lines(&path, &l);
        let r = verify(&path, &key);
        assert!(
            r.problems
                .iter()
                .any(|p| p.contains("does not match the line before")),
            "{:?}",
            r.problems
        );
        std::fs::remove_file(path).ok();
    }

    /// A new key store folder under the system temporary directory, with
    /// one real SLH-DSA-SHAKE-256s audit key per pair (made at, valid
    /// through). Each key costs a key generation and its trial signature.
    fn store_with_audit_keys(dates: &[(u64, u64)]) -> (PathBuf, Arc<KeyStore>) {
        let dir = std::env::temp_dir().join(format!("pqtg-audit-keys-{}", uuid::Uuid::new_v4()));
        std::fs::create_dir_all(&dir).unwrap();
        let mut store = KeyStore::create(&dir.join("keys")).unwrap();
        let provider = crate::provider::current();
        for &(created, not_after) in dates {
            let (handle, public) = provider
                .generate_signing_key(AUDIT_KEY_ALG.sign_algorithm())
                .unwrap();
            store
                .add(&keystore::KeyRecord {
                    algorithm: AUDIT_KEY_ALG,
                    role: Role::Audit,
                    created,
                    not_after,
                    secret: provider.export_signing_key(&handle).unwrap(),
                    public,
                })
                .unwrap();
        }
        (dir, Arc::new(store))
    }

    fn verify_with(path: &Path, trusted: &TrustedKeys) -> VerifyReport {
        verify_log_with(BufReader::new(File::open(path).unwrap()), trusted).unwrap()
    }

    fn audit_only(print: [u8; 32]) -> TrustedKeys {
        TrustedKeys {
            identity_slh_dsa_vk: None,
            audit_keys: vec![print],
        }
    }

    fn has_problem(r: &VerifyReport, text: &str) -> bool {
        r.problems.iter().any(|p| p.contains(text))
    }

    /// The whole of the audit key's path: the key store's audit key signs a
    /// segment through the one place PQTG signs, the segment's first line
    /// names it, the verifier accepts the segment only when given that key's
    /// fingerprint, and every change to what names the key or to what it
    /// signed is a failed check.
    #[test]
    fn the_audit_key_signs_a_segment_and_the_verifier_finds_it_by_its_fingerprint() {
        use crate::signing::{sites, SignSite};
        let (dir, store) = store_with_audit_keys(&[(1_000, 2_000)]);
        let AuditKeyChoice::Current(key) = choose_audit_key(&store, 1_500) else {
            panic!("the store's one audit key has not ended at 1500");
        };
        let stored = &store.keys()[0];
        assert_eq!(key.printed_fingerprint(), stored.printed_fingerprint());
        assert_eq!(key.not_after(), 2_000);
        let path = temp_log();
        let log = AuditLog::open_with(&path, Some(CheckpointSigner::AuditKey(key)), 1000).unwrap();
        for i in 0..3 {
            event(&log, i);
        }
        let (written, signed_at) = sites::during(|| log.checkpoint_now().unwrap());
        assert!(written);
        assert_eq!(signed_at, vec![SignSite::AuditCheckpoint]);
        event(&log, 3);
        event(&log, 4);

        // What the log says of its key, and what the checkpoint carries.
        let written = lines(&path);
        let first: Value = serde_json::from_str(&written[0]).unwrap();
        let d = &first["details"];
        assert_eq!(d["signed"], json!(true));
        assert_eq!(d["slh_dsa_vk"], Value::Null);
        assert_eq!(
            d["audit_key"],
            json!({ "alg": "slh-dsa-shake-256s", "public": hex(&stored.public) })
        );
        let checkpoint: Value = serde_json::from_str(&written[4]).unwrap();
        assert_eq!(checkpoint["event_type"], json!("checkpoint"));
        assert_eq!(checkpoint["details"]["alg"], json!("slh-dsa-shake-256s"));
        let signature = B64
            .decode(checkpoint["details"]["signature"].as_str().unwrap())
            .unwrap();
        assert_eq!(signature.len(), 29_792);

        // Given the key's fingerprint, the segment verifies.
        let trusted = audit_only(stored.fingerprint);
        let r = verify_with(&path, &trusted);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.verdict(), Verdict::Verified);
        let seg = &r.segments[0];
        assert_eq!(
            seg.signer,
            SegmentSigner::AuditKey {
                fingerprint: stored.printed_fingerprint()
            }
        );
        assert!(seg.signer.describe().contains("category 5"));
        assert_eq!((seg.checkpoints, seg.signed_through), (1, Some(3)));
        assert_eq!(seg.unsigned_events, 2);
        assert_eq!(r.signed_at_category_1(), 0);

        // Not given it, nothing of the segment verifies, whatever else is
        // given: no key, another audit key's fingerprint, an identity's key.
        let identity = PqKeyExchange::new().unwrap();
        for wrong in [
            TrustedKeys::default(),
            audit_only([7u8; 32]),
            TrustedKeys {
                identity_slh_dsa_vk: Some(identity.slh_dsa_pk_bytes().to_vec()),
                audit_keys: vec![[7u8; 32]],
            },
        ] {
            let r = verify_with(&path, &wrong);
            assert_eq!(r.verdict(), Verdict::Failed, "{wrong:?}");
            assert!(
                has_problem(
                    &r,
                    &format!(
                        "line 1: the segment was signed by an audit key that is not among \
                         those given: {}",
                        stored.printed_fingerprint()
                    )
                ),
                "{:?}",
                r.problems
            );
            assert_eq!(r.segments[0].checkpoints, 0);
        }
        // The verifier of before, which knows identities only.
        let old = File::open(&path).unwrap();
        let r = verify_log(BufReader::new(old), identity.slh_dsa_pk_bytes()).unwrap();
        assert_eq!(r.verdict(), Verdict::Failed);

        // Each change below is made to a copy of the log, alone.
        let changed = |at: usize, from: &str, to: &str| -> VerifyReport {
            let mut copy = written.clone();
            assert!(copy[at].contains(from), "{from} is not in line {at}");
            copy[at] = copy[at].replacen(from, to, 1);
            let other = temp_log();
            write_lines(&other, &copy);
            let r = verify_with(&other, &trusted);
            std::fs::remove_file(other).ok();
            r
        };
        let public = hex(&stored.public);
        for (at, from, to, problem) in [
            // The checkpoint says another algorithm signed it.
            (
                4,
                r#""alg":"slh-dsa-shake-256s""#,
                r#""alg":"slh-dsa-shake128f""#,
                "names the algorithm",
            ),
            // The first line names an identity's key beside the audit key.
            (
                0,
                r#""slh_dsa_vk":null"#,
                r#""slh_dsa_vk":"00""#,
                "names two signing keys",
            ),
            // Its audit key is of another algorithm, or cut short, or in
            // capital letters.
            (
                0,
                r#""alg":"slh-dsa-shake-256s""#,
                r#""alg":"slh-dsa-shake-128f""#,
                "audit key cannot be read",
            ),
            (0, &public, &public[2..], "audit key cannot be read"),
            (
                0,
                &public,
                &public.to_uppercase(),
                "audit key cannot be read",
            ),
            // An event the checkpoint covers is changed.
            (
                2,
                "10.0.0.1:4000",
                "10.0.0.9:4000",
                "does not match the log",
            ),
        ] {
            let r = changed(at, from, to);
            assert_eq!(r.verdict(), Verdict::Failed, "{from} -> {to}");
            assert!(has_problem(&r, problem), "{from} -> {to}: {:?}", r.problems);
        }
        // Another audit key's public key in the first line: its fingerprint
        // is not the one given.
        let (other_dir, other_store) = store_with_audit_keys(&[(1_000, 2_000)]);
        let r = changed(0, &public, &hex(&other_store.keys()[0].public));
        assert!(has_problem(&r, "not among those given"), "{:?}", r.problems);
        // The signature with one byte changed.
        let mut forged = signature.clone();
        forged[100] ^= 1;
        let r = changed(
            4,
            checkpoint["details"]["signature"].as_str().unwrap(),
            &B64.encode(&forged),
        );
        assert!(has_problem(&r, "does not verify"), "{:?}", r.problems);
        assert_eq!(r.segments[0].checkpoints, 0);

        std::fs::remove_file(path).ok();
        std::fs::remove_dir_all(dir).ok();
        std::fs::remove_dir_all(other_dir).ok();
    }

    /// A log whose first run the identity signed and whose second the audit
    /// key signs: each segment verifies under its own key, the report says
    /// which is at category 1, and with one of the two keys missing the
    /// other's segment still verifies and the log as a whole does not.
    #[test]
    fn a_log_that_goes_from_the_identity_s_key_to_the_audit_key_needs_both() {
        let path = temp_log();
        let identity = Arc::new(PqKeyExchange::new().unwrap());
        {
            let log = AuditLog::open(&path, Some(Arc::clone(&identity)), 1000).unwrap();
            event(&log, 0);
            assert!(log.checkpoint_now().unwrap());
        }
        let (dir, store) = store_with_audit_keys(&[(1_000, 2_000)]);
        let AuditKeyChoice::Current(key) = choose_audit_key(&store, 1_500) else {
            panic!("the store's one audit key has not ended at 1500");
        };
        {
            let log =
                AuditLog::open_with(&path, Some(CheckpointSigner::AuditKey(key)), 1000).unwrap();
            event(&log, 1);
            assert!(log.checkpoint_now().unwrap());
        }
        let print = store.keys()[0].fingerprint;
        let both = TrustedKeys {
            identity_slh_dsa_vk: Some(identity.slh_dsa_pk_bytes().to_vec()),
            audit_keys: vec![print],
        };

        let r = verify_with(&path, &both);
        assert!(r.problems.is_empty(), "{:?}", r.problems);
        assert_eq!(r.verdict(), Verdict::Verified);
        assert_eq!(r.segments.len(), 2);
        assert_eq!(r.segments[0].signer, SegmentSigner::Identity);
        assert!(r.segments[0].signer.describe().contains("category 1"));
        assert!(matches!(
            r.segments[1].signer,
            SegmentSigner::AuditKey { .. }
        ));
        assert_eq!(r.signed_at_category_1(), 1);
        // The first line of the identity's segment is as before: it names no
        // audit key at all.
        assert!(!lines(&path)[0].contains("audit_key"));

        // The identity's key alone.
        let r = verify_log(
            BufReader::new(File::open(&path).unwrap()),
            identity.slh_dsa_pk_bytes(),
        )
        .unwrap();
        assert_eq!(r.verdict(), Verdict::Failed);
        assert!(has_problem(&r, "not among those given"), "{:?}", r.problems);
        assert_eq!(
            (r.segments[0].checkpoints, r.segments[1].checkpoints),
            (1, 0)
        );
        // The audit key alone.
        let r = verify_with(&path, &audit_only(print));
        assert_eq!(r.verdict(), Verdict::Failed);
        assert!(
            has_problem(
                &r,
                "line 1: the segment was signed by an identity's key, and no identity key was given"
            ),
            "{:?}",
            r.problems
        );
        assert_eq!(
            (r.segments[0].checkpoints, r.segments[1].checkpoints),
            (0, 1)
        );

        std::fs::remove_file(path).ok();
        std::fs::remove_dir_all(dir).ok();
    }

    /// The audit key is chosen by the key store's rule when the log is
    /// opened: the one made first among those that have not ended; when all
    /// have ended, the one that ended last, and the answer says it has
    /// ended; none when the store has no audit key.
    #[test]
    fn the_audit_key_is_chosen_by_the_key_store_s_rule_and_an_ended_one_is_said_to_be() {
        let (dir, store) = store_with_audit_keys(&[(100, 200), (150, 400)]);
        let print_of = |made: u64| {
            store
                .keys()
                .iter()
                .find(|k| k.created == made)
                .unwrap()
                .printed_fingerprint()
        };
        let chosen = |now: u64| match choose_audit_key(&store, now) {
            AuditKeyChoice::Current(key) => ("current", key.printed_fingerprint()),
            AuditKeyChoice::Ended(key) => ("ended", key.printed_fingerprint()),
            AuditKeyChoice::None => ("none", String::new()),
        };
        // The one made first, through its last second.
        assert_eq!(chosen(120), ("current", print_of(100)));
        assert_eq!(chosen(200), ("current", print_of(100)));
        // Then the next one.
        assert_eq!(chosen(201), ("current", print_of(150)));
        assert_eq!(chosen(400), ("current", print_of(150)));
        // Both have ended: the one that ended last, said to have ended.
        assert_eq!(chosen(401), ("ended", print_of(150)));

        // A store with no audit key: an empty one, and one that holds a key
        // of another role.
        let other = std::env::temp_dir().join(format!("pqtg-audit-keys-{}", uuid::Uuid::new_v4()));
        std::fs::create_dir_all(&other).unwrap();
        let mut plain = KeyStore::create(&other.join("keys")).unwrap();
        assert!(matches!(
            choose_audit_key(&Arc::new(KeyStore::open(&other.join("keys")).unwrap()), 120),
            AuditKeyChoice::None
        ));
        let provider = crate::provider::current();
        let (handle, public) = provider
            .generate_signing_key(KeyAlg::MlDsa65.sign_algorithm())
            .unwrap();
        plain
            .add(&keystore::KeyRecord {
                algorithm: KeyAlg::MlDsa65,
                role: Role::GatewayHandshake,
                created: 100,
                not_after: 200,
                secret: provider.export_signing_key(&handle).unwrap(),
                public,
            })
            .unwrap();
        assert!(matches!(
            choose_audit_key(&Arc::new(plain), 120),
            AuditKeyChoice::None
        ));

        std::fs::remove_dir_all(dir).ok();
        std::fs::remove_dir_all(other).ok();
    }

    #[test]
    fn a_checkpoint_signs_at_the_audit_checkpoint_site() {
        use crate::signing::{sites, SignSite};
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(key), 1000).unwrap();
        let (written, s) = sites::during(|| log.checkpoint_now().unwrap());
        assert!(written);
        assert_eq!(s, vec![SignSite::AuditCheckpoint]);
        std::fs::remove_file(path).ok();
    }
}
