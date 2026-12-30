//! Main proxy server implementation.
//!
//! Wire protocol (v2, KEM-based):
//!   ClientHello { version, client_random, kem_ek, falcon_vk, slh_dsa_vk, requested_key_size }
//!   ServerHello { version, server_random, falcon_vk, slh_dsa_vk, kem_ciphertext, transcript_sig }
//!
//! Both sides derive `transcript = SHA3(client_random ‖ server_random ‖ kem_ek
//! ‖ server_falcon_vk ‖ kem_ciphertext)` and `session_key = SHA3("pqtg-session-v2"
//! ‖ kem_ss ‖ transcript)`. v2 never mixes a QKD key: `handshake_v2` takes the
//! session with `into_session(None)`, since v2 cannot carry the `key_ID` a
//! client would need. Hybrid mode is v3 only (`handshake_v3`).
//!
//! Session layer (wire `2.1` and `3.2`, both handshakes): the session key is
//! expanded into one AES-256-GCM key per direction and each end accepts only
//! the next expected frame (`crypto::PqSession`, docs/KEY-SCHEDULE.md §5). The
//! server speaks exactly these two versions and refuses older peers at the
//! hello, since their session layer is not compatible.
//!
//! Which of the two a gateway accepts is a setting, `proxy.versions`, and it
//! is `["3.2"]` unless the operator says otherwise. The 2.1 hello is not
//! signed, so wire 2.1 is off by default; where it is switched on, only a
//! client key whose `authorized_keys` line carries `wire=2.1` may use it, and
//! that key is then refused on 3.2 (`check_wire_enabled`, `check_key_wire`).

use crate::{
    audit,
    auth::{Authenticator, AuthorizedKey},
    config::{Config, ProxyConfig, WIRE_2_1, WIRE_3_2, WIRE_4_0},
    crypto::{
        derive_session_key, derive_v3_session_key, encapsulate_to, mix_keys, random_bytes,
        transcript_hash, transcript_hash_v3, HandshakeVersion, PqKeyExchange, PqSession, Role,
        FALCON_512_VK_LEN, MIN_SESSION_FRAME_BYTES, ML_KEM_768_EK_LEN, SLH_DSA_SHAKE128F_VK_LEN,
    },
    handshake4::{self, QkdKey},
    keystore::{KeyStore, Role as KeyRole},
    live::Live,
    qkd_client::{QkdClient, Status},
    ratelimit::ClientLimiter,
    replay::{ReplayGuard, Verdict},
    session4::{Session4, FRAME_OVERHEAD},
    signing::SignSite,
};
use anyhow::{anyhow, Context, Result};
use serde::{Deserialize, Serialize};
use socket2::{SockRef, TcpKeepalive};
use std::collections::HashMap;
use std::net::{IpAddr, SocketAddr};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tracing::{debug, error, info, warn};
use zeroize::Zeroizing;

#[derive(Clone)]
pub struct ProxyServer {
    config: Arc<Config>,
    qkd_client: Arc<QkdClient>,
    /// Who is let in, as the clients' file read at the start or at the last
    /// reload (`src/reload.rs`). A hello is judged against the value of the
    /// moment it arrives.
    authenticator: Arc<Live<Authenticator>>,
    /// The order of the root in force, if this gateway trusts a root
    /// (`src/suite_order.rs`). A hello under wire 4.0 is judged under the
    /// order of the moment it arrives.
    orders: Arc<crate::suite_order::Orders>,
    host_key: Arc<PqKeyExchange>,
    /// v3 hello replay guard (backlog B8): every admitted `client_random`
    /// inside the freshness window. Shared by all connections; the critical
    /// section is a hash lookup and the count of one handshake, and it is
    /// taken only after the signature has verified, so unauthenticated
    /// traffic never touches it. It holds admitted hellos only, so each
    /// client's share of it is bounded by its handshake allowance.
    replay_guard: Arc<Mutex<ReplayGuard>>,
    /// Per-client limits on handshakes and on key requests, shared by all
    /// connections: a client does not get a new allowance by reconnecting.
    limits: Arc<ClientLimits>,
    /// At most one loud log line a minute for each alarm about one SAE. The
    /// audit log gets every alarm.
    alarm_lines: Arc<Mutex<ClientLimiter>>,
    /// The key store, when this gateway speaks wire 4.0
    /// (`proxy.versions` lists it): its `gateway-handshake` keys sign the
    /// 4.0 transcripts, and its install identifier is the target a 4.0
    /// hello must name. `None`: 4.0 is off, and a 4.0 hello is refused at
    /// the version check.
    wire4_keys: Option<Arc<KeyStore>>,
    /// The connections `serve` holds now, in all and for each source.
    connections: Arc<Mutex<Connections>>,
}

/// Most connections one source may hold at a time, of the
/// `proxy.max_connections` the gateway holds in all. Without it one host
/// takes every place, and it costs that host nothing: a connection that says
/// nothing keeps its place for `proxy.connection_timeout` seconds and is then
/// replaced. The same number, for the same reason, as the relay's
/// `MAX_CONNECTIONS_PER_IP`. Where `proxy.max_connections` is this or less,
/// this bound never applies.
pub const MAX_CONNECTIONS_PER_SOURCE: u32 = 32;

/// TCP keepalive on a client's connection: idle 30 s, then a probe every
/// 10 s, three of them. A session has no end of its own, so a client that is
/// gone without closing (power, a NAT that dropped the mapping) would keep
/// its place among `proxy.max_connections` until the gateway restarts. The
/// relay's values, for the relay's reason.
const KEEPALIVE_IDLE: Duration = Duration::from_secs(30);
const KEEPALIVE_INTERVAL: Duration = Duration::from_secs(10);
const KEEPALIVE_RETRIES: u32 = 3;

/// The connections the gateway holds: how many in all, and how many for each
/// source.
#[derive(Default)]
struct Connections {
    live: usize,
    per_source: HashMap<IpAddr, u32>,
}

/// One place among the gateway's connections. Dropping it gives the place
/// back, so the count is right whichever way the connection's task ends.
struct Place {
    connections: Arc<Mutex<Connections>>,
    source: IpAddr,
}

impl Drop for Place {
    fn drop(&mut self) {
        let mut c = self.connections.lock().unwrap_or_else(|e| e.into_inner());
        c.live = c.live.saturating_sub(1);
        if let Some(n) = c.per_source.get_mut(&self.source) {
            *n = n.saturating_sub(1);
            if *n == 0 {
                c.per_source.remove(&self.source);
            }
        }
    }
}

/// Why a connection found no place.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum NoPlace {
    /// The gateway holds `proxy.max_connections` connections.
    Full,
    /// This source holds `MAX_CONNECTIONS_PER_SOURCE` of them.
    SourceFull,
}

/// What counts as one source: an IPv4 address (also when it arrives as an
/// IPv4-mapped IPv6 address on a dual-stack socket), or an IPv6 /64, since a
/// single host usually has a whole /64 to connect from.
pub(crate) fn source_of(ip: IpAddr) -> IpAddr {
    match ip.to_canonical() {
        IpAddr::V6(v6) => {
            let mut bytes = v6.octets();
            bytes[8..].fill(0);
            IpAddr::from(bytes)
        }
        v4 => v4,
    }
}

impl Connections {
    /// Take a place for a connection from `ip`, if there is one.
    fn take(
        connections: &Arc<Mutex<Self>>,
        ip: IpAddr,
        max_connections: usize,
    ) -> std::result::Result<Place, NoPlace> {
        let source = source_of(ip);
        let mut c = connections.lock().unwrap_or_else(|e| e.into_inner());
        if c.live >= max_connections {
            return Err(NoPlace::Full);
        }
        // Looked up before anything is inserted: a refused source leaves no
        // entry behind.
        if c.per_source.get(&source).copied().unwrap_or(0) >= MAX_CONNECTIONS_PER_SOURCE {
            return Err(NoPlace::SourceFull);
        }
        c.live += 1;
        *c.per_source.entry(source).or_insert(0) += 1;
        Ok(Place {
            connections: Arc::clone(connections),
            source,
        })
    }
}

/// Why the gateway could not draw a QKD key, as far as the key manager says.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KeyAlarm {
    /// The key manager answers, and reports no key in store for this SAE:
    /// its keys are used up, by its own client or by someone else.
    SaeDrained,
    /// Anything else: the key manager did not answer, refused, or reports
    /// keys in store and still gave none.
    KeyUnavailable,
}

impl KeyAlarm {
    /// The `kind` of the alarm in the audit log and in the log line.
    fn kind(self) -> &'static str {
        match self {
            KeyAlarm::SaeDrained => "sae_drained",
            KeyAlarm::KeyUnavailable => "qkd_key_unavailable",
        }
    }

    /// Which alarm a failed allocation is, from the key manager's status for
    /// the SAE, asked right after the failure. Only a status that answers
    /// and counts zero keys says "drained"; a status that fails says nothing
    /// about the store.
    fn from_status(status: &Result<Status>) -> Self {
        match status {
            Ok(status) if status.stored_key_count == 0 => KeyAlarm::SaeDrained,
            _ => KeyAlarm::KeyUnavailable,
        }
    }
}

/// The two per-client limits of a gateway (`src/ratelimit.rs`).
struct ClientLimits {
    /// `proxy.client_handshakes_per_minute`.
    handshakes: Mutex<ClientLimiter>,
    /// `proxy.client_key_requests_per_minute`.
    key_requests: Mutex<ClientLimiter>,
}

impl ClientLimits {
    fn new(proxy: &ProxyConfig) -> Self {
        Self {
            handshakes: Mutex::new(ClientLimiter::per_minute(
                proxy.client_handshakes_per_minute,
            )),
            key_requests: Mutex::new(ClientLimiter::per_minute(
                proxy.client_key_requests_per_minute,
            )),
        }
    }
}

/// Count one event for this client against a limit, now. An error when the
/// client already had its limit in the minute that ends now; the event is
/// then not counted. The clock is read while the lock is held, so readings
/// never go back from one call to the next.
fn charge(
    limiter: &Mutex<ClientLimiter>,
    client_key_id: &str,
    what: &str,
    setting: &str,
) -> Result<()> {
    let mut limiter = limiter.lock().unwrap_or_else(|p| p.into_inner());
    if limiter.allow(client_key_id, Instant::now()) {
        return Ok(());
    }
    Err(anyhow!(
        "client key {client_key_id} is over its limit of {} {what} per minute ({setting})",
        limiter.limit()
    ))
}

/// A finished handshake: the session, and which authorized key it belongs to.
struct Established {
    session: LiveSession,
    /// The client's Falcon key, as its hello gave it. Not used after the
    /// handshake: the session holds its own copy for the inner signatures.
    #[allow(dead_code)]
    client_falcon_vk: Vec<u8>,
    /// The `key_id` of the client's `authorized_keys` line, which the
    /// per-client limits are counted under.
    client_key_id: String,
}

/// A session, as the handshake that opened it left it.
enum LiveSession {
    /// Wire 2.1 or 3.2: every message carries a Falcon signature inside.
    Signed(PqSession),
    /// Wire 4.0: no signature inside a message (`src/session4.rs`).
    V4(Session4),
}

/// Open the key store for wire 4.0, when `proxy.versions` lists it. A
/// gateway that lists 4.0 and cannot sign a 4.0 handshake does not start:
/// refused are a configuration with no key store, a store that does not
/// open, and one with no `gateway-handshake` key that still signs now.
fn open_wire4_keys(config: &Config) -> Result<Option<Arc<KeyStore>>> {
    if !config.proxy.accepts_wire(WIRE_4_0) {
        return Ok(None);
    }
    let folder = config
        .security
        .key_store
        .as_deref()
        .filter(|folder| !folder.trim().is_empty())
        .ok_or_else(|| {
            anyhow!(
                "proxy.versions lists {WIRE_4_0:?} and the configuration names no key store: \
                 set key_store under [security] and make a handshake key with \
                 --generate-keys --alg ml-dsa-87 --role gateway-handshake"
            )
        })?;
    let store = KeyStore::open(std::path::Path::new(folder))
        .with_context(|| format!("opening the key store {folder} for wire {WIRE_4_0}"))?;
    let now = unix_now();
    let signing: Vec<String> = store
        .with_role(KeyRole::GatewayHandshake)
        .filter(|key| !key.ended_at(now))
        .map(|key| key.printed_fingerprint())
        .collect();
    if signing.is_empty() {
        return Err(anyhow!(
            "proxy.versions lists {WIRE_4_0:?} and the key store {folder} has no \
             gateway-handshake key that still signs: make one with \
             --generate-keys --alg ml-dsa-87 --role gateway-handshake"
        ));
    }
    info!(
        "Wire {WIRE_4_0} is on. A client names this gateway by its install identifier, {}, and \
         pins one of its handshake keys: {}",
        store.printed_install_id(),
        signing.join(", ")
    );
    audit::log_wire4_ready(&store.printed_install_id(), &signing);
    Ok(Some(Arc::new(store)))
}

/// Seconds since the Unix epoch, the clock the v3 hello timestamp is compared
/// against. A clock before 1970 reads as 0, which fails the freshness check.
fn unix_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

/// Everything the server checks on a v3 hello AFTER the allow-list and BEFORE
/// spending anything on it (QKD allocation, encapsulation): proof of
/// possession (B6), freshness and first sight (B8). The signature is checked
/// first so only authenticated hellos reach the timestamp and the guard; the
/// guard lock is held for a hash lookup only. Pure over its inputs so it can be
/// tested without a socket.
///
/// The gateway itself runs the two halves apart, `check_hello_v3` and then
/// `first_sight` with the client's handshake allowance, and checks the SAE
/// ID in between: see `handshake_v3`. This one is for the library API and
/// the tests; the binary never calls it, hence the bin-side allow.
#[allow(dead_code)]
pub fn admit_hello_v3(
    hello: &ClientHelloV3,
    now_unix: u64,
    max_skew_secs: u64,
    guard: &Mutex<ReplayGuard>,
    now: Instant,
) -> Result<()> {
    check_hello_v3(hello, now_unix, max_skew_secs)?;
    first_sight(hello, guard, now, || Ok(())).map_err(|e| match e {
        NotAdmitted::Hello(e) | NotAdmitted::OverLimit(e) => e,
    })
}

/// Proof of possession (B6) and freshness (B8) of a v3 hello: its signature
/// verifies under the key it names, and its signed timestamp is within
/// `max_skew_secs` of the server clock.
fn check_hello_v3(hello: &ClientHelloV3, now_unix: u64, max_skew_secs: u64) -> Result<()> {
    if !hello.verify_hello_sig()? {
        return Err(anyhow!(
            "hello signature does not verify under its falcon_vk"
        ));
    }
    let skew = hello.timestamp.abs_diff(now_unix);
    if skew > max_skew_secs {
        return Err(anyhow!(
            "hello timestamp is {skew} s from server time (max {max_skew_secs} s): stale, \
             future-dated, or a replay"
        ));
    }
    Ok(())
}

/// Why a hello that passed `check_hello_v3` is not admitted.
enum NotAdmitted {
    /// It was admitted before, or the guard has no room.
    Hello(anyhow::Error),
    /// The client has had its allowance: what `charge` said.
    OverLimit(anyhow::Error),
}

/// First sight (B8) of a hello that passed `check_hello_v3`, and the charge
/// for it, as one step under the guard's lock: the hello is remembered only
/// if `charge` accepts it, and `charge` is asked only for a hello that is
/// neither a replay nor refused for lack of room
/// (`ReplayGuard::check_and_insert_if`, which is outside the Verus proof).
///
/// So the guard holds admitted hellos and nothing else, and a client's
/// allowance of handshakes bounds what that client can put in it. Before,
/// the hello was remembered first and charged afterwards: a client over its
/// allowance, or one sending signed hellos that named an SAE ID it does not
/// own, was refused every time and filled the guard all the same, and a
/// full guard refuses every client.
///
/// A hello refused by `charge` is therefore not remembered: presented again
/// inside the window, by the client or by someone who recorded it, it is
/// judged again, and if admitted then it is charged to the client and
/// remembered. A hello is still admitted at most once.
fn first_sight(
    hello: &ClientHelloV3,
    guard: &Mutex<ReplayGuard>,
    now: Instant,
    charge: impl FnOnce() -> Result<()>,
) -> std::result::Result<(), NotAdmitted> {
    let mut guard = guard
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    match guard.check_and_insert_if(hello.client_random, now, charge) {
        Ok(Verdict::Fresh) => Ok(()),
        Ok(Verdict::Replay) => Err(NotAdmitted::Hello(anyhow!(
            "replayed ClientHello: this client_random was already admitted inside the window"
        ))),
        Ok(Verdict::Full) => Err(NotAdmitted::Hello(anyhow!(
            "hello replay cache full at {} entries: refusing rather than reopening the replay \
             window; raise proxy.hello_replay_cache_entries",
            guard.len()
        ))),
        Err(e) => Err(NotAdmitted::OverLimit(e)),
    }
}

#[derive(Serialize, Deserialize)]
pub struct ClientHello {
    pub version: String,
    pub client_random: [u8; 32],
    /// ML-KEM-768 encapsulation key.
    pub kem_ek: Vec<u8>,
    /// Falcon-512 verification key (client identity, used for inner-channel signatures).
    pub falcon_vk: Vec<u8>,
    /// SLH-DSA-Shake128f verification key: a second identity key, matched
    /// against `authorized_keys` together with `falcon_vk`. Nothing is signed
    /// or verified with it.
    pub slh_dsa_vk: Vec<u8>,
    pub requested_key_size: usize,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct ServerHello {
    pub version: String,
    pub server_random: [u8; 32],
    pub falcon_vk: Vec<u8>,
    pub slh_dsa_vk: Vec<u8>,
    /// ML-KEM-768 ciphertext (server's encapsulation against client's EK).
    pub kem_ciphertext: Vec<u8>,
    /// Falcon-512 signature over the transcript hash.
    pub transcript_sig: Vec<u8>,
}

// ── Wire protocol v3 (PROTOCOL-V3-QKD-KEYID.md) ─────────────────────────────
//
// v3 transports the ETSI 014 `key_ID` (a non-secret UUID) inside the signed
// ServerHello so a peer-SAE client can run `dec_keys` at its own KME and
// reproduce the QKD contribution — making hybrid mode interoperable — while
// binding key_ID / key_mode / master SAE-ID / key length under the Falcon-512
// transcript signature (no MITM key-id substitution, no silent downgrade).
// See docs/audit-vs-eprint-2025-1671.md for the attack model this closes.

/// Negotiated key mode, set authoritatively by the server and signed (§5).
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum KeyMode {
    Hybrid,
    PqcOnly,
}

impl KeyMode {
    /// Byte committed into the v3 transcript (spec §4): 0x01 Hybrid, 0x00 PqcOnly.
    pub fn wire_byte(self) -> u8 {
        match self {
            KeyMode::Hybrid => 0x01,
            KeyMode::PqcOnly => 0x00,
        }
    }
}

#[derive(Clone, Serialize, Deserialize)]
pub struct ClientHelloV3 {
    pub version: String,
    pub client_random: [u8; 32],
    pub kem_ek: Vec<u8>,
    pub falcon_vk: Vec<u8>,
    pub slh_dsa_vk: Vec<u8>,
    pub requested_key_size: usize,
    /// ETSI SAE-ID this client is registered as at its KME. Empty ⇒ no KME,
    /// request PQC-only. The server allocates the QKD key for this slave SAE.
    pub client_sae_id: String,
    /// True iff the client can run ETSI 014 `dec_keys` against a KME that
    /// shares keys with the server's KME. Drives QKD-vs-PQC negotiation.
    pub qkd_capable: bool,
    /// Client clock, seconds since the Unix epoch, under the signature. The
    /// server refuses a hello more than `proxy.hello_max_skew_secs` from its
    /// own clock, so a recorded hello is worthless after the window; inside
    /// it, the replay guard refuses a second sight (backlog B8).
    pub timestamp: u64,
    /// Falcon-512 signature by the client's identity key (the one `falcon_vk`
    /// names) over `crypto::client_hello_digest_v3` of every field above.
    /// Proves the sender holds the allow-listed key and binds THIS `kem_ek` to
    /// it, so an on-path attacker cannot present an authorized client's public
    /// keys with its own KEM key and obtain the server's session key (Verifpal
    /// finding F1, backlog B6; `formal/pqtg-handshake-clientauth.vp`). Verified
    /// before any QKD key is allocated, and again inside `respond_v3` so the
    /// type-state cannot produce a session from an unverified hello.
    pub hello_sig: Vec<u8>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct ServerHelloV3 {
    pub version: String,
    pub server_random: [u8; 32],
    pub falcon_vk: Vec<u8>,
    pub slh_dsa_vk: Vec<u8>,
    pub kem_ciphertext: Vec<u8>,
    /// Falcon-512 signature over the v3 transcript — which includes key_mode,
    /// qkd_key_id, master_sae_id and qkd_key_len (tamper-evident negotiation).
    pub transcript_sig: Vec<u8>,
    /// Negotiated key mode the server actually used (authoritative).
    pub key_mode: KeyMode,
    /// Present iff `key_mode == Hybrid`: the ETSI 014 key_ID (UUID) the client
    /// must fetch via `dec_keys` to reproduce the QKD contribution.
    pub qkd_key_id: Option<String>,
    /// Master SAE-ID for the client's `dec_keys` call (= this gateway's SAE).
    pub master_sae_id: String,
    /// Bytes of QKD material mixed (0 in PqcOnly) — transcript-bound.
    pub qkd_key_len: u32,
}

impl ClientHelloV3 {
    /// The digest `hello_sig` signs: every field except the signature itself.
    pub fn digest(&self) -> [u8; 32] {
        crate::crypto::client_hello_digest_v3(
            &self.client_random,
            self.timestamp,
            &self.kem_ek,
            &self.falcon_vk,
            &self.slh_dsa_vk,
            self.requested_key_size as u64,
            self.client_sae_id.as_bytes(),
            self.qkd_capable,
        )
    }

    /// Client side: sign the hello with the identity whose keys it carries.
    /// `identity.falcon_pk_bytes()` must equal `self.falcon_vk`; a signature by
    /// any other key could never verify under `falcon_vk` on the server.
    /// Library API for clients; the gateway binary itself never signs a hello,
    /// hence the bin-side allow.
    #[allow(dead_code)]
    pub fn sign(&mut self, identity: &PqKeyExchange) -> Result<()> {
        if identity.falcon_pk_bytes() != self.falcon_vk.as_slice() {
            return Err(anyhow!(
                "ClientHelloV3.falcon_vk does not match the signing identity"
            ));
        }
        self.hello_sig = identity.sign_falcon(SignSite::GatewayClientHello, &self.digest())?;
        Ok(())
    }

    /// Server side: does `hello_sig` verify under the hello's own `falcon_vk`?
    /// The caller has already checked that `falcon_vk` is allow-listed; this is
    /// the proof of possession that turns "names an authorized key" into "is
    /// the authorized client, and this is its KEM key".
    pub fn verify_hello_sig(&self) -> Result<bool> {
        if self.hello_sig.is_empty() {
            return Ok(false);
        }
        PqKeyExchange::verify_falcon(&self.digest(), &self.hello_sig, &self.falcon_vk)
    }
}

/// The handshake a hello's `version` selects. Exact match only: in this
/// protocol a minor bump has always meant an incompatible key schedule or
/// session layer (3.0, 3.1, 3.2; 2.0, 2.1), so a prefix match would let a peer
/// complete a handshake whose session it cannot speak. An older peer is
/// refused here, before authorization, encapsulation or any QKD allocation.
fn handshake_for_version(version: &str) -> Result<HandshakeVersion> {
    match version {
        PROTOCOL_VERSION => Ok(HandshakeVersion::V2),
        PROTOCOL_VERSION_V3 => Ok(HandshakeVersion::V3),
        other => Err(anyhow!(
            "Unsupported protocol version {other:?}: this gateway speaks {PROTOCOL_VERSION_V3} \
             and {PROTOCOL_VERSION} only. Peers on 3.1, 3.0 or 2.0 seal with one session key \
             in both directions and must upgrade (docs/KEY-SCHEDULE.md §5)"
        )),
    }
}

/// The name a wire version has on the wire, in `proxy.versions` and in the
/// `wire=` option of `authorized_keys`.
fn wire_name(version: HandshakeVersion) -> &'static str {
    match version {
        HandshakeVersion::V2 => PROTOCOL_VERSION,
        HandshakeVersion::V3 => PROTOCOL_VERSION_V3,
    }
}

/// Is this wire version switched on at this gateway (`proxy.versions`)? Runs
/// on the version field alone, before the hello is parsed any further: with
/// the default setting a 2.1 hello costs the gateway nothing, whoever sent it
/// and whatever keys it names.
fn check_wire_enabled(proxy: &ProxyConfig, version: HandshakeVersion) -> Result<()> {
    let name = wire_name(version);
    if proxy.accepts_wire(name) {
        return Ok(());
    }
    Err(anyhow!(
        "wire {name} is switched off on this gateway (proxy.versions = {:?}). A client that \
         cannot speak another version yet needs {name:?} in proxy.versions and wire={name} on \
         its authorized_keys line",
        proxy.versions
    ))
}

/// May this authorized key speak this wire version? Each key has one: 3.2, or
/// 2.1 when its `authorized_keys` line says `wire=2.1`. So a key that speaks
/// 3.2 cannot be named in a 2.1 hello, which carries no proof that its sender
/// holds the key, and a request signed in a 3.2 session has no 2.1 session to
/// be replayed in.
fn check_key_wire(key: &AuthorizedKey, version: HandshakeVersion) -> Result<()> {
    if key.wire == version {
        return Ok(());
    }
    Err(anyhow!(
        "client key {} is registered for wire {} and was presented in a wire {} hello",
        key.key_id,
        wire_name(key.wire),
        wire_name(version)
    ))
}

/// May this authorized key name this SAE ID in its hello? Only an SAE ID its
/// own `authorized_keys` line lists (`sae=`). A key with no list gets no QKD
/// key: the hello is refused, it does not become a session without QKD,
/// since a client that asked for a QKD key must be told it got none.
fn check_sae_binding(key: &AuthorizedKey, sae_id: &str) -> Result<()> {
    if key.may_name_sae(sae_id) {
        return Ok(());
    }
    if key.sae_ids.is_empty() {
        return Err(anyhow!(
            "client key {} named SAE {sae_id:?} and its authorized_keys line lists no SAE: add \
             sae={sae_id} to that line if this client may use that SAE's keys",
            key.key_id
        ));
    }
    Err(anyhow!(
        "client key {} named SAE {sae_id:?}, which is not among the SAE IDs of its \
         authorized_keys line ({})",
        key.key_id,
        key.sae_ids.join(", ")
    ))
}

/// Say at startup how many keys may ask for a QKD key, and name every SAE ID
/// that more than one key lists.
fn log_sae_policy(authenticator: &Authenticator) {
    info!(
        "{} of {} authorized key(s) may ask for a QKD key (sae= on their line)",
        authenticator.count_with_sae_ids(),
        authenticator.authorized_count()
    );
    for (sae_id, keys) in authenticator.shared_sae_ids() {
        warn!(
            "SAE {sae_id:?} is listed by {keys} authorized keys: each of them can use up its keys"
        );
    }
}

/// Say at startup which wire versions are on and how many keys can use each,
/// and warn about every combination in which a client will be refused or in
/// which wire 2.1 is open.
fn log_wire_policy(proxy: &ProxyConfig, authenticator: &Authenticator) {
    info!("Wire versions accepted: {:?}", proxy.versions);
    for version in [HandshakeVersion::V3, HandshakeVersion::V2] {
        let name = wire_name(version);
        let keys = authenticator.count_for_wire(version);
        match (proxy.accepts_wire(name), keys) {
            (true, 0) => warn!(
                "Wire {name} is switched on but no authorized key is registered for it: no \
                 client can use it"
            ),
            (false, 0) => {}
            (false, n) => warn!(
                "{n} authorized key(s) are registered for wire {name}, which is switched off \
                 (proxy.versions): those clients will be refused"
            ),
            (true, n) => info!("Wire {name}: {n} authorized key(s)"),
        }
    }
    if proxy.accepts_wire(WIRE_2_1) {
        warn!(
            "Wire {WIRE_2_1} is switched ON. Its hello is not signed: anyone who knows the \
             public keys of a client marked wire={WIRE_2_1} can open a session in its name, and \
             a key request that client once signed is accepted again in such a session \
             (docs/THREAT-MODEL.md, L6). Remove {WIRE_2_1:?} from proxy.versions once those \
             clients speak {WIRE_3_2}"
        );
    }
}

/// Minimal prefix decode to pick the struct shape before full deserialization.
/// bincode is not self-describing, but it encodes the leading `version:
/// String` first in both v2 and v3 hellos, so a peek at that one field is
/// reliable (spec §8).
#[derive(Deserialize)]
struct VersionPeek {
    version: String,
}

#[derive(Serialize, Deserialize)]
pub struct KeyRequest {
    pub key_id: String,
    pub size: usize,
    pub purpose: String,
}

#[derive(Serialize, Deserialize)]
pub struct KeyResponse {
    pub key_id: String,
    pub key_data: Vec<u8>,
    pub metadata: KeyMetadata,
}

#[derive(Serialize, Deserialize)]
pub struct KeyMetadata {
    pub algorithm: String,
    pub created_at: i64,
    pub expires_at: Option<i64>,
    pub qkd_enhanced: bool,
}

/// What the gateway writes on a key it hands out.
///
/// The gateway relays keys from the key manager it was pointed at. It does
/// not know how they were made, so it names no protocol of its own: until
/// 2026-11-21 it wrote `"QKD-BB84"` and `qkd_enhanced: true` on every key,
/// whatever the key manager was, a bench stand-in included. Now `algorithm`
/// is what the operator declared (`qkd.declared_key_source`), or
/// `"key-manager"`, and `qkd_enhanced` is the operator's declaration
/// (`qkd.declared_qkd`), `false` unless given. Both are the operator's word:
/// a client that needs to know a key is a QKD key checks that by another
/// road (docs/CLIENT-INTEGRATION.md). The fields and their order are
/// unchanged, so the bytes of a response differ only in these values.
pub fn key_metadata(qkd: &crate::config::QkdConfig, created_at: i64) -> KeyMetadata {
    KeyMetadata {
        algorithm: qkd
            .declared_key_source
            .as_deref()
            .unwrap_or(crate::config::UNDECLARED_KEY_SOURCE)
            .to_string(),
        created_at,
        expires_at: None,
        qkd_enhanced: qkd.declared_qkd,
    }
}

/// 2.1: the v2 handshake is unchanged, but its session key is now expanded
/// into one record key per direction with strict receive sequencing
/// (`crypto::PqSession`). A 2.0 peer seals with the session key itself, in
/// both directions, so it is refused at the hello.
const PROTOCOL_VERSION: &str = WIRE_2_1;
/// 3.2: the v3 handshake and key schedule of 3.1 are unchanged, and the
/// session layer changes as for 2.1. History: 3.1 moved the v3 hashes and key
/// schedule to the domain tree and keyed chain in `crate::kdf` (backlog
/// B2/B3); 3.0 used flat labels. Neither is accepted.
const PROTOCOL_VERSION_V3: &str = WIRE_3_2;
const MAX_HELLO_BYTES: usize = 16 * 1024;
const MAX_REQUEST_BYTES: usize = 1024 * 1024;

/// Longest `key_id` and `purpose` of a key request, in bytes. Both are the
/// client's own labels: the gateway does not act on either, and writes
/// `key_id` to the audit log with every request. An ETSI 014 key_ID is a
/// UUID, 36 bytes. Without a bound a request could carry a megabyte there
/// (`MAX_REQUEST_BYTES`), and every request would write that megabyte to
/// the audit log.
pub const MAX_REQUEST_KEY_ID_BYTES: usize = 128;
pub const MAX_REQUEST_PURPOSE_BYTES: usize = 256;

/// A request whose labels are over their bounds is refused before it is
/// counted, logged or served. The refusal ends the session, as any other
/// request the gateway cannot accept does.
fn check_request_labels(request: &KeyRequest) -> Result<()> {
    for (name, len, max) in [
        ("key_id", request.key_id.len(), MAX_REQUEST_KEY_ID_BYTES),
        ("purpose", request.purpose.len(), MAX_REQUEST_PURPOSE_BYTES),
    ] {
        if len > max {
            return Err(anyhow!(
                "KeyRequest.{name} too long: {len} bytes (max {max})"
            ));
        }
    }
    Ok(())
}
/// Sanity cap on the client-supplied SAE-ID (ETSI 014 SAE_IDs are short
/// logical labels; anything longer is malformed or hostile).
use crate::qkd_client::MAX_SAE_ID_BYTES;

// ── Type-state server handshake ─────────────────────────────────────────────
//
// The PQ handshake is modelled as a state machine whose states are types.
// A `PqSession` — the only thing that can encrypt/decrypt application data —
// can be produced *solely* by `ServerHandshake::<HelloAccepted>::into_session`.
// You therefore cannot send or receive data before the handshake has been
// completed in order (encapsulate → transcript → sign → derive). The ordering
// is enforced by the compiler, not by convention.

/// Initial handshake state: no client hello processed yet.
pub struct AwaitingHello;

/// Reached after a client hello has been accepted: the `ServerHello` is ready
/// to send and the shared secret / transcript are committed.
pub struct HelloAccepted {
    server_hello: ServerHello,
    pqc_secret: [u8; 32],
    transcript: [u8; 32],
    client_falcon_vk: Vec<u8>,
}

/// Server-side PQ handshake, parameterised by protocol state `S`.
pub struct ServerHandshake<S> {
    state: S,
}

impl ServerHandshake<AwaitingHello> {
    pub fn new() -> Self {
        Self {
            state: AwaitingHello,
        }
    }

    /// Encapsulate against the (already length-validated, authorized) client
    /// hello, build and sign the transcript, and prepare the `ServerHello`.
    /// Consumes `self`; on success advances to `HelloAccepted`.
    pub fn respond(
        self,
        client_hello: &ClientHello,
        host_key: &PqKeyExchange,
    ) -> Result<ServerHandshake<HelloAccepted>> {
        let (kem_ciphertext, pqc_secret) = encapsulate_to(&client_hello.kem_ek)?;
        let server_random = random_bytes::<32>();
        let transcript = transcript_hash(
            &client_hello.client_random,
            &server_random,
            &client_hello.kem_ek,
            host_key.falcon_pk_bytes(),
            &kem_ciphertext,
        );
        let transcript_sig = host_key.sign_falcon(SignSite::GatewayV2Transcript, &transcript)?;
        let server_hello = ServerHello {
            version: PROTOCOL_VERSION.to_string(),
            server_random,
            falcon_vk: host_key.falcon_pk_bytes().to_vec(),
            slh_dsa_vk: host_key.slh_dsa_pk_bytes().to_vec(),
            kem_ciphertext,
            transcript_sig,
        };
        Ok(ServerHandshake {
            state: HelloAccepted {
                server_hello,
                pqc_secret,
                transcript,
                client_falcon_vk: client_hello.falcon_vk.clone(),
            },
        })
    }
}

impl ServerHandshake<HelloAccepted> {
    /// The `ServerHello` to write to the wire. Only exists in this state, so
    /// it cannot be sent before a client hello has been accepted.
    pub fn server_hello(&self) -> &ServerHello {
        &self.state.server_hello
    }

    /// Derive the session — optionally mixing in one-time QKD key material —
    /// and yield the established `PqSession` plus the client's Falcon vk.
    /// Consumes `self`: this is the *only* constructor of a live session, so
    /// no data can flow before the handshake is complete.
    ///
    /// The handshake cannot be touched after the session is taken:
    ///
    /// ```compile_fail,E0382
    /// use pq_qkd_proxy::proxy::ServerHandshake;
    /// use pq_qkd_proxy::{ClientHello, PqKeyExchange};
    /// fn handshake(hello: &ClientHello, host: &PqKeyExchange) {
    ///     let hs = ServerHandshake::new().respond(hello, host).unwrap();
    ///     let _session = hs.into_session(None); // consumes the handshake
    ///     let _ = hs.server_hello(); // error[E0382]: borrow of moved value
    /// }
    /// ```
    pub fn into_session(self, qkd_material: Option<&[u8]>) -> Result<(PqSession, Vec<u8>)> {
        let s = self.state;
        let final_secret = match qkd_material {
            Some(m) => mix_keys(m, &s.pqc_secret),
            None => s.pqc_secret,
        };
        let session_key = derive_session_key(&final_secret, &s.transcript);
        let session = PqSession::new(
            &session_key,
            HandshakeVersion::V2,
            Role::Server,
            random_bytes::<32>(),
            s.client_falcon_vk.clone(),
        )?;
        Ok((session, s.client_falcon_vk))
    }
}

impl Default for ServerHandshake<AwaitingHello> {
    fn default() -> Self {
        Self::new()
    }
}

// ── v3 type-state ────────────────────────────────────────────────────────────
//
// The v3 ordering difference vs v2 is load-bearing: the QKD key is allocated
// BEFORE the transcript is built, so its key_ID (and the negotiated mode) sit
// under the Falcon-512 signature. In v2 the key was fetched after ServerHello
// was already on the wire — which is exactly why its key_ID could never be
// transcript-bound, and why v2 hybrid mode could not interoperate.

/// Reached after a v3 client hello has been accepted and QKD negotiation has
/// resolved: the signed `ServerHelloV3` is ready and the secrets are committed.
pub struct HelloAcceptedV3 {
    server_hello: ServerHelloV3,
    pqc_secret: [u8; 32],
    transcript: [u8; 32],
    client_falcon_vk: Vec<u8>,
    qkd_material: Option<Zeroizing<Vec<u8>>>,
}

impl ServerHandshake<AwaitingHello> {
    /// v3 responder. `qkd` is the outcome of negotiation: `Some((key_ID,
    /// material))` for Hybrid (already allocated for the client's slave SAE
    /// via `enc_keys`), `None` for PqcOnly. The key mode, key_ID, master
    /// SAE-ID and key length are all committed into the transcript and
    /// therefore signed — tamper-evident negotiation, no silent downgrade.
    pub fn respond_v3(
        self,
        client_hello: &ClientHelloV3,
        host_key: &PqKeyExchange,
        qkd: Option<(String, Zeroizing<Vec<u8>>)>,
        master_sae_id: &str,
    ) -> Result<ServerHandshake<HelloAcceptedV3>> {
        // Proof of possession before encapsulation. `handshake_v3` checks this
        // earlier too (before the QKD allocation); repeating it here means the
        // type-state itself cannot yield a session from an unverified hello.
        if !client_hello.verify_hello_sig()? {
            return Err(anyhow!(
                "ClientHelloV3.hello_sig does not verify under falcon_vk; refusing to encapsulate"
            ));
        }
        let (kem_ciphertext, pqc_secret) = encapsulate_to(&client_hello.kem_ek)?;
        let server_random = random_bytes::<32>();
        let (key_mode, qkd_key_id, qkd_key_len, qkd_material) = match qkd {
            Some((kid, material)) => {
                let len = u32::try_from(material.len())
                    .map_err(|_| anyhow!("QKD key too large for u32 length"))?;
                (KeyMode::Hybrid, Some(kid), len, Some(material))
            }
            None => (KeyMode::PqcOnly, None, 0u32, None),
        };
        let transcript = transcript_hash_v3(
            &client_hello.client_random,
            &server_random,
            &client_hello.kem_ek,
            host_key.falcon_pk_bytes(),
            &kem_ciphertext,
            key_mode.wire_byte(),
            qkd_key_id.as_deref().unwrap_or("").as_bytes(),
            master_sae_id.as_bytes(),
            qkd_key_len,
        );
        let transcript_sig = host_key.sign_falcon(SignSite::GatewayV3Transcript, &transcript)?;
        let server_hello = ServerHelloV3 {
            version: PROTOCOL_VERSION_V3.to_string(),
            server_random,
            falcon_vk: host_key.falcon_pk_bytes().to_vec(),
            slh_dsa_vk: host_key.slh_dsa_pk_bytes().to_vec(),
            kem_ciphertext,
            transcript_sig,
            key_mode,
            qkd_key_id,
            master_sae_id: master_sae_id.to_string(),
            qkd_key_len,
        };
        Ok(ServerHandshake {
            state: HelloAcceptedV3 {
                server_hello,
                pqc_secret,
                transcript,
                client_falcon_vk: client_hello.falcon_vk.clone(),
                qkd_material,
            },
        })
    }
}

impl ServerHandshake<HelloAcceptedV3> {
    /// The signed `ServerHelloV3` to write to the wire.
    pub fn server_hello(&self) -> &ServerHelloV3 {
        &self.state.server_hello
    }

    /// Derive the v3 session through the keyed chain
    /// (`crypto::derive_v3_session_key`): KEM secret, then the QKD bytes in
    /// Hybrid mode, then the transcript, which commits the key_ID, mode,
    /// SAE-ID and length (docs/audit-vs-eprint-2025-1671.md). Consumes
    /// `self`; the only constructor of a live v3 session.
    pub fn into_session(self) -> Result<(PqSession, Vec<u8>)> {
        let s = self.state;
        let session_key = derive_v3_session_key(
            &s.pqc_secret,
            s.qkd_material.as_ref().map(|m| m.as_slice()),
            &s.transcript,
        );
        let session = PqSession::new(
            &session_key,
            HandshakeVersion::V3,
            Role::Server,
            random_bytes::<32>(),
            s.client_falcon_vk.clone(),
        )?;
        Ok((session, s.client_falcon_vk))
    }
}

impl ProxyServer {
    // Library API and tests; the binary calls `with_identity`.
    #[allow(dead_code)]
    pub async fn new(config: Arc<Config>) -> Result<Self> {
        let (host_key, _) = Self::load_identity(&config.security.proxy_private_key)?;
        Self::with_identity(config, Arc::new(host_key)).await
    }

    /// Build the server around an identity the caller loaded, so the binary
    /// shares one copy of the secret keys with the audit-log signer.
    pub async fn with_identity(config: Arc<Config>, host_key: Arc<PqKeyExchange>) -> Result<Self> {
        let qkd_client = QkdClient::new(&config)?;
        let authenticator = Authenticator::new(&config)?;
        log_wire_policy(&config.proxy, &authenticator);
        log_sae_policy(&authenticator);
        // Who is let in, as read at this start, for whoever checks the audit
        // log later. A no-op when the audit log is off.
        audit::log_policy_loaded(crate::policy::loaded_record(&config, &authenticator));
        info!(
            "Per client and per minute: {} handshakes, {} key requests",
            config.proxy.client_handshakes_per_minute, config.proxy.client_key_requests_per_minute
        );
        let wire4_keys = open_wire4_keys(&config)?;
        let limits = Arc::new(ClientLimits::new(&config.proxy));
        let alarm_lines = Arc::new(Mutex::new(ClientLimiter::per_minute(1)));
        // The guard must remember a hello for the whole interval in which its
        // timestamp is acceptable, which is one second more than 2 × skew:
        // `for_skew` gives the window (see replay.rs).
        let replay_guard = Arc::new(Mutex::new(ReplayGuard::for_skew(
            config.proxy.hello_max_skew_secs,
            config.proxy.hello_replay_cache_entries,
        )));
        Ok(Self {
            config,
            qkd_client: Arc::new(qkd_client),
            authenticator: Arc::new(Live::new(authenticator)),
            orders: crate::suite_order::no_orders(),
            host_key,
            replay_guard,
            limits,
            alarm_lines,
            wire4_keys,
            connections: Arc::new(Mutex::new(Connections::default())),
        })
    }

    /// Load the persisted identity file if present (`true`); otherwise
    /// generate a fresh ephemeral identity and warn loudly (`false`).
    /// Production deployments MUST run `--generate-keys` once to create a
    /// stable identity, since regenerating on every start invalidates
    /// client-side vk pinning (issue #2) and leaves the audit log unsigned.
    pub fn load_identity(path: &str) -> Result<(PqKeyExchange, bool)> {
        match PqKeyExchange::load_if_present(path)? {
            Some(identity) => {
                info!("Loaded persisted PQTG identity from {}", path);
                Ok((identity, true))
            }
            None => {
                warn!(
                    "No persisted identity at {}; generating ephemeral identity. \
                     This is acceptable for development but MUST NOT be used \
                     in production — restart-stable identity is required for \
                     client vk pinning. Run `--generate-keys` to fix.",
                    path
                );
                Ok((PqKeyExchange::new()?, false))
            }
        }
    }

    /// Who is let in, as a reload replaces it (`src/reload.rs`).
    /// Judge every hello under wire 4.0 that arrives from now on under the
    /// order of the root in force (`src/suite_order.rs`). Without this call
    /// the gateway obeys no order.
    pub fn obeying(mut self, orders: Arc<crate::suite_order::Orders>) -> Self {
        self.orders = orders;
        self
    }

    pub fn clients(&self) -> Arc<Live<Authenticator>> {
        self.authenticator.clone()
    }

    pub async fn check_vendor_api(&self) -> Result<()> {
        info!("Checking vendor QKD API connectivity...");
        match self.qkd_client.check_connectivity().await {
            Ok(()) => {
                info!("Successfully connected to vendor QKD API");
                Ok(())
            }
            Err(e) => {
                error!("Failed to connect to vendor QKD API: {}", e);
                Err(e)
            }
        }
    }

    /// Accept connections on `listener` for as long as the process runs,
    /// each on a task of its own, and hold no more of them than
    /// `proxy.max_connections`, and no more for one source than
    /// `MAX_CONNECTIONS_PER_SOURCE`. A connection over either bound, or from
    /// outside `proxy.allowed_sources`, is closed at once: nothing is read
    /// from it and nothing is sent.
    ///
    /// Up to 3.1.0 the binary accepted without any bound: `max_connections`
    /// was read from the configuration and never used.
    pub async fn serve(&self, listener: TcpListener) -> Result<()> {
        let max_connections = self.config.proxy.max_connections;
        loop {
            let (stream, addr) = match listener.accept().await {
                Ok(v) => v,
                Err(e) => {
                    error!("Accept error: {}", e);
                    tokio::time::sleep(Duration::from_millis(100)).await;
                    continue;
                }
            };
            if !self.config.is_allowed_source(&addr) {
                warn!("Rejected connection from unauthorized address: {}", addr);
                continue;
            }
            let place = match Connections::take(&self.connections, addr.ip(), max_connections) {
                Ok(place) => place,
                Err(NoPlace::Full) => {
                    warn!(
                        "Holding {} connections (proxy.max_connections): closing the one from {}",
                        max_connections, addr
                    );
                    continue;
                }
                Err(NoPlace::SourceFull) => {
                    warn!(
                        "{} holds {} connections, the most for one source: closing the one from {}",
                        addr.ip(),
                        MAX_CONNECTIONS_PER_SOURCE,
                        addr
                    );
                    continue;
                }
            };
            info!("New connection from {}", addr);
            let proxy = self.clone();
            tokio::spawn(async move {
                let _place = place;
                // `{:#}` keeps the cause chain: `{}` printed only the
                // outermost context ("Handshake failed"), which blamed
                // the client for any failure on this side.
                if let Err(e) = proxy.handle_connection(stream, addr).await {
                    error!("Connection error from {}: {:#}", addr, e);
                }
            });
        }
    }

    pub async fn handle_connection(
        &self,
        mut stream: TcpStream,
        peer_addr: SocketAddr,
    ) -> Result<()> {
        disable_nagle(&stream, &peer_addr);
        enable_keepalive(&stream, &peer_addr);
        audit::log_connection(&peer_addr);
        let timeout = tokio::time::Duration::from_secs(self.config.proxy.connection_timeout);
        let established =
            tokio::time::timeout(timeout, self.perform_handshake(&mut stream, &peer_addr))
                .await
                .context("Handshake timeout")?
                .context("Handshake failed")?;
        info!(
            "Established PQ session with {} (client key {})",
            peer_addr, established.client_key_id
        );
        self.handle_session(
            stream,
            established.session,
            peer_addr,
            &established.client_key_id,
        )
        .await
    }

    /// Raise the alarm for a QKD key the key manager did not give: ask its
    /// status for the SAE, to tell an empty store from a key manager that
    /// does not answer, write the alarm to the audit log, and log it loudly,
    /// at most once a minute for each kind and SAE. Runs on a task of its
    /// own, so the handshake or the session that met the failure does not
    /// wait for the status call.
    fn spawn_key_alarm(
        &self,
        peer_addr: &SocketAddr,
        client_key_id: &str,
        sae_id: &str,
        error: &anyhow::Error,
    ) {
        let this = self.clone();
        let peer = *peer_addr;
        let client_key_id = client_key_id.to_string();
        let sae_id = sae_id.to_string();
        let reason = format!("{error:#}");
        tokio::spawn(async move {
            let status = this.qkd_client.status(&sae_id).await;
            let alarm = KeyAlarm::from_status(&status);
            let stored_key_count = status.as_ref().ok().map(|s| s.stored_key_count);
            audit::log_alarm(
                alarm.kind(),
                serde_json::json!({
                    "peer_address": peer.to_string(),
                    "client_key": client_key_id,
                    "sae_id": sae_id,
                    "stored_key_count": stored_key_count,
                    "reason": reason,
                }),
            );
            let loud = this
                .alarm_lines
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .allow(&format!("{}:{sae_id}", alarm.kind()), Instant::now());
            let line = match alarm {
                KeyAlarm::SaeDrained => format!(
                    "ALARM sae_drained: the key manager has no key left for SAE {sae_id:?} \
                     (asked for client key {client_key_id}, peer {peer}): {reason}"
                ),
                KeyAlarm::KeyUnavailable => format!(
                    "ALARM qkd_key_unavailable: no QKD key for SAE {sae_id:?} (asked for client \
                     key {client_key_id}, peer {peer}; keys in store per the key manager: {}): \
                     {reason}",
                    stored_key_count.map_or("not known".to_string(), |n| n.to_string())
                ),
            };
            if loud {
                error!("{line}");
            } else {
                debug!("{line} (repeated within the minute)");
            }
        });
    }

    /// Count one handshake for this client, or refuse it: the client has had
    /// its `proxy.client_handshakes_per_minute` in the last minute. Called
    /// once the hello is known to come from the client (wire 3.2) or to name
    /// it (wire 2.1, whose hello proves nothing more), and before anything is
    /// signed, encapsulated or asked of the key manager.
    fn charge_handshake(&self, client_key: &AuthorizedKey, peer_addr: &SocketAddr) -> Result<()> {
        self.count_handshake(&client_key.key_id)
            .inspect_err(|e| self.handshake_over_limit(&client_key.key_id, peer_addr, e))
    }

    /// The count alone, for the client counted as `client_key_id`: takes
    /// the limiter's lock for a moment, and writes nothing anywhere, so it
    /// can run under the replay guard's lock.
    fn count_handshake(&self, client_key_id: &str) -> Result<()> {
        charge(
            &self.limits.handshakes,
            client_key_id,
            "handshakes",
            "proxy.client_handshakes_per_minute",
        )
    }

    /// Record a handshake refused because the client is over its allowance.
    fn handshake_over_limit(&self, client_key_id: &str, peer_addr: &SocketAddr, e: &anyhow::Error) {
        audit::log_rate_limited(
            peer_addr,
            client_key_id,
            "handshakes",
            self.config.proxy.client_handshakes_per_minute as usize,
        );
        warn!("Rejected client {}: {}", peer_addr, e);
    }

    async fn perform_handshake(
        &self,
        stream: &mut TcpStream,
        peer_addr: &SocketAddr,
    ) -> Result<Established> {
        // Read the hello frame ONCE as raw bytes. bincode is not
        // self-describing, so peek the leading `version` string to pick the
        // struct shape (PROTOCOL-V3-QKD-KEYID.md §8), then branch on major.
        //
        // A gateway that speaks wire 4.0 reads up to that version's limit,
        // which is larger (`wire4::MAX_HELLO_BYTES`: a hello signed with
        // SLH-DSA does not fit in 16 KiB), and then holds a hello of an
        // earlier version to the limit it always had.
        let cap = if self.wire4_keys.is_some() {
            crate::wire4::MAX_HELLO_BYTES
        } else {
            MAX_HELLO_BYTES
        };
        let hello_bytes = read_frame_bytes(stream, cap).await?;
        let peek: VersionPeek = bincode::deserialize(&hello_bytes)
            .map_err(|_| anyhow!("Malformed hello: cannot read protocol version"))?;
        // Wire 4.0 starts with the bytes this peek reads as "4.0"
        // (`wire4::PREFIX`). It is refused here, on the version alone, by a
        // gateway whose settings do not list it.
        if peek.version == WIRE_4_0 {
            let Some(keys) = self.wire4_keys.as_deref() else {
                let e = anyhow!(
                    "wire {WIRE_4_0} is switched off on this gateway (proxy.versions = {:?})",
                    self.config.proxy.versions
                );
                warn!("Refused hello from {}: {}", peer_addr, e);
                return Err(e);
            };
            return self
                .handshake_v4(stream, peer_addr, &hello_bytes, keys)
                .await;
        }
        if hello_bytes.len() > MAX_HELLO_BYTES {
            let e = anyhow!("Frame too large: {} > {MAX_HELLO_BYTES}", hello_bytes.len());
            warn!("Refused hello from {}: {}", peer_addr, e);
            return Err(e);
        }
        let version = handshake_for_version(&peek.version).inspect_err(|e| {
            warn!("Refused hello from {}: {}", peer_addr, e);
        })?;
        check_wire_enabled(&self.config.proxy, version).inspect_err(|e| {
            warn!("Refused hello from {}: {}", peer_addr, e);
        })?;
        match version {
            HandshakeVersion::V3 => self.handshake_v3(stream, peer_addr, &hello_bytes).await,
            HandshakeVersion::V2 => self.handshake_v2(stream, peer_addr, &hello_bytes).await,
        }
    }

    /// Shared ClientHello validation (issue #5) + authorization (issue #1).
    /// Authorization is fail-closed and runs before any encapsulation so an
    /// unauthorized peer cannot exhaust crypto budget — or, in v3, consume
    /// KMS keys (spec §7, DoS note).
    fn validate_and_authorize(
        &self,
        version: HandshakeVersion,
        kem_ek: &[u8],
        falcon_vk: &[u8],
        slh_dsa_vk: &[u8],
        peer_addr: &SocketAddr,
    ) -> Result<AuthorizedKey> {
        if kem_ek.len() != ML_KEM_768_EK_LEN {
            return Err(anyhow!(
                "ClientHello.kem_ek wrong size: expected {} bytes, got {}",
                ML_KEM_768_EK_LEN,
                kem_ek.len()
            ));
        }
        if falcon_vk.len() != FALCON_512_VK_LEN {
            return Err(anyhow!(
                "ClientHello.falcon_vk wrong size: expected {} bytes, got {}",
                FALCON_512_VK_LEN,
                falcon_vk.len()
            ));
        }
        if slh_dsa_vk.len() != SLH_DSA_SHAKE128F_VK_LEN {
            return Err(anyhow!(
                "ClientHello.slh_dsa_vk wrong size: expected {} bytes, got {}",
                SLH_DSA_SHAKE128F_VK_LEN,
                slh_dsa_vk.len()
            ));
        }
        let authenticator = self.authenticator.now();
        match authenticator.verify_client(falcon_vk, slh_dsa_vk) {
            Ok(auth_key) => {
                // An authorized key on the wrong wire version is refused like
                // an unknown key, and recorded: it is either a client that has
                // not been moved in `authorized_keys`, or someone naming a 3.2
                // client in a 2.1 hello.
                if let Err(e) = check_key_wire(auth_key, version) {
                    audit::log_auth_failure(peer_addr, &e.to_string());
                    warn!("Rejected client {}: {}", peer_addr, e);
                    return Err(e);
                }
                debug!(
                    "Client authorized: key_id={} wire={} peer={}",
                    auth_key.key_id,
                    wire_name(version),
                    peer_addr
                );
                Ok(auth_key.clone())
            }
            Err(e) => {
                audit::log_auth_failure(peer_addr, &e.to_string());
                warn!("Rejected unauthorized client {}: {}", peer_addr, e);
                Err(anyhow!("Client not in authorized_keys"))
            }
        }
    }

    /// Legacy v2 flow. QKD mixing is intentionally NOT performed for v2
    /// clients: v2 cannot transport the key_ID, so a mixed session could
    /// never be reproduced by an external client (the v2 interop hole,
    /// PROTOCOL-V3-QKD-KEYID.md §1). v2 is therefore PQC-only — honestly —
    /// and hybrid requires wire v3.
    async fn handshake_v2(
        &self,
        stream: &mut TcpStream,
        peer_addr: &SocketAddr,
        hello_bytes: &[u8],
    ) -> Result<Established> {
        let client_hello: ClientHello = bincode::deserialize(hello_bytes)?;
        let client_key = self.validate_and_authorize(
            HandshakeVersion::V2,
            &client_hello.kem_ek,
            &client_hello.falcon_vk,
            &client_hello.slh_dsa_vk,
            peer_addr,
        )?;
        // The 2.1 hello is not signed, so this counts every hello that names
        // the key, whoever sent it: someone else can use up a 2.1 client's
        // allowance. That is the price of bounding what a 2.1 key can be
        // made to cost the gateway.
        self.charge_handshake(&client_key, peer_addr)?;
        let client_key_id = client_key.key_id.clone();
        let handshake = ServerHandshake::new().respond(&client_hello, &self.host_key)?;
        write_framed(stream, handshake.server_hello()).await?;
        debug!(
            "v2 client {}: PQC-only session (hybrid requires wire protocol v3)",
            peer_addr
        );
        let (session, client_falcon_vk) = handshake.into_session(None)?;
        Ok(Established {
            session: LiveSession::Signed(session),
            client_falcon_vk,
            client_key_id,
        })
    }

    /// v3 flow (PROTOCOL-V3-QKD-KEYID.md §5-§6): negotiate the key mode and
    /// allocate the QKD key BEFORE building the transcript, so the key_ID and
    /// mode are signed. Failure to allocate ⇒ PqcOnly, signaled and signed —
    /// the client's local policy decides whether to accept the downgrade.
    async fn handshake_v3(
        &self,
        stream: &mut TcpStream,
        peer_addr: &SocketAddr,
        hello_bytes: &[u8],
    ) -> Result<Established> {
        let client_hello: ClientHelloV3 = bincode::deserialize(hello_bytes)?;
        if client_hello.client_sae_id.len() > MAX_SAE_ID_BYTES {
            return Err(anyhow!(
                "ClientHello.client_sae_id too long: {} bytes (max {})",
                client_hello.client_sae_id.len(),
                MAX_SAE_ID_BYTES
            ));
        }
        // An empty SAE ID means "no QKD". Any other value will become a path
        // segment of the key manager URL, so a malformed one refuses the
        // hello here. It must not reach the key manager, and it must not
        // turn into a quiet PqcOnly fallback.
        if !client_hello.client_sae_id.is_empty() {
            crate::qkd_client::validate_sae_id(&client_hello.client_sae_id)
                .map_err(|e| anyhow!("ClientHello.client_sae_id refused: {e}"))?;
        }
        let client_key = self.validate_and_authorize(
            HandshakeVersion::V3,
            &client_hello.kem_ek,
            &client_hello.falcon_vk,
            &client_hello.slh_dsa_vk,
            peer_addr,
        )?;

        // ── Admission: possession (B6) and freshness (B8) ───────────────────
        // After the allow-list, before any QKD allocation or encapsulation.
        // The allow-list proves the hello NAMES an authorized key; the
        // signature proves the sender HOLDS it and bound this kem_ek to it
        // (Verifpal F1); the signed timestamp, with the replay guard below,
        // makes a recorded hello worthless, so a copy of one cannot drain
        // QKD keys.
        if let Err(e) = check_hello_v3(
            &client_hello,
            unix_now(),
            self.config.proxy.hello_max_skew_secs,
        ) {
            audit::log_auth_failure(peer_addr, &e.to_string());
            warn!("Rejected client {}: {}", peer_addr, e);
            return Err(anyhow!("ClientHello refused: {e}"));
        }

        // ── The SAE ID belongs to this client ───────────────────────────────
        // After the signature, so the refusal is about the client that holds
        // the key, and before any key is asked of the key manager. A hello
        // with no SAE ID asks for no QKD key and needs no list.
        if !client_hello.client_sae_id.is_empty() {
            if let Err(e) = check_sae_binding(&client_key, &client_hello.client_sae_id) {
                audit::log_auth_failure(peer_addr, &e.to_string());
                warn!("Rejected client {}: {}", peer_addr, e);
                return Err(anyhow!("ClientHello refused: {e}"));
            }
        }

        // ── First sight (B8), and the client's handshake allowance ──────────
        // One step: see `first_sight`. Only a hello that passed every check
        // above is counted: it is signed, fresh and seen for the first time,
        // so nobody else can use up this client's allowance, with a copy of
        // its hello either. And only a hello that is counted is remembered,
        // so the allowance also bounds the client's share of the replay
        // guard, which all clients depend on.
        match first_sight(&client_hello, &self.replay_guard, Instant::now(), || {
            self.count_handshake(&client_key.key_id)
        }) {
            Ok(()) => {}
            Err(NotAdmitted::Hello(e)) => {
                audit::log_auth_failure(peer_addr, &e.to_string());
                warn!("Rejected client {}: {}", peer_addr, e);
                return Err(anyhow!("ClientHello refused: {e}"));
            }
            Err(NotAdmitted::OverLimit(e)) => {
                self.handshake_over_limit(&client_key.key_id, peer_addr, &e);
                return Err(e);
            }
        }
        let client_key_id = client_key.key_id.clone();

        // ── QKD negotiation (spec §5) — after authorization, before transcript
        let want_qkd = client_hello.qkd_capable && !client_hello.client_sae_id.is_empty();
        let qkd = if want_qkd {
            match self
                .qkd_client
                .get_key_for_sae(&client_hello.client_sae_id, 32)
                .await
            {
                Ok(key) => {
                    audit::log_qkd_key_used(peer_addr, key.key_id());
                    let kid = key.key_id().to_string();
                    // Consume the key: QKD material is one-time, used exactly once.
                    Some((kid, key.into_material()))
                }
                Err(e) => {
                    warn!(
                        "QKD unavailable for slave SAE {:?} ({e}); negotiating PqcOnly",
                        client_hello.client_sae_id
                    );
                    // The client asked for a QKD key and gets a session
                    // without one, which the signed ServerHello tells it.
                    // The operator is told too.
                    self.spawn_key_alarm(
                        peer_addr,
                        &client_key_id,
                        &client_hello.client_sae_id,
                        &e,
                    );
                    None
                }
            }
        } else {
            None
        };

        // The gateway's own SAE identity, announced so the client can run
        // `dec_keys(master_sae_id, [key_ID])` at its KME. Reuses the
        // `qkd.default_master_sae_id` config value as this gateway's label.
        let master_sae_id = self.config.qkd.default_master_sae_id.clone();

        let handshake = ServerHandshake::new().respond_v3(
            &client_hello,
            &self.host_key,
            qkd,
            &master_sae_id,
        )?;
        write_framed(stream, handshake.server_hello()).await?;
        info!(
            "v3 session with {}: key_mode={:?}",
            peer_addr,
            handshake.server_hello().key_mode
        );
        let (session, client_falcon_vk) = handshake.into_session()?;
        Ok(Established {
            session: LiveSession::Signed(session),
            client_falcon_vk,
            client_key_id,
        })
    }

    /// Wire 4.0 (`src/handshake4.rs`): judge the hello in the design's order,
    /// count it against the client's allowance, draw a QKD key if the client
    /// asked for one, answer, and open the session.
    ///
    /// A refusal before the hello's signature has verified is of a stranger
    /// who may have copied a client's public key: its record names no
    /// client.
    async fn handshake_v4(
        &self,
        stream: &mut TcpStream,
        peer_addr: &SocketAddr,
        hello_bytes: &[u8],
        keys: &KeyStore,
    ) -> Result<Established> {
        // The clients' file as it is in force when this hello arrives: the
        // whole hello is judged against it, whatever a reload does meanwhile.
        let authenticator = self.authenticator.now();
        // The order of the root in force at the same moment.
        let order = self.orders.now();
        let gateway = handshake4::Gateway {
            install_id: keys.install_id(),
            purpose: handshake4::Purpose::KeyDelivery,
            registry: authenticator.client_registry(),
            keys,
            max_skew_secs: self.config.proxy.hello_max_skew_secs,
            // No signed policy changes yet: the serial stays 0.
            policy_serial: 0,
            order: order.as_ref().as_ref(),
        };
        let now = unix_now();
        // The allowance is the client's, over all its keys. Only a hello
        // that passed every check is counted: it is signed, fresh and seen
        // for the first time. And the count and first sight are one step
        // (`handshake4::Gateway::admit_counted`): a hello over the allowance
        // is not remembered, so the allowance also bounds the client's share
        // of the replay guard, which all clients depend on.
        let counted_as = |key: &crate::policy::ClientKey| format!("client:{}", key.client);
        let admitted = gateway
            .admit_counted(
                hello_bytes,
                now,
                &self.replay_guard,
                Instant::now(),
                |key| {
                    let client_key_id = counted_as(key);
                    self.count_handshake(&client_key_id)
                        .map_err(|e| (client_key_id, e))
                },
            )
            .map_err(|not_admitted| match not_admitted {
                handshake4::NotAdmitted::Refused(refusal) => {
                    let who = if refusal.proves_the_client() {
                        "a registered client"
                    } else {
                        "unauthenticated"
                    };
                    let reason = format!("wire {WIRE_4_0}, {who}: {refusal}");
                    audit::log_auth_failure(peer_addr, &reason);
                    warn!("Rejected client {}: {}", peer_addr, reason);
                    anyhow!("ClientHello refused: {refusal}")
                }
                // Recorded once the guard's lock is let go.
                handshake4::NotAdmitted::OverAllowance((client_key_id, e)) => {
                    self.handshake_over_limit(&client_key_id, peer_addr, &e);
                    e
                }
            })?;
        let client = admitted.client();
        let client_key_id = counted_as(client);

        // The SAE ID becomes a path segment of the key manager's URL: one
        // that is not a plain label refuses the hello, as in 3.2.
        let sae = admitted.sae_for_qkd().map(str::to_owned);
        if let Some(sae) = &sae {
            crate::qkd_client::validate_sae_id(sae)
                .map_err(|e| anyhow!("ClientHello.client_sae_id refused: {e}"))?;
        }
        let qkd = match &sae {
            Some(sae) => match self.qkd_client.get_key_for_sae(sae, 32).await {
                Ok(key) => {
                    audit::log_qkd_key_used(peer_addr, key.key_id());
                    let key_id = key.key_id().to_string();
                    Some((key_id, key.into_material()))
                }
                Err(e) => {
                    warn!("QKD unavailable for slave SAE {sae:?} ({e}); negotiating PqcOnly");
                    self.spawn_key_alarm(peer_addr, &client_key_id, sae, &e);
                    None
                }
            },
            None => None,
        };
        let master_sae_id = self.config.qkd.default_master_sae_id.clone();
        let answer = admitted.respond(
            &gateway,
            now,
            qkd.as_ref().map(|(key_id, material)| QkdKey {
                key_id,
                key: material.as_slice(),
            }),
            &master_sae_id,
        )?;
        write_frame(stream, &answer.server_hello).await?;
        info!(
            "wire {WIRE_4_0} session with {} ({}): suite {}, key_mode={:?}",
            peer_addr,
            client_key_id,
            answer.suite.name(),
            answer.key_mode
        );
        audit::log_session(
            peer_addr,
            &client.client,
            WIRE_4_0,
            answer.suite.name(),
            match answer.key_mode {
                KeyMode::Hybrid => "Hybrid",
                KeyMode::PqcOnly => "PqcOnly",
            },
            (hello_bytes.len(), answer.server_hello.len()),
        );
        Ok(Established {
            session: LiveSession::V4(answer.session()),
            client_falcon_vk: Vec::new(),
            client_key_id,
        })
    }

    async fn handle_session(
        &self,
        mut stream: TcpStream,
        mut session: LiveSession,
        peer_addr: SocketAddr,
        client_key_id: &str,
    ) -> Result<()> {
        loop {
            let mut len_buf = [0u8; 4];
            match stream.read_exact(&mut len_buf).await {
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => {
                    debug!("Client disconnected");
                    break;
                }
                Err(e) => return Err(e.into()),
            }
            let len = u32::from_be_bytes(len_buf) as usize;
            let minimum = match &session {
                LiveSession::Signed(_) => MIN_SESSION_FRAME_BYTES,
                LiveSession::V4(_) => FRAME_OVERHEAD,
            };
            if len < minimum {
                return Err(anyhow!(
                    "Request too small: {len} bytes (minimum {minimum})"
                ));
            }
            if len > MAX_REQUEST_BYTES {
                return Err(anyhow!("Request too large: {len} bytes"));
            }
            let mut encrypted = vec![0u8; len];
            stream.read_exact(&mut encrypted).await?;

            // Opens under the client-to-server key and only at the next
            // expected counter: a replayed, reordered or reflected frame ends
            // the connection here, before any key is requested.
            // In 2.1 and 3.2 the client's signature inside the frame is
            // checked too; a 4.0 frame carries none.
            let request_bytes = match &mut session {
                LiveSession::Signed(session) => session.decrypt_and_verify(&encrypted)?,
                LiveSession::V4(session) => session.open(&encrypted)?,
            };
            let request: KeyRequest = bincode::deserialize(&request_bytes)?;
            check_request_labels(&request)?;

            // The client's allowance of key requests, over all its sessions.
            // Counted once the request has opened and its signature has
            // verified, and before the key manager is asked. A request over
            // the limit ends the session: the protocol has no way to say
            // "later".
            charge(
                &self.limits.key_requests,
                client_key_id,
                "key requests",
                "proxy.client_key_requests_per_minute",
            )
            .inspect_err(|e| {
                audit::log_rate_limited(
                    &peer_addr,
                    client_key_id,
                    "key requests",
                    self.config.proxy.client_key_requests_per_minute as usize,
                );
                warn!("Ending the session with {}: {}", peer_addr, e);
            })?;
            audit::log_key_request(&peer_addr, &request.key_id, request.size);

            let response = self
                .process_key_request(request, &peer_addr, client_key_id)
                .await?;
            let response_bytes = bincode::serialize(&response)?;
            let (delivered_id, delivered_len) = (response.key_id.clone(), response.key_data.len());
            let encrypted_response = match &mut session {
                LiveSession::Signed(session) => {
                    session.sign_and_encrypt(&response_bytes, self.host_key.falcon_signing_key())?
                }
                LiveSession::V4(session) => session.seal(&response_bytes)?,
            };

            write_frame(&mut stream, &encrypted_response).await?;
            audit::log_key_delivered(
                &peer_addr,
                &delivered_id,
                delivered_len,
                encrypted_response.len(),
            );
        }
        Ok(())
    }

    async fn process_key_request(
        &self,
        request: KeyRequest,
        peer_addr: &SocketAddr,
        client_key_id: &str,
    ) -> Result<KeyResponse> {
        if request.size > self.config.qkd.max_key_size {
            return Err(anyhow!("Requested key size exceeds maximum"));
        }
        let qkd_key = self
            .qkd_client
            .get_key(request.size)
            .await
            .inspect_err(|e| {
                // No key under the default SAE, which every client's key
                // requests draw from: the session ends, and the operator is
                // told.
                self.spawn_key_alarm(
                    peer_addr,
                    client_key_id,
                    &self.config.qkd.default_slave_sae_id,
                    e,
                );
            })?;
        let key_id = qkd_key.key_id().to_string();
        Ok(KeyResponse {
            key_id,
            key_data: qkd_key.into_material().to_vec(),
            metadata: key_metadata(&self.config.qkd, chrono::Utc::now().timestamp()),
        })
    }
}

/// Read one length-prefixed frame as raw bytes (caller picks the struct
/// shape — needed for the v2/v3 version peek).
async fn read_frame_bytes(stream: &mut TcpStream, max: usize) -> Result<Vec<u8>> {
    let mut len_buf = [0u8; 4];
    stream.read_exact(&mut len_buf).await?;
    let len = u32::from_be_bytes(len_buf) as usize;
    if len > max {
        return Err(anyhow!("Frame too large: {len} > {max}"));
    }
    let mut buf = vec![0u8; len];
    stream.read_exact(&mut buf).await?;
    Ok(buf)
}

#[allow(dead_code)]
async fn read_framed<T: for<'de> Deserialize<'de>>(
    stream: &mut TcpStream,
    max: usize,
) -> Result<T> {
    let buf = read_frame_bytes(stream, max).await?;
    Ok(bincode::deserialize(&buf)?)
}

async fn write_framed<T: Serialize>(stream: &mut TcpStream, msg: &T) -> Result<()> {
    write_frame(stream, &bincode::serialize(msg)?).await
}

/// Write one frame (`be32(len) ‖ payload`) in a single write. Written as two,
/// the payload of a small frame waited for the ACK of the length prefix, which
/// the client's delayed-ACK timer holds: about 40 ms per key request on Linux.
async fn write_frame(stream: &mut TcpStream, payload: &[u8]) -> Result<()> {
    let mut frame = Vec::with_capacity(4 + payload.len());
    frame.extend_from_slice(&(payload.len() as u32).to_be_bytes());
    frame.extend_from_slice(payload);
    stream.write_all(&frame).await?;
    stream.flush().await?;
    Ok(())
}

/// Disable Nagle's algorithm on a gateway connection, as the relay does
/// (`relay.rs::configure_socket`): every message is a small frame, and Nagle
/// can hold one back until the client acknowledges the previous segment. Best
/// effort: a socket that refuses still works, so a failure is only logged.
fn disable_nagle(stream: &TcpStream, peer: &SocketAddr) {
    if let Err(e) = stream.set_nodelay(true) {
        warn!("could not disable Nagle on the connection from {peer}: {e}");
    }
}

fn enable_keepalive(stream: &TcpStream, peer: &SocketAddr) {
    let keepalive = TcpKeepalive::new()
        .with_time(KEEPALIVE_IDLE)
        .with_interval(KEEPALIVE_INTERVAL)
        .with_retries(KEEPALIVE_RETRIES);
    if let Err(e) = SockRef::from(stream).set_tcp_keepalive(&keepalive) {
        warn!("could not enable TCP keepalive on the connection from {peer}: {e}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::crypto::EphemeralKemKey;

    #[test]
    fn places_are_bounded_in_all_and_for_each_source_and_are_given_back() {
        let connections = Arc::new(Mutex::new(Connections::default()));
        let a: IpAddr = "192.0.2.1".parse().unwrap();
        let b: IpAddr = "192.0.2.2".parse().unwrap();
        let take = |ip, max| Connections::take(&connections, ip, max);

        // In all.
        let first = take(a, 2).unwrap();
        let second = take(b, 2).unwrap();
        assert_eq!(take(b, 2).err(), Some(NoPlace::Full));
        drop(first);
        let third = take(b, 2).unwrap();
        drop((second, third));
        assert!(connections.lock().unwrap().per_source.is_empty());

        // For one source: the same address as IPv4 and as IPv4-mapped IPv6,
        // and one IPv6 /64, each count as one.
        let mapped: IpAddr = "::ffff:192.0.2.1".parse().unwrap();
        let mut held: Vec<Place> = (0..MAX_CONNECTIONS_PER_SOURCE / 2)
            .flat_map(|_| [take(a, 1000).unwrap(), take(mapped, 1000).unwrap()])
            .collect();
        assert_eq!(take(a, 1000).err(), Some(NoPlace::SourceFull));
        assert_eq!(take(mapped, 1000).err(), Some(NoPlace::SourceFull));
        held.push(take(b, 1000).unwrap());
        let v6 = |host: u16| -> IpAddr { format!("2001:db8:0:1::{host:x}").parse().unwrap() };
        held.extend((0..MAX_CONNECTIONS_PER_SOURCE).map(|i| take(v6(i as u16 + 1), 1000).unwrap()));
        assert_eq!(take(v6(0x999), 1000).err(), Some(NoPlace::SourceFull));
        held.push(take("2001:db8:0:2::1".parse().unwrap(), 1000).unwrap());
        // A refused source leaves nothing behind.
        assert_eq!(connections.lock().unwrap().per_source.len(), 4);
        drop(held);
        let c = connections.lock().unwrap();
        assert_eq!((c.live, c.per_source.len()), (0, 0));
    }

    async fn loopback_pair() -> (TcpStream, TcpStream) {
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let accept = tokio::spawn(async move { listener.accept().await.unwrap().0 });
        let client = TcpStream::connect(addr).await.unwrap();
        (accept.await.unwrap(), client)
    }

    #[tokio::test]
    async fn gateway_connections_disable_nagle() {
        // With Nagle on, each key request took about 44 ms on Linux (the
        // two-board kit, 2026-10-29) against about 2 ms on macOS.
        let (server, _client) = loopback_pair().await;
        disable_nagle(&server, &server.peer_addr().unwrap());
        assert!(server.nodelay().unwrap(), "Nagle must be off");
    }

    #[tokio::test]
    async fn a_frame_is_its_length_then_its_payload() {
        let (mut server, mut client) = loopback_pair().await;
        write_frame(&mut server, b"payload").await.unwrap();
        let mut got = [0u8; 11];
        client.read_exact(&mut got).await.unwrap();
        assert_eq!(&got[..4], &7u32.to_be_bytes());
        assert_eq!(&got[4..], b"payload");
    }

    /// End-to-end check of the type-state server handshake (previously the
    /// handshake path had no unit coverage). Drives the state machine the way
    /// `perform_handshake` does, then verifies a client can (a) verify the
    /// server's transcript signature and (b) derive the *same* session key and
    /// decrypt server traffic — proving key agreement.
    #[test]
    fn server_handshake_binds_transcript_and_agrees_on_session_key() {
        let host_key = PqKeyExchange::new().unwrap();

        // Client materials.
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_ek = client_kem.ek_bytes.clone();
        let client_random = random_bytes::<32>();
        let client_id = PqKeyExchange::new().unwrap();
        let hello = ClientHello {
            version: PROTOCOL_VERSION.to_string(),
            client_random,
            kem_ek: client_ek.clone(),
            falcon_vk: client_id.falcon_pk_bytes().to_vec(),
            slh_dsa_vk: client_id.slh_dsa_pk_bytes().to_vec(),
            requested_key_size: 32,
        };

        // Server side: AwaitingHello -> HelloAccepted -> Established session.
        let handshake = ServerHandshake::new().respond(&hello, &host_key).unwrap();
        let server_hello = handshake.server_hello().clone();
        let (mut server_session, returned_vk) = handshake.into_session(None).unwrap();
        assert_eq!(returned_vk, hello.falcon_vk);

        // The server's transcript signature must verify under its Falcon vk.
        let transcript = transcript_hash(
            &client_random,
            &server_hello.server_random,
            &client_ek,
            &server_hello.falcon_vk,
            &server_hello.kem_ciphertext,
        );
        assert!(
            PqKeyExchange::verify_falcon(
                &transcript,
                &server_hello.transcript_sig,
                &server_hello.falcon_vk
            )
            .unwrap(),
            "server transcript signature must verify"
        );

        // Client re-derives the session key (single-use ephemeral key) and
        // exchanges a request and a response with the server, which proves
        // both sides agree on both direction keys.
        let client_ss = client_kem
            .decapsulate(&server_hello.kem_ciphertext)
            .unwrap();
        let client_session_key = derive_session_key(&client_ss, &transcript);
        let mut client_session = PqSession::new(
            &client_session_key,
            HandshakeVersion::V2,
            Role::Client,
            random_bytes::<32>(),
            server_hello.falcon_vk,
        )
        .unwrap();
        request_response(
            &mut client_session,
            &mut server_session,
            b"quantum-safe hello",
        );
    }

    /// One request from the client end and one response from the server end,
    /// each opened by the other: the session loop of `handle_session`, without
    /// the socket.
    fn request_response(client: &mut PqSession, server: &mut PqSession, msg: &[u8]) {
        let (ct, nonce) = client.encrypt(msg).unwrap();
        assert_eq!(server.decrypt(&ct, &nonce).unwrap(), msg);
        let (ct, nonce) = server.encrypt(msg).unwrap();
        assert_eq!(client.decrypt(&ct, &nonce).unwrap(), msg);
    }

    /// Exact version match. The two current versions select their handshake;
    /// every older one is refused, including the ones whose prefix the server
    /// used to accept.
    #[test]
    fn only_wire_2_1_and_3_2_are_accepted() {
        assert_eq!(handshake_for_version("2.1").unwrap(), HandshakeVersion::V2);
        assert_eq!(handshake_for_version("3.2").unwrap(), HandshakeVersion::V3);
        for old in [
            "2.0", "3.0", "3.1", "2.", "3.", "3.2.0", "4.0", "relay-4", "relay-5", "relay-6",
            "relay-7", "",
        ] {
            let err = handshake_for_version(old).unwrap_err();
            assert!(
                err.to_string().contains("Unsupported protocol version"),
                "{old:?} must be refused, got: {err}"
            );
        }
        assert_eq!(PROTOCOL_VERSION, "2.1");
        assert_eq!(PROTOCOL_VERSION_V3, "3.2");
    }

    // ── which of the two a gateway accepts (`proxy.versions`, `wire=`) ───────

    fn proxy_config(versions: &[&str]) -> ProxyConfig {
        let mut proxy = Config::default().proxy;
        proxy.versions = versions.iter().map(|v| v.to_string()).collect();
        proxy
    }

    fn authorized_key(wire: HandshakeVersion) -> AuthorizedKey {
        AuthorizedKey {
            key_id: "key-0".to_string(),
            falcon_public_key: vec![1u8; FALCON_512_VK_LEN],
            sphincs_public_key: vec![2u8; SLH_DSA_SHAKE128F_VK_LEN],
            permissions: vec!["read".to_string()],
            comment: String::new(),
            wire,
            sae_ids: Vec::new(),
        }
    }

    /// With the default setting a 2.1 hello is refused on its version alone,
    /// and a 3.2 hello passes. The refusal says what to change.
    #[test]
    fn wire_2_1_is_refused_unless_the_gateway_lists_it() {
        let default = Config::default().proxy;
        check_wire_enabled(&default, HandshakeVersion::V3).expect("3.2 is on by default");
        let err =
            check_wire_enabled(&default, HandshakeVersion::V2).expect_err("2.1 is off by default");
        let text = err.to_string();
        assert!(text.contains("wire 2.1 is switched off"), "got: {text}");
        assert!(text.contains("proxy.versions"), "got: {text}");
        assert!(text.contains("wire=2.1"), "got: {text}");

        let both = proxy_config(&["3.2", "2.1"]);
        check_wire_enabled(&both, HandshakeVersion::V3).unwrap();
        check_wire_enabled(&both, HandshakeVersion::V2).unwrap();

        let legacy_only = proxy_config(&["2.1"]);
        check_wire_enabled(&legacy_only, HandshakeVersion::V2).unwrap();
        let err = check_wire_enabled(&legacy_only, HandshakeVersion::V3).unwrap_err();
        assert!(
            err.to_string().contains("wire 3.2 is switched off"),
            "{err}"
        );

        // A list set by hand to nothing, or to a version the gateway does not
        // speak, switches everything off. It never switches something on.
        for versions in [&[][..], &["3.1"][..], &["2.0", "4.0"][..]] {
            let odd = proxy_config(versions);
            assert!(check_wire_enabled(&odd, HandshakeVersion::V2).is_err());
            assert!(check_wire_enabled(&odd, HandshakeVersion::V3).is_err());
        }
    }

    /// A key speaks one wire version. A 3.2 key named in a 2.1 hello is
    /// refused, and so is a 2.1 key in a 3.2 hello.
    #[test]
    fn a_key_is_refused_on_the_wire_version_it_is_not_registered_for() {
        let modern = authorized_key(HandshakeVersion::V3);
        check_key_wire(&modern, HandshakeVersion::V3).unwrap();
        let err = check_key_wire(&modern, HandshakeVersion::V2).unwrap_err();
        assert!(
            err.to_string()
                .contains("registered for wire 3.2 and was presented in a wire 2.1 hello"),
            "got: {err}"
        );

        let legacy = authorized_key(HandshakeVersion::V2);
        check_key_wire(&legacy, HandshakeVersion::V2).unwrap();
        let err = check_key_wire(&legacy, HandshakeVersion::V3).unwrap_err();
        assert!(
            err.to_string()
                .contains("registered for wire 2.1 and was presented in a wire 3.2 hello"),
            "got: {err}"
        );
    }

    /// A key may name an SAE ID of its own line and no other. The refusal
    /// says which case it is, and what to add when the line lists none.
    #[test]
    fn a_key_may_name_only_the_sae_ids_of_its_own_line() {
        let mut key = authorized_key(HandshakeVersion::V3);
        let err = check_sae_binding(&key, "sae-a").unwrap_err().to_string();
        assert!(err.contains("lists no SAE"), "got: {err}");
        assert!(err.contains("sae=sae-a"), "got: {err}");

        key.sae_ids = vec!["sae-a".to_string(), "sae-b".to_string()];
        check_sae_binding(&key, "sae-a").unwrap();
        check_sae_binding(&key, "sae-b").unwrap();
        for other in ["sae-c", "sae-a2", "sae", "SAE-A", ""] {
            let err = check_sae_binding(&key, other).unwrap_err().to_string();
            assert!(err.contains("not among the SAE IDs"), "{other:?}: {err}");
            assert!(err.contains("sae-a, sae-b"), "{other:?}: {err}");
        }
    }

    /// Only a key manager that answers and counts zero keys says "drained".
    #[test]
    fn a_failed_allocation_is_a_drained_sae_only_when_the_key_manager_says_so() {
        fn status(stored_key_count: u32) -> Status {
            Status {
                source_KME_ID: "kme-a".to_string(),
                target_KME_ID: "kme-b".to_string(),
                master_SAE_ID: "sae-a".to_string(),
                slave_SAE_ID: "sae-b".to_string(),
                key_size: 256,
                stored_key_count,
                max_key_count: 1000,
                max_key_per_request: 1,
                max_key_size: 256,
                min_key_size: 256,
                max_SAE_ID_count: 0,
                status_extension: None,
            }
        }
        assert_eq!(KeyAlarm::from_status(&Ok(status(0))), KeyAlarm::SaeDrained);
        assert_eq!(
            KeyAlarm::from_status(&Ok(status(1))),
            KeyAlarm::KeyUnavailable
        );
        assert_eq!(
            KeyAlarm::from_status(&Ok(status(1000))),
            KeyAlarm::KeyUnavailable
        );
        assert_eq!(
            KeyAlarm::from_status(&Err(anyhow!("connection refused"))),
            KeyAlarm::KeyUnavailable
        );
        assert_eq!(KeyAlarm::SaeDrained.kind(), "sae_drained");
        assert_eq!(KeyAlarm::KeyUnavailable.kind(), "qkd_key_unavailable");
    }

    /// The two limiters take their limits from the configuration, count each
    /// client apart, and do not share a count with each other.
    #[test]
    fn the_client_limits_come_from_the_configuration() {
        let mut proxy = Config::default().proxy;
        proxy.client_handshakes_per_minute = 7;
        proxy.client_key_requests_per_minute = 11;
        let limits = ClientLimits::new(&proxy);
        assert_eq!(limits.handshakes.lock().unwrap().limit(), 7);
        assert_eq!(limits.key_requests.lock().unwrap().limit(), 11);

        let setting = "proxy.client_handshakes_per_minute";
        for _ in 0..7 {
            charge(&limits.handshakes, "key-0", "handshakes", setting).unwrap();
        }
        let err = charge(&limits.handshakes, "key-0", "handshakes", setting)
            .unwrap_err()
            .to_string();
        assert_eq!(
            err,
            "client key key-0 is over its limit of 7 handshakes per minute \
             (proxy.client_handshakes_per_minute)"
        );
        charge(&limits.handshakes, "key-1", "handshakes", setting)
            .expect("another client has its own count");
        charge(&limits.key_requests, "key-0", "key requests", "s")
            .expect("key requests are counted apart from handshakes");
    }

    /// The version strings of the setting, of the `wire=` option and of the
    /// hello are the same strings.
    #[test]
    fn the_setting_and_the_hello_name_versions_the_same_way() {
        assert_eq!(wire_name(HandshakeVersion::V2), WIRE_2_1);
        assert_eq!(wire_name(HandshakeVersion::V3), WIRE_3_2);
        for version in [HandshakeVersion::V2, HandshakeVersion::V3] {
            assert_eq!(handshake_for_version(wire_name(version)).unwrap(), version);
        }
    }

    // ── v3 (PROTOCOL-V3-QKD-KEYID.md) ────────────────────────────────────────

    fn v3_hello(client_kem: &EphemeralKemKey, client_id: &PqKeyExchange) -> ClientHelloV3 {
        let mut hello = ClientHelloV3 {
            version: PROTOCOL_VERSION_V3.to_string(),
            client_random: random_bytes::<32>(),
            kem_ek: client_kem.ek_bytes.clone(),
            falcon_vk: client_id.falcon_pk_bytes().to_vec(),
            slh_dsa_vk: client_id.slh_dsa_pk_bytes().to_vec(),
            requested_key_size: 32,
            client_sae_id: "sae-102".to_string(),
            qkd_capable: true,
            timestamp: unix_now(),
            hello_sig: Vec::new(),
        };
        hello.sign(client_id).expect("sign hello");
        hello
    }

    /// Each gateway signature goes through `crate::signing::sign` under the
    /// site that names it on a fault.
    #[test]
    fn each_gateway_signature_names_its_site_at_the_chokepoint() {
        use crate::signing::sites;
        let host_key = PqKeyExchange::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();

        let client_kem = EphemeralKemKey::new().unwrap();
        let hello = ClientHello {
            version: PROTOCOL_VERSION.to_string(),
            client_random: random_bytes::<32>(),
            kem_ek: client_kem.ek_bytes.clone(),
            falcon_vk: client_id.falcon_pk_bytes().to_vec(),
            slh_dsa_vk: client_id.slh_dsa_pk_bytes().to_vec(),
            requested_key_size: 32,
        };
        let (_, s) = sites::during(|| ServerHandshake::new().respond(&hello, &host_key).unwrap());
        assert_eq!(s, vec![SignSite::GatewayV2Transcript]);

        let client_kem = EphemeralKemKey::new().unwrap();
        let (hello_v3, s) = sites::during(|| v3_hello(&client_kem, &client_id));
        assert_eq!(s, vec![SignSite::GatewayClientHello]);
        let (_, s) = sites::during(|| {
            ServerHandshake::new()
                .respond_v3(&hello_v3, &host_key, None, "master-sae")
                .unwrap()
        });
        assert_eq!(s, vec![SignSite::GatewayV3Transcript]);
    }

    /// A small guard, built the way `ProxyServer::new` builds it, for the
    /// 120 s default skew.
    fn guard(max_entries: usize) -> Mutex<ReplayGuard> {
        guard_for_skew(120, max_entries)
    }

    /// A guard built the way `ProxyServer::new` builds it for `skew`.
    fn guard_for_skew(skew: u64, max_entries: usize) -> Mutex<ReplayGuard> {
        Mutex::new(ReplayGuard::for_skew(skew, max_entries))
    }

    /// Client-side v3 transcript reconstruction from wire data — what a real
    /// external client computes from its own hello + the ServerHelloV3.
    fn client_transcript_v3(hello: &ClientHelloV3, sh: &ServerHelloV3) -> [u8; 32] {
        transcript_hash_v3(
            &hello.client_random,
            &sh.server_random,
            &hello.kem_ek,
            &sh.falcon_vk,
            &sh.kem_ciphertext,
            sh.key_mode.wire_byte(),
            sh.qkd_key_id.as_deref().unwrap_or("").as_bytes(),
            sh.master_sae_id.as_bytes(),
            sh.qkd_key_len,
        )
    }

    /// THE v3 fix, end to end: in Hybrid mode an external client — holding
    /// only wire data plus the QKD bytes its own KME returns for the signed
    /// key_ID — derives the SAME session key as the server. (This is exactly
    /// what v2 could not do: its mixed sessions were server-only secrets.)
    #[test]
    fn v3_hybrid_handshake_interoperates_end_to_end() {
        let host_key = PqKeyExchange::new().unwrap();
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let hello = v3_hello(&client_kem, &client_id);

        // The QKD key the server's KME allocated for slave SAE "sae-102";
        // the client's KME will return the same bytes for this key_ID.
        let qkd_bytes = vec![0x5Au8; 32];
        let kid = "1e4d1e4d-aaaa-bbbb-cccc-0123456789ab".to_string();

        let handshake = ServerHandshake::new()
            .respond_v3(
                &hello,
                &host_key,
                Some((kid.clone(), Zeroizing::new(qkd_bytes.clone()))),
                "sae-101",
            )
            .unwrap();
        let sh = handshake.server_hello().clone();
        assert_eq!(sh.key_mode, KeyMode::Hybrid);
        assert_eq!(sh.qkd_key_id.as_deref(), Some(kid.as_str()));
        assert_eq!(sh.qkd_key_len, 32);
        let (mut server_session, _) = handshake.into_session().unwrap();

        // Client side: verify the signed transcript, then reproduce the key.
        let transcript = client_transcript_v3(&hello, &sh);
        assert!(
            PqKeyExchange::verify_falcon(&transcript, &sh.transcript_sig, &sh.falcon_vk).unwrap(),
            "v3 transcript signature must verify"
        );
        let client_ss = client_kem.decapsulate(&sh.kem_ciphertext).unwrap();
        let client_key = derive_v3_session_key(&client_ss, Some(&qkd_bytes), &transcript);
        let mut client_session = PqSession::new(
            &client_key,
            HandshakeVersion::V3,
            Role::Client,
            random_bytes::<32>(),
            sh.falcon_vk.clone(),
        )
        .unwrap();
        request_response(
            &mut client_session,
            &mut server_session,
            b"hybrid interop at last",
        );
    }

    /// PqcOnly negotiation: no QKD → key_mode signed as PqcOnly, sessions agree.
    #[test]
    fn v3_pqconly_handshake_interoperates() {
        let host_key = PqKeyExchange::new().unwrap();
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let hello = v3_hello(&client_kem, &client_id);

        let handshake = ServerHandshake::new()
            .respond_v3(&hello, &host_key, None, "sae-101")
            .unwrap();
        let sh = handshake.server_hello().clone();
        assert_eq!(sh.key_mode, KeyMode::PqcOnly);
        assert!(sh.qkd_key_id.is_none());
        assert_eq!(sh.qkd_key_len, 0);
        let (mut server_session, _) = handshake.into_session().unwrap();

        let transcript = client_transcript_v3(&hello, &sh);
        assert!(
            PqKeyExchange::verify_falcon(&transcript, &sh.transcript_sig, &sh.falcon_vk).unwrap()
        );
        let client_ss = client_kem.decapsulate(&sh.kem_ciphertext).unwrap();
        let client_key = derive_v3_session_key(&client_ss, None, &transcript);
        let mut client_session = PqSession::new(
            &client_key,
            HandshakeVersion::V3,
            Role::Client,
            random_bytes::<32>(),
            sh.falcon_vk.clone(),
        )
        .unwrap();
        request_response(&mut client_session, &mut server_session, b"pqc-only ok");
    }

    /// Downgrade attack: a MITM flips Hybrid→PqcOnly in flight. The client's
    /// recomputed transcript no longer matches ⇒ signature verification FAILS.
    #[test]
    fn v3_downgrade_tampering_breaks_signature() {
        let host_key = PqKeyExchange::new().unwrap();
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let hello = v3_hello(&client_kem, &client_id);

        let handshake = ServerHandshake::new()
            .respond_v3(
                &hello,
                &host_key,
                Some(("uuid-x".to_string(), Zeroizing::new(vec![0x5A; 32]))),
                "sae-101",
            )
            .unwrap();
        let mut sh = handshake.server_hello().clone();

        // MITM strips the QKD parameters to force PQC-only.
        sh.key_mode = KeyMode::PqcOnly;
        sh.qkd_key_id = None;
        sh.qkd_key_len = 0;

        let tampered_transcript = client_transcript_v3(&hello, &sh);
        assert!(
            !PqKeyExchange::verify_falcon(&tampered_transcript, &sh.transcript_sig, &sh.falcon_vk)
                .unwrap(),
            "downgrade tampering MUST break the transcript signature"
        );
    }

    /// Key-ID substitution: a MITM swaps in a key_ID it can fetch ⇒ FAILS.
    #[test]
    fn v3_key_id_substitution_breaks_signature() {
        let host_key = PqKeyExchange::new().unwrap();
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let hello = v3_hello(&client_kem, &client_id);

        let handshake = ServerHandshake::new()
            .respond_v3(
                &hello,
                &host_key,
                Some(("uuid-legit".to_string(), Zeroizing::new(vec![0x5A; 32]))),
                "sae-101",
            )
            .unwrap();
        let mut sh = handshake.server_hello().clone();
        sh.qkd_key_id = Some("uuid-attacker".to_string());

        let tampered_transcript = client_transcript_v3(&hello, &sh);
        assert!(
            !PqKeyExchange::verify_falcon(&tampered_transcript, &sh.transcript_sig, &sh.falcon_vk)
                .unwrap(),
            "key_ID substitution MUST break the transcript signature"
        );
    }

    // ── client proof of possession (Verifpal F1 / backlog B6) ───────────────

    /// The F1 attack, end to end: an on-path attacker takes an honest client's
    /// hello and swaps in its own KEM key, hoping the server encapsulates to
    /// it. Before hello_sig the server did exactly that
    /// (formal/verifpal-output-leak-qkd.txt); now it refuses before
    /// encapsulating (formal/verifpal-output-clientauth-leak-qkd.txt).
    #[test]
    fn v3_substituted_kem_ek_is_refused_before_encapsulation() {
        let host_key = PqKeyExchange::new().unwrap();
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let mut hello = v3_hello(&client_kem, &client_id);
        assert!(
            hello.verify_hello_sig().unwrap(),
            "an honest hello verifies"
        );

        let attacker_kem = EphemeralKemKey::new().unwrap();
        hello.kem_ek = attacker_kem.ek_bytes.clone();
        assert!(
            !hello.verify_hello_sig().unwrap(),
            "a substituted kem_ek must break hello_sig"
        );
        assert!(
            ServerHandshake::new()
                .respond_v3(&hello, &host_key, None, "sae-101")
                .is_err(),
            "the server must not encapsulate to a KEM key the client did not sign"
        );
    }

    #[test]
    fn v3_unsigned_hello_is_refused() {
        let host_key = PqKeyExchange::new().unwrap();
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let mut hello = v3_hello(&client_kem, &client_id);
        hello.hello_sig.clear();
        assert!(!hello.verify_hello_sig().unwrap());
        assert!(ServerHandshake::new()
            .respond_v3(&hello, &host_key, None, "sae-101")
            .is_err());
    }

    /// An attacker who knows an authorized client's PUBLIC keys but holds a
    /// different private key: the hello names the authorized vk, the
    /// signature is by the attacker's key. This is exactly what passes the
    /// allow-list and must fail here.
    #[test]
    fn v3_hello_signed_by_another_identity_is_refused() {
        let host_key = PqKeyExchange::new().unwrap();
        let client_kem = EphemeralKemKey::new().unwrap();
        let victim = PqKeyExchange::new().unwrap();
        let attacker = PqKeyExchange::new().unwrap();
        let mut hello = v3_hello(&client_kem, &victim);
        hello.hello_sig = attacker.sign_transcript(&hello.digest()).unwrap();
        assert!(!hello.verify_hello_sig().unwrap());
        assert!(ServerHandshake::new()
            .respond_v3(&hello, &host_key, None, "sae-101")
            .is_err());
        // The client-side helper also refuses to sign for a vk it does not hold.
        assert!(hello.sign(&attacker).is_err());
    }

    /// Every hello field is under the signature, so none can be altered in
    /// flight (the KEM key is the one that matters for F1; the SAE-ID and
    /// capability flag are what a downgrade-minded attacker would touch).
    #[test]
    fn v3_hello_signature_covers_every_field() {
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let honest = v3_hello(&client_kem, &client_id);
        assert!(honest.verify_hello_sig().unwrap());

        type Mutation = (&'static str, Box<dyn Fn(&mut ClientHelloV3)>);
        let mutations: Vec<Mutation> = vec![
            ("client_random", Box::new(|h| h.client_random[0] ^= 1)),
            ("timestamp", Box::new(|h| h.timestamp += 1)),
            ("kem_ek", Box::new(|h| h.kem_ek[0] ^= 1)),
            ("slh_dsa_vk", Box::new(|h| h.slh_dsa_vk[0] ^= 1)),
            (
                "requested_key_size",
                Box::new(|h| h.requested_key_size += 1),
            ),
            ("client_sae_id", Box::new(|h| h.client_sae_id.push('x'))),
            ("qkd_capable", Box::new(|h| h.qkd_capable = !h.qkd_capable)),
        ];
        for (field, mutate) in mutations {
            let mut h = honest.clone();
            mutate(&mut h);
            assert!(
                !h.verify_hello_sig().unwrap(),
                "{field} must be covered by hello_sig"
            );
        }
    }

    // ── freshness and replay (backlog B8) ────────────────────────────────────

    /// The replay Verifpal reported: the same honest hello presented twice.
    /// First sight is admitted, the second is refused inside the window, and
    /// once the window has passed the timestamp check refuses it even though
    /// the guard has forgotten it.
    #[test]
    fn v3_replayed_hello_is_refused_inside_and_beyond_the_window() {
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let hello = v3_hello(&client_kem, &client_id);
        let g = guard(16);
        let t0 = Instant::now();

        admit_hello_v3(&hello, hello.timestamp, 120, &g, t0).expect("first sight is admitted");
        let err = admit_hello_v3(&hello, hello.timestamp, 120, &g, t0).unwrap_err();
        assert!(err.to_string().contains("replayed"), "got: {err}");
        let err = admit_hello_v3(
            &hello,
            hello.timestamp + 60,
            120,
            &g,
            t0 + Duration::from_secs(60),
        )
        .unwrap_err();
        assert!(
            err.to_string().contains("replayed"),
            "still inside the window: {err}"
        );

        // Beyond the window the guard has forgotten it; the timestamp check
        // is what keeps the recording worthless.
        let err = admit_hello_v3(
            &hello,
            hello.timestamp + 121,
            120,
            &g,
            t0 + Duration::from_secs(300),
        )
        .unwrap_err();
        assert!(err.to_string().contains("timestamp"), "got: {err}");
    }

    /// The timestamp is compared in whole seconds, so a hello stamped `t` is
    /// acceptable while the server's clock reads `t - skew ..= t + skew`: an
    /// interval of `2 * skew + 1` seconds of real time, not `2 * skew`. A
    /// hello first seen at the very start of that interval (dated `skew`
    /// seconds ahead of the server) is still acceptable `2 * skew` seconds
    /// later, and must still be remembered then.
    #[test]
    fn v3_hello_first_seen_at_the_early_edge_is_still_refused_at_the_late_edge() {
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let hello = v3_hello(&client_kem, &client_id);
        let skew = 120u64;
        let g = guard_for_skew(skew, 16);
        let t0 = Instant::now();

        // Server clock reads t - skew: the hello is dated `skew` seconds ahead.
        admit_hello_v3(&hello, hello.timestamp - skew, skew, &g, t0)
            .expect("first sight, at the early edge, is admitted");

        // 2 * skew seconds later the server clock reads t + skew, the last
        // second in which the timestamp check accepts this hello.
        let later = t0 + Duration::from_secs(2 * skew);
        let err = admit_hello_v3(&hello, hello.timestamp + skew, skew, &g, later)
            .expect_err("a second sight inside the acceptance interval must be refused");
        assert!(err.to_string().contains("replayed"), "got: {err}");

        // And at any later instant of that last second.
        let later = t0 + Duration::from_secs(2 * skew) + Duration::from_millis(999);
        let err = admit_hello_v3(&hello, hello.timestamp + skew, skew, &g, later)
            .expect_err("still inside the acceptance interval");
        assert!(err.to_string().contains("replayed"), "got: {err}");
    }

    #[test]
    fn v3_stale_or_future_dated_hello_is_refused_before_the_guard() {
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let hello = v3_hello(&client_kem, &client_id);
        let g = guard(16);
        let t0 = Instant::now();

        for server_clock in [hello.timestamp - 121, hello.timestamp + 121] {
            let err = admit_hello_v3(&hello, server_clock, 120, &g, t0).unwrap_err();
            assert!(err.to_string().contains("timestamp"), "got: {err}");
        }
        assert!(
            g.lock().unwrap().is_empty(),
            "a refused hello must not occupy a slot"
        );
        // Exactly at the skew boundary is still acceptable.
        admit_hello_v3(&hello, hello.timestamp + 120, 120, &g, t0).expect("boundary");
    }

    #[test]
    fn v3_invalid_signature_is_refused_before_the_timestamp_and_the_guard() {
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let mut hello = v3_hello(&client_kem, &client_id);
        hello.hello_sig.clear();
        let g = guard(16);
        let err = admit_hello_v3(&hello, hello.timestamp, 120, &g, Instant::now()).unwrap_err();
        assert!(err.to_string().contains("signature"), "got: {err}");
        assert!(
            g.lock().unwrap().is_empty(),
            "unauthenticated hellos never reach the cache"
        );
    }

    #[test]
    fn v3_replay_cache_full_fails_closed() {
        let client_id = PqKeyExchange::new().unwrap();
        let g = guard(2);
        let t0 = Instant::now();
        let mut hellos = Vec::new();
        for _ in 0..3 {
            let kem = EphemeralKemKey::new().unwrap();
            hellos.push(v3_hello(&kem, &client_id));
        }
        admit_hello_v3(&hellos[0], hellos[0].timestamp, 120, &g, t0).expect("1");
        admit_hello_v3(&hellos[1], hellos[1].timestamp, 120, &g, t0).expect("2");
        let err = admit_hello_v3(&hellos[2], hellos[2].timestamp, 120, &g, t0).unwrap_err();
        assert!(err.to_string().contains("cache full"), "got: {err}");
        // A replay of an admitted hello is still named as a replay, not as Full.
        let err = admit_hello_v3(&hellos[0], hellos[0].timestamp, 120, &g, t0).unwrap_err();
        assert!(err.to_string().contains("replayed"), "got: {err}");
    }

    /// The signed hello still round-trips the wire and keeps the version
    /// peek working (the signature is the last field; bincode encodes the
    /// version string first).
    #[test]
    fn v3_signed_hello_round_trips_and_still_peeks() {
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();
        let hello = v3_hello(&client_kem, &client_id);
        let bytes = bincode::serialize(&hello).unwrap();
        let back: ClientHelloV3 = bincode::deserialize(&bytes).unwrap();
        assert!(back.verify_hello_sig().unwrap());
        let peek: VersionPeek = bincode::deserialize(&bytes).unwrap();
        assert!(peek.version.starts_with("3."));
    }

    /// The version peek picks the right struct shape for both wire versions.
    #[test]
    fn version_peek_distinguishes_v2_and_v3() {
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_id = PqKeyExchange::new().unwrap();

        let v2 = ClientHello {
            version: PROTOCOL_VERSION.to_string(),
            client_random: random_bytes::<32>(),
            kem_ek: client_kem.ek_bytes.clone(),
            falcon_vk: client_id.falcon_pk_bytes().to_vec(),
            slh_dsa_vk: client_id.slh_dsa_pk_bytes().to_vec(),
            requested_key_size: 32,
        };
        let v3 = v3_hello(&client_kem, &client_id);

        let v2_bytes = bincode::serialize(&v2).unwrap();
        let v3_bytes = bincode::serialize(&v3).unwrap();

        let p2: VersionPeek = bincode::deserialize(&v2_bytes).unwrap();
        let p3: VersionPeek = bincode::deserialize(&v3_bytes).unwrap();
        assert!(p2.version.starts_with("2."));
        assert!(p3.version.starts_with("3."));
    }
}

#[cfg(test)]
mod key_label_tests {
    use super::*;
    use crate::config::Config;

    #[test]
    fn a_key_names_no_protocol_the_gateway_cannot_know() {
        let config = Config::default();
        let m = key_metadata(&config.qkd, 1_700_000_000);
        assert_eq!(m.algorithm, "key-manager");
        assert!(!m.qkd_enhanced);
        assert_eq!(m.created_at, 1_700_000_000);
        assert_eq!(m.expires_at, None);
    }

    #[test]
    fn a_key_carries_what_the_operator_declared_and_nothing_inferred() {
        let mut config = Config::default();
        config.qkd.declared_key_source = Some("QKD system of site 102".to_string());
        // A label alone does not make a key a QKD key.
        let m = key_metadata(&config.qkd, 0);
        assert_eq!(m.algorithm, "QKD system of site 102");
        assert!(!m.qkd_enhanced);
        config.qkd.declared_qkd = true;
        let m = key_metadata(&config.qkd, 0);
        assert_eq!(m.algorithm, "QKD system of site 102");
        assert!(m.qkd_enhanced);
        // And the declaration alone invents no label.
        config.qkd.declared_key_source = None;
        let m = key_metadata(&config.qkd, 0);
        assert_eq!(m.algorithm, "key-manager");
        assert!(m.qkd_enhanced);
    }

    #[test]
    fn a_response_keeps_its_fields_and_their_order() {
        // The encoding has no field names: a client of an earlier build
        // reads the same four fields in the same order, with new values.
        let config = Config::default();
        let response = KeyResponse {
            key_id: "k-1".to_string(),
            key_data: vec![1, 2, 3],
            metadata: key_metadata(&config.qkd, 7),
        };
        let bytes = bincode::serialize(&response).unwrap();
        let before = KeyResponse {
            key_id: "k-1".to_string(),
            key_data: vec![1, 2, 3],
            metadata: KeyMetadata {
                algorithm: "key-manager".to_string(),
                created_at: 7,
                expires_at: None,
                qkd_enhanced: false,
            },
        };
        assert_eq!(bytes, bincode::serialize(&before).unwrap());
        let back: KeyResponse = bincode::deserialize(&bytes).unwrap();
        assert_eq!(back.key_id, "k-1");
        assert_eq!(back.key_data, [1, 2, 3]);
        assert_eq!(back.metadata.algorithm, "key-manager");
        assert!(!back.metadata.qkd_enhanced);
    }

    /// No test can watch `process_key_request` without a key manager, so
    /// this one reads it: the response's metadata comes from
    /// [`key_metadata`], and nothing in this file's code writes a protocol
    /// name on a key.
    #[test]
    fn the_key_request_takes_its_label_from_the_settings() {
        let source = include_str!("proxy.rs");
        let start = source
            .find("async fn process_key_request(")
            .expect("process_key_request");
        let body = &source[start..];
        let body = &body[..body.find("\n    }\n").expect("its end")];
        assert!(body.contains("metadata: key_metadata(&self.config.qkd,"));
        assert!(!body.contains("KeyMetadata {"));
        let code_only: String = source
            .lines()
            .filter(|l| !l.trim_start().starts_with("//"))
            .collect::<Vec<_>>()
            .join("\n");
        let name = ["QKD", "BB84"].join("-");
        assert!(
            !code_only.contains(&name),
            "a protocol name is written in code"
        );
    }
}
