//! Configuration management for PQ-QKD-Proxy

use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use std::net::{IpAddr, SocketAddr};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::physical_pad::{PadSide, PhysicalPad};
use crate::relay::PhysicalKeyPolicy;

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Config {
    pub proxy: ProxyConfig,
    pub qkd: QkdConfig,
    pub security: SecurityConfig,
    /// Post-quantum TCP relay. Optional and disabled by default, so an existing
    /// gateway deployment is unaffected.
    #[serde(default)]
    pub relay: RelayConfig,
    #[serde(default)]
    pub performance: PerformanceConfig,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct ProxyConfig {
    /// Address to listen on for PQ connections
    pub listen: SocketAddr,

    /// The most connections the gateway holds at a time, handshakes and
    /// sessions together; one over that is closed as it arrives. One source
    /// address holds at most `proxy::MAX_CONNECTIONS_PER_SOURCE` (32) of
    /// them. Default 100.
    #[serde(default = "default_max_connections")]
    pub max_connections: usize,

    /// Connection timeout in seconds
    #[serde(default = "default_connection_timeout")]
    pub connection_timeout: u64,

    /// Allowed source IP ranges (CIDR notation)
    #[serde(default)]
    pub allowed_sources: Vec<String>,

    /// v3 hello freshness (backlog B8): reject a ClientHello whose signed
    /// timestamp is more than this many seconds from the server clock, in
    /// either direction. Together with the replay cache this bounds how long a
    /// recorded hello stays usable. Clients need clocks within this skew.
    #[serde(default = "default_hello_max_skew_secs")]
    pub hello_max_skew_secs: u64,

    /// v3 hello replay cache capacity, in entries (32 bytes each plus
    /// bookkeeping). Size to handshake rate × (2 × `hello_max_skew_secs` + 2)
    /// seconds, the time the guard remembers a hello. Only
    /// signature-valid, in-window hellos are inserted; when full the guard
    /// fails closed rather than reopening the replay window.
    #[serde(default = "default_hello_replay_cache_entries")]
    pub hello_replay_cache_entries: usize,

    /// Wire versions this gateway accepts for key delivery sessions: `"3.2"`
    /// and, for a client that cannot move yet, `"2.1"`. Default: `["3.2"]`.
    ///
    /// Wire 2.1 is off unless it is listed here. Its hello is not signed:
    /// anyone can open a 2.1 session in the name of a client whose public
    /// keys it knows, and a key request that client once signed is accepted
    /// again in such a session (`docs/THREAT-MODEL.md`, L6). Listing `"2.1"`
    /// here is not enough for a client: its line in `authorized_keys` must
    /// also carry `wire=2.1`, and a key marked that way is refused on 3.2.
    #[serde(default = "default_versions")]
    pub versions: Vec<String>,

    /// Handshakes one client key may complete in any minute. Each costs the
    /// gateway a signature by its long-term key and an encapsulation, and a
    /// hybrid one a QKD key. Default 30. Counted after the allow-list, and
    /// on wire 3.2 after the hello's signature, so nobody else can use up a
    /// 3.2 client's allowance. There is no value for "no limit": use a
    /// number above what the client can need.
    #[serde(default = "default_client_handshakes_per_minute")]
    pub client_handshakes_per_minute: u32,

    /// Key requests one client key may make in any minute, over all its
    /// sessions. Each draws a QKD key from the key manager, under the SAE
    /// every client shares, and costs a signature by the gateway's long-term
    /// key. Default 120. A request over the limit ends its session.
    #[serde(default = "default_client_key_requests_per_minute")]
    pub client_key_requests_per_minute: u32,
}

/// The wire versions a gateway can be told to accept (`proxy.versions`).
pub const WIRE_3_2: &str = "3.2";
pub const WIRE_2_1: &str = "2.1";
/// Wire 4.0 (`src/wire4.rs`): off unless the list names it, and a gateway
/// that lists it takes its handshake keys from the key store
/// (`security.key_store`).
pub const WIRE_4_0: &str = "4.0";

impl ProxyConfig {
    /// Is this wire version switched on at this gateway?
    pub fn accepts_wire(&self, version: &str) -> bool {
        self.versions.iter().any(|v| v == version)
    }

    /// `proxy.versions` must name at least one version, only versions this
    /// gateway speaks, and each once. A value such as `"3.1"` or `"2.0"` is
    /// refused here and not ignored: those peers are refused at the hello
    /// whatever the list says, and an operator who lists one should learn it
    /// at startup.
    fn validate_versions(&self) -> Result<()> {
        if self.versions.is_empty() {
            anyhow::bail!(
                "proxy.versions is empty: the gateway would refuse every client. \
                 Use [\"{WIRE_3_2}\"], the default"
            );
        }
        for (i, v) in self.versions.iter().enumerate() {
            if v != WIRE_3_2 && v != WIRE_2_1 && v != WIRE_4_0 {
                anyhow::bail!(
                    "proxy.versions: {v:?} is not a wire version this gateway speaks \
                     (\"{WIRE_3_2}\", \"{WIRE_4_0}\", and \"{WIRE_2_1}\" for clients that cannot move \
                     yet)"
                );
            }
            if self.versions[..i].contains(v) {
                anyhow::bail!("proxy.versions lists {v:?} twice");
            }
        }
        Ok(())
    }

    /// The two per-client limits and the connection limit must allow
    /// something. Zero would refuse every client, and it is not a way to say
    /// "no limit".
    fn validate_client_limits(&self) -> Result<()> {
        if self.max_connections == 0 {
            anyhow::bail!(
                "proxy.max_connections is 0, which refuses every connection. There is no \
                 value for \"no limit\": use a number above what the clients can need"
            );
        }
        for (name, value) in [
            (
                "proxy.client_handshakes_per_minute",
                self.client_handshakes_per_minute,
            ),
            (
                "proxy.client_key_requests_per_minute",
                self.client_key_requests_per_minute,
            ),
        ] {
            if value == 0 {
                anyhow::bail!(
                    "{name} is 0, which refuses every client. There is no value for \"no \
                     limit\": use a number above what a client can need"
                );
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct QkdConfig {
    /// Vendor API endpoint (must be localhost)
    pub vendor_api: String,

    /// Path to vendor certificate
    pub vendor_cert: Option<String>,

    /// Vendor API key
    pub vendor_api_key: Option<String>,

    /// ETSI QKD API version
    #[serde(default = "default_qkd_api_version")]
    pub api_version: String,

    /// Key request timeout in seconds
    #[serde(default = "default_key_timeout")]
    pub key_timeout: u64,

    /// Maximum key size in bytes
    #[serde(default = "default_max_key_size")]
    pub max_key_size: usize,

    /// Default `slave_SAE_ID` used for status checks and the
    /// `get_key(size)` shortcut. ETSI GS QKD 014 v1.1.1 §5.
    #[serde(default = "default_slave_sae_id")]
    pub default_slave_sae_id: String,

    /// Default `master_SAE_ID` used for `get_keys_by_id` lookups.
    #[serde(default = "default_master_sae_id")]
    pub default_master_sae_id: String,

    /// If `true` (default), validate the vendor's TLS certificate against the
    /// configured `vendor_cert` (and the system trust store if applicable).
    /// Set `false` ONLY for bench/dev KMEs that ship self-signed certs
    /// without providing the cert bundle — and prefer providing the bundle
    /// via `vendor_cert` instead. Default flipped to `true` 2026-08-18
    /// (audit-vs-eprint-2025-1671.md fix #4): a gateway whose thesis is
    /// "the 014 link's classical TLS is the seam" must not skip cert
    /// validation on that very link by default.
    #[serde(default = "default_tls_verify")]
    pub tls_verify: bool,

    /// What the operator declares the key manager to be, written as the
    /// `algorithm` of every key the gateway hands out, for example
    /// `"QKD system of site 102"`. The gateway cannot check it: it relays
    /// keys from the key manager it was pointed at and knows nothing of how
    /// they were made. Left out, the label is [`UNDECLARED_KEY_SOURCE`].
    /// 1 to 64 printable ASCII characters.
    #[serde(default)]
    pub declared_key_source: Option<String>,

    /// Whether the operator declares that the key manager is a QKD system.
    /// It is the `qkd_enhanced` of every key the gateway hands out, and it
    /// is the operator's word, not something the gateway verified. `false`
    /// unless the operator says otherwise: a bench stand-in that serves
    /// random numbers is not QKD.
    #[serde(default)]
    pub declared_qkd: bool,
}

/// The label of a key whose source the operator did not declare: all the
/// gateway knows is that the key came from its key manager.
pub const UNDECLARED_KEY_SOURCE: &str = "key-manager";

/// The longest `qkd.declared_key_source`, in bytes.
pub const MAX_DECLARED_KEY_SOURCE: usize = 64;

/// `qkd.declared_key_source` is 1 to 64 printable ASCII characters, with a
/// character that is not a space at each end: it is shown to people, in a
/// client's output and in documents, and is written one way.
pub fn check_declared_key_source(label: &str) -> Result<()> {
    if label.is_empty() || label.len() > MAX_DECLARED_KEY_SOURCE {
        bail!(
            "qkd.declared_key_source is {} bytes long (1 to {MAX_DECLARED_KEY_SOURCE})",
            label.len()
        );
    }
    if !label.bytes().all(|b| (0x20..=0x7e).contains(&b)) {
        bail!("qkd.declared_key_source must be printable ASCII");
    }
    if label.starts_with(' ') || label.ends_with(' ') {
        bail!("qkd.declared_key_source must not start or end with a space");
    }
    Ok(())
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct SecurityConfig {
    /// Post-quantum algorithm for key encapsulation
    #[serde(default = "default_pq_algorithm")]
    pub pq_algorithm: String,

    /// Signature algorithm
    #[serde(default = "default_sig_algorithm")]
    pub sig_algorithm: String,

    /// Path to authorized public keys
    pub authorized_keys: String,

    /// Path to proxy's private key
    pub proxy_private_key: String,

    /// The key store folder (`src/keystore.rs`): one key per file, each with
    /// its role. Optional, and nothing is read from it unless it is set. The
    /// key commands of the command line make it and fill it
    /// (`src/keycli.rs`). When it is set, the gateway opens it at start and
    /// signs its audit log with the folder's audit key (`src/audit.rs`); the
    /// gateway and the relay still load `proxy_private_key` for their
    /// handshakes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub key_store: Option<String>,

    /// The root whose orders this gateway obeys (`src/suite_order.rs`): the
    /// path of a file that holds the root's HSS public key (LMS, RFC 8554)
    /// in hexadecimal. An order says which suite to move to and which
    /// suites are refused from when. Optional: a gateway without it obeys
    /// no order. It goes with `suite_order` and needs `key_store`, whose
    /// install identifier says which gateway this is.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suite_order_root: Option<String>,

    /// The file an order of the root arrives in. It is read at the start
    /// and at each SIGHUP; it need not exist until the first order comes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suite_order: Option<String>,

    /// Where the gateway remembers the last order it obeyed, so that an
    /// older one is not put back. Without it: the path of `suite_order`
    /// with `.obeyed` added.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suite_order_obeyed: Option<String>,

    /// Path to proxy's certificate
    pub proxy_certificate: String,

    /// Enable audit logging
    #[serde(default = "default_audit_enabled")]
    pub audit_enabled: bool,

    /// Audit log path
    #[serde(default = "default_audit_log")]
    pub audit_log: String,

    /// Write a signed checkpoint after this many audit events, or sooner when
    /// `audit_checkpoint_secs` elapses (see `src/audit.rs`). Each checkpoint
    /// line carries a ~17 KB SLH-DSA-Shake128f signature (~23 KB as base64),
    /// or, when the key store's audit key signs, a 29,792-byte
    /// SLH-DSA-SHAKE-256s signature (about 40 KB as base64).
    #[serde(default = "default_audit_checkpoint_events")]
    pub audit_checkpoint_events: u64,

    /// Longest time, in seconds, that audit events stay unsigned. A gateway
    /// with no new events writes no checkpoint, so an idle log does not grow.
    #[serde(default = "default_audit_checkpoint_secs")]
    pub audit_checkpoint_secs: u64,

    /// Key rotation interval in hours
    #[serde(default = "default_key_rotation_hours")]
    pub key_rotation_hours: u64,
}

impl SecurityConfig {
    /// The three paths of the suite orders (`src/suite_order.rs`), when the
    /// gateway obeys the orders of a root: the root's public key, the order
    /// file, and where the last order obeyed is remembered. `None` when no
    /// root is named.
    pub fn suite_order_paths(&self) -> Option<(String, String, String)> {
        let root = self.suite_order_root.clone()?;
        let order = self.suite_order.clone()?;
        let obeyed = self
            .suite_order_obeyed
            .clone()
            .unwrap_or_else(|| format!("{order}.obeyed"));
        Some((root, order, obeyed))
    }

    fn validate_suite_order(&self) -> Result<()> {
        let named = |value: &Option<String>| value.as_deref().is_some_and(|v| !v.trim().is_empty());
        match (named(&self.suite_order_root), named(&self.suite_order)) {
            (false, false) => {
                if named(&self.suite_order_obeyed) {
                    anyhow::bail!(
                        "security.suite_order_obeyed is set and no root is named: set \
                         suite_order_root and suite_order with it, or take it out"
                    );
                }
                Ok(())
            }
            (true, false) => anyhow::bail!(
                "security.suite_order_root names a root and suite_order names no file for its \
                 orders to arrive in: set both, or neither"
            ),
            (false, true) => anyhow::bail!(
                "security.suite_order names an order file and suite_order_root names no root to \
                 verify it under: an order nobody verifies is not obeyed. Set both, or neither"
            ),
            (true, true) => {
                if !named(&self.key_store) {
                    anyhow::bail!(
                        "security.suite_order_root is set and the configuration names no key \
                         store: an order says which gateway it is for by the install identifier \
                         of the key store (security.key_store)"
                    );
                }
                Ok(())
            }
        }
    }
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct PerformanceConfig {
    /// Worker threads
    #[serde(default = "default_worker_threads")]
    pub worker_threads: usize,

    /// Request queue size
    #[serde(default = "default_queue_size")]
    pub queue_size: usize,

    /// Enable caching
    #[serde(default = "default_cache_enabled")]
    pub cache_enabled: bool,

    /// Cache TTL in seconds
    #[serde(default = "default_cache_ttl")]
    pub cache_ttl: u64,
}

/// Post-quantum TCP relay.
///
/// PQTG runs as an ETSI-014 gateway, a relay, or both. The relay parses nothing
/// it carries, so it can front any TCP service. Disabled unless `mode` is set.
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct RelayConfig {
    /// When true, run ONLY the post-quantum relay and do not start the ETSI-014
    /// gateway (no proxy port bind, no vendor-API check). This is the drop-in
    /// PQ sidecar deployment: front any TCP service, touch nothing else. Default
    /// false so existing gateway deployments are unchanged.
    #[serde(default)]
    pub standalone: bool,

    /// `off` (default), `server`, or `client`.
    ///
    /// `server` accepts post-quantum connections and forwards plaintext to
    /// `backend`. `client` accepts plaintext locally and carries it to a remote
    /// relay server at `remote`.
    #[serde(default = "default_relay_mode")]
    pub mode: String,
    /// Address to listen on.
    #[serde(default)]
    pub listen: Option<SocketAddr>,
    /// Server mode: where decrypted traffic is delivered.
    #[serde(default)]
    pub backend: Option<SocketAddr>,
    /// Client mode: the remote relay server to carry traffic to.
    #[serde(default)]
    pub remote: Option<SocketAddr>,
    /// Server mode: connections relayed at once before new ones are refused.
    #[serde(default = "default_relay_max_connections")]
    pub max_connections: usize,
    /// Client mode: the relay server's identity fingerprint, `SHA3-256:<base64>`
    /// as printed by `--print-fingerprint` on the server. Required unless
    /// `allow_unpinned` is set: without it the client verifies the server's
    /// signature under a key the server itself supplied, which authenticates
    /// nobody (Verifpal finding F2, `formal/VERIFICATION-RESULTS-2026-09-12.md`).
    #[serde(default)]
    pub pin: Option<String>,
    /// Client mode: run without a pin. Every handshake is logged at WARN. For
    /// a bench on a link you already trust; never for a validator.
    #[serde(default)]
    pub allow_unpinned: bool,
    /// Server mode: relay clients allowed to open a tunnel to `backend`, by
    /// identity fingerprint (`SHA3-256:<base64>`, what `--print-fingerprint`
    /// prints on each client). Required unless `allow_any_client` is set: a
    /// relay server that accepts any client is an open door to its backend
    /// (Verifpal finding R1, `formal/RELAY-RESULTS-2026-09-12.md`).
    #[serde(default)]
    pub authorized_clients: Vec<String>,
    /// Server mode: accept any client that signs its hello. Logged at WARN on
    /// every handshake. Only for a backend that authenticates its own peers.
    #[serde(default)]
    pub allow_any_client: bool,
    /// Server mode: how many handshakes one client is admitted with in any
    /// minute. A client is a fingerprint of `authorized_clients`, a source
    /// address where `allow_any_client` is set, or under wire 4.0 a client
    /// of the clients' file. Default 600: a bound on abuse, far above what a
    /// client that redials needs.
    #[serde(default = "default_relay_client_handshakes_per_minute")]
    pub client_handshakes_per_minute: u32,
    /// How long, in milliseconds, every COMMIT position takes at each end,
    /// whatever the work there: drawing or taking a physical key, ML-KEM,
    /// sealing and opening (`relay::CommitWindow`, `docs/THREAT-MODEL.md`
    /// T14). Default 100, about ten times the slowest draw seen on the bench
    /// boards. At most two COMMIT positions have their window open at once
    /// in all of this relay's sessions (`relay::DEFAULT_COMMIT_SLOTS`), so a
    /// burst of sessions opening at once takes about one window per session.
    /// Work that takes longer than the window shows in the timing, rounded up
    /// to whole windows; it is counted and logged at WARN. 0 holds nothing,
    /// which leaves the timing open, and is meant for tests (WARN at
    /// startup). At most 10,000.
    #[serde(default = "default_commit_window_ms")]
    pub commit_window_ms: u64,
    /// `[relay.physical]`: feed the relay ratchet with keys from a pad file,
    /// a bench stand-in for a physical link (`docs/PHYSICAL-PAD.md`).
    /// Absent: no physical keys, the behaviour from before this table
    /// existed.
    #[serde(default)]
    pub physical: Option<PhysicalConfig>,
    /// The handshake a tunnel opens under: `"relay-7"` (the default: the
    /// identity of two keys, Falcon-512 and ML-KEM-768, with `pin` and
    /// `authorized_clients`) or `"4.0"`, the handshake of key delivery
    /// (`src/handshake4.rs`), with its suites, its named clients and its
    /// pins. Both ends say the same: a server answers one handshake only.
    ///
    /// With `"4.0"`, a server signs with the `gateway-handshake` keys of
    /// `security.key_store` and lets in the clients of
    /// `security.authorized_keys` whose line says `tunnel=yes`; a client
    /// reads `client_settings`. `pin`, `allow_unpinned`,
    /// `authorized_clients`, `allow_any_client`, `remote` and
    /// `[relay.physical]` then have no meaning and are refused.
    #[serde(default = "default_relay_handshake")]
    pub handshake: String,
    /// Client mode with `handshake = "4.0"`: the settings file of the
    /// client, the one `--fetch-keys` takes (`src/client4.rs`): `gateway`
    /// (the relay server's address), `target` (that gateway's install
    /// identifier), `pins`, `key_store`, `suites`, and `serial_file` if
    /// wanted. It names no `sae_id` and no `[key_manager]`: a tunnel's
    /// handshake takes no key from a key manager yet.
    #[serde(default)]
    pub client_settings: Option<String>,
    /// Client mode with `handshake = "4.0"`: this client answers the
    /// server's asks to move an open tunnel to another of the suites its
    /// settings list (`src/tunnel_switch.rs`), and says so in the hello
    /// that opens each tunnel. Default false, and to be set only once the
    /// server runs a version that knows such a hello: one from before it
    /// refuses the hello, and no tunnel opens. A server has nothing to
    /// set: it answers both kinds of client.
    #[serde(default)]
    pub answer_switch: bool,
}

/// `[relay.physical]`: where this relay takes physical keys from, and what it
/// insists on. A pad is one link with one peer, so a server with a pad must
/// admit exactly one client and a client with a pad must pin its server.
#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PhysicalConfig {
    /// The pad file, written by `pq-qkd-proxy --generate-pad` and copied to
    /// both ends of the link. Read and written: each key is erased from it
    /// as it is used. No permissions for group or others (0o600 or
    /// stricter), and in use by no other relay process.
    pub pad: PathBuf,
    /// This end of the link: `"a"` or `"b"`. The other end takes the other
    /// side.
    pub side: String,
    /// `"required"` or `"preferred"` (`docs/KEY-SCHEDULE.md` §6). Nothing on
    /// the wire negotiates it, so both ends must say the same.
    pub policy: String,
    /// How many of this side's keys to keep drawn ahead, erased on disk and
    /// held in memory, so that drawing one at a COMMIT does no disk work
    /// while the pool holds a key; the first draw after a start, and any
    /// while the pool is empty, still reads, erases and flushes its slot
    /// (`docs/PHYSICAL-PAD.md`). Default 4; 0 keeps no pool; at most 64. Up
    /// to this many keys are lost each time the relay stops: erased, never
    /// used, never reused.
    #[serde(default = "default_ready_keys")]
    pub ready_keys: usize,
}

fn default_ready_keys() -> usize {
    crate::physical_pad::DEFAULT_READY_KEYS
}

fn default_commit_window_ms() -> u64 {
    crate::relay::DEFAULT_COMMIT_WINDOW.as_millis() as u64
}

impl PhysicalConfig {
    pub fn side(&self) -> Result<PadSide> {
        PadSide::parse(&self.side).map_err(|_| {
            anyhow::anyhow!(
                "relay.physical.side must be \"a\" or \"b\", got {:?}",
                self.side
            )
        })
    }

    pub fn policy(&self) -> Result<PhysicalKeyPolicy> {
        match self.policy.as_str() {
            "required" => Ok(PhysicalKeyPolicy::Required),
            "preferred" => Ok(PhysicalKeyPolicy::Preferred),
            other => anyhow::bail!(
                "relay.physical.policy must be \"required\" or \"preferred\", got {other:?}"
            ),
        }
    }
}

fn default_relay_mode() -> String {
    "off".to_string()
}

fn default_relay_max_connections() -> usize {
    256
}

fn default_relay_client_handshakes_per_minute() -> u32 {
    crate::relay::DEFAULT_CLIENT_HANDSHAKES_PER_MINUTE
}

fn default_relay_handshake() -> String {
    crate::relay::RELAY_VERSION.to_string()
}

impl Default for RelayConfig {
    fn default() -> Self {
        Self {
            standalone: false,
            mode: default_relay_mode(),
            listen: None,
            backend: None,
            remote: None,
            max_connections: default_relay_max_connections(),
            pin: None,
            allow_unpinned: false,
            authorized_clients: Vec::new(),
            allow_any_client: false,
            client_handshakes_per_minute: default_relay_client_handshakes_per_minute(),
            commit_window_ms: default_commit_window_ms(),
            physical: None,
            handshake: default_relay_handshake(),
            client_settings: None,
            answer_switch: false,
        }
    }
}

impl RelayConfig {
    pub fn is_enabled(&self) -> bool {
        self.mode != "off"
    }

    /// Whether tunnels open under wire 4.0 (`handshake = "4.0"`) and not
    /// under `relay-7`. Any other name is refused.
    pub fn wire4(&self) -> Result<bool> {
        match self.handshake.as_str() {
            crate::relay::RELAY_VERSION => Ok(false),
            crate::wire4::WIRE_4_0 => Ok(true),
            other => anyhow::bail!(
                "relay.handshake must be {:?} or {:?}, got {other:?}",
                crate::relay::RELAY_VERSION,
                crate::wire4::WIRE_4_0
            ),
        }
    }

    /// The settings of a client whose tunnels open under wire 4.0: the
    /// file `client_settings` names, read as `--fetch-keys` reads it.
    /// Refused: no `client_settings`, a file that does not read, and one
    /// that asks for a key from a key manager.
    pub fn tunnel_settings(&self) -> Result<crate::client4::ClientSettings> {
        let path = self.client_settings.as_deref().ok_or_else(|| {
            anyhow::anyhow!(
                "relay.mode = \"client\" with relay.handshake = \"4.0\" requires \
                 relay.client_settings, the client's settings file (the one --fetch-keys takes)"
            )
        })?;
        let text = std::fs::read_to_string(path)
            .with_context(|| format!("reading relay.client_settings, {path}"))?;
        let settings = crate::client4::ClientSettings::parse(&text)
            .with_context(|| format!("relay.client_settings, {path}"))?;
        if !settings.sae_id.is_empty() || settings.key_manager.is_some() {
            anyhow::bail!(
                "relay.client_settings, {path}: a tunnel's handshake takes no key from a key \
                 manager yet, so its settings name no sae_id and no [key_manager]"
            );
        }
        Ok(settings)
    }

    /// What `handshake = "4.0"` leaves no meaning to, in the mode at hand:
    /// each is refused by name, so that none is believed to be in force.
    fn refuse_what_wire4_replaces(&self) -> Result<()> {
        let said = |name: &str, instead: &str| {
            anyhow::anyhow!("relay.{name} has no meaning with relay.handshake = \"4.0\": {instead}")
        };
        if self.physical.is_some() {
            return Err(said(
                "physical",
                "a tunnel under wire 4.0 takes no physical keys yet",
            ));
        }
        match self.mode.as_str() {
            "server" => {
                const CLIENTS: &str = "the clients are those of security.authorized_keys whose \
                                       line says tunnel=yes";
                if !self.authorized_clients.is_empty() {
                    return Err(said("authorized_clients", CLIENTS));
                }
                if self.allow_any_client {
                    return Err(said("allow_any_client", CLIENTS));
                }
            }
            "client" => {
                const PINS: &str = "the server's keys are pinned in relay.client_settings";
                if self.pin.is_some() {
                    return Err(said("pin", PINS));
                }
                if self.allow_unpinned {
                    return Err(said("allow_unpinned", PINS));
                }
                if self.remote.is_some() {
                    return Err(said(
                        "remote",
                        "the server's address is gateway in relay.client_settings",
                    ));
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// The client policy for server mode. A non-empty allow-list always wins;
    /// `allow_any_client` only matters when the list is empty.
    pub fn client_policy(&self) -> Result<crate::relay::ClientPolicy> {
        use crate::relay::{ClientPolicy, ServerPin};
        if !self.authorized_clients.is_empty() {
            let list = self
                .authorized_clients
                .iter()
                .map(|s| {
                    ServerPin::parse(s).map_err(|e| {
                        anyhow::anyhow!(
                            "relay.authorized_clients entry {s:?} is not a valid fingerprint: {e}"
                        )
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            return Ok(ClientPolicy::Authorized(list));
        }
        if self.allow_any_client {
            return Ok(ClientPolicy::AnyClient);
        }
        anyhow::bail!(
            "relay.mode = \"server\" requires relay.authorized_clients (each client's fingerprint \
             from `pq-qkd-proxy --print-fingerprint`), or relay.allow_any_client = true only when \
             the backend authenticates its own peers: an open relay exposes the backend to anyone \
             who can reach this port"
        )
    }

    /// The server-identity policy for client mode. A configured pin always
    /// wins; `allow_unpinned` only matters when there is no pin.
    pub fn pin_policy(&self) -> Result<crate::relay::PinPolicy> {
        use crate::relay::{PinPolicy, ServerPin};
        match &self.pin {
            Some(pin) => Ok(PinPolicy::Require(ServerPin::parse(pin).map_err(|e| {
                anyhow::anyhow!("relay.pin is not a valid fingerprint: {e}")
            })?)),
            None if self.allow_unpinned => Ok(PinPolicy::Unpinned),
            None => anyhow::bail!(
                "relay.mode = \"client\" requires relay.pin, the server's fingerprint from \
                 `pq-qkd-proxy --print-fingerprint` (or relay.allow_unpinned = true, only for a \
                 bench on a trusted link: an unpinned client cannot authenticate the server)"
            ),
        }
    }

    /// The pad and policy of `[relay.physical]`, or `None` when the table is
    /// absent. Opens the pad, which checks the file (readable and writable,
    /// no permissions for group or others, a valid header, not locked by
    /// another relay process) and takes its lock for as long as the returned
    /// pad lives. The lock is advisory: it keeps out other relays, not other
    /// programs.
    ///
    /// A pad is one link with one peer, so it is refused on a server that
    /// could admit more than one client (`allow_any_client`, or more than one
    /// entry in `authorized_clients`) and on a client that could reach
    /// another server (`allow_unpinned`): a stranger completing the handshake
    /// would spend keys from the link, and could make this end erase the
    /// peer's.
    pub fn physical_keys(&self) -> Result<Option<(Arc<PhysicalPad>, PhysicalKeyPolicy)>> {
        let Some(physical) = &self.physical else {
            return Ok(None);
        };
        match self.mode.as_str() {
            "server" => {
                if self.allow_any_client {
                    anyhow::bail!(
                        "relay.physical cannot be used with relay.allow_any_client: a pad is one \
                         link with one peer, so the server must admit exactly one client \
                         (relay.authorized_clients with a single entry)"
                    );
                }
                if self.authorized_clients.len() > 1 {
                    anyhow::bail!(
                        "relay.physical needs exactly one entry in relay.authorized_clients, \
                         found {}: a pad is one link with one peer",
                        self.authorized_clients.len()
                    );
                }
            }
            "client" => {
                if self.allow_unpinned {
                    anyhow::bail!(
                        "relay.physical cannot be used with relay.allow_unpinned: a pad is one \
                         link with one peer, so the client must pin that peer (relay.pin)"
                    );
                }
            }
            other => anyhow::bail!(
                "relay.physical is set but relay.mode is \"{other}\"; physical keys feed a relay \
                 server or client"
            ),
        }
        let side = physical.side()?;
        let policy = physical.policy()?;
        if physical.ready_keys > crate::physical_pad::MAX_READY_KEYS {
            anyhow::bail!(
                "relay.physical.ready_keys is {}, more than the {} allowed: every key drawn ahead \
                 is held in memory and lost when the relay stops",
                physical.ready_keys,
                crate::physical_pad::MAX_READY_KEYS
            );
        }
        // Nothing is drawn until the first session needs a key, so a pad
        // opened here and closed again (by `validate`) erases nothing.
        let pad = PhysicalPad::open(&physical.pad, side)
            .and_then(|pad| pad.with_ready_keys(physical.ready_keys))
            .map_err(|e| anyhow::anyhow!("relay.physical.pad: {e:#}"))?;
        Ok(Some((Arc::new(pad), policy)))
    }

    /// The COMMIT window, `commit_window_ms`, refused above
    /// `relay::MAX_COMMIT_WINDOW`.
    pub fn commit_window(&self) -> Result<std::time::Duration> {
        let window = std::time::Duration::from_millis(self.commit_window_ms);
        if window > crate::relay::MAX_COMMIT_WINDOW {
            anyhow::bail!(
                "relay.commit_window_ms is {}, more than the {} allowed: each connection's first \
                 exchange waits about twice the window",
                self.commit_window_ms,
                crate::relay::MAX_COMMIT_WINDOW.as_millis()
            );
        }
        Ok(window)
    }

    /// Reject a relay configuration that cannot work, at startup rather than on
    /// the first connection. A relay that binds and then fails every request is
    /// worse than one that refuses to start.
    pub fn validate(&self) -> Result<()> {
        match self.mode.as_str() {
            "off" => {
                if self.physical.is_some() {
                    anyhow::bail!(
                        "relay.physical is set but relay.mode is \"off\"; physical keys feed a \
                         relay server or client"
                    );
                }
                Ok(())
            }
            "server" => {
                if self.listen.is_none() {
                    anyhow::bail!("relay.mode = \"server\" requires relay.listen");
                }
                if self.backend.is_none() {
                    anyhow::bail!("relay.mode = \"server\" requires relay.backend");
                }
                if self.max_connections == 0 {
                    anyhow::bail!("relay.max_connections must be greater than zero");
                }
                if self.client_handshakes_per_minute == 0 {
                    anyhow::bail!(
                        "relay.client_handshakes_per_minute is 0, which refuses every client"
                    );
                }
                self.commit_window()?;
                if self.client_settings.is_some() {
                    anyhow::bail!(
                        "relay.client_settings is read by a client whose relay.handshake is \
                         \"4.0\", not by a server"
                    );
                }
                if self.answer_switch {
                    anyhow::bail!(
                        "relay.answer_switch is set at a client whose relay.handshake is \
                         \"4.0\", not at a server: a server answers every client that says it \
                         takes such asks"
                    );
                }
                if self.wire4()? {
                    // The key store and the clients' file are checked with
                    // the rest of the configuration (`Config::validate`).
                    return self.refuse_what_wire4_replaces();
                }
                // Refuse a missing or malformed allow-list at startup, not on
                // the first connection.
                self.client_policy()?;
                // Likewise a pad that cannot be used. The pad opened here is
                // closed again at once, which releases its lock before the
                // relay opens it for good.
                self.physical_keys().map(|_| ())
            }
            "client" => {
                if self.listen.is_none() {
                    anyhow::bail!("relay.mode = \"client\" requires relay.listen");
                }
                if self.wire4()? {
                    self.commit_window()?;
                    self.refuse_what_wire4_replaces()?;
                    return self.tunnel_settings().map(|_| ());
                }
                if self.client_settings.is_some() {
                    anyhow::bail!(
                        "relay.client_settings is read only when relay.handshake is \"4.0\""
                    );
                }
                if self.answer_switch {
                    anyhow::bail!(
                        "relay.answer_switch has a meaning only when relay.handshake is \"4.0\": \
                         a tunnel under relay-7 has one suite"
                    );
                }
                if self.remote.is_none() {
                    anyhow::bail!("relay.mode = \"client\" requires relay.remote");
                }
                self.commit_window()?;
                // Refuse a missing or malformed pin at startup, not on the
                // first connection.
                self.pin_policy()?;
                self.physical_keys().map(|_| ())
            }
            other => anyhow::bail!(
                "relay.mode must be \"off\", \"server\" or \"client\", got \"{other}\""
            ),
        }
    }
}

/// Where the daemon's configuration is when `PQ_QKD_PROXY_CONFIG` names no
/// file.
pub const DEFAULT_CONFIG_PATH: &str = "/etc/pq-qkd-proxy/config.toml";

/// The path of the daemon's configuration file: the one
/// `PQ_QKD_PROXY_CONFIG` names, or [`DEFAULT_CONFIG_PATH`]. The daemon and
/// the key commands of the command line both ask here, so that they read the
/// same file.
pub fn daemon_config_path() -> String {
    std::env::var("PQ_QKD_PROXY_CONFIG").unwrap_or_else(|_| DEFAULT_CONFIG_PATH.to_string())
}

impl Config {
    pub fn load<P: AsRef<Path>>(path: P) -> Result<Self> {
        let content = std::fs::read_to_string(path).context("Failed to read configuration file")?;

        let config = Self::parse(&content)?;

        config.validate()?;

        Ok(config)
    }

    /// Parse a configuration file's text, without the checks of
    /// [`Self::validate`]. Besides the typed parse, refuses any table under
    /// `[relay]` other than `[relay.physical]`. `RelayConfig` ignores keys it
    /// does not know (the deploy examples set `enabled`, which it has no field
    /// for), so a name misspelt after `relay.`, such as `[relay.phyiscal]`,
    /// would otherwise be dropped without a word, and the relay would run
    /// with no physical keys. A misspelling before the dot, such as
    /// `[relays.physical]`, makes a top-level table of its own, which this
    /// does not catch: unknown top-level tables stay allowed, so that
    /// existing configuration files keep loading.
    pub fn parse(content: &str) -> Result<Self> {
        let raw: toml::Table = toml::from_str(content).context("Failed to parse configuration")?;
        if let Some(toml::Value::Table(relay)) = raw.get("relay") {
            for (key, value) in relay {
                let is_table = match value {
                    toml::Value::Table(_) => true,
                    toml::Value::Array(items) => items.iter().any(toml::Value::is_table),
                    _ => false,
                };
                if is_table && key != "physical" {
                    anyhow::bail!(
                        "unknown table relay.{key} in the configuration; the only table under \
                         [relay] is [relay.physical]"
                    );
                }
            }
        }
        toml::from_str(content).context("Failed to parse configuration")
    }

    pub fn validate(&self) -> Result<()> {
        self.relay.validate()?;
        // A server whose tunnels open under wire 4.0 signs with a
        // `gateway-handshake` key of the key store: with no store named it
        // could answer nobody.
        if self.relay.mode == "server"
            && self.relay.wire4()?
            && self
                .security
                .key_store
                .as_deref()
                .is_none_or(|folder| folder.trim().is_empty())
        {
            anyhow::bail!(
                "relay.handshake = \"4.0\" on a server and the configuration names no key store: \
                 set key_store under [security] and make a handshake key with --generate-keys \
                 --alg ml-dsa-87 --role gateway-handshake"
            );
        }
        self.security.validate_suite_order()?;
        self.proxy.validate_versions()?;
        self.proxy.validate_client_limits()?;

        // The vendor API must be on this machine: its TLS is the classical
        // link the gateway exists to keep off the network.
        check_vendor_api_is_loopback(&self.qkd.vendor_api)?;

        // SAE IDs become a path segment of the key manager URL.
        crate::qkd_client::validate_sae_id(&self.qkd.default_slave_sae_id)
            .context("qkd.default_slave_sae_id")?;
        crate::qkd_client::validate_sae_id(&self.qkd.default_master_sae_id)
            .context("qkd.default_master_sae_id")?;

        // What the gateway writes on the keys it hands out.
        if let Some(label) = &self.qkd.declared_key_source {
            check_declared_key_source(label)?;
        }

        // Validate algorithms
        match self.security.pq_algorithm.as_str() {
            "falcon512" => {}
            _ => anyhow::bail!("Unsupported PQ algorithm: {}", self.security.pq_algorithm),
        }

        match self.security.sig_algorithm.as_str() {
            "sphincsplus" | "sphincs+" => {}
            _ => anyhow::bail!(
                "Unsupported signature algorithm: {}",
                self.security.sig_algorithm
            ),
        }

        if self.security.audit_checkpoint_events == 0 || self.security.audit_checkpoint_secs == 0 {
            anyhow::bail!("audit_checkpoint_events and audit_checkpoint_secs must be at least 1");
        }

        // Check paths exist
        if !Path::new(&self.security.authorized_keys).exists() {
            anyhow::bail!(
                "Authorized keys file not found: {}",
                self.security.authorized_keys
            );
        }

        Ok(())
    }

    /// Is this peer permitted to connect?
    ///
    /// An empty `allowed_sources` means no restriction, which is the documented
    /// default. A NON-empty list is now actually enforced: until 2026-09-08 this
    /// returned `true` unconditionally behind a TODO while being wired into the
    /// accept loop, so every operator who configured an allowlist believed they
    /// had one and did not. It failed open.
    ///
    /// Accepts bare addresses (`10.0.0.5`, `2001:db8::1`) and CIDR blocks
    /// (`10.0.0.0/8`, `2001:db8::/32`). An entry that does not parse is refused
    /// rather than ignored, so a typo cannot silently widen access.
    pub fn is_allowed_source(&self, addr: &SocketAddr) -> bool {
        if self.proxy.allowed_sources.is_empty() {
            return true;
        }
        self.proxy
            .allowed_sources
            .iter()
            .any(|entry| source_matches(entry, addr.ip()))
    }
}

/// Does one allowlist entry cover this address?
///
/// Returns false for anything that does not parse. A malformed entry must never
/// widen access: an operator who writes `10.0.0.0/33` should lose that rule, not
/// gain a wildcard.
fn source_matches(entry: &str, ip: IpAddr) -> bool {
    let entry = entry.trim();
    if entry.is_empty() {
        return false;
    }

    let (net_str, prefix_str) = match entry.split_once('/') {
        Some((n, p)) => (n, Some(p)),
        None => (entry, None),
    };

    let Ok(net) = net_str.parse::<IpAddr>() else {
        return false;
    };

    // A bare address is an exact match. Mixing families never matches.
    let Some(prefix_str) = prefix_str else {
        return net == ip;
    };
    let Ok(prefix) = prefix_str.parse::<u8>() else {
        return false;
    };

    match (net, ip) {
        (IpAddr::V4(net), IpAddr::V4(ip)) => {
            if prefix > 32 {
                return false;
            }
            prefix_match(&net.octets(), &ip.octets(), prefix)
        }
        (IpAddr::V6(net), IpAddr::V6(ip)) => {
            if prefix > 128 {
                return false;
            }
            prefix_match(&net.octets(), &ip.octets(), prefix)
        }
        // An IPv4 rule does not cover an IPv6 peer, or the reverse.
        _ => false,
    }
}

/// Compare the first `prefix` bits of two addresses.
fn prefix_match(net: &[u8], ip: &[u8], prefix: u8) -> bool {
    let whole = (prefix / 8) as usize;
    let bits = prefix % 8;
    if net[..whole] != ip[..whole] {
        return false;
    }
    if bits == 0 {
        return true;
    }
    let mask = 0xffu8 << (8 - bits);
    net[whole] & mask == ip[whole] & mask
}

impl Default for Config {
    fn default() -> Self {
        Self {
            proxy: ProxyConfig {
                listen: ([127, 0, 0, 1], 8443).into(),
                max_connections: default_max_connections(),
                connection_timeout: default_connection_timeout(),
                allowed_sources: vec![],
                hello_max_skew_secs: default_hello_max_skew_secs(),
                hello_replay_cache_entries: default_hello_replay_cache_entries(),
                versions: default_versions(),
                client_handshakes_per_minute: default_client_handshakes_per_minute(),
                client_key_requests_per_minute: default_client_key_requests_per_minute(),
            },
            qkd: QkdConfig {
                vendor_api: "https://localhost:8080".to_string(),
                vendor_cert: None,
                vendor_api_key: None,
                api_version: default_qkd_api_version(),
                key_timeout: default_key_timeout(),
                max_key_size: default_max_key_size(),
                default_slave_sae_id: default_slave_sae_id(),
                default_master_sae_id: default_master_sae_id(),
                tls_verify: default_tls_verify(),
                declared_key_source: None,
                declared_qkd: false,
            },
            relay: RelayConfig::default(),
            security: SecurityConfig {
                pq_algorithm: default_pq_algorithm(),
                sig_algorithm: default_sig_algorithm(),
                authorized_keys: "/etc/pq-qkd-proxy/authorized_keys".to_string(),
                proxy_private_key: "/etc/pq-qkd-proxy/proxy.key".to_string(),
                key_store: None,
                suite_order_root: None,
                suite_order: None,
                suite_order_obeyed: None,
                proxy_certificate: "/etc/pq-qkd-proxy/proxy.cert".to_string(),
                audit_enabled: default_audit_enabled(),
                audit_log: default_audit_log(),
                audit_checkpoint_events: default_audit_checkpoint_events(),
                audit_checkpoint_secs: default_audit_checkpoint_secs(),
                key_rotation_hours: default_key_rotation_hours(),
            },
            performance: PerformanceConfig::default(),
        }
    }
}

impl Default for PerformanceConfig {
    fn default() -> Self {
        Self {
            worker_threads: default_worker_threads(),
            queue_size: default_queue_size(),
            cache_enabled: default_cache_enabled(),
            cache_ttl: default_cache_ttl(),
        }
    }
}

// Default value functions
fn default_max_connections() -> usize {
    100
}
fn default_connection_timeout() -> u64 {
    30
}
fn default_hello_max_skew_secs() -> u64 {
    120
}
fn default_versions() -> Vec<String> {
    vec![WIRE_3_2.to_string()]
}
fn default_client_handshakes_per_minute() -> u32 {
    30
}
fn default_client_key_requests_per_minute() -> u32 {
    120
}
fn default_hello_replay_cache_entries() -> usize {
    131_072
}
fn default_qkd_api_version() -> String {
    "1.1.1".to_string()
}
fn default_key_timeout() -> u64 {
    5
}
fn default_max_key_size() -> usize {
    1024 * 1024
} // 1MB
/// Refuse a vendor API URL whose host is not this machine.
///
/// The URL is parsed and its host compared: the name `localhost`, an IPv4
/// address in 127.0.0.0/8, or `::1`. A substring test is not enough:
/// `https://localhost.example.net` and `https://example.net/?localhost`
/// both contain "localhost" and both leave the machine.
///
/// `localhost` is resolved by the operating system. A hosts file that maps
/// it elsewhere is outside what this check can see.
pub fn check_vendor_api_is_loopback(vendor_api: &str) -> Result<()> {
    let url = reqwest::Url::parse(vendor_api)
        .with_context(|| format!("qkd.vendor_api is not a URL: {vendor_api:?}"))?;
    match url.scheme() {
        "https" | "http" => {}
        other => anyhow::bail!("qkd.vendor_api scheme must be https or http, got {other:?}"),
    }
    if !url.username().is_empty() || url.password().is_some() {
        anyhow::bail!("qkd.vendor_api must not carry a user name or password");
    }
    // host_str gives an IPv6 address in brackets; IpAddr parses it without.
    let local = match url.host_str() {
        Some(host) if host.eq_ignore_ascii_case("localhost") => true,
        Some(host) => host
            .trim_start_matches('[')
            .trim_end_matches(']')
            .parse::<IpAddr>()
            .map(|ip| ip.is_loopback())
            .unwrap_or(false),
        None => false,
    };
    if !local {
        anyhow::bail!(
            "QKD vendor API must be on localhost for security (host of {vendor_api:?} is not \
             localhost, 127.0.0.0/8 or ::1)"
        );
    }
    Ok(())
}

fn default_slave_sae_id() -> String {
    "default-slave".to_string()
}
fn default_tls_verify() -> bool {
    true
}
fn default_master_sae_id() -> String {
    "default-master".to_string()
}
fn default_pq_algorithm() -> String {
    "falcon512".to_string()
}
fn default_sig_algorithm() -> String {
    "sphincsplus".to_string()
}
fn default_audit_enabled() -> bool {
    true
}
fn default_audit_log() -> String {
    "/var/log/pq-qkd-proxy/audit.log".to_string()
}
fn default_audit_checkpoint_events() -> u64 {
    1000
}
fn default_audit_checkpoint_secs() -> u64 {
    300
}
fn default_key_rotation_hours() -> u64 {
    24
}
fn default_worker_threads() -> usize {
    4
}
fn default_queue_size() -> usize {
    1000
}
fn default_cache_enabled() -> bool {
    true
}
fn default_cache_ttl() -> u64 {
    300
} // 5 minutes

#[cfg(test)]
mod allowlist_and_relay_tests {
    use super::*;

    #[test]
    fn vendor_api_on_this_machine_is_accepted() {
        for ok in [
            "https://localhost:443",
            "https://LOCALHOST:8080/",
            "http://127.0.0.1:8080",
            "https://127.5.6.7",
            "https://[::1]:8443/api",
        ] {
            check_vendor_api_is_loopback(ok).unwrap_or_else(|e| panic!("{ok:?} refused: {e}"));
        }
    }

    #[test]
    fn vendor_api_elsewhere_is_refused() {
        for bad in [
            "https://localhost.example.net",
            "https://example.net/?localhost",
            "https://example.net/127.0.0.1",
            "https://127.0.0.1.example.net",
            "https://localhost@example.net",
            "https://user:pw@localhost",
            "https://10.0.0.1",
            "https://[::ffff:10.0.0.1]",
            "ftp://localhost",
            "localhost:443",
            "not a url",
            "",
        ] {
            assert!(
                check_vendor_api_is_loopback(bad).is_err(),
                "{bad:?} was accepted"
            );
        }
    }

    #[test]
    fn config_refuses_a_default_sae_id_that_could_steer_the_url() {
        let mut c = Config::default();
        c.qkd.default_slave_sae_id = "../status".to_string();
        assert!(c.validate().is_err());
        let mut c = Config::default();
        c.qkd.default_master_sae_id = "a?b".to_string();
        assert!(c.validate().is_err());
    }

    /// A config written before the [relay] section existed must still parse,
    /// with the relay off. If this breaks, every deployed gateway fails to
    /// start on upgrade.
    #[test]
    fn a_config_without_a_relay_section_still_parses() {
        let toml_src = r#"
[proxy]
listen = "127.0.0.1:8443"

[qkd]
vendor_api = "https://localhost:8080"
default_slave_sae_id = "sae-b"
default_master_sae_id = "sae-a"

[security]
pq_algorithm = "falcon512"
sig_algorithm = "sphincsplus"
authorized_keys = "/etc/pq-qkd-proxy/authorized_keys"
proxy_private_key = "/etc/pq-qkd-proxy/proxy.key"
proxy_certificate = "/etc/pq-qkd-proxy/proxy.crt"
audit_log = "/var/log/pq-qkd-proxy/audit.log"

[performance]
"#;
        let cfg: Config = toml::from_str(toml_src).expect("legacy config must parse");
        assert!(!cfg.relay.is_enabled(), "the relay must default to OFF");
    }

    /// `security.key_store` names the key store folder. A file written
    /// before the field existed parses with none, and a configuration with
    /// none writes no such line: nothing changes for an install that has no
    /// key store.
    #[test]
    fn the_key_store_folder_is_optional_and_is_under_security() {
        let file = |security_line: &str| {
            format!(
                r#"
[proxy]
listen = "127.0.0.1:8443"

[qkd]
vendor_api = "https://localhost:8080"
default_slave_sae_id = "sae-b"
default_master_sae_id = "sae-a"

[security]
authorized_keys = "/etc/pq-qkd-proxy/authorized_keys"
proxy_private_key = "/etc/pq-qkd-proxy/proxy.key"
proxy_certificate = "/etc/pq-qkd-proxy/proxy.crt"
{security_line}

[performance]
"#
            )
        };
        let without = Config::parse(&file("")).unwrap();
        assert_eq!(without.security.key_store, None);
        assert_eq!(Config::default().security.key_store, None);
        assert!(!toml::to_string(&without).unwrap().contains("key_store"));

        let with = Config::parse(&file(r#"key_store = "/etc/pq-qkd-proxy/keys""#)).unwrap();
        assert_eq!(
            with.security.key_store.as_deref(),
            Some("/etc/pq-qkd-proxy/keys")
        );
        // It comes back from what is written.
        let written = toml::to_string(&with).unwrap();
        assert_eq!(
            Config::parse(&written).unwrap().security.key_store,
            with.security.key_store
        );
        // The daemon's checks do not look at it, since the gateway loads no
        // key from it yet: with the field or without, they say the same of
        // this file (whose other paths are not on this machine).
        assert_eq!(
            with.validate().map_err(|e| format!("{e:#}")),
            without.validate().map_err(|e| format!("{e:#}"))
        );
        // It is a path, not a table or a number.
        assert!(Config::parse(&file("key_store = 7")).is_err());
    }

    /// The daemon and the key commands read the same file.
    #[test]
    fn the_configuration_path_has_one_default() {
        assert_eq!(DEFAULT_CONFIG_PATH, "/etc/pq-qkd-proxy/config.toml");
    }

    /// The same file, as a base for the tests of `proxy.versions`: `extra`
    /// goes under `[proxy]`.
    fn config_with_proxy_lines(extra: &str) -> Result<Config> {
        Config::parse(&format!(
            r#"
[proxy]
listen = "127.0.0.1:8443"
{extra}

[qkd]
vendor_api = "https://localhost:8080"
default_slave_sae_id = "sae-b"
default_master_sae_id = "sae-a"

[security]
pq_algorithm = "falcon512"
sig_algorithm = "sphincsplus"
authorized_keys = "/etc/pq-qkd-proxy/authorized_keys"
proxy_private_key = "/etc/pq-qkd-proxy/proxy.key"
proxy_certificate = "/etc/pq-qkd-proxy/proxy.crt"
audit_log = "/var/log/pq-qkd-proxy/audit.log"

[performance]
"#
        ))
    }

    /// Wire 2.1 is off unless the operator switches it on: in the built-in
    /// default, and in a file that says nothing about versions, which is
    /// every file written before the setting existed. Such a gateway serves
    /// 3.2 clients as before and refuses 2.1 clients after the upgrade.
    #[test]
    fn wire_2_1_is_off_by_default() {
        let built_in = Config::default();
        assert_eq!(built_in.proxy.versions, vec!["3.2".to_string()]);
        assert!(built_in.proxy.accepts_wire(WIRE_3_2));
        assert!(!built_in.proxy.accepts_wire(WIRE_2_1));
        built_in
            .proxy
            .validate_versions()
            .expect("the default is valid");

        let from_file = config_with_proxy_lines("").expect("a file without versions parses");
        assert_eq!(from_file.proxy.versions, vec!["3.2".to_string()]);
        assert!(!from_file.proxy.accepts_wire(WIRE_2_1));
    }

    /// Wire 4.0 is off in the built-in default and in a file that says
    /// nothing, and on only where the list names it. That a gateway which
    /// lists it can sign it is checked where the gateway starts
    /// (`proxy::open_wire4_keys`).
    #[test]
    fn wire_4_0_is_on_only_when_listed() {
        assert!(!Config::default().proxy.accepts_wire(WIRE_4_0));
        let from_file = config_with_proxy_lines("").unwrap();
        assert!(!from_file.proxy.accepts_wire(WIRE_4_0));

        let cfg = config_with_proxy_lines(r#"versions = ["3.2", "4.0"]"#).unwrap();
        cfg.proxy.validate_versions().expect("3.2 and 4.0 is valid");
        assert!(cfg.proxy.accepts_wire(WIRE_3_2));
        assert!(cfg.proxy.accepts_wire(WIRE_4_0));
        assert!(!cfg.proxy.accepts_wire(WIRE_2_1));

        let cfg = config_with_proxy_lines(r#"versions = ["4.0"]"#).unwrap();
        cfg.proxy.validate_versions().expect("4.0 alone is valid");
        for near in ["4", "4.00", "4.1", "v4.0", " 4.0"] {
            assert!(!cfg.proxy.accepts_wire(near), "{near:?} must not match");
        }
    }

    #[test]
    fn wire_2_1_is_on_only_when_listed() {
        let cfg = config_with_proxy_lines(r#"versions = ["3.2", "2.1"]"#).unwrap();
        cfg.proxy
            .validate_versions()
            .expect("both versions is valid");
        assert!(cfg.proxy.accepts_wire(WIRE_3_2));
        assert!(cfg.proxy.accepts_wire(WIRE_2_1));

        // A gateway may also be told to serve its legacy clients only.
        let cfg = config_with_proxy_lines(r#"versions = ["2.1"]"#).unwrap();
        cfg.proxy.validate_versions().expect("2.1 alone is valid");
        assert!(!cfg.proxy.accepts_wire(WIRE_3_2));
        assert!(cfg.proxy.accepts_wire(WIRE_2_1));

        // A version is matched exactly: nothing is on by prefix or by number.
        for near in ["2", "2.10", "3", "3.20", " 2.1", "2.1 ", "v2.1", ""] {
            assert!(!cfg.proxy.accepts_wire(near), "{near:?} must not match");
        }
    }

    /// Both per-client limits are on without any setting, in the built-in
    /// default and in a file that says nothing about them.
    #[test]
    fn the_client_limits_are_on_by_default() {
        for cfg in [Config::default(), config_with_proxy_lines("").unwrap()] {
            assert_eq!(cfg.proxy.client_handshakes_per_minute, 30);
            assert_eq!(cfg.proxy.client_key_requests_per_minute, 120);
            cfg.proxy.validate_client_limits().unwrap();
        }
        let cfg = config_with_proxy_lines(
            "client_handshakes_per_minute = 5\nclient_key_requests_per_minute = 7",
        )
        .unwrap();
        assert_eq!(cfg.proxy.client_handshakes_per_minute, 5);
        assert_eq!(cfg.proxy.client_key_requests_per_minute, 7);
        cfg.proxy.validate_client_limits().unwrap();
    }

    /// Zero is refused at startup: it would refuse every client, and it must
    /// not be read as "no limit".
    #[test]
    fn a_client_limit_of_zero_is_refused_at_startup() {
        for lines in [
            "client_handshakes_per_minute = 0",
            "client_key_requests_per_minute = 0",
        ] {
            let cfg = config_with_proxy_lines(lines).expect("the file itself parses");
            let err = cfg.proxy.validate_client_limits().unwrap_err().to_string();
            assert!(err.contains("is 0"), "{lines}: {err}");
            assert!(
                err.contains(lines.split(' ').next().unwrap()),
                "{lines}: {err}"
            );
            assert!(
                cfg.validate().is_err(),
                "{lines}: validate must refuse it too"
            );
        }
        // A negative number or a fraction is a parse error.
        assert!(config_with_proxy_lines("client_handshakes_per_minute = -1").is_err());
        assert!(config_with_proxy_lines("client_key_requests_per_minute = 1.5").is_err());
    }

    /// A list the gateway cannot serve is refused at startup, with the
    /// reason, and never read as "the default".
    #[test]
    fn a_bad_version_list_is_refused_at_startup() {
        for (lines, expected) in [
            (r#"versions = []"#, "is empty"),
            (r#"versions = ["3.1"]"#, "not a wire version"),
            (r#"versions = ["3.2", "2.0"]"#, "not a wire version"),
            (r#"versions = ["3.2", "4.1"]"#, "not a wire version"),
            (r#"versions = ["3.2", "5.0"]"#, "not a wire version"),
            (r#"versions = ["4.0", "4.0"]"#, "twice"),
            (r#"versions = ["3.2", "3.2"]"#, "twice"),
            (r#"versions = ["2.1", "3.2", "2.1"]"#, "twice"),
        ] {
            let cfg = config_with_proxy_lines(lines).expect("the file itself parses");
            let err = cfg
                .proxy
                .validate_versions()
                .expect_err("the list must be refused");
            assert!(err.to_string().contains(expected), "{lines}: {err}");
            // And `validate`, which the binary runs, stops on it.
            let err = cfg.validate().expect_err("validate must refuse it too");
            assert!(err.to_string().contains(expected), "{lines}: {err}");
        }
        // A value of the wrong type is a parse error.
        assert!(config_with_proxy_lines(r#"versions = "3.2""#).is_err());
        assert!(config_with_proxy_lines(r#"versions = [3.2]"#).is_err());
    }

    fn sock(s: &str) -> SocketAddr {
        format!("{s}:9999").parse().unwrap()
    }
    fn v6(s: &str) -> SocketAddr {
        format!("[{s}]:9999").parse().unwrap()
    }

    fn cfg_with_sources(sources: &[&str]) -> Config {
        let mut c = Config::default();
        c.proxy.allowed_sources = sources.iter().map(|s| s.to_string()).collect();
        c
    }

    // ---- the bug this replaced -------------------------------------------

    #[test]
    fn a_configured_allowlist_actually_excludes() {
        // Until 2026-09-08 this returned true unconditionally, so every
        // operator who configured an allowlist had none. This is the
        // regression test for that.
        let c = cfg_with_sources(&["10.0.0.0/8"]);
        assert!(c.is_allowed_source(&sock("10.1.2.3")));
        assert!(
            !c.is_allowed_source(&sock("192.168.1.1")),
            "an address outside every rule must be refused"
        );
    }

    #[test]
    fn an_empty_allowlist_still_means_no_restriction() {
        let c = cfg_with_sources(&[]);
        assert!(c.is_allowed_source(&sock("203.0.113.7")));
    }

    // ---- matching --------------------------------------------------------

    #[test]
    fn a_bare_address_is_an_exact_match() {
        let c = cfg_with_sources(&["203.0.113.7"]);
        assert!(c.is_allowed_source(&sock("203.0.113.7")));
        assert!(!c.is_allowed_source(&sock("203.0.113.8")));
    }

    #[test]
    fn cidr_boundaries_are_respected_on_non_byte_prefixes() {
        // /12 is the case a byte-wise comparison gets wrong.
        let c = cfg_with_sources(&["172.16.0.0/12"]);
        assert!(c.is_allowed_source(&sock("172.16.0.1")));
        assert!(c.is_allowed_source(&sock("172.31.255.254")));
        assert!(
            !c.is_allowed_source(&sock("172.32.0.1")),
            "172.32.0.1 is outside 172.16.0.0/12"
        );
        assert!(!c.is_allowed_source(&sock("172.15.255.255")));
    }

    #[test]
    fn a_zero_prefix_matches_everything_in_its_family() {
        let c = cfg_with_sources(&["0.0.0.0/0"]);
        assert!(c.is_allowed_source(&sock("1.2.3.4")));
        assert!(
            !c.is_allowed_source(&v6("2001:db8::1")),
            "an IPv4 rule must not cover an IPv6 peer"
        );
    }

    #[test]
    fn ipv6_is_matched_and_families_do_not_mix() {
        let c = cfg_with_sources(&["2001:db8::/32"]);
        assert!(c.is_allowed_source(&v6("2001:db8::1")));
        assert!(c.is_allowed_source(&v6("2001:db8:ffff::9")));
        assert!(!c.is_allowed_source(&v6("2001:db9::1")));
        assert!(
            !c.is_allowed_source(&sock("10.0.0.1")),
            "an IPv6 rule must not cover an IPv4 peer"
        );
    }

    #[test]
    fn several_rules_are_a_union() {
        let c = cfg_with_sources(&["10.0.0.0/8", "203.0.113.7", "2001:db8::/32"]);
        assert!(c.is_allowed_source(&sock("10.9.9.9")));
        assert!(c.is_allowed_source(&sock("203.0.113.7")));
        assert!(c.is_allowed_source(&v6("2001:db8::5")));
        assert!(!c.is_allowed_source(&sock("8.8.8.8")));
    }

    // ---- malformed entries must never widen access -----------------------

    #[test]
    fn a_malformed_entry_is_refused_rather_than_ignored() {
        // The dangerous failure would be treating an unparseable rule as a
        // wildcard. Each of these must match nothing.
        for bad in [
            "10.0.0.0/33",    // prefix too long for v4
            "2001:db8::/129", // prefix too long for v6
            "not-an-address",
            "10.0.0.0/abc",
            "",
            "   ",
        ] {
            let c = cfg_with_sources(&[bad]);
            assert!(
                !c.is_allowed_source(&sock("10.0.0.1")),
                "malformed entry {bad:?} must not admit anything"
            );
        }
    }

    #[test]
    fn one_bad_rule_does_not_disable_the_good_ones() {
        let c = cfg_with_sources(&["nonsense/99", "10.0.0.0/8"]);
        assert!(c.is_allowed_source(&sock("10.0.0.1")));
        assert!(!c.is_allowed_source(&sock("8.8.8.8")));
    }

    // ---- relay config ----------------------------------------------------

    #[test]
    fn relay_is_off_by_default_and_a_legacy_config_still_parses() {
        let c = Config::default();
        assert!(!c.relay.is_enabled());
        assert!(c.relay.validate().is_ok());
    }

    #[test]
    fn server_mode_requires_listen_and_backend() {
        let mut r = RelayConfig {
            standalone: false,
            mode: "server".into(),
            ..Default::default()
        };
        assert!(r.validate().is_err(), "no listen, no backend");
        r.listen = Some(sock("127.0.0.1"));
        assert!(r.validate().is_err(), "still no backend");
        r.backend = Some(sock("127.0.0.1"));
        assert!(r.validate().is_err(), "still no client allow-list");
        r.allow_any_client = true;
        assert!(r.validate().is_ok());
    }

    // ---- relay server client allow-list (Verifpal R1) ---------------------

    fn server_cfg() -> RelayConfig {
        RelayConfig {
            standalone: false,
            mode: "server".into(),
            listen: Some(sock("127.0.0.1")),
            backend: Some(sock("127.0.0.1")),
            ..Default::default()
        }
    }

    #[test]
    fn a_server_without_an_allow_list_is_refused_at_startup() {
        // The open relay is the R1 configuration. It must not start by
        // default, and the error must tell the operator what to do.
        let err = server_cfg().validate().unwrap_err().to_string();
        assert!(err.contains("relay.authorized_clients"), "got: {err}");
        assert!(err.contains("print-fingerprint"), "got: {err}");
    }

    #[test]
    fn a_server_with_a_valid_allow_list_starts_and_enforces_it() {
        let mut r = server_cfg();
        r.authorized_clients = vec![test_pin(), test_pin()];
        assert!(r.validate().is_ok());
        match r.client_policy().expect("policy") {
            crate::relay::ClientPolicy::Authorized(list) => assert_eq!(list.len(), 2),
            other => panic!("expected Authorized, got {other:?}"),
        }
    }

    #[test]
    fn a_malformed_allow_list_entry_is_refused_at_startup() {
        for bad in ["", "SHA3-256:", "SHA3-256:AAAA", "deadbeef"] {
            let mut r = server_cfg();
            r.authorized_clients = vec![test_pin(), bad.into()];
            let err = r.validate().unwrap_err().to_string();
            assert!(
                err.contains("relay.authorized_clients"),
                "{bad:?}: got: {err}"
            );
        }
    }

    #[test]
    fn allow_any_client_is_an_explicit_opt_out() {
        let mut r = server_cfg();
        r.allow_any_client = true;
        assert!(r.validate().is_ok());
        assert!(matches!(
            r.client_policy().expect("policy"),
            crate::relay::ClientPolicy::AnyClient
        ));
        // A non-empty allow-list wins over the opt-out.
        r.authorized_clients = vec![test_pin()];
        assert!(matches!(
            r.client_policy().expect("policy"),
            crate::relay::ClientPolicy::Authorized(_)
        ));
    }

    #[test]
    fn client_mode_requires_listen_and_remote() {
        let mut r = RelayConfig {
            standalone: false,
            mode: "client".into(),
            pin: Some(test_pin()),
            ..Default::default()
        };
        assert!(r.validate().is_err());
        r.listen = Some(sock("127.0.0.1"));
        assert!(r.validate().is_err(), "still no remote");
        r.remote = Some(sock("127.0.0.1"));
        assert!(r.validate().is_ok());
    }

    // ---- relay client pin (Verifpal F2) ----------------------------------

    /// A syntactically valid fingerprint for config tests: the pin of a fresh
    /// identity, in the exact form `--print-fingerprint` prints.
    fn test_pin() -> String {
        let id = crate::crypto::PqKeyExchange::new().expect("identity");
        crate::crypto::format_fingerprint(&id.identity_fingerprint())
    }

    fn client_cfg() -> RelayConfig {
        RelayConfig {
            standalone: false,
            mode: "client".into(),
            listen: Some(sock("127.0.0.1")),
            remote: Some(sock("127.0.0.1")),
            ..Default::default()
        }
    }

    #[test]
    fn a_client_without_a_pin_is_refused_at_startup() {
        // The unpinned client is the F2 configuration. It must not start by
        // default, and the error must tell the operator what to do.
        let err = client_cfg().validate().unwrap_err().to_string();
        assert!(err.contains("relay.pin"), "got: {err}");
        assert!(err.contains("print-fingerprint"), "got: {err}");
    }

    #[test]
    fn a_client_with_a_pin_starts_and_requires_it() {
        let mut r = client_cfg();
        r.pin = Some(test_pin());
        assert!(r.validate().is_ok());
        assert!(matches!(
            r.pin_policy().expect("policy"),
            crate::relay::PinPolicy::Require(_)
        ));
    }

    #[test]
    fn a_malformed_pin_is_refused_at_startup() {
        for bad in ["", "SHA3-256:", "SHA3-256:AAAA", "deadbeef"] {
            let mut r = client_cfg();
            r.pin = Some(bad.into());
            let err = r.validate().unwrap_err().to_string();
            assert!(err.contains("relay.pin"), "{bad:?}: got: {err}");
        }
    }

    #[test]
    fn allow_unpinned_is_an_explicit_opt_out() {
        let mut r = client_cfg();
        r.allow_unpinned = true;
        assert!(r.validate().is_ok());
        assert!(matches!(
            r.pin_policy().expect("policy"),
            crate::relay::PinPolicy::Unpinned
        ));
        // A pin, when present, wins over the opt-out.
        r.pin = Some(test_pin());
        assert!(matches!(
            r.pin_policy().expect("policy"),
            crate::relay::PinPolicy::Require(_)
        ));
    }

    // ---- tunnels under wire 4.0 (relay.handshake) --------------------------

    const A_PIN: &str = "SHA3-256:AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA";

    fn settings_file(name: &str, more: &str) -> String {
        let path = std::env::temp_dir().join(format!(
            "pqtg-tunnel-settings-{}-{name}.toml",
            std::process::id()
        ));
        std::fs::write(
            &path,
            format!(
                "gateway = \"127.0.0.1:9443\"\ntarget = \"{}\"\npins = [\"ml-dsa-87:{A_PIN}\"]\n\
                 key_store = \"/nowhere\"\n{more}",
                "7a".repeat(32)
            ),
        )
        .unwrap();
        path.to_string_lossy().into_owned()
    }

    #[test]
    fn the_handshake_of_a_tunnel_is_relay_7_unless_the_settings_say_4_0() {
        assert_eq!(RelayConfig::default().handshake, "relay-7");
        assert!(!RelayConfig::default().wire4().unwrap());
        for bad in ["", "4", "relay-8", "4.0 ", "RELAY-7"] {
            let r = RelayConfig {
                handshake: bad.into(),
                authorized_clients: vec![A_PIN.into()],
                ..server_cfg()
            };
            let err = r.validate().unwrap_err().to_string();
            assert!(err.contains("relay.handshake must be"), "{bad:?}: {err}");
        }
    }

    #[test]
    fn a_server_under_4_0_takes_its_clients_from_the_clients_file() {
        let server = || RelayConfig {
            handshake: "4.0".into(),
            ..server_cfg()
        };
        // No list of fingerprints is asked for: the clients are named in
        // the clients' file.
        server().validate().expect("a server under 4.0");
        for (r, word) in [
            (
                RelayConfig {
                    authorized_clients: vec![A_PIN.into()],
                    ..server()
                },
                "relay.authorized_clients has no meaning",
            ),
            (
                RelayConfig {
                    allow_any_client: true,
                    ..server()
                },
                "relay.allow_any_client has no meaning",
            ),
            (
                RelayConfig {
                    client_settings: Some("x".into()),
                    ..server()
                },
                "client_settings",
            ),
        ] {
            let err = match r.validate() {
                Ok(()) => panic!("taken: {word}"),
                Err(e) => e.to_string(),
            };
            assert!(err.contains(word), "{err}");
        }
        // It signs with a key of the key store: none named, no start.
        let c = Config {
            relay: server(),
            ..Default::default()
        };
        let err = c.validate().unwrap_err().to_string();
        assert!(err.contains("names no key store"), "{err}");
        // And relay-7 does not read a client's settings file.
        let r = RelayConfig {
            authorized_clients: vec![A_PIN.into()],
            client_settings: Some("x".into()),
            ..server_cfg()
        };
        assert!(r
            .validate()
            .unwrap_err()
            .to_string()
            .contains("client_settings"));
    }

    #[test]
    fn a_client_under_4_0_reads_its_settings_file_and_nothing_of_relay_7() {
        let client = |file: &str| RelayConfig {
            handshake: "4.0".into(),
            remote: None,
            client_settings: Some(file.into()),
            ..client_cfg()
        };
        let good = settings_file("good", "suites = [\"std-3\"]\n");
        client(&good).validate().expect("a client under 4.0");
        let settings = client(&good).tunnel_settings().unwrap();
        assert_eq!(settings.gateway, "127.0.0.1:9443");
        assert_eq!(settings.suites, ["std-3"]);

        let no_file = RelayConfig {
            client_settings: None,
            ..client(&good)
        };
        let err = no_file.validate().unwrap_err().to_string();
        assert!(err.contains("requires relay.client_settings"), "{err}");
        for (r, word) in [
            (
                RelayConfig {
                    pin: Some(A_PIN.into()),
                    ..client(&good)
                },
                "relay.pin has no meaning",
            ),
            (
                RelayConfig {
                    allow_unpinned: true,
                    ..client(&good)
                },
                "relay.allow_unpinned has no meaning",
            ),
            (
                RelayConfig {
                    remote: Some(sock("127.0.0.1")),
                    ..client(&good)
                },
                "relay.remote has no meaning",
            ),
            (
                client("/nowhere/at/all.toml"),
                "reading relay.client_settings",
            ),
            (
                client(&settings_file("typo", "suite = [\"std-3\"]\n")),
                "unknown field",
            ),
            (
                client(&settings_file(
                    "qkd",
                    "sae_id = \"sae-1\"\n[key_manager]\nurl = \"https://127.0.0.1:1\"\n",
                )),
                "takes no key from a key manager yet",
            ),
            (
                client(&settings_file(
                    "manager",
                    "[key_manager]\nurl = \"https://127.0.0.1:1\"\n",
                )),
                "takes no key from a key manager yet",
            ),
        ] {
            let err = match r.validate() {
                Ok(()) => panic!("taken: {word}"),
                Err(e) => format!("{e:#}"),
            };
            assert!(err.contains(word), "{word}: {err}");
        }
        // relay-7 reads no settings file.
        let r = RelayConfig {
            pin: Some(A_PIN.into()),
            client_settings: Some(good.clone()),
            ..client_cfg()
        };
        assert!(r
            .validate()
            .unwrap_err()
            .to_string()
            .contains("client_settings"));
        for name in ["good", "typo", "qkd", "manager"] {
            let _ = std::fs::remove_file(settings_file(name, ""));
        }
    }

    /// `relay.answer_switch`: a client whose tunnels open under 4.0 may set
    /// it, and nobody else. Left out, it is false.
    #[test]
    fn only_a_client_under_4_0_says_it_answers_asks_to_switch() {
        assert!(!RelayConfig::default().answer_switch);
        let relay: RelayConfig = toml::from_str("answer_switch = true\n").expect("parses");
        assert!(relay.answer_switch);
        let relay: RelayConfig = toml::from_str("mode = \"client\"\n").expect("parses");
        assert!(!relay.answer_switch);
        assert!(toml::from_str::<RelayConfig>("answer_switch = \"yes\"\n").is_err());

        let settings = settings_file("switch", "suites = [\"std-3\", \"std-5\"]\n");
        RelayConfig {
            handshake: "4.0".into(),
            remote: None,
            client_settings: Some(settings.clone()),
            answer_switch: true,
            ..client_cfg()
        }
        .validate()
        .expect("a client under 4.0 that answers asks to switch");
        let _ = std::fs::remove_file(settings);

        for (r, word) in [
            // A server, under 4.0 and under relay-7.
            (
                RelayConfig {
                    handshake: "4.0".into(),
                    answer_switch: true,
                    ..server_cfg()
                },
                "relay.answer_switch is set at a client",
            ),
            (
                RelayConfig {
                    authorized_clients: vec![A_PIN.into()],
                    answer_switch: true,
                    ..server_cfg()
                },
                "relay.answer_switch is set at a client",
            ),
            // A client under relay-7.
            (
                RelayConfig {
                    pin: Some(A_PIN.into()),
                    answer_switch: true,
                    ..client_cfg()
                },
                "relay.answer_switch has a meaning only when relay.handshake is \"4.0\"",
            ),
        ] {
            let err = match r.validate() {
                Ok(()) => panic!("taken: {word}"),
                Err(e) => e.to_string(),
            };
            assert!(err.contains(word), "{err}");
        }
    }

    #[test]
    fn an_unknown_relay_mode_is_refused_at_startup() {
        let r = RelayConfig {
            standalone: false,
            mode: "proxy".into(),
            ..Default::default()
        };
        let err = r.validate().unwrap_err().to_string();
        assert!(err.contains("relay.mode"), "got: {err}");
    }

    #[test]
    fn zero_max_connections_is_refused() {
        // A relay that accepts nothing would bind and then refuse every peer.
        let r = RelayConfig {
            standalone: false,
            mode: "server".into(),
            listen: Some(sock("127.0.0.1")),
            backend: Some(sock("127.0.0.1")),
            max_connections: 0,
            ..Default::default()
        };
        assert!(r.validate().is_err());
    }

    // ---- physical keys from a pad ([relay.physical]) ----------------------

    /// A temporary directory holding one fresh pad, removed on drop.
    struct PadDir(PathBuf);

    impl PadDir {
        fn new() -> Self {
            let dir =
                std::env::temp_dir().join(format!("pqtg-config-pad-{}", uuid::Uuid::new_v4()));
            std::fs::create_dir_all(&dir).unwrap();
            crate::physical_pad::generate(dir.join("link.pad"), 4).unwrap();
            Self(dir)
        }

        fn pad(&self) -> PathBuf {
            self.0.join("link.pad")
        }
    }

    impl Drop for PadDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn physical(pad: PathBuf, side: &str, policy: &str) -> Option<PhysicalConfig> {
        Some(PhysicalConfig {
            pad,
            side: side.into(),
            policy: policy.into(),
            ready_keys: crate::physical_pad::DEFAULT_READY_KEYS,
        })
    }

    fn pinned_client() -> RelayConfig {
        RelayConfig {
            pin: Some(test_pin()),
            ..client_cfg()
        }
    }

    #[test]
    fn without_a_physical_table_there_are_no_physical_keys() {
        let r = pinned_client();
        assert!(r.physical.is_none());
        assert!(r.physical_keys().expect("no table, no error").is_none());
        assert!(r.validate().is_ok());
    }

    /// The table exactly as an operator writes it, in a whole config file.
    #[test]
    fn a_physical_table_parses_and_opens_its_pad() {
        let dir = PadDir::new();
        let pin = test_pin();
        let toml_src = format!(
            r#"
[proxy]
listen = "127.0.0.1:8443"

[qkd]
vendor_api = "https://localhost:8080"

[security]
authorized_keys = "/etc/pq-qkd-proxy/authorized_keys"
proxy_private_key = "/etc/pq-qkd-proxy/proxy.key"
proxy_certificate = "/etc/pq-qkd-proxy/proxy.pub"

[relay]
mode = "client"
listen = "127.0.0.1:9444"
remote = "127.0.0.1:9443"
pin = "{pin}"

[relay.physical]
pad = '{}'
side = "b"
policy = "required"
"#,
            dir.pad().display()
        );
        let cfg: Config = toml::from_str(&toml_src).expect("parses");
        cfg.relay.validate().expect("valid");
        let (pad, policy) = cfg.relay.physical_keys().unwrap().expect("configured");
        assert_eq!(policy, PhysicalKeyPolicy::Required);
        assert_eq!(pad.side(), PadSide::B);
        assert_eq!(pad.remaining(), 4);

        // A misspelt field is refused rather than ignored.
        let misspelt = toml_src.replace("policy = \"required\"", "polcy = \"required\"");
        assert!(toml::from_str::<Config>(&misspelt).is_err());
    }

    /// `RelayConfig` ignores keys it does not know, so a misspelt table name
    /// would turn physical keys off without a word. `Config::parse`, which
    /// `Config::load` uses, refuses any table under `[relay]` but
    /// `[relay.physical]`.
    #[test]
    fn a_misspelt_physical_table_is_refused() {
        let pin = test_pin();
        let file = |relay_tail: &str| {
            format!(
                r#"
[proxy]
listen = "127.0.0.1:8443"

[qkd]
vendor_api = "https://localhost:8080"

[security]
authorized_keys = "/etc/pq-qkd-proxy/authorized_keys"
proxy_private_key = "/etc/pq-qkd-proxy/proxy.key"
proxy_certificate = "/etc/pq-qkd-proxy/proxy.pub"

[relay]
mode = "client"
listen = "127.0.0.1:9444"
remote = "127.0.0.1:9443"
pin = "{pin}"
{relay_tail}
"#
            )
        };
        let fields = "pad = \"/etc/pq-qkd-proxy/link.pad\"\nside = \"b\"\npolicy = \"required\"";
        let right = Config::parse(&file(&format!("\n[relay.physical]\n{fields}\n")))
            .expect("the table spelt right");
        assert!(right.relay.physical.is_some());

        for wrong in [
            format!("\n[relay.phyiscal]\n{fields}\n"),
            format!("phyiscal = {{ {} }}", fields.replace('\n', ", ")),
            format!("\n[[relay.physical_keys]]\n{fields}\n"),
        ] {
            let err = Config::parse(&file(&wrong)).unwrap_err().to_string();
            assert!(err.contains("unknown table relay.phy"), "{wrong}: {err}");
        }

        // A scalar it does not know is still ignored, as before.
        let cfg = Config::parse(&file("enabled = true")).expect("a scalar");
        assert!(cfg.relay.physical.is_none());
    }

    /// The deploy examples set `enabled = true` under `[relay]`, a key
    /// `RelayConfig` has no field for. They must still parse.
    #[test]
    fn the_deploy_examples_still_parse() {
        for example in [
            "examples/deploy/relay-server.toml",
            "examples/deploy/relay-client.toml",
        ] {
            let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(example);
            let text = std::fs::read_to_string(&path).unwrap();
            let cfg = Config::parse(&text).unwrap_or_else(|e| panic!("{example}: {e:#}"));
            assert!(cfg.relay.is_enabled(), "{example}");
        }
    }

    #[test]
    fn side_and_policy_must_be_spelt_out() {
        let dir = PadDir::new();
        for (side, policy, expect) in [
            ("c", "required", "relay.physical.side"),
            ("A", "required", "relay.physical.side"),
            ("a", "off", "relay.physical.policy"),
            ("a", "Required", "relay.physical.policy"),
        ] {
            let r = RelayConfig {
                physical: physical(dir.pad(), side, policy),
                ..pinned_client()
            };
            let err = r.validate().unwrap_err().to_string();
            assert!(err.contains(expect), "{side}/{policy}: {err}");
        }
        let r = RelayConfig {
            physical: physical(dir.pad(), "a", "preferred"),
            ..pinned_client()
        };
        assert_eq!(
            r.physical_keys().unwrap().unwrap().1,
            PhysicalKeyPolicy::Preferred
        );
    }

    /// `ready_keys`: 4 when not written, 0 for no pool, at most 64. The pad
    /// opened at startup carries it; nothing is drawn until a session needs
    /// a key, so the check at load (`validate`) erases nothing.
    #[test]
    fn ready_keys_defaults_to_four_and_is_bounded() {
        let dir = PadDir::new();
        let pin = test_pin();
        let file = |ready: &str| {
            format!(
                r#"
[proxy]
listen = "127.0.0.1:8443"

[qkd]
vendor_api = "https://localhost:8080"

[security]
authorized_keys = "/etc/pq-qkd-proxy/authorized_keys"
proxy_private_key = "/etc/pq-qkd-proxy/proxy.key"
proxy_certificate = "/etc/pq-qkd-proxy/proxy.pub"

[relay]
mode = "client"
listen = "127.0.0.1:9444"
remote = "127.0.0.1:9443"
pin = "{pin}"

[relay.physical]
pad = '{}'
side = "a"
policy = "required"
{ready}
"#,
                dir.pad().display()
            )
        };
        let before = std::fs::read(dir.pad()).unwrap();
        for (line, want) in [
            ("", crate::physical_pad::DEFAULT_READY_KEYS),
            ("ready_keys = 0", 0),
            ("ready_keys = 64", 64),
        ] {
            let cfg = Config::parse(&file(line)).expect("parses");
            cfg.relay.validate().expect("valid");
            assert_eq!(cfg.relay.physical.as_ref().unwrap().ready_keys, want);
            let (pad, _) = cfg.relay.physical_keys().unwrap().expect("configured");
            assert_eq!(pad.ready_keys(), want, "{line:?}");
            assert_eq!(pad.remaining(), 4, "{line:?}: nothing drawn");
        }
        assert_eq!(DEFAULT_READY, 4);
        assert_eq!(
            std::fs::read(dir.pad()).unwrap(),
            before,
            "opening and checking the pad erased nothing"
        );
        let cfg = Config::parse(&file("ready_keys = 65")).expect("parses");
        let err = cfg.relay.validate().unwrap_err().to_string();
        assert!(err.contains("relay.physical.ready_keys"), "{err}");
    }

    const DEFAULT_READY: usize = crate::physical_pad::DEFAULT_READY_KEYS;

    /// `commit_window_ms`: 100 when not written, 0 allowed (for tests), at
    /// most 10,000; checked at load in both modes.
    #[test]
    fn the_commit_window_defaults_to_100_ms_and_is_bounded() {
        let r = pinned_client();
        assert_eq!(r.commit_window_ms, 100);
        assert_eq!(
            r.commit_window().unwrap(),
            std::time::Duration::from_millis(100)
        );
        assert_eq!(crate::relay::DEFAULT_COMMIT_WINDOW.as_millis(), 100);
        for (ms, ok) in [(0, true), (1, true), (10_000, true), (10_001, false)] {
            for base in [pinned_client(), {
                let mut s = server_cfg();
                s.authorized_clients = vec![test_pin()];
                s
            }] {
                let r = RelayConfig {
                    commit_window_ms: ms,
                    ..base
                };
                let result = r.validate();
                assert_eq!(result.is_ok(), ok, "{ms} ms: {result:?}");
                if !ok {
                    assert!(
                        result.unwrap_err().to_string().contains("commit_window_ms"),
                        "{ms} ms"
                    );
                }
            }
        }
        // Written in a file, under [relay].
        let file = format!(
            r#"
[proxy]
listen = "127.0.0.1:8443"

[qkd]
vendor_api = "https://localhost:8080"

[security]
authorized_keys = "/etc/pq-qkd-proxy/authorized_keys"
proxy_private_key = "/etc/pq-qkd-proxy/proxy.key"
proxy_certificate = "/etc/pq-qkd-proxy/proxy.pub"

[relay]
mode = "client"
listen = "127.0.0.1:9444"
remote = "127.0.0.1:9443"
pin = "{}"
commit_window_ms = 250
"#,
            test_pin()
        );
        let cfg = Config::parse(&file).expect("parses");
        assert_eq!(
            cfg.relay.commit_window().unwrap(),
            std::time::Duration::from_millis(250)
        );
    }

    #[test]
    fn a_missing_or_damaged_pad_is_refused_at_startup() {
        let dir = PadDir::new();
        let missing = RelayConfig {
            physical: physical(dir.0.join("absent.pad"), "a", "required"),
            ..pinned_client()
        };
        let err = missing.validate().unwrap_err().to_string();
        assert!(err.contains("relay.physical.pad"), "{err}");

        // Cut short by one byte.
        let bytes = std::fs::read(dir.pad()).unwrap();
        std::fs::write(dir.pad(), &bytes[..bytes.len() - 1]).unwrap();
        let damaged = RelayConfig {
            physical: physical(dir.pad(), "a", "required"),
            ..pinned_client()
        };
        let err = damaged.validate().unwrap_err().to_string();
        assert!(err.contains("truncated"), "{err}");
    }

    #[test]
    fn a_server_with_a_pad_admits_exactly_one_client() {
        let dir = PadDir::new();
        let mut r = server_cfg();
        r.physical = physical(dir.pad(), "a", "required");

        r.authorized_clients = vec![test_pin(), test_pin()];
        let err = r.validate().unwrap_err().to_string();
        assert!(err.contains("exactly one entry"), "{err}");

        r.authorized_clients = vec![test_pin()];
        r.allow_any_client = true;
        let err = r.validate().unwrap_err().to_string();
        assert!(err.contains("allow_any_client"), "{err}");

        r.allow_any_client = false;
        assert!(r.validate().is_ok());
    }

    #[test]
    fn an_unpinned_client_cannot_use_a_pad() {
        let dir = PadDir::new();
        let r = RelayConfig {
            allow_unpinned: true,
            physical: physical(dir.pad(), "b", "required"),
            ..pinned_client()
        };
        let err = r.validate().unwrap_err().to_string();
        assert!(err.contains("allow_unpinned"), "{err}");
    }

    #[test]
    fn a_pad_with_the_relay_off_is_refused() {
        let dir = PadDir::new();
        let r = RelayConfig {
            physical: physical(dir.pad(), "a", "required"),
            ..Default::default()
        };
        let err = r.validate().unwrap_err().to_string();
        assert!(err.contains("relay.mode is \"off\""), "{err}");
    }

    #[test]
    fn validation_leaves_the_pad_free_for_the_relay() {
        // validate() opens the pad; the relay opens it again at startup, and
        // the second open must not find the first one's lock.
        let dir = PadDir::new();
        let r = RelayConfig {
            physical: physical(dir.pad(), "a", "required"),
            ..pinned_client()
        };
        r.validate().unwrap();
        let held = r.physical_keys().unwrap().expect("configured");
        let err = r.validate().unwrap_err().to_string();
        assert!(err.contains("already open"), "{err}");
        drop(held);
        assert!(r.validate().is_ok());
    }
}

#[cfg(test)]
mod declared_key_source_tests {
    use super::*;

    #[test]
    fn a_config_that_declares_nothing_says_only_key_manager() {
        let c = Config::default();
        assert_eq!(c.qkd.declared_key_source, None);
        assert!(!c.qkd.declared_qkd);
        assert_eq!(UNDECLARED_KEY_SOURCE, "key-manager");
    }

    #[test]
    fn the_two_declarations_are_read_from_the_qkd_section() {
        let toml_src = r#"
[proxy]
listen = "127.0.0.1:8443"

[qkd]
vendor_api = "https://localhost:8080"
declared_key_source = "QKD system of site 102"
declared_qkd = true

[security]
pq_algorithm = "falcon512"
sig_algorithm = "sphincsplus"
authorized_keys = "/etc/pq-qkd-proxy/authorized_keys"
proxy_private_key = "/etc/pq-qkd-proxy/proxy.key"
proxy_certificate = "/etc/pq-qkd-proxy/proxy.crt"

[performance]
"#;
        let c = Config::parse(toml_src).expect("the configuration parses");
        assert_eq!(
            c.qkd.declared_key_source.as_deref(),
            Some("QKD system of site 102")
        );
        assert!(c.qkd.declared_qkd);
        // A configuration written before these two settings existed parses
        // with neither.
        let older = toml_src
            .replace("declared_key_source = \"QKD system of site 102\"\n", "")
            .replace("declared_qkd = true\n", "");
        let c = Config::parse(&older).expect("the older configuration parses");
        assert_eq!(c.qkd.declared_key_source, None);
        assert!(!c.qkd.declared_qkd);
    }

    #[test]
    fn a_declared_source_is_short_printable_and_written_one_way() {
        for ok in [
            "Q",
            "QKD system of site 102",
            "stand-in, random keys (bench)",
            &"x".repeat(64),
        ] {
            check_declared_key_source(ok).unwrap_or_else(|e| panic!("{ok:?} refused: {e}"));
        }
        for bad in [
            "",
            " ",
            " leading",
            "trailing ",
            "two\nlines",
            "tab\there",
            "escape\u{1b}[31m",
            "clé quantique",
            &"x".repeat(65),
        ] {
            assert!(
                check_declared_key_source(bad).is_err(),
                "{bad:?} was accepted"
            );
        }
    }

    #[test]
    fn the_start_refuses_a_declared_source_that_breaks_the_rule() {
        let mut c = Config::default();
        c.qkd.declared_key_source = Some("two\nlines".to_string());
        let refusal = c.validate().expect_err("refused");
        assert!(format!("{refusal:#}").contains("declared_key_source"));
    }
}
