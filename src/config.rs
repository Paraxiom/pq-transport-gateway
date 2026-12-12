//! Configuration management for PQ-QKD-Proxy

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::net::{IpAddr, SocketAddr};
use std::path::Path;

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
            if v != WIRE_3_2 && v != WIRE_2_1 {
                anyhow::bail!(
                    "proxy.versions: {v:?} is not a wire version this gateway speaks \
                     (\"{WIRE_3_2}\", and \"{WIRE_2_1}\" for clients that cannot move yet)"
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
    /// line carries a ~17 KB SLH-DSA-Shake128f signature (~23 KB as base64).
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
    /// minute. A client is a fingerprint of `authorized_clients`, or a source
    /// address where `allow_any_client` is set. Default 600: a bound on
    /// abuse, far above what a client that redials needs.
    #[serde(default = "default_relay_client_handshakes_per_minute")]
    pub client_handshakes_per_minute: u32,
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
        }
    }
}

impl RelayConfig {
    pub fn is_enabled(&self) -> bool {
        self.mode != "off"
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

    /// Reject a relay configuration that cannot work, at startup rather than on
    /// the first connection. A relay that binds and then fails every request is
    /// worse than one that refuses to start.
    pub fn validate(&self) -> Result<()> {
        match self.mode.as_str() {
            "off" => Ok(()),
            "server" => {
                if self.listen.is_none() {
                    anyhow::bail!("relay.mode = \"server\" requires relay.listen");
                }
                if self.client_handshakes_per_minute == 0 {
                    anyhow::bail!(
                        "relay.client_handshakes_per_minute is 0, which refuses every client"
                    );
                }
                if self.backend.is_none() {
                    anyhow::bail!("relay.mode = \"server\" requires relay.backend");
                }
                if self.max_connections == 0 {
                    anyhow::bail!("relay.max_connections must be greater than zero");
                }
                // Refuse a missing or malformed allow-list at startup, not on
                // the first connection.
                self.client_policy().map(|_| ())
            }
            "client" => {
                if self.listen.is_none() {
                    anyhow::bail!("relay.mode = \"client\" requires relay.listen");
                }
                if self.remote.is_none() {
                    anyhow::bail!("relay.mode = \"client\" requires relay.remote");
                }
                // Refuse a missing or malformed pin at startup, not on the
                // first connection.
                self.pin_policy().map(|_| ())
            }
            other => anyhow::bail!(
                "relay.mode must be \"off\", \"server\" or \"client\", got \"{other}\""
            ),
        }
    }
}

impl Config {
    pub fn load<P: AsRef<Path>>(path: P) -> Result<Self> {
        let content = std::fs::read_to_string(path).context("Failed to read configuration file")?;

        let config: Config = toml::from_str(&content).context("Failed to parse configuration")?;

        config.validate()?;

        Ok(config)
    }

    pub fn validate(&self) -> Result<()> {
        self.relay.validate()?;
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
            },
            relay: RelayConfig::default(),
            security: SecurityConfig {
                pq_algorithm: default_pq_algorithm(),
                sig_algorithm: default_sig_algorithm(),
                authorized_keys: "/etc/pq-qkd-proxy/authorized_keys".to_string(),
                proxy_private_key: "/etc/pq-qkd-proxy/proxy.key".to_string(),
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

    /// The same file, as a base for the tests of `proxy.versions`: `extra`
    /// goes under `[proxy]`.
    fn config_with_proxy_lines(extra: &str) -> Result<Config> {
        let text = format!(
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
        );
        Ok(toml::from_str::<Config>(&text)?)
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
            (r#"versions = ["3.2", "4.0"]"#, "not a wire version"),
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
}
