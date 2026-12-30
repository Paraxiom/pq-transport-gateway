//! Authentication and authorization

use crate::config::{Config, WIRE_2_1, WIRE_3_2};
use crate::crypto::HandshakeVersion;
use crate::policy::{self, ClientRegistry};
use anyhow::{anyhow, Context, Result};
use base64::{engine::general_purpose, Engine as _};
use std::collections::HashMap;
use std::path::Path;
use tracing::{info, warn};

/// Authenticator for client connections
#[allow(dead_code)] // `from_keys`, `authorized_count`, `check_permission` are
                    // public API surface used by tests and future
                    // programmatic-config callers.
pub struct Authenticator {
    authorized_keys: HashMap<String, AuthorizedKey>,
    /// The clients of the next wire version, read from the same file
    /// (`src/policy.rs`). No handshake is checked against it yet.
    registry: ClientRegistry,
    /// The lines of today's wire versions that did not read, and why. They
    /// authorize nobody. (The registry keeps its own: `registry.refused()`.)
    refused: Vec<policy::Refusal>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)] // permissions + comment are surfaced to users via
                    // logging and future per-method authz (issue #8 §4)
pub struct AuthorizedKey {
    pub key_id: String,
    pub falcon_public_key: Vec<u8>,
    pub sphincs_public_key: Vec<u8>,
    pub permissions: Vec<String>,
    pub comment: String,
    /// The one wire version this key may speak: 3.2, unless its line carries
    /// `wire=2.1`. A key never opens both doors: a key request signed in a
    /// 3.2 session would otherwise be accepted again in a 2.1 session, whose
    /// hello anyone can send in this client's name.
    pub wire: HandshakeVersion,
    /// The SAE IDs this key may name in a hello, from `sae=a,b` on its line.
    /// Empty when the line has no such option: the key then gets no QKD key,
    /// and a hello from it that names an SAE is refused. Without this list
    /// any authorized client could name any SAE and use up the keys of
    /// another client.
    pub sae_ids: Vec<String>,
}

impl AuthorizedKey {
    /// May this key name `sae_id` in a hello? Exact match with an entry of
    /// its own list.
    pub fn may_name_sae(&self, sae_id: &str) -> bool {
        self.sae_ids.iter().any(|s| s == sae_id)
    }
}

impl Authenticator {
    pub fn new(config: &Config) -> Result<Self> {
        let path = &config.security.authorized_keys;
        if !Path::new(path).exists() {
            warn!("Authorized keys file not found: {}", path);
            return Ok(Self::read(config, ""));
        }
        let content = std::fs::read_to_string(path)
            .with_context(|| format!("reading the authorized keys file {path}"))?;
        Ok(Self::read(config, &content))
    }

    /// Who `content`, the text of a clients' file, lets in. The file is read
    /// once and both kinds of line are taken from that one reading, so the
    /// two never come from two states of a file that is being written.
    pub fn read(config: &Config, content: &str) -> Self {
        let (authorized_keys, refused) = Self::parse_authorized_keys(content);

        info!("Loaded {} authorized keys", authorized_keys.len());

        // The lines of the next wire version, from the same text. What does
        // not read is refused and said here; it authorizes nobody.
        let registry = ClientRegistry::parse(content);
        for refusal in registry.refused() {
            warn!(
                "authorized_keys line {} is refused: {}",
                refusal.line, refusal.reason
            );
        }
        if registry.key_count() > 0 {
            info!(
                "Wire 4.0: {} client(s) with {} key(s) registered ({})",
                registry.clients().count(),
                registry.key_count(),
                if config.proxy.accepts_wire(crate::config::WIRE_4_0) {
                    "on: proxy.versions lists 4.0"
                } else {
                    "off: proxy.versions does not list 4.0, so none of them is let in"
                }
            );
        }
        // The default is std-5, ML-DSA-87: who is let in with the lighter
        // suite is said at every start, and so is every registered key that
        // no suite of its client's list lets in.
        for (name, lighter, both) in registry.lighter_clients() {
            info!(
                "Wire 4.0: {}",
                crate::policy::lighter_note(name, lighter, both)
            );
        }
        let tunnel_clients = registry.tunnel_clients();
        if !tunnel_clients.is_empty() {
            info!(
                "Wire 4.0: may open a tunnel (tunnel=yes), where relay.handshake is \"4.0\": {}",
                tunnel_clients.join(", ")
            );
        }
        for (client, key) in registry.keys_that_cannot_sign_in() {
            warn!(
                "authorized_keys {}",
                crate::policy::cannot_sign_in_note(client, key)
            );
        }

        Self {
            authorized_keys,
            registry,
            refused,
        }
    }

    /// Every line of the file that did not read, of either kind, in the
    /// order of the lines, with the reason. None of them lets anybody in.
    pub fn refused_lines(&self) -> Vec<policy::Refusal> {
        let mut all: Vec<policy::Refusal> = self
            .refused
            .iter()
            .chain(self.registry.refused())
            .cloned()
            .collect();
        all.sort_by_key(|refusal| refusal.line);
        all
    }

    /// Today's authorized keys, in no particular order.
    pub fn keys(&self) -> impl Iterator<Item = &AuthorizedKey> {
        self.authorized_keys.values()
    }

    /// The clients of the next wire version (`src/policy.rs`).
    #[allow(dead_code)] // read by `--print-policy` and the tests; no handshake yet
    pub fn client_registry(&self) -> &ClientRegistry {
        &self.registry
    }

    /// Construct an Authenticator from an explicit list of keys, bypassing
    /// file I/O. Used by tests and by future programmatic-config callers.
    #[allow(dead_code)] // public test helper / programmatic-config API
    pub fn from_keys(keys: Vec<AuthorizedKey>) -> Self {
        let map = keys.into_iter().map(|k| (k.key_id.clone(), k)).collect();
        Self {
            authorized_keys: map,
            registry: ClientRegistry::default(),
            refused: Vec::new(),
        }
    }

    /// Number of currently-authorized keys. Used by audit/logging.
    #[allow(dead_code)] // surfaced via future audit-log enrichment
    pub fn authorized_count(&self) -> usize {
        self.authorized_keys.len()
    }

    /// Number of authorized keys registered for this wire version.
    pub fn count_for_wire(&self, wire: HandshakeVersion) -> usize {
        self.authorized_keys
            .values()
            .filter(|k| k.wire == wire)
            .count()
    }

    /// Number of authorized keys that may ask for a QKD key: those whose
    /// line lists at least one SAE ID.
    pub fn count_with_sae_ids(&self) -> usize {
        self.authorized_keys
            .values()
            .filter(|k| !k.sae_ids.is_empty())
            .count()
    }

    /// The SAE IDs listed by more than one key, each with the number of keys
    /// that list it, sorted by name. Each of those keys can use up that
    /// SAE's keys, so the operator is told at startup.
    pub fn shared_sae_ids(&self) -> Vec<(String, usize)> {
        let mut owners: HashMap<&str, usize> = HashMap::new();
        for key in self.authorized_keys.values() {
            for sae in &key.sae_ids {
                *owners.entry(sae.as_str()).or_insert(0) += 1;
            }
        }
        let mut shared: Vec<(String, usize)> = owners
            .into_iter()
            .filter(|(_, n)| *n > 1)
            .map(|(sae, n)| (sae.to_string(), n))
            .collect();
        shared.sort();
        shared
    }

    #[cfg(test)]
    fn load_authorized_keys(path: &str) -> Result<HashMap<String, AuthorizedKey>> {
        if !Path::new(path).exists() {
            warn!("Authorized keys file not found: {}", path);
            return Ok(HashMap::new());
        }

        let content = std::fs::read_to_string(path)?;
        Ok(Self::parse_authorized_keys(&content).0)
    }

    /// The keys of today's wire versions in the text of a clients' file, and
    /// the lines of that kind that did not read. A line that does not read
    /// authorizes nobody; it is said in the log, and returned so that a
    /// reload can refuse a file that holds one (`src/reload.rs`).
    fn parse_authorized_keys(
        content: &str,
    ) -> (HashMap<String, AuthorizedKey>, Vec<policy::Refusal>) {
        let mut keys = HashMap::new();
        let mut refused = Vec::new();
        let mut refuse = |line_no: usize, reason: String| {
            warn!("Invalid authorized_keys line {}: {}", line_no + 1, reason);
            refused.push(policy::Refusal {
                line: line_no + 1,
                reason,
            });
        };

        for (line_no, line) in content.lines().enumerate() {
            let line = line.trim();

            // Skip empty lines and comments
            if line.is_empty() || line.starts_with('#') {
                continue;
            }

            // Parse line: algorithm key_data [perm=a,b] [wire=2.1] [sae=a,b] comment
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts
                .first()
                .is_some_and(|first| policy::claims_line(first))
            {
                // A line of the next wire version, whatever its length: the
                // client registry reads it and reports on it.
                continue;
            }
            if parts.len() < 3 {
                refuse(line_no, "too few fields".to_string());
                continue;
            }

            let algorithm = parts[0];
            if algorithm != "falcon512+slh-dsa-shake128f" && algorithm != "falcon512+sphincs+" {
                refuse(line_no, format!("unsupported algorithm {algorithm}"));
                continue;
            }

            // Parse base64 encoded keys
            let key_data = parts[1];
            let decoded = match general_purpose::STANDARD.decode(key_data) {
                Ok(d) => d,
                Err(e) => {
                    refuse(line_no, format!("invalid base64: {e}"));
                    continue;
                }
            };

            // Expected format: falcon_vk(897) || slh_dsa_shake128f_vk(32)
            // Falcon-512 verification key = 897 bytes
            // SLH-DSA-Shake128f verification key = 32 bytes (PK_seed ‖ PK_root, each 16 bytes)
            // The two lengths are the crate's own (`src/crypto.rs`, which
            // reads the first from the registry).
            const FALCON_VK_LEN: usize = crate::crypto::FALCON_512_VK_LEN;
            const SLH_DSA_VK_LEN: usize = crate::crypto::SLH_DSA_SHAKE128F_VK_LEN;
            if decoded.len() < FALCON_VK_LEN + SLH_DSA_VK_LEN {
                refuse(line_no, "invalid key length".to_string());
                continue;
            }

            let falcon_pk = decoded[..FALCON_VK_LEN].to_vec();
            let sphincs_pk = decoded[FALCON_VK_LEN..FALCON_VK_LEN + SLH_DSA_VK_LEN].to_vec();

            // Options, in any order, then the comment. A line whose
            // options cannot be read is dropped, like any other malformed
            // line: the key is then not authorized at all, which fails
            // closed. In particular a mistyped `wire=` never turns into the
            // default, and a malformed `sae=` never turns into another SAE.
            let options = match parse_options(&parts[2..]) {
                Ok(o) => o,
                Err(e) => {
                    refuse(line_no, e.to_string());
                    continue;
                }
            };
            let permissions = options
                .permissions
                .unwrap_or_else(|| vec!["read".to_string()]);
            let wire = options.wire.unwrap_or(HandshakeVersion::V3);
            let sae_ids = options.sae_ids.unwrap_or_default();
            if wire == HandshakeVersion::V2 && !sae_ids.is_empty() {
                warn!(
                    "authorized_keys line {}: sae= has no effect on a wire {WIRE_2_1} key, \
                     whose hello names no SAE",
                    line_no + 1
                );
            }
            let comment = parts[2 + options.consumed..].join(" ");

            // One key, one line. `verify_client` takes the first line it
            // finds for a key, in the map's order, which changes from one
            // start to the next: with a key on two lines, which options
            // applied (`sae=`, `wire=`) was a matter of chance. The first
            // line now stands and a later one is dropped, like any other
            // line that cannot be used.
            if let Some(first) = keys.values().find(|k: &&AuthorizedKey| {
                k.falcon_public_key == falcon_pk && k.sphincs_public_key == sphincs_pk
            }) {
                warn!(
                    "authorized_keys line {}: this key is already authorized by an earlier \
                     line, as {}, and that line's options apply; this line is ignored. Keep \
                     one line for each key",
                    line_no + 1,
                    first.key_id
                );
                continue;
            }

            let key_id = format!("key-{line_no}");

            keys.insert(
                key_id.clone(),
                AuthorizedKey {
                    key_id,
                    falcon_public_key: falcon_pk,
                    sphincs_public_key: sphincs_pk,
                    permissions,
                    comment,
                    wire,
                    sae_ids,
                },
            );
        }

        (keys, refused)
    }

    pub fn verify_client(&self, falcon_pk: &[u8], sphincs_pk: &[u8]) -> Result<&AuthorizedKey> {
        for auth_key in self.authorized_keys.values() {
            if auth_key.falcon_public_key == falcon_pk && auth_key.sphincs_public_key == sphincs_pk
            {
                return Ok(auth_key);
            }
        }
        Err(anyhow!("Unauthorized client key"))
    }

    /// Check whether an `AuthorizedKey` has a given permission. Currently
    /// used only by tests; the proxy's per-method authz lives in issue
    /// #8 §4 (RFC for the generalized PQ reverse proxy).
    #[allow(dead_code)]
    pub fn check_permission(&self, auth_key: &AuthorizedKey, permission: &str) -> bool {
        auth_key.permissions.contains(&permission.to_string())
            || auth_key.permissions.contains(&"*".to_string())
    }
}

/// The options of an `authorized_keys` line: what follows the key and comes
/// before the comment.
struct LineOptions {
    permissions: Option<Vec<String>>,
    wire: Option<HandshakeVersion>,
    sae_ids: Option<Vec<String>>,
    /// How many tokens were options; the comment starts after them.
    consumed: usize,
}

/// Read `perm=a,b`, `wire=2.1` (or `wire=3.2`) and `sae=a,b` from the start
/// of `tokens`, in any order, each at most once. The first token that is
/// none of them ends the options.
fn parse_options(tokens: &[&str]) -> Result<LineOptions> {
    let mut options = LineOptions {
        permissions: None,
        wire: None,
        sae_ids: None,
        consumed: 0,
    };
    for token in tokens {
        if let Some(list) = token.strip_prefix("perm=") {
            if options.permissions.is_some() {
                return Err(anyhow!("perm= given twice"));
            }
            options.permissions = Some(list.split(',').map(|s| s.to_string()).collect());
        } else if let Some(version) = token.strip_prefix("wire=") {
            if options.wire.is_some() {
                return Err(anyhow!("wire= given twice"));
            }
            options.wire = Some(match version {
                WIRE_2_1 => HandshakeVersion::V2,
                WIRE_3_2 => HandshakeVersion::V3,
                other => {
                    return Err(anyhow!(
                        "wire={other} is not a wire version (use wire={WIRE_2_1}, or no option \
                         for {WIRE_3_2})"
                    ))
                }
            });
        } else if let Some(list) = token.strip_prefix("sae=") {
            if options.sae_ids.is_some() {
                return Err(anyhow!("sae= given twice"));
            }
            // Each entry is an SAE ID as the key manager URL takes it; the
            // same check as for an SAE ID in a hello. An empty entry (`sae=`,
            // `sae=a,,b`) fails it.
            let mut ids: Vec<String> = Vec::new();
            for id in list.split(',') {
                crate::qkd_client::validate_sae_id(id)
                    .map_err(|e| anyhow!("sae={list}: {id:?} is not an SAE ID ({e})"))?;
                if !ids.iter().any(|known| known == id) {
                    ids.push(id.to_string());
                }
            }
            options.sae_ids = Some(ids);
        } else {
            break;
        }
        options.consumed += 1;
    }
    Ok(options)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(name: &str, falcon: Vec<u8>, slh: Vec<u8>, perms: Vec<&str>) -> AuthorizedKey {
        AuthorizedKey {
            key_id: name.to_string(),
            falcon_public_key: falcon,
            sphincs_public_key: slh,
            permissions: perms.into_iter().map(String::from).collect(),
            comment: String::new(),
            wire: HandshakeVersion::V3,
            sae_ids: Vec::new(),
        }
    }

    #[test]
    fn empty_authenticator_rejects_everyone() {
        let auth = Authenticator::from_keys(vec![]);
        let err = auth.verify_client(&[1u8; 897], &[2u8; 32]).unwrap_err();
        assert!(err.to_string().contains("Unauthorized"));
    }

    #[test]
    fn authorized_client_accepted() {
        let f = vec![0xAAu8; 897];
        let s = vec![0xBBu8; 32];
        let auth =
            Authenticator::from_keys(vec![key("client-1", f.clone(), s.clone(), vec!["read"])]);
        let ok = auth.verify_client(&f, &s).expect("should be authorized");
        assert_eq!(ok.key_id, "client-1");
    }

    #[test]
    fn unauthorized_client_rejected() {
        let f = vec![0xAAu8; 897];
        let s = vec![0xBBu8; 32];
        let auth = Authenticator::from_keys(vec![key("client-1", f, s, vec!["read"])]);
        // Different keys → unauthorized.
        let err = auth
            .verify_client(&[0xCCu8; 897], &[0xDDu8; 32])
            .unwrap_err();
        assert!(err.to_string().contains("Unauthorized"));
    }

    /// Falcon match but SLH-DSA mismatch is a rejection (both must align).
    #[test]
    fn partial_match_rejected() {
        let f = vec![0xAAu8; 897];
        let s = vec![0xBBu8; 32];
        let auth = Authenticator::from_keys(vec![key("client-1", f.clone(), s, vec!["read"])]);
        let err = auth.verify_client(&f, &[0xEEu8; 32]).unwrap_err();
        assert!(err.to_string().contains("Unauthorized"));
    }

    #[test]
    fn permission_check_respects_wildcard() {
        let auth =
            Authenticator::from_keys(vec![key("admin", vec![1u8; 897], vec![2u8; 32], vec!["*"])]);
        let key_ref = auth.verify_client(&[1u8; 897], &[2u8; 32]).unwrap();
        assert!(auth.check_permission(key_ref, "read"));
        assert!(auth.check_permission(key_ref, "write"));
        assert!(auth.check_permission(key_ref, "admin"));
    }

    #[test]
    fn permission_check_specific_only() {
        let auth = Authenticator::from_keys(vec![key(
            "reader",
            vec![1u8; 897],
            vec![2u8; 32],
            vec!["read"],
        )]);
        let key_ref = auth.verify_client(&[1u8; 897], &[2u8; 32]).unwrap();
        assert!(auth.check_permission(key_ref, "read"));
        assert!(!auth.check_permission(key_ref, "write"));
    }

    /// Two clients in the same Authenticator: each authorized only for itself.
    #[test]
    fn multi_client_isolation() {
        let f1 = vec![0xA1u8; 897];
        let s1 = vec![0xB1u8; 32];
        let f2 = vec![0xA2u8; 897];
        let s2 = vec![0xB2u8; 32];
        let auth = Authenticator::from_keys(vec![
            key("alice", f1.clone(), s1.clone(), vec!["read"]),
            key("bob", f2.clone(), s2.clone(), vec!["write"]),
        ]);
        assert_eq!(auth.verify_client(&f1, &s1).unwrap().key_id, "alice");
        assert_eq!(auth.verify_client(&f2, &s2).unwrap().key_id, "bob");
        // Cross-pairs are unauthorized — even though both keys are independently valid.
        assert!(auth.verify_client(&f1, &s2).is_err());
        assert!(auth.verify_client(&f2, &s1).is_err());
    }

    // ---- the wire version of a key (`wire=`) --------------------------------

    /// A key of the right length whose bytes are all `tag`, as the base64 an
    /// `authorized_keys` line carries. The loader checks lengths only.
    fn line_key(tag: u8) -> String {
        let mut vks = vec![tag; 897];
        vks.extend_from_slice(&[tag; 32]);
        general_purpose::STANDARD.encode(vks)
    }

    /// Load an `authorized_keys` file with this content.
    fn load(content: &str) -> HashMap<String, AuthorizedKey> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "pqtg-authorized-keys-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::write(&path, content).unwrap();
        let keys = Authenticator::load_authorized_keys(&path.to_string_lossy()).unwrap();
        let _ = std::fs::remove_file(&path);
        keys
    }

    /// The key loaded from the line whose key bytes are `tag`, if that line
    /// was accepted.
    fn loaded(keys: &HashMap<String, AuthorizedKey>, tag: u8) -> Option<&AuthorizedKey> {
        keys.values().find(|k| k.falcon_public_key[0] == tag)
    }

    const ALG: &str = "falcon512+slh-dsa-shake128f";

    /// A key on two lines: the first line stands, whatever the second says,
    /// on every start. Up to 3.1.0 both were kept and which one a client met
    /// changed from start to start.
    #[test]
    fn a_key_on_two_lines_keeps_its_first_line_on_every_start() {
        let content = format!(
            "{ALG} {k} sae=sae-narrow first\n{ALG} {k} sae=sae-narrow,sae-wide second\n\
             {ALG} {other} third\n",
            k = line_key(1),
            other = line_key(2)
        );
        for _ in 0..40 {
            let auth = Authenticator {
                authorized_keys: load(&content),
                registry: ClientRegistry::default(),
                refused: Vec::new(),
            };
            assert_eq!(auth.authorized_count(), 2);
            let key = auth.verify_client(&[1u8; 897], &[1u8; 32]).unwrap();
            assert_eq!(
                (key.key_id.as_str(), key.comment.as_str()),
                ("key-0", "first")
            );
            assert_eq!(key.sae_ids, ["sae-narrow"]);
            assert_eq!(
                auth.verify_client(&[2u8; 897], &[2u8; 32]).unwrap().key_id,
                "key-2"
            );
        }
    }

    /// Every line written before the option existed is a 3.2 key. No existing
    /// file gives a client wire 2.1.
    #[test]
    fn a_line_without_the_option_is_a_wire_3_2_key() {
        let keys = load(&format!(
            "{ALG} {} perm=read,write alice@example.com\n\
             {ALG} {} bob with a comment\n",
            line_key(1),
            line_key(2),
        ));
        assert_eq!(keys.len(), 2);
        let alice = loaded(&keys, 1).unwrap();
        assert_eq!(alice.wire, HandshakeVersion::V3);
        assert_eq!(alice.permissions, vec!["read", "write"]);
        assert_eq!(alice.comment, "alice@example.com");
        let bob = loaded(&keys, 2).unwrap();
        assert_eq!(bob.wire, HandshakeVersion::V3);
        assert_eq!(bob.permissions, vec!["read"]);
        assert_eq!(bob.comment, "bob with a comment");
    }

    #[test]
    fn wire_2_1_is_read_from_the_line_before_or_after_perm() {
        let keys = load(&format!(
            "{ALG} {} perm=read wire=2.1 legacy client one\n\
             {ALG} {} wire=2.1 perm=read,write legacy client two\n\
             {ALG} {} wire=2.1\n\
             {ALG} {} wire=3.2 said in full\n",
            line_key(1),
            line_key(2),
            line_key(3),
            line_key(4),
        ));
        assert_eq!(keys.len(), 4);
        let one = loaded(&keys, 1).unwrap();
        assert_eq!(one.wire, HandshakeVersion::V2);
        assert_eq!(one.permissions, vec!["read"]);
        assert_eq!(one.comment, "legacy client one");
        let two = loaded(&keys, 2).unwrap();
        assert_eq!(two.wire, HandshakeVersion::V2);
        assert_eq!(two.permissions, vec!["read", "write"]);
        assert_eq!(two.comment, "legacy client two");
        let three = loaded(&keys, 3).unwrap();
        assert_eq!(three.wire, HandshakeVersion::V2);
        assert_eq!(three.permissions, vec!["read"]);
        assert_eq!(three.comment, "");
        let four = loaded(&keys, 4).unwrap();
        assert_eq!(four.wire, HandshakeVersion::V3);
        assert_eq!(four.comment, "said in full");

        let auth = Authenticator {
            authorized_keys: keys,
            registry: ClientRegistry::default(),
            refused: Vec::new(),
        };
        assert_eq!(auth.count_for_wire(HandshakeVersion::V2), 3);
        assert_eq!(auth.count_for_wire(HandshakeVersion::V3), 1);
    }

    /// A `wire=` the loader cannot read drops the line: the key is then not
    /// authorized at all. It must never become a 3.2 key by default, nor a
    /// 2.1 key by resemblance.
    #[test]
    fn a_line_with_an_unreadable_option_authorizes_nobody() {
        for option in [
            "wire=2.0",
            "wire=3.1",
            "wire=2",
            "wire=",
            "wire=2.1,3.2",
            "wire=2.1 wire=2.1",
            "wire=2.1 wire=3.2",
            "perm=read perm=write",
        ] {
            let keys = load(&format!(
                "{ALG} {} {option} someone\n{ALG} {} perm=read the next line still loads\n",
                line_key(1),
                line_key(2),
            ));
            assert!(loaded(&keys, 1).is_none(), "{option}: the line must drop");
            assert!(loaded(&keys, 2).is_some(), "{option}: the next line loads");
        }
    }

    // ---- the SAE IDs of a key (`sae=`) --------------------------------------

    /// A line written before the option existed lists no SAE: that key gets
    /// no QKD key until the operator says which SAE is its own.
    #[test]
    fn a_line_without_the_option_lists_no_sae() {
        let keys = load(&format!(
            "{ALG} {} perm=read alice@example.com\n",
            line_key(1)
        ));
        let alice = loaded(&keys, 1).unwrap();
        assert!(alice.sae_ids.is_empty());
        assert!(!alice.may_name_sae("sae-alice"));
        assert!(!alice.may_name_sae(""));
    }

    #[test]
    fn sae_ids_are_read_from_the_line_in_any_position_among_the_options() {
        let keys = load(&format!(
            "{ALG} {} perm=read sae=sae-alice alice\n\
             {ALG} {} sae=sae-bob-1,sae-bob-2 perm=read,write bob\n\
             {ALG} {} sae=site:a.1_x\n\
             {ALG} {} sae=twice,twice,once repeated entries count once\n",
            line_key(1),
            line_key(2),
            line_key(3),
            line_key(4),
        ));
        assert_eq!(keys.len(), 4);
        let alice = loaded(&keys, 1).unwrap();
        assert_eq!(alice.sae_ids, vec!["sae-alice"]);
        assert_eq!(alice.comment, "alice");
        let bob = loaded(&keys, 2).unwrap();
        assert_eq!(bob.sae_ids, vec!["sae-bob-1", "sae-bob-2"]);
        assert_eq!(bob.permissions, vec!["read", "write"]);
        assert_eq!(bob.comment, "bob");
        assert_eq!(loaded(&keys, 3).unwrap().sae_ids, vec!["site:a.1_x"]);
        let four = loaded(&keys, 4).unwrap();
        assert_eq!(four.sae_ids, vec!["twice", "once"]);
        assert_eq!(four.comment, "repeated entries count once");

        // A key may name its own SAE IDs, exactly as written, and no other.
        assert!(bob.may_name_sae("sae-bob-1"));
        assert!(bob.may_name_sae("sae-bob-2"));
        for other in [
            "sae-alice",
            "sae-bob",
            "sae-bob-11",
            "SAE-BOB-1",
            "sae-bob-1 ",
            "",
        ] {
            assert!(!bob.may_name_sae(other), "{other:?} is not bob's");
        }

        let auth = Authenticator {
            authorized_keys: keys,
            registry: ClientRegistry::default(),
            refused: Vec::new(),
        };
        assert_eq!(auth.count_with_sae_ids(), 4);
        assert!(auth.shared_sae_ids().is_empty());
    }

    /// A `sae=` the loader cannot read drops the line. A malformed list must
    /// never authorize the key for some other SAE, or for none in silence.
    #[test]
    fn a_line_with_a_malformed_sae_list_authorizes_nobody() {
        let too_long = format!("sae={}", "a".repeat(257));
        for option in [
            "sae=",
            "sae=,",
            "sae=a,,b",
            "sae=a,",
            "sae=../status",
            "sae=a/b",
            "sae=a?b",
            "sae=a#b",
            "sae=a%2e",
            "sae=.",
            "sae=..",
            "sae=a sae=b",
            too_long.as_str(),
        ] {
            let keys = load(&format!(
                "{ALG} {} {option} someone\n{ALG} {} sae=fine the next line still loads\n",
                line_key(1),
                line_key(2),
            ));
            assert!(loaded(&keys, 1).is_none(), "{option}: the line must drop");
            assert_eq!(loaded(&keys, 2).unwrap().sae_ids, vec!["fine"], "{option}");
        }
    }

    /// One file, two readers. A line of the next wire version is left to
    /// the client registry: today's reader neither takes it for one of its
    /// own nor counts it, and the registry does not touch today's lines.
    #[test]
    fn the_lines_of_the_next_wire_version_are_left_to_the_client_registry() {
        use crate::suite::SigAlg;
        let provider = crate::provider::current();
        let (_, public) = provider
            .generate_signing_key(crate::keystore::KeyAlg::MlDsa65.sign_algorithm())
            .unwrap();
        let next = general_purpose::STANDARD.encode(&public);
        let file = format!(
            "{ALG} {} sae=one today's client\n\
             ml-dsa-65 {next} client=site-102 sae=sae-102\n\
             ml-dsa-65 broken client=x\n\
             ml-dsa-65\n\
             {ALG} {} wire=2.1 an older client\n",
            line_key(1),
            line_key(2),
        );
        // Today's reader: its two lines, and nothing of the others.
        let keys = load(&file);
        assert_eq!(keys.len(), 2);
        assert!(loaded(&keys, 1).is_some() && loaded(&keys, 2).is_some());
        // The registry: its one good line, its two refusals, none of today's.
        let registry = ClientRegistry::parse(&file);
        assert_eq!(registry.key_count(), 1);
        assert!(registry.find(SigAlg::MlDsa65, &public).is_some());
        let refused: Vec<usize> = registry.refused().iter().map(|r| r.line).collect();
        assert_eq!(refused, [3, 4]);

        // Through the gateway's own loader, from a file.
        let path = std::env::temp_dir().join(format!("pqtg-auth-{}", uuid::Uuid::new_v4()));
        std::fs::write(&path, &file).unwrap();
        let mut config = Config::default();
        config.security.authorized_keys = path.display().to_string();
        let auth = Authenticator::new(&config).unwrap();
        std::fs::remove_file(&path).ok();
        assert_eq!(auth.authorized_count(), 2);
        assert_eq!(auth.client_registry().key_count(), 1);
        assert_eq!(auth.client_registry().refused().len(), 2);
        // A file that is not there: nobody, of either kind.
        let auth = Authenticator::new(&config).unwrap();
        assert_eq!(
            (auth.authorized_count(), auth.client_registry().key_count()),
            (0, 0)
        );
    }

    /// Two keys may list the same SAE ID. It is allowed, and reported, since
    /// each of them can then use up that SAE's keys.
    #[test]
    fn an_sae_id_listed_by_two_keys_is_reported() {
        let auth = Authenticator {
            authorized_keys: load(&format!(
                "{ALG} {} sae=shared,only-one one\n\
                 {ALG} {} sae=shared,only-two two\n\
                 {ALG} {} sae=shared,also three\n\
                 {ALG} {} sae=also four\n\
                 {ALG} {} perm=read no list\n",
                line_key(1),
                line_key(2),
                line_key(3),
                line_key(4),
                line_key(5),
            )),
            registry: ClientRegistry::default(),
            refused: Vec::new(),
        };
        assert_eq!(
            auth.shared_sae_ids(),
            vec![("also".to_string(), 2), ("shared".to_string(), 3)]
        );
        assert_eq!(auth.count_with_sae_ids(), 4);
    }

    /// Once the comment has begun, nothing in it is an option.
    #[test]
    fn an_option_written_inside_the_comment_is_a_comment() {
        let keys = load(&format!(
            "{ALG} {} perm=read moved off wire=2.1 on 2026-11-12\n",
            line_key(1),
        ));
        let key = loaded(&keys, 1).unwrap();
        assert_eq!(key.wire, HandshakeVersion::V3);
        assert_eq!(key.comment, "moved off wire=2.1 on 2026-11-12");

        let keys = load(&format!(
            "{ALG} {} perm=read used to have sae=old-sae\n",
            line_key(1),
        ));
        let key = loaded(&keys, 1).unwrap();
        assert!(key.sae_ids.is_empty());
        assert_eq!(key.comment, "used to have sae=old-sae");
    }
}
