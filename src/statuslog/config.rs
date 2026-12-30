//! The log's configuration: one file, the same for everyone who touches a
//! log. The writer, each witness and whoever checks the log read it, and it
//! is all they need to know about the log beside their own key.
//!
//! ```text
//! kind = "pqtg-statuslog-config-v1"
//! log_id = "<64 lowercase hex digits>"   which log this is: 32 random bytes
//! threshold = 2                          k: how many witnesses must cosign a head
//! max_log_entries = 65536                a head over more entries is refused
//! max_cosign_age_ms = 5000               a witness does not cosign an older head
//! max_future_skew_ms = 2000              how far ahead of a clock a head may be dated
//! max_age_ms = 10000                     who checks the log: an older head is stale
//!
//! [writer]
//! key = "ml-dsa-87:SHA3-256:..."         its fingerprint, as --print-keys prints it
//! public = "<base64>"                    the key itself, 2592 bytes
//!
//! [[witness]]
//! name = "w1"
//! key = "ml-dsa-87:SHA3-256:..."
//! public = "<base64>"
//! ```
//!
//! The rules:
//!
//! 1. **The file alone decides.** Every field is written: none has a value
//!    of its own when it is left out, so two nodes that hold the same file
//!    hold the same limits whatever build they run. A field this file does
//!    not know refuses the file.
//! 2. **A key is written twice, and the two must agree.** `public` is what
//!    verifies; `key` is its fingerprint, the form `--print-keys` prints
//!    and a cosignature names its witness by. A person compares
//!    fingerprints; a key pasted under the wrong name, or cut short, is
//!    refused here.
//! 3. **Who signs and who cosigns.** One writer key and 1 to 32 witnesses,
//!    all of the algorithm the heads are signed with
//!    ([`HEAD_ALGORITHM`]). No name and no key twice, and the writer's key
//!    is no witness's: a writer does not cosign its own heads
//!    ([`WitnessPolicy::new`]).
//! 4. **The threshold** is from 1 to the number of witnesses.
//! 5. **The limits.** `max_log_entries` from 1 to [`MAX_LOG_ENTRIES_LIMIT`];
//!    the two ages at least 1 ms; and `max_future_skew_ms` no more than
//!    `max_age_ms`.
//!
//! The file holds no secret, and nothing in it is signed: it is given to
//! each node by whoever runs the log, like a key that is pinned.
//!
//! **Not here.** The settings of a node, which come with the node: where the
//! writer listens and how often each node asks. The demo of 9 November held
//! them in this file and tied the two ages to them; that tie comes back with
//! them. And no command writes or prints this file yet.

use super::head::{
    WitnessPolicy, WitnessPublicKey, WriterPublicKey, HEAD_ALGORITHM, MAX_WITNESSES,
};
use super::witness::WitnessLimits;
use super::{hex, unhex32, write_atomic};
use crate::keystore;
use crate::provider;
use anyhow::{anyhow, bail, Context, Result};
use base64::engine::general_purpose::STANDARD;
use base64::Engine as _;
use serde::{Deserialize, Serialize};
use std::io::Read as _;
use std::path::Path;

/// What a configuration file says it is.
pub const CONFIG_KIND: &str = "pqtg-statuslog-config-v1";
/// Most entries `max_log_entries` may allow: whoever checks the log holds it
/// whole.
pub const MAX_LOG_ENTRIES_LIMIT: u64 = 1 << 20;
/// Longest name of a witness, in bytes.
pub const MAX_WITNESS_NAME_BYTES: usize = 64;
/// Longest configuration file that is read: 32 witnesses and a writer are
/// under 130 KiB.
pub const MAX_CONFIG_BYTES: u64 = 256 * 1024;

/// What [`StatusLogConfig::new_log`] writes for `max_log_entries`.
pub const DEFAULT_MAX_LOG_ENTRIES: u64 = 65_536;
/// What [`StatusLogConfig::new_log`] writes for `max_cosign_age_ms`.
pub const DEFAULT_MAX_COSIGN_AGE_MS: u64 = 5_000;
/// What [`StatusLogConfig::new_log`] writes for `max_future_skew_ms`.
pub const DEFAULT_MAX_FUTURE_SKEW_MS: u64 = 2_000;
/// What [`StatusLogConfig::new_log`] writes for `max_age_ms`.
pub const DEFAULT_MAX_AGE_MS: u64 = 10_000;

/// A key as the file writes it: its fingerprint and the key itself.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KeyEntry {
    /// The fingerprint in its printed form (`ml-dsa-87:SHA3-256:...`).
    pub key: String,
    /// The public key, in standard base64 with padding.
    pub public: String,
}

/// One witness as the file lists it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WitnessEntry {
    /// A name for people.
    pub name: String,
    /// The fingerprint in its printed form.
    pub key: String,
    /// The public key, in standard base64 with padding.
    pub public: String,
}

/// See the module docs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StatusLogConfig {
    /// [`CONFIG_KIND`].
    pub kind: String,
    /// Which log this is, in 64 lowercase hex digits.
    pub log_id: String,
    /// How many witnesses must cosign a head.
    pub threshold: usize,
    /// Most entries a head may cover.
    pub max_log_entries: u64,
    /// How old a head may be when a witness cosigns it, in milliseconds.
    pub max_cosign_age_ms: u64,
    /// How far ahead of a clock a head may be dated, in milliseconds.
    pub max_future_skew_ms: u64,
    /// How old a cosigned head may be for whoever checks the log, in
    /// milliseconds: past that the log is stale.
    pub max_age_ms: u64,
    /// The writer's key.
    pub writer: KeyEntry,
    /// The witnesses, in the order of the file.
    #[serde(rename = "witness", default)]
    pub witnesses: Vec<WitnessEntry>,
}

/// The fingerprint and the base64 of a public key of [`HEAD_ALGORITHM`].
fn written(what: &str, public: &[u8]) -> Result<(String, String)> {
    let fingerprint =
        keystore::fingerprint(HEAD_ALGORITHM, public).with_context(|| what.to_string())?;
    Ok((
        keystore::format_fingerprint(HEAD_ALGORITHM, &fingerprint),
        STANDARD.encode(public),
    ))
}

/// The public key the file gives for `what`, checked against the
/// fingerprint written beside it (rule 2).
fn read_key(what: &str, key: &str, public: &str) -> Result<Vec<u8>> {
    let (algorithm, fingerprint) =
        keystore::parse_fingerprint(key).with_context(|| format!("{what}: its fingerprint"))?;
    if algorithm != HEAD_ALGORITHM {
        bail!(
            "{what}: its fingerprint is of a {} key, and a head is signed with {}",
            algorithm.name(),
            HEAD_ALGORITHM.name()
        );
    }
    let bytes = STANDARD
        .decode(public.as_bytes())
        .map_err(|e| anyhow!("{what}: its public key is not base64 ({e})"))?;
    let computed =
        keystore::fingerprint(HEAD_ALGORITHM, &bytes).with_context(|| what.to_string())?;
    if computed != fingerprint {
        bail!(
            "{what}: the public key and the fingerprint do not belong together (the key's \
             fingerprint is {})",
            keystore::format_fingerprint(HEAD_ALGORITHM, &computed)
        );
    }
    Ok(bytes)
}

/// A witness's name: 1 to [`MAX_WITNESS_NAME_BYTES`] ASCII letters, digits,
/// `.`, `_` or `-`, the first a letter or a digit.
fn check_name(name: &str) -> Result<()> {
    if name.is_empty() {
        bail!("a witness has no name");
    }
    if name.len() > MAX_WITNESS_NAME_BYTES {
        bail!(
            "a witness's name is {} bytes long (at most {MAX_WITNESS_NAME_BYTES})",
            name.len()
        );
    }
    if !name.as_bytes()[0].is_ascii_alphanumeric() {
        bail!("a witness's name starts with a letter or a digit, not {name:?}");
    }
    if let Some(bad) = name
        .chars()
        .find(|c| !(c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-')))
    {
        bail!("a witness's name holds letters, digits, '.', '_' and '-', not {bad:?}");
    }
    Ok(())
}

impl KeyEntry {
    /// The entry for a public key of [`HEAD_ALGORITHM`]. Refuses a key of
    /// another length.
    pub fn of(public: &[u8]) -> Result<Self> {
        let (key, public) = written("the key", public)?;
        Ok(Self { key, public })
    }
}

impl WitnessEntry {
    /// The entry for a witness with this name and this public key. Refuses
    /// a name that is not one, and a key of another length.
    pub fn new(name: &str, public: &[u8]) -> Result<Self> {
        check_name(name)?;
        let (key, public) = written(&format!("the key of witness {name}"), public)?;
        Ok(Self {
            name: name.to_string(),
            key,
            public,
        })
    }
}

impl StatusLogConfig {
    /// The configuration of a new log: a random `log_id` from the provider,
    /// the default limits written out, and the keys given. Refuses what
    /// [`StatusLogConfig::validate`] refuses.
    pub fn new_log(writer: &[u8], witnesses: &[(&str, &[u8])], threshold: usize) -> Result<Self> {
        let mut id = [0u8; 32];
        provider::current()
            .fill_random(&mut id)
            .context("no identifier for the new log")?;
        let config = Self {
            kind: CONFIG_KIND.to_string(),
            log_id: hex(&id),
            threshold,
            max_log_entries: DEFAULT_MAX_LOG_ENTRIES,
            max_cosign_age_ms: DEFAULT_MAX_COSIGN_AGE_MS,
            max_future_skew_ms: DEFAULT_MAX_FUTURE_SKEW_MS,
            max_age_ms: DEFAULT_MAX_AGE_MS,
            writer: KeyEntry::of(writer).context("the writer's key")?,
            witnesses: witnesses
                .iter()
                .map(|(name, public)| WitnessEntry::new(name, public))
                .collect::<Result<_>>()?,
        };
        config.validate()?;
        Ok(config)
    }

    /// The rules of the module docs. Nothing is read from a file, and
    /// nothing is written to one, that does not pass.
    pub fn validate(&self) -> Result<()> {
        if self.kind != CONFIG_KIND {
            bail!("it says it is {:?}, not {CONFIG_KIND:?}", self.kind);
        }
        self.log_id()?;
        if self.witnesses.is_empty() {
            bail!("the file lists no witness: a head nobody cosigns is the writer's word alone");
        }
        if self.witnesses.len() > MAX_WITNESSES {
            bail!(
                "{} witnesses listed, at most {MAX_WITNESSES} allowed",
                self.witnesses.len()
            );
        }
        for witness in &self.witnesses {
            check_name(&witness.name)?;
        }
        // The keys, each against its fingerprint; then no name and no key
        // twice, the writer's key no witness's, and the threshold.
        self.policy()?;
        if self.max_log_entries == 0 || self.max_log_entries > MAX_LOG_ENTRIES_LIMIT {
            bail!(
                "max_log_entries = {} must be between 1 and {MAX_LOG_ENTRIES_LIMIT}",
                self.max_log_entries
            );
        }
        for (name, value) in [
            ("max_cosign_age_ms", self.max_cosign_age_ms),
            ("max_age_ms", self.max_age_ms),
        ] {
            if value == 0 {
                bail!("{name} = 0: every head would be too old");
            }
        }
        if self.max_future_skew_ms > self.max_age_ms {
            bail!(
                "max_future_skew_ms = {} must not exceed max_age_ms = {}",
                self.max_future_skew_ms,
                self.max_age_ms
            );
        }
        Ok(())
    }

    /// Which log this is.
    pub fn log_id(&self) -> Result<[u8; 32]> {
        unhex32(&self.log_id).ok_or_else(|| anyhow!("log_id is not 64 lowercase hex digits"))
    }

    /// The writer's key and the witnesses, as whoever checks a head holds
    /// them, with the threshold.
    pub fn policy(&self) -> Result<WitnessPolicy> {
        let writer = WriterPublicKey::new(read_key(
            "the writer",
            &self.writer.key,
            &self.writer.public,
        )?)?;
        let witnesses = self
            .witnesses
            .iter()
            .map(|w| {
                let what = format!("witness {}", w.name);
                WitnessPublicKey::new(&w.name, read_key(&what, &w.key, &w.public)?)
            })
            .collect::<Result<Vec<_>>>()?;
        WitnessPolicy::new(writer, witnesses, self.threshold)
    }

    /// The three numbers a witness is given with the log.
    pub fn witness_limits(&self) -> WitnessLimits {
        WitnessLimits {
            max_log_entries: self.max_log_entries,
            max_cosign_age_ms: self.max_cosign_age_ms,
            max_future_skew_ms: self.max_future_skew_ms,
        }
    }

    /// Read a configuration from its text. What comes back passes
    /// [`StatusLogConfig::validate`].
    pub fn parse(text: &str) -> Result<Self> {
        let config: Self = toml::from_str(text).map_err(|e| anyhow!("{}", e.message()))?;
        config.validate()?;
        Ok(config)
    }

    /// The configuration as it is written. Refuses one that does not pass
    /// [`StatusLogConfig::validate`].
    pub fn to_toml(&self) -> Result<String> {
        self.validate()?;
        let body = toml::to_string(self).context("the configuration could not be written")?;
        Ok(format!(
            "# PQTG status log: one file, the same for the writer, each witness and\n\
             # whoever checks the log. It holds no secret. Every field is written: a\n\
             # field left out refuses the file.\n\n{body}"
        ))
    }

    /// Read the file at `path`, which is at most [`MAX_CONFIG_BYTES`] long.
    pub fn load(path: &Path) -> Result<Self> {
        let said = || format!("the status log configuration {}", path.display());
        let file = std::fs::File::open(path).with_context(said)?;
        let mut bytes = Vec::new();
        // One byte more than allowed, so that a longer file is seen as one.
        file.take(MAX_CONFIG_BYTES + 1)
            .read_to_end(&mut bytes)
            .with_context(said)?;
        if bytes.len() as u64 > MAX_CONFIG_BYTES {
            bail!("{} is more than {MAX_CONFIG_BYTES} bytes long", said());
        }
        let text = String::from_utf8(bytes).map_err(|_| anyhow!("{} is not text", said()))?;
        Self::parse(&text).with_context(said)
    }

    /// Write the file at `path`, in one step (`write_atomic`).
    pub fn save(&self, path: &Path) -> Result<()> {
        write_atomic(path, self.to_toml()?.as_bytes())
    }
}

#[cfg(test)]
mod tests {
    use super::super::head::{cosign, sign_head, CosignedHead, HeadError, TreeHead};
    use super::*;
    use crate::keystore::{KeyRecord, KeyStore, Role, StoredKey};

    /// A folder of its own under the system's temporary folder, removed
    /// when dropped.
    struct TempDir(std::path::PathBuf);

    impl TempDir {
        fn new() -> Self {
            Self(std::env::temp_dir().join(format!(
                "pqtg-statuslog-config-test-{}",
                uuid::Uuid::new_v4()
            )))
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn add(store: &mut KeyStore, role: Role) -> [u8; 32] {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(HEAD_ALGORITHM.sign_algorithm())
            .unwrap();
        let record = KeyRecord {
            algorithm: HEAD_ALGORITHM,
            role,
            created: 1_794_000_000,
            not_after: 1_794_000_000 + 365 * 86_400,
            secret: provider.export_signing_key(&key).unwrap(),
            public,
        };
        store.add(&record).unwrap().fingerprint
    }

    /// A key store with a writer key and three witness keys, and the
    /// configuration of a log they run, two of three.
    struct Bench {
        dir: TempDir,
        store: KeyStore,
        writer: [u8; 32],
        witnesses: [[u8; 32]; 3],
        config: StatusLogConfig,
    }

    impl Bench {
        fn new() -> Self {
            let dir = TempDir::new();
            let mut store = KeyStore::create(&dir.0).unwrap();
            let writer = add(&mut store, Role::StatusLogWriter);
            let witnesses = [0, 1, 2].map(|_| add(&mut store, Role::StatusLogWitness));
            let public = |role, print: &[u8; 32]| {
                store
                    .find(role, HEAD_ALGORITHM, print)
                    .unwrap()
                    .public
                    .clone()
            };
            let writer_public = public(Role::StatusLogWriter, &writer);
            let keys: Vec<Vec<u8>> = witnesses
                .iter()
                .map(|w| public(Role::StatusLogWitness, w))
                .collect();
            let config = StatusLogConfig::new_log(
                &writer_public,
                &[("w1", &keys[0]), ("w2", &keys[1]), ("w3", &keys[2])],
                2,
            )
            .unwrap();
            Self {
                dir,
                store,
                writer,
                witnesses,
                config,
            }
        }

        fn writer_key(&self) -> &StoredKey {
            self.store
                .find(Role::StatusLogWriter, HEAD_ALGORITHM, &self.writer)
                .unwrap()
        }

        fn witness_key(&self, i: usize) -> &StoredKey {
            self.store
                .find(Role::StatusLogWitness, HEAD_ALGORITHM, &self.witnesses[i])
                .unwrap()
        }
    }

    #[test]
    fn a_new_log_is_written_read_back_and_gives_what_each_node_needs() {
        let b = Bench::new();
        let config = &b.config;
        // A new log: an identifier of its own, and the limits written out.
        assert_eq!(config.kind, CONFIG_KIND);
        let log_id = config.log_id().unwrap();
        assert_ne!(log_id, [0u8; 32]);
        assert_ne!(Bench::new().config.log_id, config.log_id);
        assert_eq!(
            (
                config.max_log_entries,
                config.max_cosign_age_ms,
                config.max_future_skew_ms,
                config.max_age_ms
            ),
            (65_536, 5_000, 2_000, 10_000)
        );
        assert_eq!(
            config.witness_limits(),
            WitnessLimits {
                max_log_entries: 65_536,
                max_cosign_age_ms: 5_000,
                max_future_skew_ms: 2_000,
            }
        );

        // Written and read back, as text and as a file.
        let text = config.to_toml().unwrap();
        assert_eq!(&StatusLogConfig::parse(&text).unwrap(), config);
        for needle in [
            "kind = \"pqtg-statuslog-config-v1\"\n",
            "threshold = 2\n",
            "max_log_entries = 65536\n",
            "max_cosign_age_ms = 5000\n",
            "max_future_skew_ms = 2000\n",
            "max_age_ms = 10000\n",
            "\n[writer]\nkey = \"ml-dsa-87:SHA3-256:",
            "\n[[witness]]\nname = \"w1\"\nkey = \"ml-dsa-87:SHA3-256:",
            "\n[[witness]]\nname = \"w3\"\n",
        ] {
            assert!(text.contains(needle), "{needle:?} missing in:\n{text}");
        }
        assert!(text.contains(&format!("log_id = \"{}\"\n", hex(&log_id))));
        // The fingerprints are those the key store prints.
        assert_eq!(config.writer.key, b.writer_key().printed_fingerprint());
        assert_eq!(
            config.witnesses[1].key,
            b.witness_key(1).printed_fingerprint()
        );
        let path = b.dir.0.join("log.toml");
        config.save(&path).unwrap();
        assert_eq!(&StatusLogConfig::load(&path).unwrap(), config);
        assert_eq!(std::fs::read_to_string(&path).unwrap(), text);

        // What whoever checks a head holds: the writer's key, the three
        // witnesses in the file's order, two of them needed.
        let policy = config.policy().unwrap();
        assert_eq!((policy.len(), policy.threshold()), (3, 2));
        assert_eq!(policy.writer().fingerprint(), &b.writer);
        let named: Vec<(&str, [u8; 32])> = policy
            .witnesses()
            .iter()
            .map(|w| (w.name.as_str(), w.fingerprint))
            .collect();
        assert_eq!(
            named,
            [
                ("w1", b.witnesses[0]),
                ("w2", b.witnesses[1]),
                ("w3", b.witnesses[2])
            ]
        );
    }

    /// The file and the keys go together: a head the writer signs and two
    /// witnesses cosign, with keys of the key store, is taken under the
    /// policy the file gives, and one cosignature is not enough.
    #[test]
    fn a_head_signed_with_the_store_s_keys_is_taken_under_the_file_s_policy() {
        let b = Bench::new();
        let policy = b.config.policy().unwrap();
        let head = TreeHead {
            log_id: b.config.log_id().unwrap(),
            tree_size: 0,
            root: super::super::merkle::empty_root(),
            timestamp_ms: 1_794_000_000_000,
        };
        let signed = sign_head(b.writer_key(), head).unwrap();
        let cosignatures: Vec<_> = [0, 2]
            .iter()
            .map(|i| cosign(b.witness_key(*i), policy.writer(), &signed).unwrap())
            .collect();
        let cosigned = CosignedHead {
            head: signed.head,
            writer_signature: signed.writer_signature.clone(),
            cosignatures: cosignatures.clone(),
        };
        assert_eq!(policy.check(&cosigned), Ok(vec![0, 2]));
        let one = CosignedHead {
            cosignatures: cosignatures[..1].to_vec(),
            ..cosigned.clone()
        };
        assert_eq!(
            policy.check(&one),
            Err(HeadError::BelowThreshold {
                valid: 1,
                needed: 2
            })
        );
    }

    #[test]
    fn each_rule_of_the_file_has_its_refusal() {
        let b = Bench::new();
        let text = b.config.to_toml().unwrap();
        let refused = |from: &str, to: &str, what: &str| {
            assert!(text.contains(from), "{from:?} is not in the file");
            let changed = text.replacen(from, to, 1);
            let why = format!("{:#}", StatusLogConfig::parse(&changed).unwrap_err());
            assert!(why.contains(what), "expected `{what}` in: {why}");
        };
        // Rule 1: the file alone decides.
        refused(CONFIG_KIND, "pqtg-statuslog-config-v2", "it says it is");
        refused(
            "threshold = 2\n",
            "threshold = 2\nextra = 1\n",
            "unknown field",
        );
        refused("max_age_ms = 10000\n", "", "missing field `max_age_ms`");
        refused(
            "max_log_entries = 65536\n",
            "",
            "missing field `max_log_entries`",
        );
        refused("max_cosign_age_ms = 5000\n", "", "missing field");
        refused("max_future_skew_ms = 2000\n", "", "missing field");
        refused("threshold = 2\n", "", "missing field `threshold`");
        refused("threshold = 2\n", "threshold = \"2\"\n", "invalid type");
        refused("threshold = 2\n", "threshold = -1\n", "invalid value");
        let log_id = b.config.log_id.clone();
        refused(
            &log_id,
            &log_id.to_uppercase(),
            "log_id is not 64 lowercase hex digits",
        );
        refused(
            &log_id,
            &log_id[2..],
            "log_id is not 64 lowercase hex digits",
        );
        // Rule 2: a key and its fingerprint.
        let writer = b.config.writer.clone();
        let (w1, w2) = (b.config.witnesses[0].clone(), b.config.witnesses[1].clone());
        refused(
            &writer.key,
            &w1.key,
            "the writer: the public key and the fingerprint do not belong together",
        );
        refused(
            &w1.public,
            &w2.public,
            "witness w1: the public key and the fingerprint do not belong together",
        );
        // Cut short by whole bytes: still base64, no longer a key.
        refused(
            &w1.public,
            &w1.public[4..],
            "witness w1: a ml-dsa-87 public key is 2592 bytes, not 2589",
        );
        refused(
            &w1.public,
            &w1.public[1..],
            "witness w1: its public key is not base64",
        );
        let short = STANDARD.encode(&STANDARD.decode(&w1.public).unwrap()[..1952]);
        refused(&w1.public, &short, "public key is 2592 bytes, not 1952");
        refused(
            &format!("key = \"{}\"", w1.key),
            &format!("key = \"{}\"", w1.key.replacen("ml-dsa-87", "ml-dsa-65", 1)),
            "witness w1: its fingerprint is of a ml-dsa-65 key, and a head is signed with \
             ml-dsa-87",
        );
        refused(
            &format!("key = \"{}\"", w1.key),
            "key = \"SHA3-256:abc\"",
            "witness w1: its fingerprint",
        );
        refused(
            &format!("public = \"{}\"", w1.public),
            &format!("public = \" {}\"", w1.public),
            "witness w1: its public key is not base64",
        );
        // Rule 3: who signs and who cosigns.
        refused(
            "name = \"w2\"",
            "name = \"w1\"",
            "witness name w1 is listed twice",
        );
        refused("name = \"w2\"", "name = \"\"", "a witness has no name");
        refused("name = \"w2\"", "name = \"w 2\"", "not ' '");
        refused(
            "name = \"w2\"",
            "name = \"-w2\"",
            "starts with a letter or a digit",
        );
        refused(
            "name = \"w2\"",
            &format!("name = \"{}\"", "w".repeat(MAX_WITNESS_NAME_BYTES + 1)),
            "65 bytes long",
        );
        let block = |w: &WitnessEntry| {
            format!(
                "[[witness]]\nname = \"{}\"\nkey = \"{}\"\npublic = \"{}\"\n",
                w.name, w.key, w.public
            )
        };
        // The same key under another name.
        refused(
            &block(&w2),
            &block(&WitnessEntry {
                name: "w2".into(),
                ..w1.clone()
            }),
            "witnesses w1 and w2 have the same key",
        );
        // The writer's key as a witness.
        refused(
            &block(&w2),
            &block(&WitnessEntry {
                name: "w2".into(),
                key: writer.key.clone(),
                public: writer.public.clone(),
            }),
            "witness w2 has the writer's key",
        );
        // Rule 4: the threshold.
        refused(
            "threshold = 2\n",
            "threshold = 0\n",
            "threshold 0 must be between 1 and",
        );
        refused(
            "threshold = 2\n",
            "threshold = 4\n",
            "threshold 4 must be between 1 and",
        );
        // Rule 5: the limits.
        refused(
            "max_log_entries = 65536\n",
            "max_log_entries = 0\n",
            "max_log_entries = 0 must be between 1 and 1048576",
        );
        refused(
            "max_log_entries = 65536\n",
            "max_log_entries = 1048577\n",
            "must be between 1 and 1048576",
        );
        refused(
            "max_cosign_age_ms = 5000\n",
            "max_cosign_age_ms = 0\n",
            "max_cosign_age_ms = 0: every head would be too old",
        );
        refused("max_age_ms = 10000\n", "max_age_ms = 0\n", "max_age_ms = 0");
        refused(
            "max_future_skew_ms = 2000\n",
            "max_future_skew_ms = 10001\n",
            "max_future_skew_ms = 10001 must not exceed max_age_ms = 10000",
        );

        // The edges that pass.
        let edge = |from: &str, to: &str| {
            assert!(text.contains(from), "{from}");
            StatusLogConfig::parse(&text.replacen(from, to, 1)).unwrap()
        };
        edge("threshold = 2\n", "threshold = 1\n");
        edge("threshold = 2\n", "threshold = 3\n");
        edge("max_log_entries = 65536\n", "max_log_entries = 1\n");
        edge("max_log_entries = 65536\n", "max_log_entries = 1048576\n");
        edge("max_future_skew_ms = 2000\n", "max_future_skew_ms = 0\n");
        edge(
            "max_future_skew_ms = 2000\n",
            "max_future_skew_ms = 10000\n",
        );
        edge("max_cosign_age_ms = 5000\n", "max_cosign_age_ms = 1\n");

        // No witness at all, and one too many.
        let mut none = b.config.clone();
        none.witnesses.clear();
        none.threshold = 1;
        let why = none.validate().unwrap_err().to_string();
        assert!(why.contains("the file lists no witness"), "{why}");
        assert!(none.to_toml().is_err(), "it would have been written");
        let mut many = b.config.clone();
        many.witnesses = (0..=MAX_WITNESSES)
            .map(|i| WitnessEntry {
                name: format!("w{i}"),
                ..w1.clone()
            })
            .collect();
        let why = many.validate().unwrap_err().to_string();
        assert!(
            why.contains("33 witnesses listed, at most 32 allowed"),
            "{why}"
        );
    }

    #[test]
    fn what_is_not_a_configuration_file_is_refused_and_a_save_changes_nothing_it_should_not() {
        let b = Bench::new();
        let path = b.dir.0.join("log.toml");
        // No file, a folder, a file that is not one, a file too long.
        let why = format!("{:#}", StatusLogConfig::load(&path).unwrap_err());
        assert!(why.contains("the status log configuration"), "{why}");
        assert!(StatusLogConfig::load(&b.dir.0).is_err());
        std::fs::write(&path, "not = [a configuration").unwrap();
        assert!(StatusLogConfig::load(&path).is_err());
        std::fs::write(&path, [0xff, 0xfe, 0x00]).unwrap();
        let why = format!("{:#}", StatusLogConfig::load(&path).unwrap_err());
        assert!(why.contains("is not text"), "{why}");
        std::fs::write(&path, vec![b'#'; MAX_CONFIG_BYTES as usize + 1]).unwrap();
        let why = format!("{:#}", StatusLogConfig::load(&path).unwrap_err());
        assert!(why.contains("more than 262144 bytes long"), "{why}");
        // The largest configuration there is fits under that length.
        let key = STANDARD.decode(&b.config.writer.public).unwrap();
        let entry = WitnessEntry::new(&"w".repeat(MAX_WITNESS_NAME_BYTES), &key).unwrap();
        let largest = 2 * 1024 + (MAX_WITNESSES + 1) * (entry.key.len() + entry.public.len() + 160);
        assert!((largest as u64) < MAX_CONFIG_BYTES, "{largest}");

        // A configuration that breaks a rule is not written, and the file
        // that was there stays.
        b.config.save(&path).unwrap();
        let before = std::fs::read(&path).unwrap();
        let mut odd = b.config.clone();
        odd.threshold = 9;
        assert!(odd.save(&path).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), before);
        // Entries are made from keys of the right length only.
        assert!(KeyEntry::of(&key[1..]).is_err());
        assert!(WitnessEntry::new("w 1", &key).is_err());
        assert!(StatusLogConfig::new_log(&key, &[("w1", &key)], 1).is_err());
        assert!(StatusLogConfig::new_log(&key, &[], 1).is_err());
    }
}
