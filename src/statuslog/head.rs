//! Tree heads, the writer's signature, the witnesses' cosignatures, and the
//! k of n witness policy.
//!
//! ```text
//! TreeHead        { log_id (32), tree_size, root (32), timestamp_ms }
//! writer_message  = H(D[statuslog/v1/writer-head], [log_id, be64(tree_size), root, be64(timestamp_ms)])
//! cosign_message  = H(D[statuslog/v1/head], [log_id, be64(tree_size), root, be64(timestamp_ms),
//!                     writer_signature])
//! witness         = the fingerprint of the witness's public key, as the key store gives it:
//!                   H(D[identity/v2/fingerprint], [be16(algorithm id), public key])
//! ```
//!
//! `H` is `kdf::hash`: SHA3-256 over the domain constant and length-prefixed
//! parts, the same pattern as the audit log's checkpoint. `log_id` is 32
//! random bytes chosen when the log is made, so a signature for one log
//! cannot be replayed into another.
//!
//! The writer signs every head it proposes ([`sign_head`], [`SignedHead`]).
//! A witness cosigns only a proposal whose writer signature verifies under
//! the writer's key it was given ([`cosign`]), and its cosignature covers the
//! writer's signature too, so it counts only for the writer-signed proposal
//! it was made for. Whoever checks a head checks the writer's signature
//! again, then the cosignatures ([`WitnessPolicy::check`]). The two messages
//! use two domains, so neither signature can stand in for the other, and the
//! policy refuses a writer key that is also listed as a witness.
//!
//! **Keys.** The writer's key and a witness's key are keys of the key store
//! (`src/keystore.rs`), with roles of their own: `status-log-writer` and
//! `status-log-witness`. A key has one role, so the writer's key cannot
//! cosign and a witness's key cannot sign a head, and neither can sign a
//! handshake or an audit checkpoint. Both signatures are made through
//! `src/signing.rs`, like every signature of PQTG, each at a site of its own.
//! A witness is named by the fingerprint of its key, the one `--print-keys`
//! prints, so nothing here has an identifier of its own.
//!
//! **Algorithm.** ML-DSA-87 (FIPS 204, category 5), for the writer and for
//! the witnesses ([`HEAD_ALGORITHM`]): the default signature of PQTG since
//! 15 November 2026. The signatures are hedged: two signatures of the
//! same message differ, so witnesses are told apart by their keys, never by
//! signature bytes.
//!
//! [`WitnessPolicy::check`] reads a cosigned head like this: the writer's
//! signature first, then the cosignatures. It examines at most 2n
//! cosignatures; it skips a witness the policy does not list; each listed
//! witness counts at most once however many of its cosignatures are there,
//! and an invalid one counts for nothing; a verification error (a wrong
//! length, bytes that cannot be decoded) is an invalid signature and never
//! ends the count early. A head is accepted only when the writer's signature
//! verifies and the distinct valid signers number at least k.
//!
//! **Not here.** What else a witness must refuse before it cosigns: a head
//! that rewrites what it cosigned before (a consistency proof from the last
//! head it cosigned, [`super::merkle::verify_consistency`]), and a head that
//! is not fresh. Those belong to the witness that keeps state, which is not
//! brought onto this line yet. Nor is the choice of the key by date: a
//! caller picks the writer's or the witness's current key with
//! `KeyStore::signer`, which knows the clock; a key loaded past its end
//! still signs here if a caller hands it over, as the audit key does.

use super::{hex, serde_b64, serde_hex32, Hash};
use crate::kdf::{self, STATUSLOG_V1_HEAD, STATUSLOG_V1_WRITER_HEAD};
use crate::keystore::{self, KeyAlg, Role, StoredKey};
use crate::provider::{self, KeyHandle};
use crate::signing::{self, SignSite};
use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};

/// The one algorithm a head is signed with, by the writer and by the
/// witnesses. A later move to another one changes this module and the two
/// roles of the key store, not the formats: a witness is named by a
/// fingerprint that already holds its algorithm.
pub const HEAD_ALGORITHM: KeyAlg = KeyAlg::MlDsa87;
/// The length of a signature of [`HEAD_ALGORITHM`].
pub const HEAD_SIGNATURE_LEN: usize = 4627;
/// Most witnesses a log may name.
pub const MAX_WITNESSES: usize = 32;

/// A tree head: what the writer signs, the witnesses cosign and everyone
/// else checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TreeHead {
    /// The log this head is of: 32 random bytes chosen when the log is made.
    #[serde(with = "serde_hex32")]
    pub log_id: [u8; 32],
    /// How many entries the log holds at this head.
    pub tree_size: u64,
    /// The root of the tree over those entries ([`super::merkle`]).
    #[serde(with = "serde_hex32")]
    pub root: Hash,
    /// When the writer made this head, in milliseconds since 1970-01-01
    /// 00:00:00 UTC.
    pub timestamp_ms: u64,
}

impl TreeHead {
    /// The 32 bytes the writer signs.
    pub fn writer_message(&self) -> [u8; 32] {
        kdf::hash(
            &STATUSLOG_V1_WRITER_HEAD,
            &[
                self.log_id.as_slice(),
                &self.tree_size.to_be_bytes(),
                self.root.as_slice(),
                &self.timestamp_ms.to_be_bytes(),
            ],
        )
    }

    /// The 32 bytes each witness signs: this head and the writer's signature
    /// on it.
    pub fn cosign_message(&self, writer_signature: &[u8]) -> [u8; 32] {
        kdf::hash(
            &STATUSLOG_V1_HEAD,
            &[
                self.log_id.as_slice(),
                &self.tree_size.to_be_bytes(),
                self.root.as_slice(),
                &self.timestamp_ms.to_be_bytes(),
                writer_signature,
            ],
        )
    }
}

/// A head the writer proposes, with its signature: the only thing a witness
/// cosigns.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SignedHead {
    pub head: TreeHead,
    #[serde(with = "serde_b64")]
    pub writer_signature: Vec<u8>,
}

impl SignedHead {
    /// What each witness signs for this proposal.
    pub fn cosign_message(&self) -> [u8; 32] {
        self.head.cosign_message(&self.writer_signature)
    }
}

/// One witness's signature over a proposal's cosign message.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cosignature {
    /// The fingerprint of the witness's key (`keystore::fingerprint`).
    #[serde(with = "serde_hex32")]
    pub witness: [u8; 32],
    #[serde(with = "serde_b64")]
    pub signature: Vec<u8>,
}

/// A writer-signed head with the cosignatures collected for it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CosignedHead {
    pub head: TreeHead,
    #[serde(with = "serde_b64")]
    pub writer_signature: Vec<u8>,
    pub cosignatures: Vec<Cosignature>,
}

impl CosignedHead {
    /// What each witness signed for this head.
    pub fn cosign_message(&self) -> [u8; 32] {
        self.head.cosign_message(&self.writer_signature)
    }

    /// The writer-signed proposal, without the cosignatures.
    pub fn signed(&self) -> SignedHead {
        SignedHead {
            head: self.head,
            writer_signature: self.writer_signature.clone(),
        }
    }
}

/// A signature check that never errors: a wrong length or a verifier error
/// is an invalid signature, nothing more.
fn verifies(public: &[u8], message: &[u8; 32], signature: &[u8]) -> bool {
    if signature.len() != HEAD_SIGNATURE_LEN {
        return false;
    }
    matches!(
        provider::current().verify(HEAD_ALGORITHM.sign_algorithm(), public, message, signature),
        Ok(true)
    )
}

/// The writer's public key, as whoever checks a head holds it.
#[derive(Clone)]
pub struct WriterPublicKey {
    public: Vec<u8>,
    fingerprint: [u8; 32],
}

impl WriterPublicKey {
    /// Refuses a key that does not have the length of [`HEAD_ALGORITHM`]'s.
    pub fn new(public: Vec<u8>) -> Result<Self> {
        let fingerprint =
            keystore::fingerprint(HEAD_ALGORITHM, &public).context("the writer's key")?;
        Ok(Self {
            public,
            fingerprint,
        })
    }

    pub fn bytes(&self) -> &[u8] {
        &self.public
    }

    /// The fingerprint of this key (`keystore::fingerprint`).
    pub fn fingerprint(&self) -> &[u8; 32] {
        &self.fingerprint
    }

    /// Does `writer_signature` sign `head` under this key?
    pub fn verify(&self, head: &TreeHead, writer_signature: &[u8]) -> bool {
        verifies(&self.public, &head.writer_message(), writer_signature)
    }
}

impl std::fmt::Debug for WriterPublicKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WriterPublicKey")
            .field(
                "fingerprint",
                &keystore::format_fingerprint(HEAD_ALGORITHM, &self.fingerprint),
            )
            .finish()
    }
}

/// A witness, as whoever checks a head holds it: a name for people, and its
/// public key.
#[derive(Clone)]
pub struct WitnessPublicKey {
    pub name: String,
    /// The fingerprint of `public` (`keystore::fingerprint`): what a
    /// cosignature names its witness by.
    pub fingerprint: [u8; 32],
    public: Vec<u8>,
}

impl WitnessPublicKey {
    /// Refuses a key that does not have the length of [`HEAD_ALGORITHM`]'s.
    pub fn new(name: &str, public: Vec<u8>) -> Result<Self> {
        let fingerprint = keystore::fingerprint(HEAD_ALGORITHM, &public)
            .with_context(|| format!("the key of witness {name}"))?;
        Ok(Self {
            name: name.to_string(),
            fingerprint,
            public,
        })
    }

    pub fn bytes(&self) -> &[u8] {
        &self.public
    }
}

impl std::fmt::Debug for WitnessPublicKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WitnessPublicKey")
            .field("name", &self.name)
            .field(
                "fingerprint",
                &keystore::format_fingerprint(HEAD_ALGORITHM, &self.fingerprint),
            )
            .finish()
    }
}

/// Why a cosigned head is not believed.
#[derive(Debug, thiserror::Error, PartialEq, Eq)]
pub enum HeadError {
    #[error("the writer's signature does not verify under the writer's key")]
    WriterSignature,
    #[error("{valid} distinct valid cosignature(s), {needed} needed")]
    BelowThreshold { valid: usize, needed: usize },
}

/// What a cosigned head must carry to be believed: a valid signature by the
/// writer's key, and valid cosignatures from at least k of the n witnesses.
#[derive(Clone, Debug)]
pub struct WitnessPolicy {
    writer: WriterPublicKey,
    witnesses: Vec<WitnessPublicKey>,
    threshold: usize,
}

impl WitnessPolicy {
    /// Refuses k = 0, k > n, n > 32, a key or a name listed twice, and the
    /// writer's key listed as a witness (the writer would then cosign its own
    /// heads).
    pub fn new(
        writer: WriterPublicKey,
        witnesses: Vec<WitnessPublicKey>,
        threshold: usize,
    ) -> Result<Self> {
        let n = witnesses.len();
        if n > MAX_WITNESSES {
            bail!("{n} witnesses listed, at most {MAX_WITNESSES} allowed");
        }
        if threshold == 0 || threshold > n {
            bail!("threshold {threshold} must be between 1 and the number of witnesses ({n})");
        }
        for (i, a) in witnesses.iter().enumerate() {
            if a.public == writer.public {
                bail!(
                    "witness {} has the writer's key: the writer would cosign its own heads",
                    a.name
                );
            }
            for b in &witnesses[..i] {
                if a.public == b.public {
                    bail!(
                        "witnesses {} and {} have the same key: a key listed twice would count twice",
                        b.name,
                        a.name
                    );
                }
                if a.name == b.name {
                    bail!("witness name {} is listed twice", a.name);
                }
            }
        }
        Ok(Self {
            writer,
            witnesses,
            threshold,
        })
    }

    pub fn threshold(&self) -> usize {
        self.threshold
    }

    pub fn len(&self) -> usize {
        self.witnesses.len()
    }

    pub fn is_empty(&self) -> bool {
        self.witnesses.is_empty()
    }

    pub fn writer(&self) -> &WriterPublicKey {
        &self.writer
    }

    pub fn witnesses(&self) -> &[WitnessPublicKey] {
        &self.witnesses
    }

    /// The place in the list of the witness with this key fingerprint.
    pub fn index_of(&self, fingerprint: &[u8; 32]) -> Option<usize> {
        self.witnesses
            .iter()
            .position(|w| &w.fingerprint == fingerprint)
    }

    /// Does the writer's key sign this proposal?
    pub fn verify_writer(&self, signed: &SignedHead) -> bool {
        self.writer.verify(&signed.head, &signed.writer_signature)
    }

    /// The place in the list of the witness whose valid signature over
    /// `message` (a cosign message) `c` is, if any. An error from the
    /// verifier (a wrong length, bytes that cannot be decoded) is an invalid
    /// signature, nothing more.
    pub fn verify_one(&self, message: &[u8; 32], c: &Cosignature) -> Option<usize> {
        let idx = self.index_of(&c.witness)?;
        verifies(&self.witnesses[idx].public, message, &c.signature).then_some(idx)
    }

    /// The distinct listed witnesses with a valid cosignature on `ch` (its
    /// head and its writer signature), in the order first found. Examines at
    /// most 2n entries. The writer's signature itself is checked by
    /// [`WitnessPolicy::check`], not here.
    pub fn valid_signers(&self, ch: &CosignedHead) -> Vec<usize> {
        let n = self.witnesses.len();
        let message = ch.cosign_message();
        let mut counted = vec![false; n];
        let mut out = Vec::new();
        for c in ch.cosignatures.iter().take(2 * n) {
            let Some(idx) = self.index_of(&c.witness) else {
                continue;
            };
            if counted[idx] {
                continue;
            }
            if self.verify_one(&message, c) == Some(idx) {
                counted[idx] = true;
                out.push(idx);
            }
        }
        out
    }

    /// Ok with the signers when the writer's signature verifies and at least
    /// k distinct witnesses cosigned.
    pub fn check(&self, ch: &CosignedHead) -> Result<Vec<usize>, HeadError> {
        if !self.writer.verify(&ch.head, &ch.writer_signature) {
            return Err(HeadError::WriterSignature);
        }
        let signers = self.valid_signers(ch);
        if signers.len() >= self.threshold {
            Ok(signers)
        } else {
            Err(HeadError::BelowThreshold {
                valid: signers.len(),
                needed: self.threshold,
            })
        }
    }
}

/// The handle of `key` if it is a key of `role` and of [`HEAD_ALGORITHM`];
/// a refusal that names both roles if it is not.
pub(super) fn key_of_role(key: &StoredKey, role: Role) -> Result<&KeyHandle> {
    if key.role != role {
        bail!(
            "a {} key does not sign as {}: a key has one role (key {})",
            key.role.name(),
            role.name(),
            key.printed_fingerprint()
        );
    }
    if key.algorithm != HEAD_ALGORITHM {
        bail!(
            "a head is signed with {}, and key {} is not of that algorithm",
            HEAD_ALGORITHM.name(),
            key.printed_fingerprint()
        );
    }
    Ok(key.handle())
}

/// The public key of a stored writer key, as whoever checks its heads holds
/// it. Refuses a key of another role.
pub fn writer_public_key(writer: &StoredKey) -> Result<WriterPublicKey> {
    key_of_role(writer, Role::StatusLogWriter)?;
    WriterPublicKey::new(writer.public.clone())
}

/// Sign `head` as the log's writer, with a `status-log-writer` key of the
/// key store. Refuses a key of any other role.
pub fn sign_head(writer: &StoredKey, head: TreeHead) -> Result<SignedHead> {
    let key = key_of_role(writer, Role::StatusLogWriter)?;
    let writer_signature = signing::sign(key, &head.writer_message(), SignSite::StatusLogHead)?;
    Ok(SignedHead {
        head,
        writer_signature,
    })
}

/// Cosign a proposal as a witness, with a `status-log-witness` key of the
/// key store. Refused, with no signature made: a key of any other role; a
/// witness key that is the writer's key; and a proposal whose writer
/// signature does not verify under `writer`, the key of the log's writer as
/// this witness was given it.
///
/// The cosignature names the witness by its key's fingerprint and covers the
/// writer's signature, so it counts for this proposal and no other.
pub fn cosign(
    witness: &StoredKey,
    writer: &WriterPublicKey,
    signed: &SignedHead,
) -> Result<Cosignature> {
    let key = key_of_role(witness, Role::StatusLogWitness)?;
    if witness.public == writer.public {
        bail!("this witness key is the writer's key: a writer does not cosign its own heads");
    }
    if !writer.verify(&signed.head, &signed.writer_signature) {
        bail!(
            "no cosignature: the proposal for log {} at size {} is not signed by the log's writer",
            hex(&signed.head.log_id),
            signed.head.tree_size
        );
    }
    let signature = signing::sign(key, &signed.cosign_message(), SignSite::StatusLogCosign)?;
    Ok(Cosignature {
        witness: witness.fingerprint,
        signature,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keystore::{KeyRecord, KeyStore};
    use crate::signing::sites;

    /// A folder of its own under the system's temporary folder, removed
    /// when dropped.
    struct TempDir(std::path::PathBuf);

    impl TempDir {
        fn new() -> Self {
            let dir = std::env::temp_dir()
                .join(format!("pqtg-statuslog-head-test-{}", uuid::Uuid::new_v4()));
            Self(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// A key store with two writer keys (the log's and a stranger's), four
    /// witness keys (three listed in the policies of these tests and a
    /// stranger's), and one key of another role.
    struct Bench {
        _dir: TempDir,
        store: KeyStore,
        writer: [u8; 32],
        stranger_writer: [u8; 32],
        witnesses: [[u8; 32]; 3],
        stranger_witness: [u8; 32],
        handshake: [u8; 32],
    }

    fn add(store: &mut KeyStore, algorithm: KeyAlg, role: Role) -> [u8; 32] {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(algorithm.sign_algorithm())
            .unwrap();
        let record = KeyRecord {
            algorithm,
            role,
            created: 1_794_000_000,
            not_after: 1_794_000_000 + 365 * 86_400,
            secret: provider.export_signing_key(&key).unwrap(),
            public,
        };
        store.add(&record).unwrap().fingerprint
    }

    impl Bench {
        fn new() -> Self {
            let dir = TempDir::new();
            let mut store = KeyStore::create(&dir.0).unwrap();
            let writer = add(&mut store, HEAD_ALGORITHM, Role::StatusLogWriter);
            let stranger_writer = add(&mut store, HEAD_ALGORITHM, Role::StatusLogWriter);
            let witnesses =
                [0, 1, 2].map(|_| add(&mut store, HEAD_ALGORITHM, Role::StatusLogWitness));
            let stranger_witness = add(&mut store, HEAD_ALGORITHM, Role::StatusLogWitness);
            let handshake = add(&mut store, HEAD_ALGORITHM, Role::GatewayHandshake);
            Self {
                _dir: dir,
                store,
                writer,
                stranger_writer,
                witnesses,
                stranger_witness,
                handshake,
            }
        }

        fn key(&self, role: Role, fingerprint: &[u8; 32]) -> &StoredKey {
            self.store
                .find(role, HEAD_ALGORITHM, fingerprint)
                .expect("a key of the bench")
        }

        fn writer_key(&self) -> &StoredKey {
            self.key(Role::StatusLogWriter, &self.writer)
        }

        fn stranger_writer_key(&self) -> &StoredKey {
            self.key(Role::StatusLogWriter, &self.stranger_writer)
        }

        fn witness_key(&self, i: usize) -> &StoredKey {
            self.key(Role::StatusLogWitness, &self.witnesses[i])
        }

        fn stranger_witness_key(&self) -> &StoredKey {
            self.key(Role::StatusLogWitness, &self.stranger_witness)
        }

        fn writer(&self) -> WriterPublicKey {
            writer_public_key(self.writer_key()).unwrap()
        }

        fn policy(&self, threshold: usize) -> WitnessPolicy {
            let list = (0..3)
                .map(|i| {
                    WitnessPublicKey::new(&format!("w{i}"), self.witness_key(i).public.clone())
                        .unwrap()
                })
                .collect();
            WitnessPolicy::new(self.writer(), list, threshold).unwrap()
        }

        fn signed(&self) -> SignedHead {
            sign_head(self.writer_key(), head()).unwrap()
        }

        /// `head`, signed by the writer and cosigned by the witnesses at
        /// these places.
        fn cosigned(&self, head: TreeHead, signers: &[usize]) -> CosignedHead {
            let signed = sign_head(self.writer_key(), head).unwrap();
            CosignedHead {
                head,
                cosignatures: signers
                    .iter()
                    .map(|&i| cosign(self.witness_key(i), &self.writer(), &signed).unwrap())
                    .collect(),
                writer_signature: signed.writer_signature,
            }
        }
    }

    fn head() -> TreeHead {
        TreeHead {
            log_id: [5; 32],
            tree_size: 3,
            root: [6; 32],
            timestamp_ms: 1_789_000_000_000,
        }
    }

    #[test]
    fn k_distinct_valid_cosignatures_are_accepted() {
        let b = Bench::new();
        let p = b.policy(2);
        assert_eq!(p.check(&b.cosigned(head(), &[0, 1])), Ok(vec![0, 1]));
        assert_eq!(p.check(&b.cosigned(head(), &[2, 0, 1])), Ok(vec![2, 0, 1]));
        assert_eq!(
            b.policy(3)
                .check(&b.cosigned(head(), &[0, 1, 2]))
                .unwrap()
                .len(),
            3
        );
    }

    #[test]
    fn k_minus_one_valid_cosignatures_are_refused() {
        let b = Bench::new();
        assert_eq!(
            b.policy(2).check(&b.cosigned(head(), &[1])),
            Err(HeadError::BelowThreshold {
                valid: 1,
                needed: 2
            })
        );
        assert!(b.policy(3).check(&b.cosigned(head(), &[0, 2])).is_err());
        assert!(b.policy(1).check(&b.cosigned(head(), &[])).is_err());
    }

    #[test]
    fn a_head_the_writer_did_not_sign_is_refused_whatever_its_cosignatures() {
        let b = Bench::new();
        let p = b.policy(2);
        let good = b.cosigned(head(), &[0, 1, 2]);
        assert!(p.check(&good).is_ok());
        assert!(p.verify_writer(&good.signed()));
        // No writer signature, a junk one, a truncated one.
        for sig in [
            Vec::new(),
            vec![0x42; HEAD_SIGNATURE_LEN],
            good.writer_signature[..100].to_vec(),
        ] {
            let mut bad = good.clone();
            bad.writer_signature = sig;
            assert_eq!(p.check(&bad), Err(HeadError::WriterSignature));
        }
        // A stranger's writer key, and three witnesses that were given that
        // key as the writer's: they cosigned what the stranger signed, and
        // that is still not a head of this log's writer.
        let forged = sign_head(b.stranger_writer_key(), head()).unwrap();
        let strangers_key = writer_public_key(b.stranger_writer_key()).unwrap();
        let cosigned = CosignedHead {
            head: head(),
            writer_signature: forged.writer_signature.clone(),
            cosignatures: (0..3)
                .map(|i| cosign(b.witness_key(i), &strangers_key, &forged).unwrap())
                .collect(),
        };
        assert_eq!(p.valid_signers(&cosigned), vec![0, 1, 2]);
        assert_eq!(p.check(&cosigned), Err(HeadError::WriterSignature));
        assert!(!p.verify_writer(&forged));
        // The writer's signature over another head.
        let mut moved = good.clone();
        moved.head.timestamp_ms += 1;
        assert_eq!(p.check(&moved), Err(HeadError::WriterSignature));
    }

    #[test]
    fn a_witness_does_not_cosign_what_the_writer_did_not_sign() {
        let b = Bench::new();
        let writer = b.writer();
        let good = b.signed();
        // A stranger's signature, a junk one, none, and the writer's own
        // signature moved to another head: no cosignature, and no signature
        // is made at all.
        let forged = sign_head(b.stranger_writer_key(), head()).unwrap();
        let junk = SignedHead {
            head: head(),
            writer_signature: vec![0x42; HEAD_SIGNATURE_LEN],
        };
        let none = SignedHead {
            head: head(),
            writer_signature: Vec::new(),
        };
        let mut moved = good.clone();
        moved.head.tree_size += 1;
        for proposal in [&forged, &junk, &none, &moved] {
            let (answer, signed_at) = sites::during(|| cosign(b.witness_key(0), &writer, proposal));
            let why = answer.unwrap_err().to_string();
            assert!(why.contains("is not signed by the log's writer"), "{why}");
            assert_eq!(signed_at, vec![], "no signature is made for a refusal");
        }
        // The writer's own proposal is cosigned, at the witness's site.
        let (answer, signed_at) = sites::during(|| cosign(b.witness_key(0), &writer, &good));
        assert_eq!(signed_at, vec![SignSite::StatusLogCosign]);
        let c = answer.unwrap();
        assert_eq!(c.witness, b.witnesses[0]);
        assert_eq!(c.signature.len(), HEAD_SIGNATURE_LEN);
        // And the writer signs at its own.
        let (signed, signed_at) = sites::during(|| sign_head(b.writer_key(), head()).unwrap());
        assert_eq!(signed_at, vec![SignSite::StatusLogHead]);
        assert_eq!(signed.writer_signature.len(), HEAD_SIGNATURE_LEN);
    }

    #[test]
    fn a_key_signs_only_in_its_role() {
        let b = Bench::new();
        let writer = b.writer();
        let good = b.signed();
        // A witness key, and a key of another role, do not sign a head.
        for (key, role) in [
            (b.witness_key(0), "status-log-witness"),
            (
                b.key(Role::GatewayHandshake, &b.handshake),
                "gateway-handshake",
            ),
        ] {
            let (answer, signed_at) = sites::during(|| sign_head(key, head()));
            let why = answer.unwrap_err().to_string();
            assert!(
                why.contains(&format!("a {role} key does not sign as status-log-writer")),
                "{why}"
            );
            assert_eq!(signed_at, vec![]);
            assert!(writer_public_key(key).is_err());
        }
        // The writer's key, and a key of another role, do not cosign.
        for (key, role) in [
            (b.writer_key(), "status-log-writer"),
            (
                b.key(Role::GatewayHandshake, &b.handshake),
                "gateway-handshake",
            ),
        ] {
            let (answer, signed_at) = sites::during(|| cosign(key, &writer, &good));
            let why = answer.unwrap_err().to_string();
            assert!(
                why.contains(&format!("a {role} key does not sign as status-log-witness")),
                "{why}"
            );
            assert_eq!(signed_at, vec![]);
        }
        // A witness is named by the fingerprint the key store prints.
        let c = cosign(b.witness_key(1), &writer, &good).unwrap();
        assert_eq!(
            keystore::format_fingerprint(HEAD_ALGORITHM, &c.witness),
            b.witness_key(1).printed_fingerprint()
        );
        assert_eq!(
            keystore::format_fingerprint(HEAD_ALGORITHM, writer.fingerprint()),
            b.writer_key().printed_fingerprint()
        );
    }

    #[test]
    fn a_cosignature_covers_the_writer_signature_it_was_made_for() {
        let b = Bench::new();
        let p = b.policy(2);
        let good = b.cosigned(head(), &[0, 1]);
        // The same head signed again by the writer (hedged: other bytes). The
        // writer signature is valid, but the cosignatures were made for the
        // other one and count for nothing here.
        let resigned = sign_head(b.writer_key(), head()).unwrap();
        assert_ne!(resigned.writer_signature, good.writer_signature);
        let swapped = CosignedHead {
            writer_signature: resigned.writer_signature,
            ..good.clone()
        };
        assert_eq!(p.valid_signers(&swapped), Vec::<usize>::new());
        assert_eq!(
            p.check(&swapped),
            Err(HeadError::BelowThreshold {
                valid: 0,
                needed: 2
            })
        );
    }

    #[test]
    fn writer_and_witness_signatures_cannot_stand_in_for_each_other() {
        let b = Bench::new();
        let s = b.signed();
        assert_ne!(s.head.writer_message(), s.cosign_message());
        assert_ne!(s.head.writer_message(), s.head.cosign_message(&[]));
        // A cosignature's bytes offered as the writer's signature.
        let c = cosign(b.witness_key(0), &b.writer(), &s).unwrap();
        assert!(!b.writer().verify(&s.head, &c.signature));
        // The writer's signature offered as a cosignature, under a policy
        // whose only witness key is the writer's: refused when the policy is
        // made.
        let as_witness = WitnessPublicKey::new("w", b.writer_key().public.clone()).unwrap();
        let err = WitnessPolicy::new(b.writer(), vec![as_witness], 1)
            .unwrap_err()
            .to_string();
        assert!(err.contains("writer's key"), "{err}");
        // A witness that was handed its own key as the writer's refuses too.
        let own = WriterPublicKey::new(b.witness_key(0).public.clone()).unwrap();
        let err = cosign(b.witness_key(0), &own, &s).unwrap_err().to_string();
        assert!(err.contains("is the writer's key"), "{err}");
    }

    #[test]
    fn the_same_witness_twice_counts_once() {
        let b = Bench::new();
        let p = b.policy(2);
        // The same entry listed twice.
        let mut ch = b.cosigned(head(), &[0]);
        ch.cosignatures.push(ch.cosignatures[0].clone());
        assert_eq!(p.valid_signers(&ch), vec![0]);
        assert!(p.check(&ch).is_err());
        // Two different valid (hedged) signatures by one key.
        let second = cosign(b.witness_key(0), &b.writer(), &ch.signed()).unwrap();
        assert_ne!(second.signature, ch.cosignatures[0].signature);
        ch.cosignatures[1] = second;
        assert_eq!(p.valid_signers(&ch), vec![0]);
        assert!(p.check(&ch).is_err());
        // An invalid one first does not stop a valid one by the same key.
        let mut junk_first = b.cosigned(head(), &[1, 2]);
        let mut junk = junk_first.cosignatures[0].clone();
        junk.signature[10] ^= 1;
        junk_first.cosignatures.insert(0, junk);
        assert_eq!(p.valid_signers(&junk_first), vec![1, 2]);
    }

    #[test]
    fn a_policy_listing_the_same_key_or_name_twice_is_refused() {
        let b = Bench::new();
        let k = b.witness_key(0).public.clone();
        let list = vec![
            WitnessPublicKey::new("a", k.clone()).unwrap(),
            WitnessPublicKey::new("b", k).unwrap(),
        ];
        let err = WitnessPolicy::new(b.writer(), list, 1)
            .unwrap_err()
            .to_string();
        assert!(err.contains("same key"), "{err}");
        let list = vec![
            WitnessPublicKey::new("a", b.witness_key(0).public.clone()).unwrap(),
            WitnessPublicKey::new("a", b.witness_key(1).public.clone()).unwrap(),
        ];
        let err = WitnessPolicy::new(b.writer(), list, 1)
            .unwrap_err()
            .to_string();
        assert!(err.contains("listed twice"), "{err}");
        // The threshold is between 1 and n, and n is at most 32.
        let one = || vec![WitnessPublicKey::new("a", b.witness_key(0).public.clone()).unwrap()];
        for k in [0, 2] {
            let err = WitnessPolicy::new(b.writer(), one(), k)
                .unwrap_err()
                .to_string();
            assert!(err.contains("must be between 1 and"), "{err}");
        }
        assert!(WitnessPolicy::new(b.writer(), Vec::new(), 1).is_err());
        assert!(WitnessPolicy::new(b.writer(), one(), 1).is_ok());
    }

    #[test]
    fn a_witness_the_policy_does_not_list_does_not_count() {
        let b = Bench::new();
        let p = b.policy(2);
        let mut ch = b.cosigned(head(), &[0]);
        let strangers = cosign(b.stranger_witness_key(), &b.writer(), &ch.signed()).unwrap();
        ch.cosignatures.push(strangers.clone());
        assert_eq!(p.valid_signers(&ch), vec![0]);
        // A listed witness's fingerprint on a stranger's signature counts for
        // nothing.
        let mut forged = strangers;
        forged.witness = b.witnesses[1];
        ch.cosignatures.push(forged);
        assert_eq!(p.valid_signers(&ch), vec![0]);
        assert!(p.check(&ch).is_err());
    }

    #[test]
    fn a_signature_over_another_head_does_not_count() {
        let b = Bench::new();
        let p = b.policy(2);
        let good = b.cosigned(head(), &[0, 1]);
        let mut changed = Vec::new();
        let mut h = head();
        h.tree_size += 1;
        changed.push(h);
        let mut h = head();
        h.root[0] ^= 1;
        changed.push(h);
        let mut h = head();
        h.timestamp_ms += 1;
        changed.push(h);
        let mut h = head();
        h.log_id[31] ^= 1;
        changed.push(h);
        for h in changed {
            let moved = CosignedHead {
                head: h,
                writer_signature: good.writer_signature.clone(),
                cosignatures: good.cosignatures.clone(),
            };
            assert_eq!(p.valid_signers(&moved), Vec::<usize>::new(), "{h:?}");
            assert_eq!(p.check(&moved), Err(HeadError::WriterSignature), "{h:?}");
        }
    }

    #[test]
    fn malformed_signatures_or_keys_count_as_invalid_without_panicking() {
        let b = Bench::new();
        let p = b.policy(1);
        let id = b.witnesses[0];
        let s = b.signed();
        let good = cosign(b.witness_key(0), &b.writer(), &s).unwrap().signature;
        let mut long = good.clone();
        long.push(0);
        for sig in [
            Vec::new(),
            vec![0u8; 10],
            good[..100].to_vec(),
            long,
            vec![0xff; HEAD_SIGNATURE_LEN],
        ] {
            let ch = CosignedHead {
                head: head(),
                writer_signature: s.writer_signature.clone(),
                cosignatures: vec![Cosignature {
                    witness: id,
                    signature: sig,
                }],
            };
            assert_eq!(
                p.check(&ch),
                Err(HeadError::BelowThreshold {
                    valid: 0,
                    needed: 1
                })
            );
        }
        // A key of the wrong length is refused when it is listed.
        let len = HEAD_ALGORITHM.public_len();
        assert!(WitnessPublicKey::new("x", vec![0; 10]).is_err());
        assert!(WitnessPublicKey::new("x", vec![0; len + 1]).is_err());
        assert!(WriterPublicKey::new(vec![0; len - 1]).is_err());
        // A key of the right length that is junk verifies nothing.
        let junk_key = vec![0xab; len];
        let junk = WitnessPolicy::new(
            b.writer(),
            vec![WitnessPublicKey::new("junk", junk_key.clone()).unwrap()],
            1,
        )
        .unwrap();
        let mut ch = b.cosigned(head(), &[0]);
        ch.cosignatures[0].witness = keystore::fingerprint(HEAD_ALGORITHM, &junk_key).unwrap();
        assert!(junk.check(&ch).is_err());
        let junk_writer = WriterPublicKey::new(junk_key).unwrap();
        assert!(!junk_writer.verify(&s.head, &s.writer_signature));
        // A signature of another algorithm's size (SLH-DSA-SHAKE-128f is
        // 17,088 bytes) is refused on length, never parsed as ML-DSA.
        let ch = CosignedHead {
            head: head(),
            writer_signature: s.writer_signature.clone(),
            cosignatures: vec![Cosignature {
                witness: id,
                signature: vec![0x5a; 17_088],
            }],
        };
        assert!(p.check(&ch).is_err());
        let mut long_writer = s.clone();
        long_writer.writer_signature = vec![0x5a; 17_088];
        assert!(!p.verify_writer(&long_writer));
    }

    #[test]
    fn the_cosignature_list_is_capped_at_2n() {
        let b = Bench::new();
        let p = b.policy(2);
        let good = b.cosigned(head(), &[0, 1, 2]);
        let junk = cosign(b.stranger_witness_key(), &b.writer(), &good.signed()).unwrap();
        let mut ch = CosignedHead {
            head: head(),
            writer_signature: good.writer_signature.clone(),
            cosignatures: vec![junk; 2 * p.len()],
        };
        ch.cosignatures.extend(good.cosignatures);
        assert!(p.check(&ch).is_err(), "entries past 2n are not examined");
        ch.cosignatures.drain(..2);
        assert_eq!(p.valid_signers(&ch), vec![0, 1], "within 2n they count");
    }

    #[test]
    fn head_messages_bind_every_field() {
        let sig = vec![7u8; HEAD_SIGNATURE_LEN];
        let base = (head().writer_message(), head().cosign_message(&sig));
        let mut h = head();
        h.log_id[0] ^= 1;
        let mut variants = vec![h];
        let mut h = head();
        h.tree_size ^= 1;
        variants.push(h);
        let mut h = head();
        h.root[0] ^= 1;
        variants.push(h);
        let mut h = head();
        h.timestamp_ms ^= 1;
        variants.push(h);
        for h in variants {
            assert_ne!(h.writer_message(), base.0, "{h:?}");
            assert_ne!(h.cosign_message(&sig), base.1, "{h:?}");
        }
        let mut other_sig = sig.clone();
        other_sig[0] ^= 1;
        assert_ne!(head().cosign_message(&other_sig), base.1);
        assert_eq!(
            (head().writer_message(), head().cosign_message(&sig)),
            base,
            "deterministic"
        );
        // The size and the time do not trade places: the two numbers are
        // separate parts of the message.
        let mut swapped = head();
        std::mem::swap(&mut swapped.tree_size, &mut swapped.timestamp_ms);
        assert_ne!(swapped.writer_message(), base.0);
    }

    #[test]
    fn a_head_is_written_and_read_back_and_what_is_not_one_is_refused() {
        let b = Bench::new();
        let ch = b.cosigned(head(), &[0, 2]);
        let text = serde_json::to_string(&ch).unwrap();
        let back: CosignedHead = serde_json::from_str(&text).unwrap();
        assert_eq!(back, ch);
        assert_eq!(b.policy(2).check(&back), Ok(vec![0, 2]));
        // The 32-byte values are 64 hex digits and the signatures base64.
        let v: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(v["head"]["log_id"], hex(&[5; 32]));
        assert_eq!(v["head"]["root"], hex(&[6; 32]));
        assert_eq!(v["head"]["tree_size"], 3);
        assert_eq!(v["head"]["timestamp_ms"], 1_789_000_000_000u64);
        assert_eq!(v["cosignatures"][1]["witness"], hex(&b.witnesses[2]));
        // A field that is not one of a head's, a short identifier, a
        // signature that is not base64, a size that is not a number: refused.
        for (from, to) in [
            ("\"tree_size\":3", "\"tree_size\":3,\"extra\":1"),
            ("\"tree_size\":3", "\"tree_size\":\"3\""),
            ("\"tree_size\":3", "\"tree_size\":-3"),
            (
                &format!("\"log_id\":\"{}\"", hex(&[5; 32])),
                "\"log_id\":\"0505\"",
            ),
            ("\"writer_signature\":\"", "\"writer_signature\":\"*"),
        ] {
            assert!(text.contains(from), "{from}");
            let changed = text.replacen(from, to, 1);
            assert!(
                serde_json::from_str::<CosignedHead>(&changed).is_err(),
                "{to}"
            );
        }
    }

    #[test]
    fn the_public_keys_show_their_fingerprints_and_not_their_bytes() {
        let b = Bench::new();
        let w = format!("{:?}", b.writer());
        assert!(w.contains(&b.writer_key().printed_fingerprint()), "{w}");
        let p = format!("{:?}", b.policy(2));
        assert!(p.contains(&b.witness_key(2).printed_fingerprint()), "{p}");
        assert!(p.contains("w2"), "{p}");
        assert!(
            p.len() < 1_500,
            "no key bytes in it: {} characters",
            p.len()
        );
    }
}
