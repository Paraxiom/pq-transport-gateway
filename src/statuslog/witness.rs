//! The witness's own rules, and what it remembers.
//!
//! A witness cosigns a head of the log only when all of this holds, checked
//! in this order:
//!
//! ```text
//! 1. the writer signed it          the writer's key, as this witness was given it
//! 2. it is a head of this log      its log_id
//! 3. it is not too large           tree_size <= max_log_entries; an empty log has the empty root
//! 4. it is fresh                   not older than max_cosign_age_ms, not dated more than
//!                                  max_future_skew_ms ahead of this witness's clock
//! 5. time did not go back          not dated before the last head this witness cosigned
//! 6. the log did not shrink        not smaller than that head
//! 7. the log did not fork          at the same size, the same root
//! 8. history was not rewritten     at a larger size, a consistency proof from that head
//!                                  (RFC 9162 2.1.4) that verifies
//! ```
//!
//! Rules 5 to 8 need a memory: the last head this witness cosigned, kept in
//! a state file ([`WitnessState`]). The file holds the writer's signed
//! proposal and the witness's own cosignature on it, so it can be checked
//! when it is read: a state that is not a head this witness cosigned for
//! this log's writer is refused, and the witness does not start on it.
//!
//! **One way to a cosignature.** [`Witness::cosign`] makes every check
//! itself, signs, writes the new state to disk, and only then hands the
//! cosignature out. So no cosignature leaves this process for a head the
//! witness would not remember after a crash, and none for a head it did not
//! check. [`Witness::examine`] says what the witness would do and signs
//! nothing: a caller uses it to learn that a consistency proof is needed
//! before it asks the writer for one.
//!
//! **Evidence.** When rule 7 or 8 refuses, the witness holds two heads the
//! writer signed that no single append-only history contains.
//! [`Witness::evidence`] puts both in one JSON value, each with the writer's
//! signature, which anyone can check with the writer's public key.
//!
//! **What this does not do.**
//! - It does not talk to anything: the witness that asks a writer over the
//!   network, and the file it writes evidence to, come with the node.
//! - A first cosignature takes the history up to that head on trust: a
//!   witness that has cosigned nothing has nothing to compare with.
//! - The state file is this witness's memory and nothing guards it against
//!   its own host: whoever can put an older state file back makes the
//!   witness forget what it cosigned since. A counter outside the file (a
//!   hardware one) would close that; none is used.
//! - The clock is the caller's: every function takes the time as a number.

use super::head::{
    self, key_of_role, Cosignature, CosignedHead, SignedHead, TreeHead, WitnessPolicy,
    WitnessPublicKey, WriterPublicKey,
};
use super::merkle::{empty_root, verify_consistency};
use super::{hex, serde_hex32, write_atomic, Hash};
use crate::keystore::{Role, StoredKey};
use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

/// What a state file says it is.
pub const STATE_KIND: &str = "pqtg-statuslog-witness-state-v1";
/// What an evidence value says it is.
pub const EVIDENCE_KIND: &str = "pqtg-statuslog-fork-evidence-v1";

/// The three numbers a witness is given with the log: they come from the
/// log's configuration, which every witness of a log shares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WitnessLimits {
    /// Most entries a head may cover.
    pub max_log_entries: u64,
    /// How old a head may be when it is cosigned, in milliseconds.
    pub max_cosign_age_ms: u64,
    /// How far ahead of this witness's clock a head may be dated, in
    /// milliseconds.
    pub max_future_skew_ms: u64,
}

/// The last head a witness cosigned: the writer's proposal, and the
/// witness's cosignature on it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LastCosigned {
    pub signed: SignedHead,
    pub cosignature: Cosignature,
}

/// What a witness remembers, as its state file holds it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WitnessState {
    /// [`STATE_KIND`].
    pub kind: String,
    /// The log this witness witnesses.
    #[serde(with = "serde_hex32")]
    pub log_id: [u8; 32],
    /// The last head it cosigned; nothing before the first.
    pub last: Option<LastCosigned>,
}

impl WitnessState {
    /// A witness that has cosigned nothing.
    pub fn initial(log_id: &[u8; 32]) -> Self {
        Self {
            kind: STATE_KIND.to_string(),
            log_id: *log_id,
            last: None,
        }
    }

    /// The head this witness last cosigned.
    pub fn last_head(&self) -> Option<&TreeHead> {
        self.last.as_ref().map(|l| &l.signed.head)
    }
}

/// Why a witness refuses to cosign. Each is a rule of the module docs.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Refusal {
    #[error(
        "the head is not signed by the log's writer: it is anyone's word, and nothing else \
         about it is looked at"
    )]
    WriterSignature,
    #[error("the head belongs to another log")]
    WrongLog,
    #[error("the head covers {size} entries, over the limit of {max}")]
    TooLarge { size: u64, max: u64 },
    #[error("the head says the log is empty and gives a root that is not the empty log's")]
    EmptyLogWithARoot,
    #[error("the head is {age_ms} ms old, past the age at which a head is still cosigned")]
    NotFresh { age_ms: u64 },
    #[error("the head is dated {ahead_ms} ms ahead of this witness's clock, past what is allowed")]
    FutureDated { ahead_ms: u64 },
    #[error("the head is dated before the last head this witness cosigned")]
    TimeWentBack,
    #[error("rollback: the log went from {from} to {to} entries")]
    Rollback { from: u64, to: u64 },
    #[error("fork at size {size}: this witness cosigned root {ours}, the writer now shows root {theirs}")]
    Fork {
        size: u64,
        ours: String,
        theirs: String,
    },
    #[error(
        "the consistency proof from size {from} to {to} does not verify: history was rewritten"
    )]
    Inconsistent { from: u64, to: u64 },
}

impl Refusal {
    /// Does this refusal show two writer-signed heads that no one history
    /// contains? Those are the ones evidence is kept for.
    pub fn is_evidence_of_a_fork(&self) -> bool {
        matches!(self, Refusal::Fork { .. } | Refusal::Inconsistent { .. })
    }
}

/// What a witness will do with a head it has not refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    /// The very proposal it last cosigned: it hands back the cosignature it
    /// made then and signs nothing.
    AlreadyCosigned,
    /// It has cosigned nothing yet: nothing to check against.
    FirstCosign,
    /// The same size and root as the last head: a newer date, or the same
    /// head signed again by the writer.
    Refresh,
    /// A larger size: a consistency proof from `from` must verify first
    /// (none is needed from 0, which every tree extends).
    Extend { from: u64 },
}

/// Rules 2 to 7 on a head whose writer signature has verified. Pure:
/// `now_ms` is passed in. A head that is the last one cosigned, date
/// included, is [`Decision::AlreadyCosigned`]; whether the writer's
/// signature on it is the same one is for [`Witness::examine`] to say.
pub fn decide(
    state: &WitnessState,
    proposed: &TreeHead,
    limits: &WitnessLimits,
    now_ms: u64,
) -> Result<Decision, Refusal> {
    if proposed.log_id != state.log_id {
        return Err(Refusal::WrongLog);
    }
    if proposed.tree_size > limits.max_log_entries {
        return Err(Refusal::TooLarge {
            size: proposed.tree_size,
            max: limits.max_log_entries,
        });
    }
    if proposed.tree_size == 0 && proposed.root != empty_root() {
        return Err(Refusal::EmptyLogWithARoot);
    }
    if proposed
        .timestamp_ms
        .saturating_add(limits.max_cosign_age_ms)
        < now_ms
    {
        return Err(Refusal::NotFresh {
            age_ms: now_ms - proposed.timestamp_ms,
        });
    }
    if proposed.timestamp_ms > now_ms.saturating_add(limits.max_future_skew_ms) {
        return Err(Refusal::FutureDated {
            ahead_ms: proposed.timestamp_ms - now_ms,
        });
    }
    let Some(ours) = state.last_head() else {
        return Ok(Decision::FirstCosign);
    };
    if proposed.timestamp_ms < ours.timestamp_ms {
        return Err(Refusal::TimeWentBack);
    }
    if proposed.tree_size < ours.tree_size {
        return Err(Refusal::Rollback {
            from: ours.tree_size,
            to: proposed.tree_size,
        });
    }
    if proposed.tree_size == ours.tree_size {
        if proposed.root != ours.root {
            return Err(Refusal::Fork {
                size: proposed.tree_size,
                ours: hex(&ours.root),
                theirs: hex(&proposed.root),
            });
        }
        return Ok(if proposed.timestamp_ms == ours.timestamp_ms {
            Decision::AlreadyCosigned
        } else {
            Decision::Refresh
        });
    }
    Ok(Decision::Extend {
        from: ours.tree_size,
    })
}

/// Rule 8: a larger head must be an append-only extension of the last one
/// cosigned.
pub fn check_extension(
    ours: &TreeHead,
    proposed: &TreeHead,
    proof: &[Hash],
) -> Result<(), Refusal> {
    if verify_consistency(
        ours.tree_size,
        proposed.tree_size,
        &ours.root,
        &proposed.root,
        proof,
    ) {
        Ok(())
    } else {
        Err(Refusal::Inconsistent {
            from: ours.tree_size,
            to: proposed.tree_size,
        })
    }
}

/// What [`Witness::cosign`] did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// A cosignature made now, after the state that remembers it was
    /// written to disk.
    Cosigned {
        decision: Decision,
        cosignature: Cosignature,
    },
    /// The very proposal the witness last cosigned: the cosignature it made
    /// then. Nothing was signed and nothing was written.
    AlreadyCosigned(Cosignature),
    /// A rule refused. Nothing was signed and nothing was written.
    Refused(Refusal),
}

/// A witness of one log: its key, the writer's key as it was given it, the
/// limits, and its memory.
pub struct Witness<'k> {
    key: &'k StoredKey,
    writer: WriterPublicKey,
    limits: WitnessLimits,
    state_path: PathBuf,
    state: WitnessState,
}

impl std::fmt::Debug for Witness<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Witness")
            .field("key", &self.key.printed_fingerprint())
            .field("writer", &self.writer)
            .field("limits", &self.limits)
            .field("state_path", &self.state_path)
            .field("log_id", &hex(&self.state.log_id))
            .field("last_head", &self.state.last_head())
            .finish()
    }
}

impl<'k> Witness<'k> {
    /// A witness of the log `log_id`, with a `status-log-witness` key of the
    /// key store and the public key of the log's writer. Its memory is the
    /// file at `state_path`; with no file there it has cosigned nothing, and
    /// the file is written at its first cosignature.
    ///
    /// Refused: a key of another role; a witness key that is the writer's;
    /// and a state file that is not this witness's memory of this log
    /// ([`Witness::check_state`]).
    pub fn open(
        key: &'k StoredKey,
        writer: WriterPublicKey,
        log_id: &[u8; 32],
        limits: WitnessLimits,
        state_path: &Path,
    ) -> Result<Self> {
        key_of_role(key, Role::StatusLogWitness)?;
        if key.public == writer.bytes() {
            bail!("this witness key is the writer's key: a writer does not witness its own log");
        }
        let state = match std::fs::read_to_string(state_path) {
            Ok(text) => {
                let state: WitnessState = serde_json::from_str(&text).with_context(|| {
                    format!("{} is not a witness state file", state_path.display())
                })?;
                Self::check_state(&state, key, &writer, log_id)
                    .with_context(|| format!("the witness state {}", state_path.display()))?;
                state
            }
            Err(e) if e.kind() == ErrorKind::NotFound => WitnessState::initial(log_id),
            Err(e) => {
                return Err(e).with_context(|| format!("could not read {}", state_path.display()))
            }
        };
        Ok(Self {
            key,
            writer,
            limits,
            state_path: state_path.to_path_buf(),
            state,
        })
    }

    /// Is `state` this witness's memory of this log? It must say what it is
    /// and name the log; and the head it holds, if any, must be of this log,
    /// signed by the log's writer and cosigned by this witness's key, the
    /// cosignature covering that very proposal.
    fn check_state(
        state: &WitnessState,
        key: &StoredKey,
        writer: &WriterPublicKey,
        log_id: &[u8; 32],
    ) -> Result<()> {
        if state.kind != STATE_KIND {
            bail!("says it is {:?}, not {STATE_KIND:?}", state.kind);
        }
        if &state.log_id != log_id {
            bail!(
                "belongs to another log (log_id {}); refusing to reuse it",
                hex(&state.log_id)
            );
        }
        let Some(last) = &state.last else {
            return Ok(());
        };
        if &last.signed.head.log_id != log_id {
            bail!("holds a head of another log");
        }
        let me = WitnessPublicKey::new("this witness", key.public.clone())?;
        let policy = WitnessPolicy::new(writer.clone(), vec![me], 1)?;
        let held = CosignedHead {
            head: last.signed.head,
            writer_signature: last.signed.writer_signature.clone(),
            cosignatures: vec![last.cosignature.clone()],
        };
        policy.check(&held).map(|_| ()).map_err(|why| {
            anyhow::anyhow!(
                "holds a head that is not one this witness cosigned for this log's writer ({why})"
            )
        })
    }

    /// What this witness remembers.
    pub fn state(&self) -> &WitnessState {
        &self.state
    }

    /// The writer's key, as this witness was given it.
    pub fn writer(&self) -> &WriterPublicKey {
        &self.writer
    }

    /// What this witness would do with `proposed` at `now_ms`: rules 1 to 7.
    /// It signs nothing and writes nothing. [`Decision::Extend`] says from
    /// which size a consistency proof is wanted.
    pub fn examine(&self, proposed: &SignedHead, now_ms: u64) -> Result<Decision, Refusal> {
        // Before its log, size, root or time are looked at.
        if !self
            .writer
            .verify(&proposed.head, &proposed.writer_signature)
        {
            return Err(Refusal::WriterSignature);
        }
        let decision = decide(&self.state, &proposed.head, &self.limits, now_ms)?;
        if decision == Decision::AlreadyCosigned
            && self
                .state
                .last
                .as_ref()
                .is_some_and(|l| l.signed.writer_signature != proposed.writer_signature)
        {
            // The same head, signed again by the writer: the cosignature
            // held covers the other signature and counts for nothing here.
            return Ok(Decision::Refresh);
        }
        Ok(decision)
    }

    /// The one way this witness cosigns. Every rule of the module docs is
    /// checked here, `proof` being the consistency proof from the last head
    /// cosigned to `proposed` (looked at only when the log grew from a size
    /// above 0). Then the cosignature is made, the state that remembers it
    /// is written to disk, and only then is the cosignature handed out.
    ///
    /// An error is not a refusal: the state could not be written, or the
    /// signature could not be made. Nothing was handed out, and what this
    /// witness remembers has not changed.
    pub fn cosign(
        &mut self,
        proposed: &SignedHead,
        proof: &[Hash],
        now_ms: u64,
    ) -> Result<Outcome> {
        let decision = match self.examine(proposed, now_ms) {
            Ok(decision) => decision,
            Err(refusal) => return Ok(Outcome::Refused(refusal)),
        };
        match (decision, &self.state.last) {
            (Decision::AlreadyCosigned, Some(last)) => {
                return Ok(Outcome::AlreadyCosigned(last.cosignature.clone()));
            }
            (Decision::Extend { .. }, Some(last)) => {
                if let Err(refusal) = check_extension(&last.signed.head, &proposed.head, proof) {
                    return Ok(Outcome::Refused(refusal));
                }
            }
            _ => {}
        }
        let cosignature = head::cosign(self.key, &self.writer, proposed)?;
        let next = WitnessState {
            kind: STATE_KIND.to_string(),
            log_id: self.state.log_id,
            last: Some(LastCosigned {
                signed: proposed.clone(),
                cosignature: cosignature.clone(),
            }),
        };
        // On disk before the cosignature leaves this function: after a
        // crash the witness still knows what it signed.
        let bytes = serde_json::to_vec_pretty(&next)?;
        write_atomic(&self.state_path, &bytes).with_context(|| {
            format!(
                "the witness state {} could not be written: no cosignature is handed out",
                self.state_path.display()
            )
        })?;
        self.state = next;
        Ok(Outcome::Cosigned {
            decision,
            cosignature,
        })
    }

    /// The two writer-signed heads behind a refusal for a fork or a rewrite,
    /// in one value anyone can check with the writer's public key: `ours`,
    /// the proposal this witness cosigned, and `theirs`, the one it refused.
    /// Nothing for any other refusal, and nothing from a witness that has
    /// cosigned no head.
    pub fn evidence(
        &self,
        proposed: &SignedHead,
        refusal: &Refusal,
        proof: &[Hash],
        detected_at_ms: u64,
    ) -> Option<serde_json::Value> {
        if !refusal.is_evidence_of_a_fork() {
            return None;
        }
        let last = self.state.last.as_ref()?;
        Some(serde_json::json!({
            "kind": EVIDENCE_KIND,
            "witness": self.key.printed_fingerprint(),
            "detected_at_ms": detected_at_ms,
            "refusal": refusal.to_string(),
            "ours": last.signed,
            "our_cosignature": last.cosignature,
            "theirs": proposed,
            "consistency_proof": proof.iter().map(|h| hex(h)).collect::<Vec<_>>(),
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::super::head::{sign_head, writer_public_key, HEAD_ALGORITHM};
    use super::super::merkle::MerkleLog;
    use super::*;
    use crate::keystore::{KeyRecord, KeyStore};
    use crate::provider;
    use crate::signing::{sites, SignSite};

    const NOW: u64 = 1_789_000_000_000;
    const LOG: [u8; 32] = [5; 32];
    const LIMITS: WitnessLimits = WitnessLimits {
        max_log_entries: 1_000,
        max_cosign_age_ms: 1_000,
        max_future_skew_ms: 500,
    };

    /// A folder of its own under the system's temporary folder, removed
    /// when dropped.
    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            Self(std::env::temp_dir().join(format!(
                "pqtg-statuslog-witness-test-{}",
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

    /// A key store with the log's writer key, a stranger's writer key and
    /// two witness keys, and a folder for state files.
    struct Bench {
        dir: TempDir,
        store: KeyStore,
        writer: [u8; 32],
        stranger: [u8; 32],
        witnesses: [[u8; 32]; 2],
    }

    impl Bench {
        fn new() -> Self {
            let dir = TempDir::new();
            let mut store = KeyStore::create(&dir.0).unwrap();
            let writer = add(&mut store, Role::StatusLogWriter);
            let stranger = add(&mut store, Role::StatusLogWriter);
            let witnesses = [0, 1].map(|_| add(&mut store, Role::StatusLogWitness));
            Self {
                dir,
                store,
                writer,
                stranger,
                witnesses,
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

        fn writer(&self) -> WriterPublicKey {
            writer_public_key(self.writer_key()).unwrap()
        }

        fn witness_key(&self, i: usize) -> &StoredKey {
            self.key(Role::StatusLogWitness, &self.witnesses[i])
        }

        fn state_path(&self) -> PathBuf {
            self.dir.0.join("witness-0.state.json")
        }

        /// Witness 0 of the log, with the bench's limits and state file.
        fn witness(&self) -> Witness<'_> {
            Witness::open(
                self.witness_key(0),
                self.writer(),
                &LOG,
                LIMITS,
                &self.state_path(),
            )
            .unwrap()
        }

        /// The head over `entries` at `timestamp_ms`, signed by the writer.
        fn signed(&self, entries: &[&[u8]], timestamp_ms: u64) -> SignedHead {
            sign_head(self.writer_key(), head_over(entries, timestamp_ms)).unwrap()
        }
    }

    fn log_of(entries: &[&[u8]]) -> MerkleLog {
        let mut log = MerkleLog::new();
        for e in entries {
            log.push(e);
        }
        log
    }

    fn head_over(entries: &[&[u8]], timestamp_ms: u64) -> TreeHead {
        let log = log_of(entries);
        TreeHead {
            log_id: LOG,
            tree_size: log.size(),
            root: log.root(),
            timestamp_ms,
        }
    }

    fn cosignature(outcome: Outcome) -> Cosignature {
        match outcome {
            Outcome::Cosigned { cosignature, .. } => cosignature,
            other => panic!("not cosigned: {other:?}"),
        }
    }

    fn refusal(outcome: Outcome) -> Refusal {
        match outcome {
            Outcome::Refused(refusal) => refusal,
            other => panic!("not refused: {other:?}"),
        }
    }

    #[test]
    fn a_stale_or_future_dated_head_is_refused_and_the_edges_are_not() {
        let st = WitnessState::initial(&LOG);
        let at = |ts: u64| decide(&st, &head_over(&[b"a"], ts), &LIMITS, NOW);
        assert_eq!(
            at(NOW - LIMITS.max_cosign_age_ms - 1),
            Err(Refusal::NotFresh {
                age_ms: LIMITS.max_cosign_age_ms + 1
            })
        );
        assert_eq!(
            at(NOW + LIMITS.max_future_skew_ms + 1),
            Err(Refusal::FutureDated {
                ahead_ms: LIMITS.max_future_skew_ms + 1
            })
        );
        assert_eq!(
            at(NOW - LIMITS.max_cosign_age_ms),
            Ok(Decision::FirstCosign)
        );
        assert_eq!(
            at(NOW + LIMITS.max_future_skew_ms),
            Ok(Decision::FirstCosign)
        );
        // The largest numbers do not wrap around into "fresh".
        assert_eq!(at(u64::MAX).unwrap_err(), {
            Refusal::FutureDated {
                ahead_ms: u64::MAX - NOW,
            }
        });
        assert_eq!(
            decide(&st, &head_over(&[b"a"], 0), &LIMITS, u64::MAX),
            Err(Refusal::NotFresh { age_ms: u64::MAX })
        );
        // Another log's head is refused before its date is looked at.
        let mut other = head_over(&[b"a"], 0);
        other.log_id[0] ^= 1;
        assert_eq!(decide(&st, &other, &LIMITS, NOW), Err(Refusal::WrongLog));
    }

    #[test]
    fn a_head_over_the_size_limit_or_an_empty_log_with_a_root_is_refused() {
        let st = WitnessState::initial(&LOG);
        let limits = WitnessLimits {
            max_log_entries: 2,
            ..LIMITS
        };
        assert_eq!(
            decide(&st, &head_over(&[b"a", b"b"], NOW), &limits, NOW),
            Ok(Decision::FirstCosign)
        );
        assert_eq!(
            decide(&st, &head_over(&[b"a", b"b", b"c"], NOW), &limits, NOW),
            Err(Refusal::TooLarge { size: 3, max: 2 })
        );
        // An empty log has one root.
        assert_eq!(
            decide(&st, &head_over(&[], NOW), &LIMITS, NOW),
            Ok(Decision::FirstCosign)
        );
        let mut odd = head_over(&[], NOW);
        odd.root[0] ^= 1;
        assert_eq!(
            decide(&st, &odd, &LIMITS, NOW),
            Err(Refusal::EmptyLogWithARoot)
        );
    }

    #[test]
    fn the_first_head_is_cosigned_and_remembered_on_disk_before_it_is_handed_out() {
        let b = Bench::new();
        let mut w = b.witness();
        assert_eq!(w.state(), &WitnessState::initial(&LOG));
        assert!(
            !b.state_path().exists(),
            "nothing is written before a cosignature"
        );

        let first = b.signed(&[b"a", b"b"], NOW);
        assert_eq!(w.examine(&first, NOW), Ok(Decision::FirstCosign));
        let (outcome, signed_at) = sites::during(|| w.cosign(&first, &[], NOW).unwrap());
        assert_eq!(signed_at, vec![SignSite::StatusLogCosign]);
        let Outcome::Cosigned {
            decision: Decision::FirstCosign,
            cosignature,
        } = outcome
        else {
            panic!("not a first cosignature");
        };
        assert_eq!(cosignature.witness, b.witnesses[0]);

        // The file holds the proposal and the cosignature, and a witness
        // opened on it remembers them.
        let on_disk: WitnessState =
            serde_json::from_str(&std::fs::read_to_string(b.state_path()).unwrap()).unwrap();
        assert_eq!(&on_disk, w.state());
        assert_eq!(on_disk.kind, STATE_KIND);
        let last = on_disk.last.unwrap();
        assert_eq!(last.signed, first);
        assert_eq!(last.cosignature, cosignature);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(b.state_path())
                .unwrap()
                .permissions()
                .mode();
            assert_eq!(mode & 0o777, 0o600);
        }
        assert_eq!(b.witness().state(), w.state());

        // The cosignature counts under a policy that lists this witness.
        let me = WitnessPublicKey::new("w0", b.witness_key(0).public.clone()).unwrap();
        let policy = WitnessPolicy::new(b.writer(), vec![me], 1).unwrap();
        let cosigned = CosignedHead {
            head: first.head,
            writer_signature: first.writer_signature.clone(),
            cosignatures: vec![cosignature],
        };
        assert_eq!(policy.check(&cosigned), Ok(vec![0]));
    }

    #[test]
    fn when_the_state_cannot_be_written_no_cosignature_is_handed_out() {
        let b = Bench::new();
        // The state's place is taken by a folder: the rename cannot succeed.
        let path = b.dir.0.join("taken");
        std::fs::create_dir_all(path.join("inside")).unwrap();
        let mut w =
            Witness::open(b.witness_key(0), b.writer(), &LOG, LIMITS, &b.state_path()).unwrap();
        w.state_path = path.clone();
        let first = b.signed(&[b"a"], NOW);
        let err = w.cosign(&first, &[], NOW).unwrap_err();
        assert!(
            format!("{err:#}").contains("no cosignature is handed out"),
            "{err:#}"
        );
        assert_eq!(
            w.state(),
            &WitnessState::initial(&LOG),
            "nothing remembered"
        );
        // With its file writable again, the same proposal is cosigned.
        w.state_path = b.state_path();
        assert!(matches!(
            w.cosign(&first, &[], NOW).unwrap(),
            Outcome::Cosigned { .. }
        ));
    }

    #[test]
    fn a_head_the_writer_did_not_sign_is_refused_before_anything_else_is_looked_at() {
        let b = Bench::new();
        let mut w = b.witness();
        let stranger = b.key(Role::StatusLogWriter, &b.stranger);
        // Stale, of another log, and not the writer's: the refusal is the
        // signature's.
        let mut head = head_over(&[b"a"], NOW - 1_000_000);
        head.log_id = [9; 32];
        for proposal in [
            sign_head(stranger, head).unwrap(),
            sign_head(stranger, head_over(&[b"a"], NOW)).unwrap(),
            SignedHead {
                head: head_over(&[b"a"], NOW),
                writer_signature: Vec::new(),
            },
        ] {
            assert_eq!(w.examine(&proposal, NOW), Err(Refusal::WriterSignature));
            let (outcome, signed_at) = sites::during(|| w.cosign(&proposal, &[], NOW).unwrap());
            assert_eq!(refusal(outcome), Refusal::WriterSignature);
            assert_eq!(signed_at, vec![], "nothing is signed for a refusal");
            assert!(w
                .evidence(&proposal, &Refusal::WriterSignature, &[], NOW)
                .is_none());
        }
        assert!(!b.state_path().exists(), "and nothing is written");
    }

    #[test]
    fn time_going_back_and_a_smaller_log_are_refused() {
        let b = Bench::new();
        let mut w = b.witness();
        cosignature(w.cosign(&b.signed(&[b"a", b"b"], NOW), &[], NOW).unwrap());
        let before = w.state().clone();

        let earlier = b.signed(&[b"a", b"b", b"c"], NOW - 1);
        assert_eq!(
            refusal(w.cosign(&earlier, &[], NOW).unwrap()),
            Refusal::TimeWentBack
        );
        let smaller = b.signed(&[b"a"], NOW + 10);
        assert_eq!(
            refusal(w.cosign(&smaller, &[], NOW + 10).unwrap()),
            Refusal::Rollback { from: 2, to: 1 }
        );
        // An empty log after two entries is a rollback too.
        let empty = b.signed(&[], NOW + 10);
        assert_eq!(
            refusal(w.cosign(&empty, &[], NOW + 10).unwrap()),
            Refusal::Rollback { from: 2, to: 0 }
        );
        assert_eq!(w.state(), &before, "a refusal changes nothing");
        assert!(w
            .evidence(&smaller, &Refusal::TimeWentBack, &[], NOW)
            .is_none());
    }

    #[test]
    fn a_fork_at_the_same_size_is_refused_with_evidence_that_binds_the_writer() {
        let b = Bench::new();
        let mut w = b.witness();
        let ours = b.signed(&[b"a", b"b"], NOW);
        cosignature(w.cosign(&ours, &[], NOW).unwrap());
        let before = w.state().clone();

        let theirs = b.signed(&[b"a", b"x"], NOW + 10);
        let (outcome, signed_at) = sites::during(|| w.cosign(&theirs, &[], NOW + 10).unwrap());
        assert_eq!(signed_at, vec![]);
        let why = refusal(outcome);
        assert_eq!(
            why,
            Refusal::Fork {
                size: 2,
                ours: hex(&ours.head.root),
                theirs: hex(&theirs.head.root)
            }
        );
        assert!(why.to_string().contains("fork at size 2"));
        assert_eq!(w.state(), &before);

        let ev = w.evidence(&theirs, &why, &[], NOW + 10).unwrap();
        assert_eq!(ev["kind"], EVIDENCE_KIND);
        assert_eq!(ev["witness"], b.witness_key(0).printed_fingerprint());
        assert_eq!(ev["detected_at_ms"], NOW + 10);
        assert!(ev["refusal"].as_str().unwrap().contains("fork at size 2"));
        // Both heads in the evidence verify under the writer's key, and
        // they are two roots for one size: anyone can check that.
        let back_ours: SignedHead = serde_json::from_value(ev["ours"].clone()).unwrap();
        let back_theirs: SignedHead = serde_json::from_value(ev["theirs"].clone()).unwrap();
        let writer = b.writer();
        assert!(writer.verify(&back_ours.head, &back_ours.writer_signature));
        assert!(writer.verify(&back_theirs.head, &back_theirs.writer_signature));
        assert_eq!(back_ours.head.tree_size, back_theirs.head.tree_size);
        assert_ne!(back_ours.head.root, back_theirs.head.root);
        let mine: Cosignature = serde_json::from_value(ev["our_cosignature"].clone()).unwrap();
        assert_eq!(mine.witness, b.witnesses[0]);
    }

    #[test]
    fn a_rewritten_history_is_refused_whatever_proof_comes_with_it() {
        let b = Bench::new();
        let mut w = b.witness();
        cosignature(w.cosign(&b.signed(&[b"a", b"b"], NOW), &[], NOW).unwrap());
        let before = w.state().clone();

        // A larger log that does not start with the two entries cosigned.
        let rewritten: [&[u8]; 3] = [b"a", b"x", b"c"];
        let theirs = b.signed(&rewritten, NOW + 10);
        assert_eq!(
            w.examine(&theirs, NOW + 10),
            Ok(Decision::Extend { from: 2 })
        );
        let its_own_proof = log_of(&rewritten).consistency_proof(2, 3).unwrap();
        let honest_proof = log_of(&[b"a", b"b", b"c"]).consistency_proof(2, 3).unwrap();
        for proof in [its_own_proof.clone(), honest_proof, Vec::new()] {
            let (outcome, signed_at) =
                sites::during(|| w.cosign(&theirs, &proof, NOW + 10).unwrap());
            assert_eq!(refusal(outcome), Refusal::Inconsistent { from: 2, to: 3 });
            assert_eq!(signed_at, vec![]);
        }
        assert_eq!(w.state(), &before);
        let why = Refusal::Inconsistent { from: 2, to: 3 };
        let ev = w.evidence(&theirs, &why, &its_own_proof, NOW + 10).unwrap();
        assert_eq!(
            ev["consistency_proof"].as_array().unwrap().len(),
            its_own_proof.len()
        );
        assert_eq!(ev["consistency_proof"][0], hex(&its_own_proof[0]));
    }

    #[test]
    fn a_log_that_grew_is_cosigned_with_its_proof_and_a_refresh_without_one() {
        let b = Bench::new();
        let mut w = b.witness();
        let two = b.signed(&[b"a", b"b"], NOW);
        let c2 = cosignature(w.cosign(&two, &[], NOW).unwrap());

        // The very proposal again: the cosignature made then, nothing
        // signed, nothing written.
        let stamp = std::fs::metadata(b.state_path())
            .unwrap()
            .modified()
            .unwrap();
        let (outcome, signed_at) = sites::during(|| w.cosign(&two, &[], NOW + 1).unwrap());
        assert_eq!(outcome, Outcome::AlreadyCosigned(c2.clone()));
        assert_eq!(signed_at, vec![]);
        assert_eq!(
            std::fs::metadata(b.state_path())
                .unwrap()
                .modified()
                .unwrap(),
            stamp
        );

        // The same head signed again by the writer: a new cosignature, for
        // that signature.
        let resigned = sign_head(b.writer_key(), two.head).unwrap();
        assert_ne!(resigned.writer_signature, two.writer_signature);
        assert_eq!(w.examine(&resigned, NOW + 1), Ok(Decision::Refresh));
        let again = cosignature(w.cosign(&resigned, &[], NOW + 1).unwrap());
        assert_ne!(again, c2);
        assert_eq!(w.state().last.as_ref().unwrap().signed, resigned);

        // The same size and root at a later date: a refresh.
        let later = b.signed(&[b"a", b"b"], NOW + 500);
        assert_eq!(w.examine(&later, NOW + 500), Ok(Decision::Refresh));
        cosignature(w.cosign(&later, &[], NOW + 500).unwrap());

        // Three more entries, with the proof from the two cosigned.
        let grown: [&[u8]; 5] = [b"a", b"b", b"c", b"d", b"e"];
        let five = b.signed(&grown, NOW + 900);
        assert_eq!(
            w.examine(&five, NOW + 900),
            Ok(Decision::Extend { from: 2 })
        );
        let proof = log_of(&grown).consistency_proof(2, 5).unwrap();
        let outcome = w.cosign(&five, &proof, NOW + 900).unwrap();
        assert!(matches!(
            outcome,
            Outcome::Cosigned {
                decision: Decision::Extend { from: 2 },
                ..
            }
        ));
        assert_eq!(w.state().last_head(), Some(&five.head));
    }

    #[test]
    fn a_witness_that_cosigned_the_empty_log_extends_it_with_no_proof() {
        let b = Bench::new();
        let mut w = b.witness();
        cosignature(w.cosign(&b.signed(&[], NOW), &[], NOW).unwrap());
        let one = b.signed(&[b"a"], NOW + 1);
        assert_eq!(w.examine(&one, NOW + 1), Ok(Decision::Extend { from: 0 }));
        // No proof is needed from the empty log, and one that is given
        // anyway is refused: there is one way to write it.
        let stray = vec![[1u8; 32]];
        assert_eq!(
            refusal(w.cosign(&one, &stray, NOW + 1).unwrap()),
            Refusal::Inconsistent { from: 0, to: 1 }
        );
        cosignature(w.cosign(&one, &[], NOW + 1).unwrap());
    }

    #[test]
    fn after_a_restart_the_witness_still_refuses_what_it_refused() {
        let b = Bench::new();
        let two = b.signed(&[b"a", b"b"], NOW);
        {
            let mut w = b.witness();
            cosignature(w.cosign(&two, &[], NOW).unwrap());
        }
        // A new witness on the same file: the same memory.
        let mut w = b.witness();
        assert_eq!(w.state().last_head(), Some(&two.head));
        assert_eq!(
            refusal(
                w.cosign(&b.signed(&[b"a", b"x"], NOW + 10), &[], NOW + 10)
                    .unwrap()
            ),
            Refusal::Fork {
                size: 2,
                ours: hex(&two.head.root),
                theirs: hex(&head_over(&[b"a", b"x"], 0).root)
            }
        );
        assert_eq!(
            refusal(
                w.cosign(&b.signed(&[b"a"], NOW + 10), &[], NOW + 10)
                    .unwrap()
            ),
            Refusal::Rollback { from: 2, to: 1 }
        );
        assert!(matches!(
            w.cosign(&two, &[], NOW + 10).unwrap(),
            Outcome::AlreadyCosigned(_)
        ));
    }

    #[test]
    fn a_state_file_that_is_not_this_witness_s_memory_of_this_log_is_refused() {
        let b = Bench::new();
        let two = b.signed(&[b"a", b"b"], NOW);
        {
            let mut w = b.witness();
            cosignature(w.cosign(&two, &[], NOW).unwrap());
        }
        let good = std::fs::read_to_string(b.state_path()).unwrap();
        let open = |text: &str, key: &StoredKey, writer: WriterPublicKey, log: &[u8; 32]| {
            std::fs::write(b.state_path(), text).unwrap();
            Witness::open(key, writer, log, LIMITS, &b.state_path())
                .map(|_| ())
                .map_err(|e| format!("{e:#}"))
        };
        assert_eq!(open(&good, b.witness_key(0), b.writer(), &LOG), Ok(()));

        // Another log's witness, another witness's key, another writer.
        let why = open(&good, b.witness_key(0), b.writer(), &[6; 32]).unwrap_err();
        assert!(why.contains("belongs to another log"), "{why}");
        let why = open(&good, b.witness_key(1), b.writer(), &LOG).unwrap_err();
        assert!(why.contains("not one this witness cosigned"), "{why}");
        let strangers = writer_public_key(b.key(Role::StatusLogWriter, &b.stranger)).unwrap();
        let why = open(&good, b.witness_key(0), strangers, &LOG).unwrap_err();
        assert!(why.contains("not one this witness cosigned"), "{why}");

        // A size, a root or a date changed by hand: the signatures no
        // longer cover the head.
        let mut state: WitnessState = serde_json::from_str(&good).unwrap();
        state.last.as_mut().unwrap().signed.head.tree_size = 1;
        let why = open(
            &serde_json::to_string(&state).unwrap(),
            b.witness_key(0),
            b.writer(),
            &LOG,
        )
        .unwrap_err();
        assert!(why.contains("not one this witness cosigned"), "{why}");

        // The memory of another log by the same writer and the same
        // witness, with this log's name written over it: the head it holds
        // is still the other log's.
        let other_log = [6u8; 32];
        let other_path = b.dir.0.join("other-log.state.json");
        let mut elsewhere = Witness::open(
            b.witness_key(0),
            b.writer(),
            &other_log,
            LIMITS,
            &other_path,
        )
        .unwrap();
        let mut head = head_over(&[b"a"], NOW);
        head.log_id = other_log;
        let signed = sign_head(b.writer_key(), head).unwrap();
        cosignature(elsewhere.cosign(&signed, &[], NOW).unwrap());
        let mut renamed = elsewhere.state().clone();
        renamed.log_id = LOG;
        let why = open(
            &serde_json::to_string(&renamed).unwrap(),
            b.witness_key(0),
            b.writer(),
            &LOG,
        )
        .unwrap_err();
        assert!(why.contains("holds a head of another log"), "{why}");

        // Not a state file at all, another kind, a field too many.
        let why = open("{}", b.witness_key(0), b.writer(), &LOG).unwrap_err();
        assert!(why.contains("is not a witness state file"), "{why}");
        let other_kind = good.replacen(STATE_KIND, "something-else", 1);
        let why = open(&other_kind, b.witness_key(0), b.writer(), &LOG).unwrap_err();
        assert!(why.contains("says it is"), "{why}");
        let extra = good.replacen("\"kind\"", "\"extra\": 1, \"kind\"", 1);
        let why = open(&extra, b.witness_key(0), b.writer(), &LOG).unwrap_err();
        assert!(why.contains("is not a witness state file"), "{why}");

        // A witness is a witness key, and never the writer's.
        let why = Witness::open(b.writer_key(), b.writer(), &LOG, LIMITS, &b.state_path())
            .unwrap_err()
            .to_string();
        assert!(
            why.contains("a status-log-writer key does not sign as status-log-witness"),
            "{why}"
        );
        let own = WriterPublicKey::new(b.witness_key(0).public.clone()).unwrap();
        let why = Witness::open(b.witness_key(0), own, &LOG, LIMITS, &b.state_path())
            .unwrap_err()
            .to_string();
        assert!(why.contains("is the writer's key"), "{why}");
    }
}
