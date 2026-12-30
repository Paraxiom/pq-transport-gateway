//! The check a gateway or a relay makes against a status log, without a
//! network: [`Checker`].
//!
//! A checker is given the log's configuration ([`super::config`]) and
//! trusts no single node of the log. It keeps a verified copy of the log's
//! entries, takes a head only with the entries that lead to it, and answers
//! one question about the record of an install: does the log, as its
//! witnesses cosigned it, still vouch for this record now?
//!
//! **Taking a head** ([`Checker::take`]). In this order, and the first rule
//! broken is the refusal:
//!
//! ```text
//! 1. the head is of this log                  its log_id
//! 2. the head is believed under the policy    the writer's signature and k cosignatures
//! 3. it covers no more entries than allowed   max_log_entries
//! 4. it is not dated ahead of the clock       by more than max_future_skew_ms
//! 5. the log did not shrink                   a smaller size than the copy's is a rollback
//! 6. the same size has the same root          another root is a fork
//! 7. time did not go back                     a larger log is not dated before the head held
//! 8. the entries given are the ones missing   exactly from the copy's size to the head's
//! 9. each is an entry with its place          `entry::Listing::apply`: the log's own rules,
//!                                             and every revocation's signature
//! 10. they lead to the head's root            the root recomputed over the copy
//! ```
//!
//! A refusal changes nothing: the copy, the head held and its age stay as
//! they were, and the head held goes on ageing. A head of the same size and
//! root with a later date replaces the one held; that is how a log that
//! does not grow stays fresh.
//!
//! Rule 9 is where the decision of 2026-11-16 is held for whoever does not
//! keep the log. Witnesses cosign that a log only grew; they do not read
//! its entries. So a keeper can get a head cosigned over a log that holds a
//! revocation nobody signed. A checker does not take that head, and does
//! not pass over the entry either: it stays on the last head it took, which
//! ages, and then refuses every record. A keeper can stop a log; it cannot
//! take one record back.
//!
//! **The answer** ([`Checker::status`]), in this order:
//!
//! ```text
//! Revoked   the copy holds a revocation of the record: final, and said even when stale
//! Stale     no head was taken yet, or the head held is older than max_age_ms
//! Allowed   the copy lists the record
//! Unknown   the copy says nothing of it
//! ```
//!
//! Only `Allowed` admits.
//!
//! **Age.** The caller gives two clocks at each call, both in milliseconds:
//! the wall clock (`now_ms`, since 1970) and a clock that only goes forward
//! (`mono_ms`, from any start). A head's age is the larger of two measures:
//! the wall clock minus its date, and its age when it was taken plus the
//! forward clock's time since. So a wall clock that steps back cannot keep
//! a head fresh. No function here reads a clock.
//!
//! **What the caller does first.** A status is about a record the caller
//! has already verified: signed by an organization it pinned
//! (`SignedRecord::verify_pinned`), holding by its dates
//! (`InstallRecord::valid_at`), and listing the key the peer proved it
//! holds. Nothing here reads a record's signature, dates or keys.
//!
//! **Not here.** The network: who the heads and entries are asked from, and
//! how often. Nothing kept on disk: a checker that starts again starts
//! stale, with an empty copy. The other records of an install
//! ([`super::entry`]). And no gateway or relay calls this yet.

use super::config::StatusLogConfig;
use super::entry::{Listing, RecordStatus};
use super::head::{CosignedHead, HeadError, WitnessPolicy};
use super::hex;
use super::merkle::MerkleLog;
use crate::install_record::InstallRecord;
use anyhow::Result;

/// What the log says of a record, now.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    /// The log lists the record, at entry `index`, under a fresh head.
    Allowed { index: u64 },
    /// The record's organization took it back, at entry `index`.
    Revoked {
        index: u64,
        revoked_at: u64,
        reason: String,
    },
    /// The log, under a fresh head, says nothing of the record.
    Unknown,
    /// No head was taken (`age_ms` is `None`), or the head held is older
    /// than `max_age_ms`.
    Stale {
        age_ms: Option<u64>,
        max_age_ms: u64,
    },
}

impl Status {
    /// Only `Allowed` admits.
    pub fn is_allowed(&self) -> bool {
        matches!(self, Status::Allowed { .. })
    }
}

/// Why a head is not taken.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Refused {
    #[error("the head belongs to another log")]
    WrongLog,
    #[error("the head is not believed: the writer's signature does not verify")]
    WriterSignature,
    #[error("the head is not believed: {valid} distinct valid cosignature(s), {needed} needed")]
    BelowThreshold { valid: usize, needed: usize },
    #[error("the head covers {size} entries, over the limit of {max}")]
    TooLarge { size: u64, max: u64 },
    #[error("the head is dated {ahead_ms} ms ahead of the clock, past what is allowed")]
    FutureDated { ahead_ms: u64 },
    #[error("rollback: the log went from {ours} to {theirs} entries")]
    Rollback { ours: u64, theirs: u64 },
    #[error("fork at size {size}: the copy has root {ours}, the head shows root {theirs}")]
    Fork {
        size: u64,
        ours: String,
        theirs: String,
    },
    #[error("the head of a larger log is dated before the head held")]
    TimeWentBack,
    #[error("{got} entries were given, and the head needs {wanted}")]
    WrongCount { wanted: u64, got: u64 },
    #[error("entry {index} has no place in the log: {why}")]
    BadEntry { index: u64, why: String },
    #[error("the entries given do not lead to the root of the head at size {size}")]
    RootMismatch { size: u64 },
}

impl From<HeadError> for Refused {
    fn from(e: HeadError) -> Self {
        match e {
            HeadError::WriterSignature => Refused::WriterSignature,
            HeadError::BelowThreshold { valid, needed } => {
                Refused::BelowThreshold { valid, needed }
            }
        }
    }
}

/// What a head asks for before it can be taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Need {
    /// Nothing: the head is of the size the copy has.
    Nothing,
    /// The entries from index `from` up to and without `to`.
    Entries { from: u64, to: u64 },
}

/// What taking a head changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Taken {
    /// Nothing: the head held is this one, or a later one of the same log.
    NoChange,
    /// The head held was replaced by one of the same size, dated later.
    Refreshed { timestamp_ms: u64 },
    /// The copy grew.
    Extended { from: u64, to: u64 },
}

/// The head a checker holds, and how old it was when taken.
#[derive(Clone, Debug)]
struct Held {
    head: CosignedHead,
    age_when_taken_ms: u64,
    taken_at_mono_ms: u64,
}

/// The check against one status log. See the module docs.
#[derive(Clone, Debug)]
pub struct Checker {
    policy: WitnessPolicy,
    log_id: [u8; 32],
    max_log_entries: u64,
    max_future_skew_ms: u64,
    max_age_ms: u64,
    tree: MerkleLog,
    listing: Listing,
    held: Option<Held>,
}

impl Checker {
    /// A checker of the log `config` describes, with an empty copy and no
    /// head: stale until a head is taken.
    pub fn new(config: &StatusLogConfig) -> Result<Self> {
        config.validate()?;
        Ok(Self {
            policy: config.policy()?,
            log_id: config.log_id()?,
            max_log_entries: config.max_log_entries,
            max_future_skew_ms: config.max_future_skew_ms,
            max_age_ms: config.max_age_ms,
            tree: MerkleLog::new(),
            listing: Listing::new(),
            held: None,
        })
    }

    /// How many entries the copy holds.
    pub fn size(&self) -> u64 {
        self.tree.size()
    }

    /// The head held, if one was taken.
    pub fn head(&self) -> Option<&CosignedHead> {
        self.held.as_ref().map(|h| &h.head)
    }

    /// Rules 1 to 7 of the module docs: is `head` one this checker would
    /// take, and what does it need first? Nothing changes.
    pub fn examine(&self, head: &CosignedHead, now_ms: u64) -> Result<Need, Refused> {
        if head.head.log_id != self.log_id {
            return Err(Refused::WrongLog);
        }
        self.policy.check(head)?;
        let theirs = head.head.tree_size;
        if theirs > self.max_log_entries {
            return Err(Refused::TooLarge {
                size: theirs,
                max: self.max_log_entries,
            });
        }
        let ahead_ms = head.head.timestamp_ms.saturating_sub(now_ms);
        if ahead_ms > self.max_future_skew_ms {
            return Err(Refused::FutureDated { ahead_ms });
        }
        let ours = self.tree.size();
        if theirs < ours {
            return Err(Refused::Rollback { ours, theirs });
        }
        if theirs == ours {
            let root = self.tree.root();
            if head.head.root != root {
                return Err(Refused::Fork {
                    size: ours,
                    ours: hex(&root),
                    theirs: hex(&head.head.root),
                });
            }
            return Ok(Need::Nothing);
        }
        if let Some(held) = &self.held {
            if head.head.timestamp_ms < held.head.head.timestamp_ms {
                return Err(Refused::TimeWentBack);
            }
        }
        Ok(Need::Entries {
            from: ours,
            to: theirs,
        })
    }

    /// Take `head`, with the entries [`Checker::examine`] said it needs:
    /// all ten rules of the module docs. A refusal changes nothing.
    pub fn take(
        &mut self,
        head: CosignedHead,
        entries: &[Vec<u8>],
        now_ms: u64,
        mono_ms: u64,
    ) -> Result<Taken, Refused> {
        let need = self.examine(&head, now_ms)?;
        let got = entries.len() as u64;
        let taken = match need {
            Need::Nothing => {
                if got != 0 {
                    return Err(Refused::WrongCount { wanted: 0, got });
                }
                match &self.held {
                    Some(held) if head.head.timestamp_ms <= held.head.head.timestamp_ms => {
                        return Ok(Taken::NoChange);
                    }
                    _ => Taken::Refreshed {
                        timestamp_ms: head.head.timestamp_ms,
                    },
                }
            }
            Need::Entries { from, to } => {
                if got != to - from {
                    return Err(Refused::WrongCount {
                        wanted: to - from,
                        got,
                    });
                }
                let mut tree = self.tree.clone();
                let mut listing = self.listing.clone();
                for (i, bytes) in entries.iter().enumerate() {
                    listing.apply(bytes).map_err(|why| Refused::BadEntry {
                        index: from + i as u64,
                        why: why.to_string(),
                    })?;
                    tree.push(bytes);
                }
                if tree.root() != head.head.root {
                    return Err(Refused::RootMismatch { size: to });
                }
                self.tree = tree;
                self.listing = listing;
                Taken::Extended { from, to }
            }
        };
        self.held = Some(Held {
            age_when_taken_ms: now_ms.saturating_sub(head.head.timestamp_ms),
            taken_at_mono_ms: mono_ms,
            head,
        });
        Ok(taken)
    }

    /// The age of the head held: the larger of the wall clock's measure and
    /// the forward clock's. `None` when no head was taken.
    pub fn age_ms(&self, now_ms: u64, mono_ms: u64) -> Option<u64> {
        self.held.as_ref().map(|held| {
            let by_wall = now_ms.saturating_sub(held.head.head.timestamp_ms);
            let by_mono = held
                .age_when_taken_ms
                .saturating_add(mono_ms.saturating_sub(held.taken_at_mono_ms));
            by_wall.max(by_mono)
        })
    }

    /// What the log says of `record`, now. See the module docs for the
    /// order, and for what the caller has verified first.
    pub fn status(&self, record: &InstallRecord, now_ms: u64, mono_ms: u64) -> Status {
        let said = self.listing.status(record);
        if let RecordStatus::Revoked {
            index,
            revoked_at,
            reason,
        } = said
        {
            return Status::Revoked {
                index,
                revoked_at,
                reason,
            };
        }
        let age_ms = self.age_ms(now_ms, mono_ms);
        match age_ms {
            Some(age) if age <= self.max_age_ms => {}
            _ => {
                return Status::Stale {
                    age_ms,
                    max_age_ms: self.max_age_ms,
                }
            }
        }
        match said {
            RecordStatus::Listed { index } => Status::Allowed { index },
            _ => Status::Unknown,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::entry::Entry;
    use super::super::head::{cosign, sign_head, TreeHead, HEAD_ALGORITHM};
    use super::*;
    use crate::install_record::{
        revoke, RecordKey, Revocation, SignedRevocation, ORGANIZATION_ALGORITHM,
    };
    use crate::keystore::{KeyAlg, KeyRecord, KeyStore, Role, StoredKey};
    use crate::provider;
    use std::sync::LazyLock;

    /// A wall clock reading, in milliseconds, and the same in seconds.
    const T0: u64 = 1_794_700_000_000;
    const NOW: u64 = 1_794_700_000;
    const YEAR: u64 = 365 * 86_400;

    struct TempDir(std::path::PathBuf);

    impl TempDir {
        fn new() -> Self {
            Self(std::env::temp_dir().join(format!(
                "pqtg-statuslog-check-test-{}",
                uuid::Uuid::new_v4()
            )))
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn add(store: &mut KeyStore, algorithm: KeyAlg, role: Role) -> [u8; 32] {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(algorithm.sign_algorithm())
            .unwrap();
        store
            .add(&KeyRecord {
                algorithm,
                role,
                created: NOW - 86_400,
                not_after: NOW + 10 * YEAR,
                secret: provider.export_signing_key(&key).unwrap(),
                public,
            })
            .unwrap()
            .fingerprint
    }

    fn record(organization: [u8; 32], install: u8) -> InstallRecord {
        InstallRecord {
            organization,
            install_id: [install; 32],
            serial: 1,
            parent: None,
            issued_at: NOW,
            not_after: NOW + YEAR,
            name: format!("site-{install}"),
            keys: vec![RecordKey {
                role: Role::GatewayHandshake,
                algorithm: KeyAlg::MlDsa87,
                fingerprint: [install; 32],
                not_after: NOW + YEAR,
            }],
            sae_ids: vec![],
            key_manager: None,
        }
    }

    /// A log's keys (a writer and three witnesses, two of three), its
    /// configuration, an organization with two records, and the
    /// organization's revocation of the first. Made once: the
    /// organization's signature is slow.
    struct Bench {
        _dir: TempDir,
        store: KeyStore,
        writer: [u8; 32],
        witnesses: [[u8; 32]; 3],
        config: StatusLogConfig,
        a: InstallRecord,
        b: InstallRecord,
        revoke_a: SignedRevocation,
    }

    static BENCH: LazyLock<Bench> = LazyLock::new(|| {
        let dir = TempDir::new();
        let mut store = KeyStore::create(&dir.0).unwrap();
        let writer = add(&mut store, HEAD_ALGORITHM, Role::StatusLogWriter);
        let witnesses = [0, 1, 2].map(|_| add(&mut store, HEAD_ALGORITHM, Role::StatusLogWitness));
        let organization = add(&mut store, ORGANIZATION_ALGORITHM, Role::Organization);
        let public = |role, print: &[u8; 32]| {
            store
                .find(role, HEAD_ALGORITHM, print)
                .unwrap()
                .public
                .clone()
        };
        let keys: Vec<Vec<u8>> = witnesses
            .iter()
            .map(|w| public(Role::StatusLogWitness, w))
            .collect();
        let config = StatusLogConfig::new_log(
            &public(Role::StatusLogWriter, &writer),
            &[("w1", &keys[0]), ("w2", &keys[1]), ("w3", &keys[2])],
            2,
        )
        .unwrap();
        let a = record(organization, 1);
        let b = record(organization, 2);
        let revoke_a = revoke(
            store
                .find(Role::Organization, ORGANIZATION_ALGORITHM, &organization)
                .unwrap(),
            Revocation::of(&a, NOW + 5, "key lost"),
        )
        .unwrap();
        Bench {
            _dir: dir,
            store,
            writer,
            witnesses,
            config,
            a,
            b,
            revoke_a,
        }
    });

    impl Bench {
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

        /// A head the writer signed and the witnesses `signers` cosigned,
        /// whatever it says: the keys sign what they are given.
        fn signed(&self, head: TreeHead, signers: &[usize]) -> CosignedHead {
            let policy = self.config.policy().unwrap();
            let signed = sign_head(self.writer_key(), head).unwrap();
            let cosignatures = signers
                .iter()
                .map(|&i| cosign(self.witness_key(i), policy.writer(), &signed).unwrap())
                .collect();
            CosignedHead {
                head: signed.head,
                writer_signature: signed.writer_signature,
                cosignatures,
            }
        }

        /// The head of the log whose entries are `entries`, dated
        /// `timestamp_ms`, cosigned by the first two witnesses.
        fn head(&self, entries: &[Vec<u8>], timestamp_ms: u64) -> CosignedHead {
            let mut tree = MerkleLog::new();
            for entry in entries {
                tree.push(entry);
            }
            self.signed(
                TreeHead {
                    log_id: self.config.log_id().unwrap(),
                    tree_size: tree.size(),
                    root: tree.root(),
                    timestamp_ms,
                },
                &[0, 1],
            )
        }

        fn checker(&self) -> Checker {
            Checker::new(&self.config).unwrap()
        }

        fn list_a(&self) -> Vec<u8> {
            Entry::list(&self.a).encode()
        }

        fn list_b(&self) -> Vec<u8> {
            Entry::list(&self.b).encode()
        }

        fn revocation_of_a(&self) -> Vec<u8> {
            Entry::Revoke(self.revoke_a.clone()).encode()
        }
    }

    #[test]
    fn a_record_is_stale_then_unknown_then_allowed_then_revoked() {
        let b = &*BENCH;
        let max_age = b.config.max_age_ms;
        let mut c = b.checker();
        // No head yet: nothing is vouched for.
        assert_eq!(
            c.status(&b.a, T0, 0),
            Status::Stale {
                age_ms: None,
                max_age_ms: max_age
            }
        );
        assert!(!c.status(&b.a, T0, 0).is_allowed());
        assert_eq!(c.size(), 0);
        assert!(c.head().is_none());

        // The head of the empty log: fresh, and it lists nothing.
        let empty = b.head(&[], T0);
        assert_eq!(c.examine(&empty, T0), Ok(Need::Nothing));
        assert_eq!(
            c.take(empty.clone(), &[], T0, 0),
            Ok(Taken::Refreshed { timestamp_ms: T0 })
        );
        assert_eq!(c.status(&b.a, T0, 0), Status::Unknown);
        assert_eq!(c.head(), Some(&empty));

        // Both records listed.
        let log = vec![b.list_b(), b.list_a()];
        let head = b.head(&log, T0 + 1_000);
        assert_eq!(
            c.examine(&head, T0 + 1_000),
            Ok(Need::Entries { from: 0, to: 2 })
        );
        assert_eq!(
            c.take(head, &log, T0 + 1_000, 1_000),
            Ok(Taken::Extended { from: 0, to: 2 })
        );
        assert_eq!(
            c.status(&b.a, T0 + 1_000, 1_000),
            Status::Allowed { index: 1 }
        );
        assert!(c.status(&b.a, T0 + 1_000, 1_000).is_allowed());
        assert_eq!(
            c.status(&b.b, T0 + 1_000, 1_000),
            Status::Allowed { index: 0 }
        );

        // The organization takes the first back: only the new entry is
        // given.
        let mut longer = log.clone();
        longer.push(b.revocation_of_a());
        let head = b.head(&longer, T0 + 2_000);
        assert_eq!(
            c.take(head, &longer[2..], T0 + 2_000, 2_000),
            Ok(Taken::Extended { from: 2, to: 3 })
        );
        let revoked = Status::Revoked {
            index: 2,
            revoked_at: NOW + 5,
            reason: "key lost".into(),
        };
        assert_eq!(c.status(&b.a, T0 + 2_000, 2_000), revoked);
        assert!(!revoked.is_allowed());
        assert_eq!(
            c.status(&b.b, T0 + 2_000, 2_000),
            Status::Allowed { index: 0 }
        );
        assert_eq!(c.size(), 3);

        // Long after: the other record is stale, and the revoked one is
        // still said revoked.
        let later = T0 + 2_000 + max_age + 1;
        assert_eq!(c.status(&b.a, later, later - T0), revoked);
        assert_eq!(
            c.status(&b.b, later, later - T0),
            Status::Stale {
                age_ms: Some(max_age + 1),
                max_age_ms: max_age
            }
        );
    }

    #[test]
    fn a_head_ages_by_either_clock_and_a_later_head_of_the_same_log_refreshes_it() {
        let b = &*BENCH;
        let max_age = b.config.max_age_ms;
        let log = vec![b.list_a()];
        let mut c = b.checker();
        // Taken 300 ms after it was dated.
        c.take(b.head(&log, T0), &log, T0 + 300, 50_000).unwrap();
        assert_eq!(c.age_ms(T0 + 300, 50_000), Some(300));
        assert_eq!(
            c.status(&b.a, T0 + 300, 50_000),
            Status::Allowed { index: 0 }
        );
        // The last moment it holds, and the first it does not.
        assert_eq!(
            c.status(&b.a, T0 + max_age, 50_000 + max_age - 300),
            Status::Allowed { index: 0 }
        );
        assert_eq!(
            c.status(&b.a, T0 + max_age + 1, 50_000 + max_age - 299),
            Status::Stale {
                age_ms: Some(max_age + 1),
                max_age_ms: max_age
            }
        );
        // The wall clock is set back an hour: the forward clock still says
        // how long it has been.
        assert_eq!(
            c.status(&b.a, T0 - 3_600_000, 50_000 + max_age),
            Status::Stale {
                age_ms: Some(max_age + 300),
                max_age_ms: max_age
            }
        );
        // The forward clock stands still (it should not): the wall clock
        // says it.
        assert_eq!(
            c.status(&b.a, T0 + max_age + 1, 50_000),
            Status::Stale {
                age_ms: Some(max_age + 1),
                max_age_ms: max_age
            }
        );

        // A later head of the same log: fresh again, nothing to fetch.
        let later = T0 + max_age + 500;
        let refreshed = b.head(&log, later);
        assert_eq!(c.examine(&refreshed, later), Ok(Need::Nothing));
        assert_eq!(
            c.take(refreshed.clone(), &[], later, 60_500),
            Ok(Taken::Refreshed {
                timestamp_ms: later
            })
        );
        assert_eq!(c.status(&b.a, later, 60_500), Status::Allowed { index: 0 });
        // The same head again, or the older one: taken, and nothing moves.
        assert_eq!(c.take(refreshed, &[], later, 60_500), Ok(Taken::NoChange));
        assert_eq!(
            c.take(b.head(&log, T0), &[], later, 99_000),
            Ok(Taken::NoChange)
        );
        assert_eq!(c.age_ms(later + 10, 60_510), Some(10));
        assert_eq!(c.head().unwrap().head.timestamp_ms, later);
    }

    /// Each rule of the module docs has its refusal, and a refusal changes
    /// nothing.
    #[test]
    fn each_rule_has_its_refusal_and_a_refusal_changes_nothing() {
        let b = &*BENCH;
        let log_id = b.config.log_id().unwrap();
        let log = vec![b.list_a(), b.list_b()];
        let mut c = b.checker();
        let good = b.head(&log, T0);
        c.take(good.clone(), &log, T0, 0).unwrap();
        let before = (c.size(), c.head().cloned(), c.age_ms(T0, 0));
        let mut refused = |head: CosignedHead, entries: &[Vec<u8>], now: u64, why: Refused| {
            assert_eq!(c.take(head, entries, now, 0), Err(why));
            assert_eq!((c.size(), c.head().cloned(), c.age_ms(T0, 0)), before);
            assert_eq!(c.status(&b.a, T0, 0), Status::Allowed { index: 0 });
        };
        let mut longer = log.clone();
        longer.push(b.revocation_of_a());
        let next = b.head(&longer, T0 + 100);
        let at = |size: u64, root: [u8; 32], timestamp_ms: u64| TreeHead {
            log_id,
            tree_size: size,
            root,
            timestamp_ms,
        };

        // 1. Another log's head, signed by the same keys.
        let mut other = next.head;
        other.log_id[0] ^= 1;
        refused(
            b.signed(other, &[0, 1]),
            &longer[2..],
            T0 + 100,
            Refused::WrongLog,
        );
        // 2. The writer's signature, then the cosignatures: one, one given
        //    twice, one changed.
        let mut unsigned = next.clone();
        unsigned.writer_signature[10] ^= 1;
        refused(unsigned, &longer[2..], T0 + 100, Refused::WriterSignature);
        let one = b.signed(next.head, &[2]);
        refused(
            one.clone(),
            &longer[2..],
            T0 + 100,
            Refused::BelowThreshold {
                valid: 1,
                needed: 2,
            },
        );
        let mut twice = one;
        twice.cosignatures.push(twice.cosignatures[0].clone());
        refused(
            twice,
            &longer[2..],
            T0 + 100,
            Refused::BelowThreshold {
                valid: 1,
                needed: 2,
            },
        );
        let mut changed = next.clone();
        changed.cosignatures[1].signature[10] ^= 1;
        refused(
            changed,
            &longer[2..],
            T0 + 100,
            Refused::BelowThreshold {
                valid: 1,
                needed: 2,
            },
        );
        // 3. Over the limit of entries.
        let max = b.config.max_log_entries;
        refused(
            b.signed(at(max + 1, [5; 32], T0 + 100), &[0, 1]),
            &[],
            T0 + 100,
            Refused::TooLarge { size: max + 1, max },
        );
        // 4. Dated ahead of the clock: the allowed skew passes rule 4, one
        //    more millisecond does not.
        let skew = b.config.max_future_skew_ms;
        let ahead = b.head(&longer, T0 + 100 + skew + 1);
        refused(
            ahead,
            &longer[2..],
            T0 + 100,
            Refused::FutureDated { ahead_ms: skew + 1 },
        );
        assert_eq!(
            c_examine(b, &log, &b.head(&longer, T0 + 100 + skew), T0 + 100),
            Ok(Need::Entries { from: 2, to: 3 })
        );
        // 5. A smaller log.
        refused(
            b.head(&log[..1], T0 + 100),
            &[],
            T0 + 100,
            Refused::Rollback { ours: 2, theirs: 1 },
        );
        // 6. The same size, another root.
        let other_log = vec![b.list_b(), b.list_a()];
        let fork = b.head(&other_log, T0 + 100);
        refused(
            fork.clone(),
            &[],
            T0 + 100,
            Refused::Fork {
                size: 2,
                ours: hex(&good.head.root),
                theirs: hex(&fork.head.root),
            },
        );
        // 7. A larger log dated before the head held.
        refused(
            b.head(&longer, T0 - 1),
            &longer[2..],
            T0 + 100,
            Refused::TimeWentBack,
        );
        // 8. Not the entries that are missing: none, too many, and entries
        //    given with a head that needs none.
        refused(
            next.clone(),
            &[],
            T0 + 100,
            Refused::WrongCount { wanted: 1, got: 0 },
        );
        refused(
            next.clone(),
            &longer,
            T0 + 100,
            Refused::WrongCount { wanted: 1, got: 3 },
        );
        refused(
            b.head(&log, T0 + 100),
            &longer[2..],
            T0 + 100,
            Refused::WrongCount { wanted: 0, got: 1 },
        );
        // 9. An entry with no place: bytes that are no entry, and a record
        //    listed twice.
        let junk = vec![log[0].clone(), log[1].clone(), vec![0u8; 68]];
        refused(
            b.head(&junk, T0 + 100),
            &junk[2..],
            T0 + 100,
            Refused::BadEntry {
                index: 2,
                why: "the entry is of version 0, and this code reads version 1".into(),
            },
        );
        let twice = vec![log[0].clone(), log[1].clone(), b.list_a()];
        refused(
            b.head(&twice, T0 + 100),
            &twice[2..],
            T0 + 100,
            Refused::BadEntry {
                index: 2,
                why: "the record is already listed, by entry 0".into(),
            },
        );
        // 10. Entries that are entries, and not the ones the head covers.
        let third = Entry::list(&record(b.a.organization, 3)).encode();
        refused(
            next.clone(),
            &[third],
            T0 + 100,
            Refused::RootMismatch { size: 3 },
        );

        // And the head all of these were turned away for is still taken.
        assert_eq!(
            c.take(next, &longer[2..], T0 + 100, 100),
            Ok(Taken::Extended { from: 2, to: 3 })
        );
    }

    /// `examine` on a checker that holds `log`, for a head the test above
    /// does not want to take.
    fn c_examine(
        b: &Bench,
        log: &[Vec<u8>],
        head: &CosignedHead,
        now_ms: u64,
    ) -> Result<Need, Refused> {
        let mut c = b.checker();
        c.take(b.head(log, T0), log, T0, 0).unwrap();
        c.examine(head, now_ms)
    }

    /// The decision of 2026-11-16 for whoever does not keep the log: the
    /// keeper gets a head cosigned over a revocation nobody signed, and no
    /// checker takes it.
    #[test]
    fn the_keeper_of_a_log_cannot_take_a_record_back() {
        let b = &*BENCH;
        let max_age = b.config.max_age_ms;
        let log = vec![b.list_a(), b.list_b()];
        let mut c = b.checker();
        c.take(b.head(&log, T0), &log, T0, 0).unwrap();

        // The keeper writes a revocation of the second record into its
        // entries: the organization's real statement about the first, with
        // the identifier changed. Its witnesses cosign the head: the log
        // only grew, and a witness reads no entry.
        let mut forged = b.revoke_a.clone();
        forged.revocation.record_id = b.b.id();
        let mut poisoned = log.clone();
        poisoned.push(Entry::Revoke(forged).encode());
        let head = b.head(&poisoned, T0 + 1_000);
        assert!(matches!(
            c.take(head, &poisoned[2..], T0 + 1_000, 1_000),
            Err(Refused::BadEntry { index: 2, .. })
        ));
        // The record is not revoked, and still allowed under the head held.
        assert_eq!(
            c.status(&b.b, T0 + 1_000, 1_000),
            Status::Allowed { index: 1 }
        );
        assert_eq!(c.size(), 2);

        // The keeper's log cannot go on from there for this checker: every
        // later head covers the forged entry. The head held ages, and then
        // every record is refused, the first as much as the second.
        let mut longer = poisoned.clone();
        longer.push(Entry::list(&record(b.a.organization, 3)).encode());
        let head = b.head(&longer, T0 + 2_000);
        assert!(matches!(
            c.take(head, &longer[2..], T0 + 2_000, 2_000),
            Err(Refused::BadEntry { index: 2, .. })
        ));
        let later = T0 + max_age + 1;
        for r in [&b.a, &b.b] {
            assert_eq!(
                c.status(r, later, max_age + 1),
                Status::Stale {
                    age_ms: Some(max_age + 1),
                    max_age_ms: max_age
                }
            );
        }

        // The organization's own statement, in a log without the forgery,
        // is taken by a checker that starts from nothing.
        let mut honest = log.clone();
        honest.push(b.revocation_of_a());
        let mut c = b.checker();
        c.take(b.head(&honest, T0 + 3_000), &honest, T0 + 3_000, 0)
            .unwrap();
        assert!(matches!(
            c.status(&b.a, T0 + 3_000, 0),
            Status::Revoked { index: 2, .. }
        ));
        assert_eq!(c.status(&b.b, T0 + 3_000, 0), Status::Allowed { index: 1 });
    }
}
