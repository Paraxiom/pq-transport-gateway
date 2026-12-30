//! The log's writer, without a network.
//!
//! A log has one writer. It reads the entries its folder holds, proposes a
//! head of the log, signs it, takes the witnesses' cosignatures on it, and
//! keeps the newest head that enough witnesses cosigned. What it is asked
//! comes through function calls here: the node that puts a socket in front
//! of them is not on this line yet.
//!
//! **A tick** ([`Writer::tick`]) is one step of the writer, at a time its
//! caller gives:
//!
//! ```text
//! 1. read the entries added since the last tick
//! 2. a log over max_log_entries: nothing is proposed, and the tick says why
//! 3. is a proposal due?   none was made yet, or the log grew, or the last one is
//!                         head_refresh_ms old, or it is dated further ahead of the
//!                         clock than a witness accepts
//! 4. date it              by the clock, and not before the proposal before it
//! 5. sign it              once, here
//! ```
//!
//! The time of a tick is taken by the caller before the tick reads the
//! entries, so a head that lacks an entry is dated before that entry was
//! added. A writer that starts again dates its first proposal no earlier
//! than the last head of its chain. One case dates a head before the one
//! before it: that one is dated more than `max_future_skew_ms` ahead of the
//! clock, which says the clock jumped forward and came back. Staying in the
//! future would have every witness refuse every head, so the writer dates
//! by its clock again and says so ([`Tick::clock_went_back_ms`]).
//!
//! **One signature per proposal**, made at the tick. Nothing a caller hands
//! in makes the writer sign.
//!
//! **A cosignature** ([`Writer::cosign`]) is taken only when it is for one
//! of the last [`RECENT_PROPOSALS`] proposals, from a witness the log's
//! configuration lists, with a signature that verifies over that very
//! proposal: the head and the writer's signature on it. A witness counts
//! once per proposal.
//!
//! **The head that is served as cosigned** ([`Writer::head`]) is the newest
//! proposal, by date and then by size, that k witnesses cosigned. After a
//! start it is the last head of the chain.
//!
//! **The chain.** When a head of a size the chain does not hold yet reaches
//! k cosignatures, its line is added ([`super::store::Chain::append`]), with
//! the consistency proof from the chain's last head. If the line cannot be
//! added the cosignature still counts, [`Taken::chain`] says why, and the
//! next cosignature for a head of a new size tries again.
//!
//! **Locks.** What the writer holds is behind one lock. The entries are
//! read, a head is signed and a cosignature is verified outside it, so a
//! slow disk or a flood of cosignatures that do not verify does not hold up
//! an answer. Two ticks never run at once.
//!
//! **Not here.** A socket, and the limits on who may connect. The messages.
//! The loop that calls [`Writer::tick`] and reads the clock. What an entry
//! says. What a writer key past its end date may still do: a key is found by
//! its fingerprint, the one the log's configuration names, and no date is
//! looked at.

use super::config::StatusLogConfig;
use super::head::{
    sign_head, Cosignature, CosignedHead, SignedHead, TreeHead, WitnessPolicy, HEAD_ALGORITHM,
};
use super::store::{read_entries_from, WriterFiles};
use super::Hash;
use crate::keystore::{self, KeyStore, Role, StoredKey};
use anyhow::{bail, Result};
use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};

/// How many proposals the writer keeps, with their cosignatures. A
/// cosignature for an older one is refused.
pub const RECENT_PROPOSALS: usize = 8;
/// Most entries one call of [`Writer::entries`] gives.
pub const MAX_ENTRIES_PER_ANSWER: usize = 512;
/// Shortest `head_refresh_ms` a writer takes.
pub const MIN_HEAD_REFRESH_MS: u64 = 10;
/// The `head_refresh_ms` of the demo of 9 November.
pub const DEFAULT_HEAD_REFRESH_MS: u64 = 1_000;

/// A writer's own settings: what only this node needs, and the log's
/// configuration therefore does not hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WriterSettings {
    /// How old a proposal gets before the same log is proposed again with a
    /// newer date, in milliseconds. From [`MIN_HEAD_REFRESH_MS`] to under
    /// the log's `max_cosign_age_ms`: past that a proposal would be too old
    /// to cosign before the next one is made.
    pub head_refresh_ms: u64,
}

impl Default for WriterSettings {
    fn default() -> Self {
        Self {
            head_refresh_ms: DEFAULT_HEAD_REFRESH_MS,
        }
    }
}

/// What one tick did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tick {
    /// How many entries it read that the writer had not read before.
    pub new_entries: u64,
    /// The head it proposed and signed; none when no proposal was due.
    pub proposed: Option<SignedHead>,
    /// Set when the proposal before was dated further ahead of the clock
    /// than a witness accepts, by this many milliseconds: the clock jumped
    /// forward and came back, and this head is dated by the clock again.
    /// A witness that cosigned a head dated later refuses this one until
    /// the clock has passed it.
    pub clock_went_back_ms: Option<u64>,
}

/// Why a cosignature is not taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum CosignRefusal {
    #[error("that head is not one of this writer's recent proposals")]
    NotAProposal,
    #[error("the cosignature does not verify under the key of a witness of this log")]
    NotAWitness,
    #[error("that proposal is no longer one of this writer's recent ones")]
    Expired,
}

/// What became of the chain when a cosignature was taken.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ChainStep {
    /// Nothing to add: the head has fewer than k cosignatures, or the chain
    /// already holds a head of that size or of a larger one.
    NotDue,
    /// The head's line was added.
    Added,
    /// The line could not be added, and why. The cosignature counts all the
    /// same.
    Failed(String),
}

/// What taking a cosignature did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Taken {
    /// Which witness it is from: its place in the log's configuration.
    pub witness: usize,
    /// How many witnesses have cosigned that proposal, this one included.
    pub signers: usize,
    /// What became of the chain.
    pub chain: ChainStep,
}

/// A proposal, and the cosignatures taken for it, by witness.
struct Proposal {
    signed: SignedHead,
    cosignatures: BTreeMap<usize, Cosignature>,
}

/// What the writer holds, behind its lock.
struct State {
    files: WriterFiles,
    /// The current proposal.
    proposed: Option<SignedHead>,
    /// The last [`RECENT_PROPOSALS`] proposals, oldest first; no head twice.
    recent: VecDeque<Proposal>,
    /// The newest head with k cosignatures.
    best: Option<CosignedHead>,
}

/// The writer of one log. See the module docs.
pub struct Writer {
    store: Arc<KeyStore>,
    /// The fingerprint of the writer's key in `store`.
    key: [u8; 32],
    dir: PathBuf,
    log_id: [u8; 32],
    policy: WitnessPolicy,
    max_log_entries: u64,
    max_future_skew_ms: u64,
    settings: WriterSettings,
    state: Mutex<State>,
    /// Held for a whole tick.
    ticking: Mutex<()>,
}

impl std::fmt::Debug for Writer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Writer")
            .field("key", &self.key().printed_fingerprint())
            .field("dir", &self.dir)
            .field("log_id", &super::hex(&self.log_id))
            .field("settings", &self.settings)
            .finish_non_exhaustive()
    }
}

impl Writer {
    /// The writer of the log `config` describes, with the files of the
    /// folder `dir` ([`WriterFiles::open`]) and the key of `store` that the
    /// configuration names as the log's writer.
    ///
    /// Refused: a configuration that breaks its own rules; settings outside
    /// their bounds; a key store that does not hold the log's writer key;
    /// and what [`WriterFiles::open`] refuses, a second writer on the folder
    /// among it.
    pub fn open(
        store: &Arc<KeyStore>,
        config: &StatusLogConfig,
        settings: WriterSettings,
        dir: &Path,
    ) -> Result<Self> {
        config.validate()?;
        let policy = config.policy()?;
        let log_id = config.log_id()?;
        if settings.head_refresh_ms < MIN_HEAD_REFRESH_MS {
            bail!(
                "head_refresh_ms = {} must be at least {MIN_HEAD_REFRESH_MS}",
                settings.head_refresh_ms
            );
        }
        if settings.head_refresh_ms >= config.max_cosign_age_ms {
            bail!(
                "head_refresh_ms = {} must be under the log's max_cosign_age_ms = {}: a proposal \
                 would be too old to cosign before the next one is made",
                settings.head_refresh_ms,
                config.max_cosign_age_ms
            );
        }
        let key = *policy.writer().fingerprint();
        if store
            .find(Role::StatusLogWriter, HEAD_ALGORITHM, &key)
            .is_none()
        {
            bail!(
                "the key store {} does not hold this log's writer key ({}): no head is signed \
                 with another key, since no witness would cosign it",
                store.folder().display(),
                keystore::format_fingerprint(HEAD_ALGORITHM, &key)
            );
        }
        let files = WriterFiles::open(dir, policy.clone(), &log_id)?;
        let best = files.chain.last().cloned();
        Ok(Self {
            store: Arc::clone(store),
            key,
            dir: dir.to_path_buf(),
            log_id,
            policy,
            max_log_entries: config.max_log_entries,
            max_future_skew_ms: config.max_future_skew_ms,
            settings,
            state: Mutex::new(State {
                files,
                proposed: None,
                recent: VecDeque::new(),
                best,
            }),
            ticking: Mutex::new(()),
        })
    }

    fn key(&self) -> &StoredKey {
        // `open` found it there, and a store behind an `Arc` loses no key.
        self.store
            .find(Role::StatusLogWriter, HEAD_ALGORITHM, &self.key)
            .expect("the writer's key is in its store")
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// One step of the writer at `now_ms` (milliseconds since 1970-01-01
    /// 00:00:00 UTC), which the caller reads from its clock before the call.
    /// See the module docs.
    ///
    /// An error is a tick that proposed nothing: the entries could not be
    /// read whole, the log is over its limit, or the head could not be
    /// signed. What the writer served before, it still serves.
    pub fn tick(&self, now_ms: u64) -> Result<Tick> {
        let _one_tick = self.ticking.lock().unwrap_or_else(|e| e.into_inner());
        let offset = self.lock().files.offset;
        // Outside the lock: a slow disk does not hold up an answer.
        let (new, offset) = read_entries_from(&self.dir, offset)?;
        let new_entries = new.len() as u64;
        let (head, clock_went_back_ms) = {
            let mut st = self.lock();
            for entry in new {
                st.files.log.push(&entry);
                st.files.entries.push(entry);
            }
            st.files.offset = offset;
            let size = st.files.log.size();
            if size > self.max_log_entries {
                bail!(
                    "the log holds {size} entries, over its max_log_entries = {}: no head is \
                     proposed, since no witness would cosign it, and every peer is refused once \
                     the last cosigned head is stale",
                    self.max_log_entries
                );
            }
            // Dated further ahead of the clock than a witness accepts.
            let too_far_ahead = |dated: u64| dated > now_ms.saturating_add(self.max_future_skew_ms);
            let due = match &st.proposed {
                None => true,
                Some(p) => {
                    let dated = p.head.timestamp_ms;
                    p.head.tree_size != size
                        || now_ms >= dated.saturating_add(self.settings.head_refresh_ms)
                        || too_far_ahead(dated)
                }
            };
            let quiet = |clock_went_back_ms| Tick {
                new_entries,
                proposed: None,
                clock_went_back_ms,
            };
            if !due {
                return Ok(quiet(None));
            }
            // Not before the proposal before it, or the chain's last head
            // when this writer has made no proposal yet, so that witnesses
            // see time go forward.
            let before = st.proposed.as_ref().map(|p| p.head.timestamp_ms).or(st
                .files
                .chain
                .last_head()
                .map(|h| h.timestamp_ms));
            let (timestamp_ms, went_back) = match before {
                None => (now_ms, None),
                Some(dated) if too_far_ahead(dated) => (now_ms, Some(dated - now_ms)),
                Some(dated) => (now_ms.max(dated), None),
            };
            let head = TreeHead {
                log_id: self.log_id,
                tree_size: size,
                root: st.files.log.root(),
                timestamp_ms,
            };
            if st.proposed.as_ref().map(|p| p.head) == Some(head) {
                return Ok(quiet(went_back));
            }
            (head, went_back)
        };
        // Signed once per proposal, here, outside the lock.
        let signed = sign_head(self.key(), head)?;
        let mut st = self.lock();
        st.proposed = Some(signed.clone());
        // No head twice among the recent proposals: a cosignature names one.
        st.recent.retain(|p| p.signed.head != head);
        st.recent.push_back(Proposal {
            signed: signed.clone(),
            cosignatures: BTreeMap::new(),
        });
        while st.recent.len() > RECENT_PROPOSALS {
            st.recent.pop_front();
        }
        Ok(Tick {
            new_entries,
            proposed: Some(signed),
            clock_went_back_ms,
        })
    }

    /// Take a witness's cosignature for `head`, one of the writer's recent
    /// proposals. See the module docs for what is refused and for what
    /// becomes of the chain. Nothing is signed here.
    pub fn cosign(
        &self,
        head: &TreeHead,
        cosignature: Cosignature,
    ) -> Result<Taken, CosignRefusal> {
        // What the witness must have signed: this proposal, with the
        // writer's signature on it.
        let message = self
            .lock()
            .recent
            .iter()
            .find(|p| p.signed.head == *head)
            .map(|p| p.signed.cosign_message())
            .ok_or(CosignRefusal::NotAProposal)?;
        // Verified outside the lock.
        let witness = self
            .policy
            .verify_one(&message, &cosignature)
            .ok_or(CosignRefusal::NotAWitness)?;
        let mut guard = self.lock();
        let st = &mut *guard;
        let proposal = st
            .recent
            .iter_mut()
            .find(|p| p.signed.head == *head && p.signed.cosign_message() == message)
            .ok_or(CosignRefusal::Expired)?;
        proposal.cosignatures.insert(witness, cosignature);
        let signers = proposal.cosignatures.len();
        let mut chain = ChainStep::NotDue;
        if signers >= self.policy.threshold() {
            let cosigned = CosignedHead {
                head: *head,
                writer_signature: proposal.signed.writer_signature.clone(),
                cosignatures: proposal.cosignatures.values().cloned().collect(),
            };
            let newer = st.best.as_ref().is_none_or(|best| {
                (head.timestamp_ms, head.tree_size) >= (best.head.timestamp_ms, best.head.tree_size)
            });
            if newer {
                st.best = Some(cosigned.clone());
            }
            let held = st.files.chain.last_head().map_or(0, |h| h.tree_size);
            if head.tree_size > held {
                // From the empty log no proof is needed, and none is one.
                let proof = st
                    .files
                    .log
                    .consistency_proof(held, head.tree_size)
                    .unwrap_or_default();
                chain = match st.files.chain.append(cosigned, proof) {
                    Ok(()) => ChainStep::Added,
                    Err(why) => ChainStep::Failed(format!("{why:#}")),
                };
            }
        }
        Ok(Taken {
            witness,
            signers,
            chain,
        })
    }

    /// The current proposal, and the newest head with k cosignatures: what
    /// a witness and whoever checks the log ask for.
    pub fn head(&self) -> (Option<SignedHead>, Option<CosignedHead>) {
        let st = self.lock();
        (st.proposed.clone(), st.best.clone())
    }

    /// How many entries the writer has read.
    pub fn size(&self) -> u64 {
        self.lock().files.log.size()
    }

    /// How many heads the chain holds.
    pub fn chained(&self) -> u64 {
        self.lock().files.chain.heads()
    }

    /// The entries from `start` to before `end`, in order: at most
    /// [`MAX_ENTRIES_PER_ANSWER`] of them, and no more than fit in `room`
    /// bytes, except that the first is always given. Refused: a range that
    /// is not one, or that runs past the entries read.
    pub fn entries(&self, start: u64, end: u64, room: usize) -> Result<Vec<Vec<u8>>> {
        let st = self.lock();
        let size = st.files.log.size();
        if start > end || end > size {
            bail!("entries {start} to {end} are not in a log of {size}");
        }
        let mut out = Vec::new();
        let mut bytes = 0usize;
        for entry in &st.files.entries[start as usize..end as usize] {
            let fits = bytes.saturating_add(entry.len()) <= room;
            if out.len() == MAX_ENTRIES_PER_ANSWER || (!out.is_empty() && !fits) {
                break;
            }
            bytes = bytes.saturating_add(entry.len());
            out.push(entry.clone());
        }
        Ok(out)
    }

    /// The consistency proof from the log's first `old` entries to its first
    /// `new`; none unless `0 < old <= new <= ` [`Writer::size`].
    pub fn consistency(&self, old: u64, new: u64) -> Option<Vec<Hash>> {
        self.lock().files.log.consistency_proof(old, new)
    }
}

#[cfg(test)]
mod tests {
    use super::super::head::cosign;
    use super::super::merkle::{empty_root, verify_consistency, MerkleLog};
    use super::super::store::{append_entry, verify_files, ENTRIES_FILE};
    use super::super::witness::{Decision, Outcome, Refusal, Witness};
    use super::*;
    use crate::keystore::KeyRecord;
    use crate::provider;
    use crate::signing::{sites, SignSite};

    const T0: u64 = 1_794_000_000_000;

    /// A folder of its own under the system's temporary folder, removed
    /// when dropped.
    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            let dir = std::env::temp_dir().join(format!(
                "pqtg-statuslog-writer-test-{}",
                uuid::Uuid::new_v4()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            Self(dir)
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

    fn why<T>(result: Result<T>) -> String {
        match result {
            Ok(_) => panic!("it was not refused"),
            Err(e) => format!("{e:#}"),
        }
    }

    fn tree(entries: &[&[u8]]) -> MerkleLog {
        let mut log = MerkleLog::new();
        for entry in entries {
            log.push(entry);
        }
        log
    }

    /// A key store with a writer key and three witness keys, the
    /// configuration of the log they run, two of three, and a folder for
    /// the writer's files.
    struct Bench {
        dir: TempDir,
        store: Arc<KeyStore>,
        config: StatusLogConfig,
        witnesses: [[u8; 32]; 3],
    }

    impl Bench {
        fn new() -> Self {
            let dir = TempDir::new();
            let mut store = KeyStore::create(&dir.0.join("keys")).unwrap();
            let writer = add(&mut store, Role::StatusLogWriter);
            let witnesses = [0, 1, 2].map(|_| add(&mut store, Role::StatusLogWitness));
            let config = {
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
                StatusLogConfig::new_log(
                    &public(Role::StatusLogWriter, &writer),
                    &[("w1", &keys[0]), ("w2", &keys[1]), ("w3", &keys[2])],
                    2,
                )
                .unwrap()
            };
            Self {
                dir,
                store: Arc::new(store),
                config,
                witnesses,
            }
        }

        fn folder(&self) -> PathBuf {
            self.dir.0.join("log")
        }

        fn open(&self) -> Result<Writer> {
            Writer::open(
                &self.store,
                &self.config,
                WriterSettings::default(),
                &self.folder(),
            )
        }

        fn writer(&self) -> Writer {
            self.open().unwrap()
        }

        fn policy(&self) -> WitnessPolicy {
            self.config.policy().unwrap()
        }

        fn add_entry(&self, entry: &[u8]) {
            append_entry(&self.folder(), entry, 1_000, |_| Ok(())).unwrap();
        }

        fn witness_key(&self, i: usize) -> &StoredKey {
            self.store
                .find(Role::StatusLogWitness, HEAD_ALGORITHM, &self.witnesses[i])
                .unwrap()
        }

        /// The witness `i`, with its memory in a file of its own.
        fn witness(&self, i: usize) -> Witness<'_> {
            Witness::open(
                self.witness_key(i),
                self.policy().writer().clone(),
                &self.config.log_id().unwrap(),
                self.config.witness_limits(),
                &self.dir.0.join(format!("witness-{i}.json")),
            )
            .unwrap()
        }

        /// The cosignature of witness `i` on `signed`, made with its key and
        /// none of a witness's rules.
        fn cosignature(&self, i: usize, signed: &SignedHead) -> Cosignature {
            cosign(self.witness_key(i), self.policy().writer(), signed).unwrap()
        }
    }

    /// What a witness does at `now`, as its node will: ask the writer for
    /// its proposal, and for the proof it needs, cosign under its own rules,
    /// and hand the cosignature in.
    fn witnessed(writer: &Writer, witness: &mut Witness<'_>, now: u64) -> Result<Taken, Refusal> {
        let proposed = writer.head().0.expect("a proposal");
        let proof = match witness.examine(&proposed, now) {
            Ok(Decision::Extend { from }) if from > 0 => {
                writer.consistency(from, proposed.head.tree_size).unwrap()
            }
            _ => Vec::new(),
        };
        match witness.cosign(&proposed, &proof, now).unwrap() {
            Outcome::Cosigned { cosignature, .. } | Outcome::AlreadyCosigned(cosignature) => {
                Ok(writer.cosign(&proposed.head, cosignature).unwrap())
            }
            Outcome::Refused(refusal) => Err(refusal),
        }
    }

    #[test]
    fn a_writer_proposes_when_the_log_grows_and_when_its_proposal_ages() {
        let b = Bench::new();
        let writer = b.writer();
        assert_eq!(writer.head(), (None, None));

        // The first tick proposes the log as it is, here empty, and signs
        // once.
        let (tick, signed) = sites::during(|| writer.tick(T0).unwrap());
        let first = tick.proposed.clone().unwrap();
        assert_eq!(
            tick,
            Tick {
                new_entries: 0,
                proposed: Some(first.clone()),
                clock_went_back_ms: None
            }
        );
        assert_eq!(
            first.head,
            TreeHead {
                log_id: b.config.log_id().unwrap(),
                tree_size: 0,
                root: empty_root(),
                timestamp_ms: T0
            }
        );
        assert!(b.policy().verify_writer(&first));
        assert_eq!(signed, [SignSite::StatusLogHead]);
        assert_eq!(writer.head(), (Some(first.clone()), None));

        // The same log, a proposal not yet a second old: nothing is due,
        // and nothing is signed.
        let (tick, signed) = sites::during(|| writer.tick(T0 + 999).unwrap());
        assert_eq!(
            (tick.proposed, tick.new_entries, signed.len()),
            (None, 0, 0)
        );
        assert_eq!(writer.head().0, Some(first.clone()));
        // A second old: the same log, dated anew, signed once.
        let (tick, signed) = sites::during(|| writer.tick(T0 + 1_000).unwrap());
        let second = tick.proposed.unwrap();
        assert_eq!(
            (second.head.tree_size, second.head.timestamp_ms),
            (0, T0 + 1_000)
        );
        assert_eq!(signed, [SignSite::StatusLogHead]);

        // The log grew: proposed at once, over every entry there.
        b.add_entry(b"one");
        b.add_entry(b"two");
        let tick = writer.tick(T0 + 1_001).unwrap();
        let third = tick.proposed.unwrap();
        assert_eq!(tick.new_entries, 2);
        assert_eq!(
            (
                third.head.tree_size,
                third.head.root,
                third.head.timestamp_ms
            ),
            (2, tree(&[b"one", b"two"]).root(), T0 + 1_001)
        );
        assert_eq!((writer.size(), writer.head().0), (2, Some(third.clone())));
        // The entries are read once: the next tick finds none new.
        assert_eq!(writer.tick(T0 + 1_002).unwrap().new_entries, 0);
        assert_eq!(writer.size(), 2);

        // Nothing a caller hands in makes the writer sign.
        let mut forged = b.cosignature(0, &third);
        forged.signature[0] ^= 1;
        let ((), signed) = sites::during(|| {
            let _ = writer.head();
            let _ = writer.entries(0, 2, 1 << 20);
            let _ = writer.consistency(1, 2);
            let _ = writer.cosign(&third.head, forged.clone());
            let _ = writer.cosign(&first.head, forged.clone());
        });
        assert_eq!(signed, []);
    }

    #[test]
    fn a_head_is_dated_by_the_clock_and_not_before_the_one_before_it() {
        let b = Bench::new();
        let writer = b.writer();
        writer.tick(T0).unwrap();
        // The clock goes back a little: nothing is due.
        assert_eq!(writer.tick(T0 - 500).unwrap().proposed, None);
        // The log grows: proposed at once, and dated as the one before, not
        // earlier.
        b.add_entry(b"one");
        let grown = writer.tick(T0 - 400).unwrap();
        assert_eq!(grown.clock_went_back_ms, None);
        assert_eq!(grown.proposed.unwrap().head.timestamp_ms, T0);

        // The proposal in hand is dated just as far ahead of the clock as a
        // witness accepts: nothing is due.
        let skew = b.config.max_future_skew_ms;
        assert_eq!(writer.tick(T0 - skew).unwrap().proposed, None);
        // And a log that grows then is still dated as the one before.
        b.add_entry(b"two");
        let edge = writer.tick(T0 - skew).unwrap();
        assert_eq!(edge.clock_went_back_ms, None);
        assert_eq!(edge.proposed.unwrap().head.timestamp_ms, T0);
        // One millisecond further: no witness would cosign it. The clock
        // jumped forward and came back. A head dated by the clock again, at
        // once, and the tick says so.
        let back = writer.tick(T0 - skew - 1).unwrap();
        assert_eq!(back.clock_went_back_ms, Some(skew + 1));
        assert_eq!(back.proposed.unwrap().head.timestamp_ms, T0 - skew - 1);
        // From there the clock is followed again.
        let next = writer.tick(T0 - skew - 1 + 1_000).unwrap();
        assert_eq!(next.clock_went_back_ms, None);
        assert_eq!(next.proposed.unwrap().head.timestamp_ms, T0 - skew + 999);
    }

    #[test]
    fn cosignatures_are_taken_for_recent_proposals_from_the_log_s_witnesses() {
        let b = Bench::new();
        let writer = b.writer();
        b.add_entry(b"one");
        let proposed = writer.tick(T0).unwrap().proposed.unwrap();
        let (mut w1, mut w2, mut w3) = (b.witness(0), b.witness(1), b.witness(2));

        // One witness: counted, and not enough.
        assert_eq!(
            witnessed(&writer, &mut w1, T0),
            Ok(Taken {
                witness: 0,
                signers: 1,
                chain: ChainStep::NotDue
            })
        );
        assert_eq!((writer.head().1, writer.chained()), (None, 0));
        // The same witness again: still one.
        assert_eq!(witnessed(&writer, &mut w1, T0).unwrap().signers, 1);
        assert_eq!(writer.head().1, None);
        // A second witness: the head is served as cosigned, the two in the
        // order of the configuration, and its line is in the chain.
        assert_eq!(
            witnessed(&writer, &mut w3, T0),
            Ok(Taken {
                witness: 2,
                signers: 2,
                chain: ChainStep::Added
            })
        );
        let best = writer.head().1.unwrap();
        assert_eq!(best.signed(), proposed);
        assert_eq!(
            best.cosignatures
                .iter()
                .map(|c| c.witness)
                .collect::<Vec<_>>(),
            [b.witnesses[0], b.witnesses[2]]
        );
        assert_eq!(b.policy().check(&best), Ok(vec![0, 2]));
        assert_eq!(writer.chained(), 1);
        // The third: served with three, and no second line for that size.
        assert_eq!(
            witnessed(&writer, &mut w2, T0),
            Ok(Taken {
                witness: 1,
                signers: 3,
                chain: ChainStep::NotDue
            })
        );
        assert_eq!(writer.head().1.unwrap().cosignatures.len(), 3);
        assert_eq!(writer.chained(), 1);

        // Refused, and nothing changes. A head the writer did not propose.
        let good = b.cosignature(0, &proposed);
        let mut other = proposed.head;
        other.timestamp_ms += 1;
        assert_eq!(
            writer.cosign(&other, good.clone()),
            Err(CosignRefusal::NotAProposal)
        );
        // A signature that does not verify; a witness's signature under
        // another witness's name; a name the log does not list.
        let mut changed = good.clone();
        changed.signature[100] ^= 1;
        let mut renamed = good.clone();
        renamed.witness = b.witnesses[1];
        let mut stranger = good.clone();
        stranger.witness = [9; 32];
        for bad in [changed, renamed, stranger] {
            assert_eq!(
                writer.cosign(&proposed.head, bad),
                Err(CosignRefusal::NotAWitness)
            );
        }
        // A cosignature made for the next proposal, handed in for this one.
        let next = writer.tick(T0 + 1_000).unwrap().proposed.unwrap();
        let for_next = b.cosignature(0, &next);
        assert_eq!(
            writer.cosign(&proposed.head, for_next.clone()),
            Err(CosignRefusal::NotAWitness)
        );
        assert_eq!(writer.head().1.unwrap().cosignatures.len(), 3);
        // For the proposal it was made for it is taken, and the one before
        // is still among the recent ones.
        assert_eq!(writer.cosign(&next.head, for_next).unwrap().signers, 1);
        assert_eq!(writer.cosign(&proposed.head, good).unwrap().signers, 3);
    }

    #[test]
    fn the_newest_cosigned_head_is_served_and_an_older_one_does_not_replace_it() {
        let b = Bench::new();
        let writer = b.writer();
        b.add_entry(b"one");
        let older = writer.tick(T0).unwrap().proposed.unwrap();
        let newer = writer.tick(T0 + 1_000).unwrap().proposed.unwrap();
        assert_eq!(older.head.tree_size, newer.head.tree_size);
        // The newer proposal is cosigned first.
        for i in [0, 1] {
            writer
                .cosign(&newer.head, b.cosignature(i, &newer))
                .unwrap();
        }
        assert_eq!(writer.head().1.unwrap().signed(), newer);
        assert_eq!(writer.chained(), 1);
        // The older one reaches two after it: it is not served in its
        // place, and the chain has its line for that size already.
        let last = (0..2)
            .map(|i| {
                writer
                    .cosign(&older.head, b.cosignature(i, &older))
                    .unwrap()
            })
            .last()
            .unwrap();
        assert_eq!((last.signers, last.chain), (2, ChainStep::NotDue));
        assert_eq!(writer.head().1.unwrap().signed(), newer);
        // A later one does replace it.
        let latest = writer.tick(T0 + 2_000).unwrap().proposed.unwrap();
        for i in [1, 2] {
            writer
                .cosign(&latest.head, b.cosignature(i, &latest))
                .unwrap();
        }
        assert_eq!(writer.head().1.unwrap().signed(), latest);
        assert_eq!(writer.chained(), 1);
    }

    #[test]
    fn the_chain_gets_a_line_for_each_new_size_and_a_writer_starts_again_from_it() {
        let b = Bench::new();
        let writer = b.writer();
        let (mut w1, mut w2) = (b.witness(0), b.witness(1));
        b.add_entry(b"one");
        writer.tick(T0).unwrap();
        for w in [&mut w1, &mut w2] {
            witnessed(&writer, w, T0).unwrap();
        }
        assert_eq!(writer.chained(), 1);

        // The log grows by two. Its proposal is cosigned once; before the
        // second cosignature comes in, the log has grown again.
        b.add_entry(b"two");
        b.add_entry(b"three");
        let three = writer.tick(T0 + 10).unwrap().proposed.unwrap();
        assert_eq!(
            witnessed(&writer, &mut w1, T0 + 10).unwrap().chain,
            ChainStep::NotDue
        );
        b.add_entry(b"four");
        let four = writer.tick(T0 + 20).unwrap().proposed.unwrap();
        assert_eq!((four.head.tree_size, writer.size()), (4, 4));
        // The line for size 3 is added with the proof from size 1 to size
        // 3, whatever the log holds by then.
        let late = writer
            .cosign(&three.head, b.cosignature(1, &three))
            .unwrap();
        assert_eq!((late.signers, late.chain), (2, ChainStep::Added));
        // Then size 4, by witnesses that ask for the proof they need.
        for w in [&mut w1, &mut w2] {
            witnessed(&writer, w, T0 + 20).unwrap();
        }
        assert_eq!(writer.chained(), 3);
        // The same size, a second later: cosigned, served, and no line.
        let again = writer.tick(T0 + 1_020).unwrap().proposed.unwrap();
        for w in [&mut w1, &mut w2] {
            assert_eq!(
                witnessed(&writer, w, T0 + 1_020).unwrap().chain,
                ChainStep::NotDue
            );
        }
        assert_eq!(writer.head().1.unwrap().signed(), again);
        drop(writer);

        // Anyone checks the files the writer left.
        let report = verify_files(&b.folder(), &b.policy(), &b.config.log_id().unwrap()).unwrap();
        assert_eq!(
            (report.heads, report.entries, report.covered, report.last),
            (3, 4, 4, Some(four.head))
        );

        // The writer starts again. It serves the last head of its chain,
        // and has no proposal before its first tick.
        let writer = b.writer();
        let (proposed, best) = writer.head();
        assert_eq!((proposed, best.unwrap().signed()), (None, four.clone()));
        // Its clock is behind the chain's last head: the first proposal is
        // dated as that head, not before it.
        let first = writer.tick(T0 + 5).unwrap();
        assert_eq!(first.clock_went_back_ms, None);
        assert_eq!(
            first.proposed.unwrap().head.timestamp_ms,
            four.head.timestamp_ms
        );
        // The witnesses cosigned a later head, the one of T0 + 1,020, which
        // the chain does not hold: they refuse until the clock has passed
        // it.
        assert_eq!(
            witnessed(&writer, &mut w1, T0 + 5),
            Err(Refusal::TimeWentBack)
        );
        writer.tick(T0 + 1_100).unwrap();
        for w in [&mut w1, &mut w2] {
            witnessed(&writer, w, T0 + 1_100).unwrap();
        }
        assert_eq!(writer.head().1.unwrap().head.timestamp_ms, T0 + 1_100);
    }

    #[test]
    fn a_writer_that_starts_far_behind_its_chain_dates_by_its_clock_and_says_so() {
        let b = Bench::new();
        let writer = b.writer();
        b.add_entry(b"one");
        let one = writer.tick(T0).unwrap().proposed.unwrap();
        for i in [0, 1] {
            writer.cosign(&one.head, b.cosignature(i, &one)).unwrap();
        }
        drop(writer);
        let skew = b.config.max_future_skew_ms;
        let writer = b.writer();
        let first = writer.tick(T0 - skew - 1).unwrap();
        assert_eq!(first.clock_went_back_ms, Some(skew + 1));
        assert_eq!(first.proposed.unwrap().head.timestamp_ms, T0 - skew - 1);

        // The log grows while the clock is behind the chain's last head. Its
        // head is dated before that one, so the chain does not take its
        // line. The cosignatures count all the same, the reason is given,
        // and the head served stays the newer one.
        b.add_entry(b"two");
        let early = writer.tick(T0 - skew + 10).unwrap().proposed.unwrap();
        assert_eq!(
            (early.head.tree_size, early.head.timestamp_ms),
            (2, T0 - skew + 10)
        );
        writer
            .cosign(&early.head, b.cosignature(0, &early))
            .unwrap();
        let second = writer
            .cosign(&early.head, b.cosignature(1, &early))
            .unwrap();
        assert_eq!(second.signers, 2);
        match &second.chain {
            ChainStep::Failed(said) => assert!(
                said.contains("the head at size 2 is not added to heads.jsonl")
                    && said.contains("it is dated before the head before it"),
                "{said}"
            ),
            other => panic!("the chain took the line: {other:?}"),
        }
        assert_eq!(
            (writer.chained(), writer.head().1.unwrap().signed()),
            (1, one)
        );
        // Once the clock has passed the chain's last head, a head of that
        // size gets its line.
        let later = writer.tick(T0 + 1).unwrap().proposed.unwrap();
        assert_eq!((later.head.tree_size, later.head.timestamp_ms), (2, T0 + 1));
        writer
            .cosign(&later.head, b.cosignature(0, &later))
            .unwrap();
        assert_eq!(
            writer
                .cosign(&later.head, b.cosignature(2, &later))
                .unwrap()
                .chain,
            ChainStep::Added
        );
        assert_eq!(
            (writer.chained(), writer.head().1.unwrap().signed()),
            (2, later)
        );
    }

    #[test]
    fn a_log_over_its_limit_is_not_proposed() {
        let b = Bench::new();
        let mut config = b.config.clone();
        config.max_log_entries = 2;
        let writer =
            Writer::open(&b.store, &config, WriterSettings::default(), &b.folder()).unwrap();
        b.add_entry(b"one");
        b.add_entry(b"two");
        // At the limit: proposed.
        let two = writer.tick(T0).unwrap().proposed.unwrap();
        assert_eq!(two.head.tree_size, 2);
        // An entry more, added by something that does not hold the limit.
        b.add_entry(b"three");
        for now in [T0 + 1, T0 + 5_000] {
            let said = why(writer.tick(now));
            assert!(
                said.contains(
                    "the log holds 3 entries, over its max_log_entries = 2: no head is proposed"
                ),
                "{said}"
            );
        }
        // What it served before, it still serves, and a cosignature for it
        // is still taken.
        assert_eq!(writer.head().0, Some(two.clone()));
        assert_eq!(
            writer
                .cosign(&two.head, b.cosignature(0, &two))
                .unwrap()
                .signers,
            1
        );
    }

    #[test]
    fn only_the_last_proposals_take_cosignatures() {
        let b = Bench::new();
        let writer = b.writer();
        let proposals: Vec<SignedHead> = (0..=RECENT_PROPOSALS as u64)
            .map(|i| writer.tick(T0 + i * 1_000).unwrap().proposed.unwrap())
            .collect();
        assert_eq!(proposals.len(), RECENT_PROPOSALS + 1);
        // The oldest of nine is gone; the eight after it are there.
        assert_eq!(
            writer.cosign(&proposals[0].head, b.cosignature(0, &proposals[0])),
            Err(CosignRefusal::NotAProposal)
        );
        for proposal in &proposals[1..] {
            assert_eq!(
                writer
                    .cosign(&proposal.head, b.cosignature(0, proposal))
                    .unwrap()
                    .signers,
                1
            );
        }
    }

    #[test]
    fn what_a_writer_gives_out_is_bounded() {
        let b = Bench::new();
        // 520 entries of 100 bytes, written as the entries file holds them.
        let entries: Vec<Vec<u8>> = (0..520u32)
            .map(|i| [&i.to_be_bytes()[..], &[0x5a; 96][..]].concat())
            .collect();
        let mut file = Vec::new();
        for entry in &entries {
            file.extend_from_slice(&(entry.len() as u32).to_be_bytes());
            file.extend_from_slice(entry);
        }
        b.add_entry(&entries[0]);
        std::fs::write(b.folder().join(ENTRIES_FILE), &file).unwrap();
        let writer = b.writer();
        assert_eq!(writer.tick(T0).unwrap().new_entries, 0);
        assert_eq!(writer.size(), 520);

        // A range, whole when it is small.
        assert_eq!(writer.entries(3, 6, 1 << 20).unwrap(), entries[3..6]);
        assert_eq!(
            writer.entries(7, 7, 1 << 20).unwrap(),
            Vec::<Vec<u8>>::new()
        );
        assert_eq!(writer.entries(519, 520, 0).unwrap(), entries[519..]);
        // At most 512 at once, and no more than fit in the room given,
        // except that the first always comes.
        assert_eq!(writer.entries(0, 520, 1 << 20).unwrap(), entries[..512]);
        assert_eq!(writer.entries(4, 520, 1 << 20).unwrap(), entries[4..516]);
        assert_eq!(writer.entries(0, 520, 299).unwrap(), entries[..2]);
        assert_eq!(writer.entries(0, 520, 300).unwrap(), entries[..3]);
        assert_eq!(writer.entries(0, 520, 99).unwrap(), entries[..1]);
        // Not a range of this log.
        assert!(
            why(writer.entries(6, 5, 1 << 20)).contains("entries 6 to 5 are not in a log of 520")
        );
        assert!(why(writer.entries(0, 521, 1 << 20)).contains("are not in a log of 520"));

        // A consistency proof between two sizes the log has, and none
        // otherwise.
        let log = tree(&entries.iter().map(Vec::as_slice).collect::<Vec<_>>());
        let proof = writer.consistency(3, 520).unwrap();
        assert!(verify_consistency(
            3,
            520,
            &log.root_at(3).unwrap(),
            &log.root(),
            &proof
        ));
        assert_eq!(writer.consistency(520, 520), Some(Vec::new()));
        for (old, new) in [(0, 5), (6, 5), (5, 521)] {
            assert_eq!(writer.consistency(old, new), None);
        }
    }

    #[test]
    fn a_writer_is_the_log_s_writer_and_the_only_one() {
        let b = Bench::new();
        // Another key store, with a writer key that is not this log's.
        let other = Bench::new();
        let said = why(Writer::open(
            &other.store,
            &b.config,
            WriterSettings::default(),
            &b.folder(),
        ));
        assert!(
            said.contains("does not hold this log's writer key (ml-dsa-87:SHA3-256:"),
            "{said}"
        );
        assert!(said.contains(&b.config.writer.key), "{said}");
        // Nothing was made for a writer that is refused.
        assert!(!b.folder().exists());

        // The settings.
        let with = |head_refresh_ms| {
            Writer::open(
                &b.store,
                &b.config,
                WriterSettings { head_refresh_ms },
                &b.folder(),
            )
        };
        assert!(why(with(9)).contains("head_refresh_ms = 9 must be at least 10"));
        assert!(why(with(5_000))
            .contains("head_refresh_ms = 5000 must be under the log's max_cosign_age_ms = 5000"));
        assert!(!b.folder().exists());
        drop(with(10).unwrap());
        drop(with(4_999).unwrap());

        // A configuration that breaks its own rules.
        let mut broken = b.config.clone();
        broken.max_age_ms = 0;
        assert!(why(Writer::open(
            &b.store,
            &broken,
            WriterSettings::default(),
            &b.folder()
        ))
        .contains("max_age_ms = 0: every head would be too old"));

        // One writer at a time on a folder.
        let first = b.writer();
        assert!(why(b.open()).contains("is held by another writer of this log"));
        drop(first);
        drop(b.writer());
    }
}
