//! What the log lists: the records of installs, and their revocations.
//!
//! Until now an entry was bytes ([`super::store`]). Here an entry says one of
//! two things about the record of an install (`src/install_record.rs`):
//!
//! ```text
//! List     this record is published:   the organization that signed it, and its identifier
//! Revoke   this record is taken back:  the organization's signed statement
//! ```
//!
//! **Who may revoke** (decided 2026-11-16: "organization only"). Only the
//! organization that signed a record takes it back, by a statement signed
//! with the same key (`install_record::revoke`). A `Revoke` entry is that
//! statement, whole, with its signature. Whoever keeps the log lists it and
//! cannot make one; and whoever reads the log verifies the signature again
//! ([`Listing::apply`]), so a keeper that writes into the entries file by
//! hand gains nothing by it: a log with a revocation nobody signed is a log
//! that is not taken.
//!
//! What a keeper can still do, and this module does not prevent: not list a
//! record (it stays unknown), not list a revocation it was handed, and stop
//! the log, after which its heads go stale and every record is refused. It
//! cannot remove an entry: the witnesses hold it to a log that only grows.
//!
//! **The bytes of an entry.** One way to write each:
//!
//! ```text
//! List:    0x01 ‖ 0x01 ‖ be16(0x0204) ‖ organization (32) ‖ record_id (32)
//! Revoke:  0x01 ‖ 0x02 ‖ be16(0x0204) ‖ organization (32) ‖ record_id (32)
//!          ‖ be64(revoked_at) ‖ be16(length) ‖ reason
//!          ‖ organization public key (64) ‖ signature (29,792)
//! ```
//!
//! The first byte is the version of this layout, the second the kind.
//! `0x0204` is the organization key's algorithm, SLH-DSA-SHAKE-256s, and
//! `organization` the fingerprint of that key. A `List` entry is 68 bytes; a
//! `Revoke` entry is 29,934 bytes and its reason. [`Entry::decode`] refuses
//! everything else: another version, kind or algorithm, an entry cut short,
//! bytes after its end, a reason too long or not printable ASCII, and a
//! public key that is not the one the entry names. So an entry read and
//! written again is the same bytes, and the leaf of the tree is the hash of
//! one statement written one way.
//!
//! **The rules of a log** ([`Listing`]). A record is named by the pair of
//! its organization and its identifier, and for one pair:
//!
//! ```text
//! 1. it is listed once
//! 2. it is revoked once, and the statement's signature verifies
//! 3. it is not listed after it was revoked
//! ```
//!
//! A revocation may come before the listing: it then holds the record back
//! in advance. Entries about two different pairs do not touch each other,
//! so a statement signed with some other organization key, about a record
//! that is not that organization's, changes nothing for the record.
//!
//! The same rules are held twice: where an entry is added
//! ([`add_entry`], under the lock of the entries file), and where a log is
//! read ([`Listing::of`]). The second is the one that counts for whoever
//! does not keep the log.
//!
//! **What a record's status is** ([`Listing::status`]): revoked, if its
//! pair has a revocation; else listed, if its pair is listed; else unknown.
//! A revocation is final here: nothing lists a record again.
//!
//! **Not here.**
//! - That the record itself is one its organization signed, and that it
//!   holds today: `SignedRecord::verify_pinned` and `InstallRecord::valid_at`.
//!   A `List` entry carries no signature. Listing an identifier nobody
//!   signed a record for gives that identifier to nobody.
//! - That the log is the one its witnesses cosigned, and that its head is
//!   fresh: the check that reads a cosigned head ([`super::check`]).
//! - The other records of the same install. A revocation takes back one
//!   record. The record before it, if it has not ended, is still listed
//!   until its own revocation.
//! - A command. Nothing writes an entry from the command line yet.

use super::store::{append_entry, MAX_ENTRY_BYTES};
use crate::install_record::{
    InstallRecord, Revocation, RevocationError, SignedRevocation, MAX_REASON_BYTES,
    ORGANIZATION_ALGORITHM, ORGANIZATION_SIGNATURE_LEN,
};
use anyhow::{anyhow, bail, Context, Result};
use std::collections::HashMap;
use std::path::Path;

/// The version of the layout of an entry.
pub const ENTRY_VERSION: u8 = 1;
/// The kind of an entry that lists a record.
pub const KIND_LIST: u8 = 1;
/// The kind of an entry that revokes a record.
pub const KIND_REVOKE: u8 = 2;
/// The length of a `List` entry.
pub const LIST_ENTRY_BYTES: usize = 68;

/// The largest entry there can be, a revocation with the longest reason,
/// fits the store's limit: checked when this is compiled.
const _: () = assert!(
    LIST_ENTRY_BYTES + 8 + 2 + MAX_REASON_BYTES + 64 + ORGANIZATION_SIGNATURE_LEN
        <= MAX_ENTRY_BYTES
);

/// One entry of the status log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    /// The record `record_id`, signed for the organization key
    /// `organization`, is published.
    List {
        organization: [u8; 32],
        record_id: [u8; 32],
    },
    /// The organization takes a record back.
    Revoke(SignedRevocation),
}

/// Why bytes are not an entry.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum EntryError {
    #[error("an entry of {0} bytes is over the limit of {MAX_ENTRY_BYTES}")]
    TooLarge(usize),
    #[error("the entry is cut short")]
    Truncated,
    #[error("the entry has {0} bytes after its end")]
    TrailingBytes(usize),
    #[error("the entry is of version {0}, and this code reads version {ENTRY_VERSION}")]
    UnknownVersion(u8),
    #[error("the entry is of kind {0}, which is neither a listing nor a revocation")]
    UnknownKind(u8),
    #[error("the entry names an organization key of algorithm {0:#06x}, not {expected:#06x}", expected = ORGANIZATION_ALGORITHM.id())]
    WrongAlgorithm(u16),
    #[error("the reason is {0} bytes long (at most {MAX_REASON_BYTES})")]
    ReasonTooLong(usize),
    #[error("the revocation is not written as a revocation is: {0}")]
    Revocation(String),
}

/// Reads an entry's bytes from the front, and never past their end.
struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], EntryError> {
        let end = self.pos.checked_add(n).ok_or(EntryError::Truncated)?;
        let out = self.buf.get(self.pos..end).ok_or(EntryError::Truncated)?;
        self.pos = end;
        Ok(out)
    }

    fn u8(&mut self) -> Result<u8, EntryError> {
        Ok(self.take(1)?[0])
    }

    fn be16(&mut self) -> Result<u16, EntryError> {
        let b = self.take(2)?;
        Ok(u16::from_be_bytes([b[0], b[1]]))
    }

    fn be64(&mut self) -> Result<u64, EntryError> {
        let mut a = [0u8; 8];
        a.copy_from_slice(self.take(8)?);
        Ok(u64::from_be_bytes(a))
    }

    fn hash(&mut self) -> Result<[u8; 32], EntryError> {
        let mut a = [0u8; 32];
        a.copy_from_slice(self.take(32)?);
        Ok(a)
    }
}

impl Entry {
    /// The entry that lists `record`.
    pub fn list(record: &InstallRecord) -> Self {
        Entry::List {
            organization: record.organization,
            record_id: record.id(),
        }
    }

    /// The record this entry is about: its organization and its identifier.
    pub fn subject(&self) -> ([u8; 32], [u8; 32]) {
        match self {
            Entry::List {
                organization,
                record_id,
            } => (*organization, *record_id),
            Entry::Revoke(signed) => (signed.revocation.organization, signed.revocation.record_id),
        }
    }

    /// The entry as bytes. For an entry made by hand, see
    /// [`Entry::decode`]: an entry whose fields break a rule encodes to
    /// bytes that do not read back.
    pub fn encode(&self) -> Vec<u8> {
        let (organization, record_id) = self.subject();
        let mut out = Vec::with_capacity(LIST_ENTRY_BYTES);
        out.push(ENTRY_VERSION);
        out.push(match self {
            Entry::List { .. } => KIND_LIST,
            Entry::Revoke(_) => KIND_REVOKE,
        });
        out.extend_from_slice(&ORGANIZATION_ALGORITHM.id().to_be_bytes());
        out.extend_from_slice(&organization);
        out.extend_from_slice(&record_id);
        if let Entry::Revoke(signed) = self {
            let r = &signed.revocation;
            out.extend_from_slice(&r.revoked_at.to_be_bytes());
            out.extend_from_slice(&(r.reason.len() as u16).to_be_bytes());
            out.extend_from_slice(r.reason.as_bytes());
            out.extend_from_slice(&signed.organization_public);
            out.extend_from_slice(&signed.signature);
        }
        out
    }

    /// Read an entry's bytes, and refuse everything that is not the one way
    /// an entry is written. A revocation that comes back carries the key it
    /// names; its signature has NOT been verified: that is
    /// [`Listing::admit`]'s.
    pub fn decode(bytes: &[u8]) -> Result<Self, EntryError> {
        if bytes.len() > MAX_ENTRY_BYTES {
            return Err(EntryError::TooLarge(bytes.len()));
        }
        let mut r = Reader { buf: bytes, pos: 0 };
        let version = r.u8()?;
        if version != ENTRY_VERSION {
            return Err(EntryError::UnknownVersion(version));
        }
        let kind = r.u8()?;
        if kind != KIND_LIST && kind != KIND_REVOKE {
            return Err(EntryError::UnknownKind(kind));
        }
        let algorithm = r.be16()?;
        if algorithm != ORGANIZATION_ALGORITHM.id() {
            return Err(EntryError::WrongAlgorithm(algorithm));
        }
        let organization = r.hash()?;
        let record_id = r.hash()?;
        let entry = if kind == KIND_LIST {
            Entry::List {
                organization,
                record_id,
            }
        } else {
            let revoked_at = r.be64()?;
            let reason_len = r.be16()? as usize;
            if reason_len > MAX_REASON_BYTES {
                return Err(EntryError::ReasonTooLong(reason_len));
            }
            let reason = std::str::from_utf8(r.take(reason_len)?)
                .map_err(|_| EntryError::Revocation("the reason is not text".into()))?
                .to_string();
            let organization_public = r.take(ORGANIZATION_ALGORITHM.public_len())?.to_vec();
            let signature = r.take(ORGANIZATION_SIGNATURE_LEN)?.to_vec();
            let signed = SignedRevocation {
                revocation: Revocation {
                    organization,
                    record_id,
                    revoked_at,
                    reason,
                },
                organization_public,
                signature,
            };
            signed
                .revocation
                .check()
                .map_err(|why| EntryError::Revocation(format!("{why:#}")))?;
            signed.carries_the_key_it_names().map_err(|why| match why {
                RevocationError::Malformed(why) => EntryError::Revocation(why),
                other => EntryError::Revocation(other.to_string()),
            })?;
            Entry::Revoke(signed)
        };
        let rest = bytes.len() - r.pos;
        if rest != 0 {
            return Err(EntryError::TrailingBytes(rest));
        }
        Ok(entry)
    }
}

/// Why an entry has no place in a log.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Refusal {
    #[error("{0}")]
    NotAnEntry(#[from] EntryError),
    #[error("the record is already listed, by entry {first}")]
    ListedTwice { first: u64 },
    #[error("the record is already revoked, by entry {first}")]
    RevokedTwice { first: u64 },
    #[error("the record was revoked by entry {revoked}: it is not listed again")]
    ListedAfterRevoked { revoked: u64 },
    #[error("the revocation is not one its organization signed: {0}")]
    NotSigned(RevocationError),
}

/// What a log says of one record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordStatus {
    /// The log lists the record, at entry `index`, and no entry revokes it.
    Listed { index: u64 },
    /// The record's organization took it back, at entry `index`. Final.
    Revoked {
        index: u64,
        revoked_at: u64,
        reason: String,
    },
    /// The log says nothing of this record.
    Unknown,
}

/// What the entries say of one pair of organization and record.
#[derive(Clone, Debug, Default)]
struct Subject {
    listed: Option<u64>,
    revoked: Option<(u64, u64, String)>,
}

/// The entries of a log, read in order under the rules of the module docs:
/// what each record's status is.
#[derive(Clone, Debug, Default)]
pub struct Listing {
    subjects: HashMap<([u8; 32], [u8; 32]), Subject>,
    size: u64,
}

impl Listing {
    /// The listing of an empty log.
    pub fn new() -> Self {
        Self::default()
    }

    /// The listing of the log whose entries are `entries`, in order. The
    /// refusal names the first entry that has no place in it.
    pub fn of(entries: &[Vec<u8>]) -> Result<Self> {
        let mut listing = Self::new();
        for (index, bytes) in entries.iter().enumerate() {
            listing
                .apply(bytes)
                .map_err(|why| anyhow!("entry {index} has no place in the log: {why}"))?;
        }
        Ok(listing)
    }

    /// How many entries were read.
    pub fn size(&self) -> u64 {
        self.size
    }

    /// May `entry` be the next entry of this log? The three rules of the
    /// module docs, then, for a revocation, its organization's signature.
    /// The signature is verified last: it is the slow part, and an entry
    /// that breaks a rule is refused without it.
    pub fn admit(&self, entry: &Entry) -> Result<(), Refusal> {
        let subject = self.subjects.get(&entry.subject());
        let listed = subject.and_then(|s| s.listed);
        let revoked = subject.and_then(|s| s.revoked.as_ref().map(|r| r.0));
        match entry {
            Entry::List { .. } => {
                if let Some(revoked) = revoked {
                    return Err(Refusal::ListedAfterRevoked { revoked });
                }
                if let Some(first) = listed {
                    return Err(Refusal::ListedTwice { first });
                }
                Ok(())
            }
            Entry::Revoke(signed) => {
                if let Some(first) = revoked {
                    return Err(Refusal::RevokedTwice { first });
                }
                signed.verify().map_err(Refusal::NotSigned)
            }
        }
    }

    /// Read the next entry of the log from its bytes: decoded, admitted,
    /// then counted. A refusal leaves the listing as it was.
    pub fn apply(&mut self, bytes: &[u8]) -> Result<Entry, Refusal> {
        let entry = Entry::decode(bytes)?;
        self.admit(&entry)?;
        let index = self.size;
        let subject = self.subjects.entry(entry.subject()).or_default();
        match &entry {
            Entry::List { .. } => subject.listed = Some(index),
            Entry::Revoke(signed) => {
                subject.revoked = Some((
                    index,
                    signed.revocation.revoked_at,
                    signed.revocation.reason.clone(),
                ));
            }
        }
        self.size += 1;
        Ok(entry)
    }

    /// What the log says of the record `record_id` of the organization key
    /// `organization`. Revoked comes first: a revocation is final.
    pub fn status_of(&self, organization: &[u8; 32], record_id: &[u8; 32]) -> RecordStatus {
        match self.subjects.get(&(*organization, *record_id)) {
            None => RecordStatus::Unknown,
            Some(subject) => match (&subject.revoked, subject.listed) {
                (Some((index, revoked_at, reason)), _) => RecordStatus::Revoked {
                    index: *index,
                    revoked_at: *revoked_at,
                    reason: reason.clone(),
                },
                (None, Some(index)) => RecordStatus::Listed { index },
                (None, None) => RecordStatus::Unknown,
            },
        }
    }

    /// What the log says of `record`. The caller has verified the record
    /// itself; nothing here reads its signature or its dates.
    pub fn status(&self, record: &InstallRecord) -> RecordStatus {
        self.status_of(&record.organization, &record.id())
    }
}

/// Add `entry` to the log of the folder `dir`, and return its index. The
/// entries already there are read as a log ([`Listing::of`]) and the new
/// one must have its place after them ([`Listing::admit`]), all under the
/// lock of the entries file. Refused, with nothing written: an entry that
/// does not read back as itself, a log that does not read as a log, an
/// entry with no place in it, and what `store::append_entry` refuses.
///
/// Every revocation already in the log is verified again at each call. A
/// log holds few of them; a log with thousands would want a listing kept
/// between calls.
pub fn add_entry(dir: &Path, entry: &Entry, max_entries: u64) -> Result<u64> {
    let bytes = entry.encode();
    match Entry::decode(&bytes) {
        Ok(read) if read == *entry => {}
        Ok(_) => bail!("the entry does not read back as itself: it is not added"),
        Err(why) => bail!("the entry is not added: {why}"),
    }
    append_entry(dir, &bytes, max_entries, |there| {
        let listing = Listing::of(there).context("the log's entries do not read as a log")?;
        listing
            .admit(entry)
            .map_err(|why| anyhow!("the entry is not added: {why}"))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::install_record::{revoke, RecordKey};
    use crate::keystore::{KeyAlg, KeyRecord, KeyStore, Role};
    use crate::provider;
    use crate::statuslog::store::read_entries;
    use std::sync::LazyLock;

    const NOW: u64 = 1_794_700_000;
    const YEAR: u64 = 365 * 86_400;

    struct TempDir(std::path::PathBuf);

    impl TempDir {
        fn new() -> Self {
            Self(std::env::temp_dir().join(format!(
                "pqtg-statuslog-entry-test-{}",
                uuid::Uuid::new_v4()
            )))
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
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

    /// Two organizations, two records of the first and one of the second,
    /// and the statements the tests need. A signature of the organization's
    /// algorithm is slow, so they are made once.
    struct Bench {
        _dirs: Vec<TempDir>,
        a: InstallRecord,
        b: InstallRecord,
        other: InstallRecord,
        /// The first organization takes back its record `a`.
        revoke_a: SignedRevocation,
        /// The second organization signs a statement about `a`, which is
        /// not its record: it names its own key and `a`'s identifier.
        stranger_on_a: SignedRevocation,
    }

    fn organization() -> (TempDir, KeyStore, [u8; 32]) {
        let dir = TempDir::new();
        let mut store = KeyStore::create(&dir.0).unwrap();
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(ORGANIZATION_ALGORITHM.sign_algorithm())
            .unwrap();
        let fingerprint = store
            .add(&KeyRecord {
                algorithm: ORGANIZATION_ALGORITHM,
                role: Role::Organization,
                created: NOW - 86_400,
                not_after: NOW + 10 * YEAR,
                secret: provider.export_signing_key(&key).unwrap(),
                public,
            })
            .unwrap()
            .fingerprint;
        (dir, store, fingerprint)
    }

    static BENCH: LazyLock<Bench> = LazyLock::new(|| {
        let (dir1, store1, org1) = organization();
        let (dir2, store2, org2) = organization();
        let key1 = store1
            .find(Role::Organization, ORGANIZATION_ALGORITHM, &org1)
            .unwrap();
        let key2 = store2
            .find(Role::Organization, ORGANIZATION_ALGORITHM, &org2)
            .unwrap();
        let a = record(org1, 1);
        let b = record(org1, 2);
        let other = record(org2, 3);
        let revoke_a = revoke(key1, Revocation::of(&a, NOW + 5, "key lost")).unwrap();
        let stranger_on_a = revoke(
            key2,
            Revocation {
                organization: org2,
                record_id: a.id(),
                revoked_at: NOW + 6,
                reason: String::new(),
            },
        )
        .unwrap();
        Bench {
            _dirs: vec![dir1, dir2],
            a,
            b,
            other,
            revoke_a,
            stranger_on_a,
        }
    });

    #[test]
    fn an_entry_is_written_one_way_and_reads_back_as_itself() {
        let bench = &*BENCH;
        let list = Entry::list(&bench.a);
        let bytes = list.encode();
        assert_eq!(bytes.len(), LIST_ENTRY_BYTES);
        assert_eq!(&bytes[..4], &[1, 1, 0x02, 0x04]);
        assert_eq!(&bytes[4..36], &bench.a.organization);
        assert_eq!(&bytes[36..68], &bench.a.id());
        assert_eq!(Entry::decode(&bytes).unwrap(), list);

        let revocation = Entry::Revoke(bench.revoke_a.clone());
        let bytes = revocation.encode();
        assert_eq!(
            bytes.len(),
            LIST_ENTRY_BYTES + 8 + 2 + "key lost".len() + 64 + ORGANIZATION_SIGNATURE_LEN
        );
        assert_eq!(&bytes[..4], &[1, 2, 0x02, 0x04]);
        assert_eq!(&bytes[68..76], &(NOW + 5).to_be_bytes());
        assert_eq!(&bytes[76..78], &[0, 8]);
        assert_eq!(&bytes[78..86], b"key lost");
        assert_eq!(&bytes[86..150], &bench.revoke_a.organization_public[..]);
        assert_eq!(&bytes[150..], &bench.revoke_a.signature[..]);
        assert_eq!(Entry::decode(&bytes).unwrap(), revocation);
        assert_eq!(revocation.subject(), list.subject());
    }

    #[test]
    fn bytes_that_are_not_the_one_way_are_refused() {
        let bench = &*BENCH;
        let list = Entry::list(&bench.a).encode();
        let revocation = Entry::Revoke(bench.revoke_a.clone()).encode();
        let with = |bytes: &[u8], at: usize, value: u8| {
            let mut b = bytes.to_vec();
            b[at] = value;
            Entry::decode(&b)
        };
        assert_eq!(with(&list, 0, 2), Err(EntryError::UnknownVersion(2)));
        assert_eq!(with(&list, 0, 0), Err(EntryError::UnknownVersion(0)));
        assert_eq!(with(&list, 1, 0), Err(EntryError::UnknownKind(0)));
        assert_eq!(with(&list, 1, 3), Err(EntryError::UnknownKind(3)));
        assert_eq!(
            with(&list, 3, 0x12),
            Err(EntryError::WrongAlgorithm(0x0212))
        );
        assert_eq!(Entry::decode(&[]), Err(EntryError::Truncated));
        for cut in 1..list.len() {
            assert_eq!(
                Entry::decode(&list[..cut]),
                Err(EntryError::Truncated),
                "{cut}"
            );
        }
        let mut longer = list.clone();
        longer.push(0);
        assert_eq!(Entry::decode(&longer), Err(EntryError::TrailingBytes(1)));
        // A listing's bytes under the other kind are a revocation cut short.
        assert_eq!(with(&list, 1, KIND_REVOKE), Err(EntryError::Truncated));

        for cut in [68, 75, 77, 80, 86, 149, 150, revocation.len() - 1] {
            assert_eq!(
                Entry::decode(&revocation[..cut]),
                Err(EntryError::Truncated),
                "{cut}"
            );
        }
        let mut longer = revocation.clone();
        longer.push(0);
        assert_eq!(Entry::decode(&longer), Err(EntryError::TrailingBytes(1)));
        // A reason's length is read before the reason, and held to the limit.
        let mut long_reason = revocation.clone();
        long_reason[76..78].copy_from_slice(&(MAX_REASON_BYTES as u16 + 1).to_be_bytes());
        assert_eq!(
            Entry::decode(&long_reason),
            Err(EntryError::ReasonTooLong(MAX_REASON_BYTES + 1))
        );
        // A reason is printable ASCII and spaces.
        assert!(matches!(
            with(&revocation, 78, 0x0a),
            Err(EntryError::Revocation(_))
        ));
        assert!(matches!(
            with(&revocation, 78, 0xff),
            Err(EntryError::Revocation(_))
        ));
        // The key beside a revocation is the one it names: another key, or
        // another name, and the entry is not read.
        assert!(matches!(
            with(&revocation, 86, revocation[86] ^ 1),
            Err(EntryError::Revocation(_))
        ));
        assert!(matches!(
            with(&revocation, 4, revocation[4] ^ 1),
            Err(EntryError::Revocation(_))
        ));
        // Over the store's limit: refused before a byte is read.
        assert_eq!(
            Entry::decode(&vec![1u8; MAX_ENTRY_BYTES + 1]),
            Err(EntryError::TooLarge(MAX_ENTRY_BYTES + 1))
        );
        // A changed signature still reads: it is the listing that verifies.
        let last = revocation.len() - 1;
        assert!(with(&revocation, last, revocation[last] ^ 1).is_ok());
    }

    #[test]
    fn a_record_is_unknown_then_listed_then_revoked_for_good() {
        let bench = &*BENCH;
        let mut listing = Listing::new();
        assert_eq!(listing.status(&bench.a), RecordStatus::Unknown);
        listing.apply(&Entry::list(&bench.b).encode()).unwrap();
        listing.apply(&Entry::list(&bench.a).encode()).unwrap();
        assert_eq!(listing.status(&bench.a), RecordStatus::Listed { index: 1 });
        assert_eq!(listing.status(&bench.b), RecordStatus::Listed { index: 0 });
        assert_eq!(listing.status(&bench.other), RecordStatus::Unknown);

        listing
            .apply(&Entry::Revoke(bench.revoke_a.clone()).encode())
            .unwrap();
        assert_eq!(
            listing.status(&bench.a),
            RecordStatus::Revoked {
                index: 2,
                revoked_at: NOW + 5,
                reason: "key lost".into()
            }
        );
        // The other record of the same organization is not touched.
        assert_eq!(listing.status(&bench.b), RecordStatus::Listed { index: 0 });
        assert_eq!(listing.size(), 3);

        // Listed once, revoked once, and not listed again; a refusal
        // changes nothing.
        assert_eq!(
            listing.apply(&Entry::list(&bench.b).encode()),
            Err(Refusal::ListedTwice { first: 0 })
        );
        assert_eq!(
            listing.apply(&Entry::Revoke(bench.revoke_a.clone()).encode()),
            Err(Refusal::RevokedTwice { first: 2 })
        );
        assert_eq!(
            listing.apply(&Entry::list(&bench.a).encode()),
            Err(Refusal::ListedAfterRevoked { revoked: 2 })
        );
        assert!(matches!(
            listing.apply(&[1, 9]),
            Err(Refusal::NotAnEntry(_))
        ));
        assert_eq!(listing.size(), 3);
    }

    #[test]
    fn a_revocation_before_the_listing_holds_the_record_back() {
        let bench = &*BENCH;
        let mut listing = Listing::new();
        listing
            .apply(&Entry::Revoke(bench.revoke_a.clone()).encode())
            .unwrap();
        assert!(matches!(
            listing.status(&bench.a),
            RecordStatus::Revoked { index: 0, .. }
        ));
        assert_eq!(
            listing.apply(&Entry::list(&bench.a).encode()),
            Err(Refusal::ListedAfterRevoked { revoked: 0 })
        );
    }

    /// The decision of 2026-11-16, as a test: a record is taken back by the
    /// organization that signed it and by nobody else.
    #[test]
    fn only_the_organization_that_signed_a_record_takes_it_back() {
        let bench = &*BENCH;
        let mut listing = Listing::new();
        listing.apply(&Entry::list(&bench.a).encode()).unwrap();

        // Another organization signs a statement about the record's
        // identifier, with its own key. The statement is a real one, so the
        // log takes it; it is about another pair, and the record's status
        // does not move.
        listing
            .apply(&Entry::Revoke(bench.stranger_on_a.clone()).encode())
            .unwrap();
        assert_eq!(listing.status(&bench.a), RecordStatus::Listed { index: 0 });
        assert!(!bench.stranger_on_a.revokes(&bench.a));
        assert!(bench.revoke_a.revokes(&bench.a));

        // The keeper of the log writes a revocation itself: the record's
        // organization and identifier, any key, any signature. Each way it
        // can be written is refused.
        let real = bench.revoke_a.clone();
        // 1. The real statement with another date: the signature is over
        //    the first date.
        let mut redated = real.clone();
        redated.revocation.revoked_at += 1;
        assert_eq!(
            listing.apply(&Entry::Revoke(redated).encode()),
            Err(Refusal::NotSigned(RevocationError::Signature))
        );
        // 2. The stranger's key and signature under the record's
        //    organization: the key is not the one named, so it does not
        //    even read.
        let mut borrowed = bench.stranger_on_a.clone();
        borrowed.revocation.organization = bench.a.organization;
        assert!(matches!(
            listing.apply(&Entry::Revoke(borrowed).encode()),
            Err(Refusal::NotAnEntry(EntryError::Revocation(_)))
        ));
        // 3. The right key beside a signature made by another key.
        let mut forged = real.clone();
        forged.signature = bench.stranger_on_a.signature.clone();
        assert_eq!(
            listing.apply(&Entry::Revoke(forged).encode()),
            Err(Refusal::NotSigned(RevocationError::Signature))
        );
        // 4. The real statement moved to another record of the same
        //    organization.
        let mut moved = real.clone();
        moved.revocation.record_id = bench.b.id();
        assert_eq!(
            listing.apply(&Entry::Revoke(moved).encode()),
            Err(Refusal::NotSigned(RevocationError::Signature))
        );
        assert_eq!(listing.status(&bench.a), RecordStatus::Listed { index: 0 });
        assert_eq!(listing.status(&bench.b), RecordStatus::Unknown);

        // The organization's own statement is the one that counts.
        listing.apply(&Entry::Revoke(real).encode()).unwrap();
        assert!(matches!(
            listing.status(&bench.a),
            RecordStatus::Revoked { index: 2, .. }
        ));
    }

    #[test]
    fn a_log_with_an_entry_out_of_place_is_not_read() {
        let bench = &*BENCH;
        let list_a = Entry::list(&bench.a).encode();
        let list_b = Entry::list(&bench.b).encode();
        let mut forged = bench.revoke_a.clone();
        forged.revocation.reason = "key sold".into();
        let forged = Entry::Revoke(forged).encode();

        let listing = Listing::of(&[list_a.clone(), list_b.clone()]).unwrap();
        assert_eq!(listing.size(), 2);
        assert_eq!(Listing::of(&[]).unwrap().size(), 0);

        let why = Listing::of(&[list_a.clone(), list_b.clone(), list_a.clone()]).unwrap_err();
        assert!(
            format!("{why:#}").contains("entry 2 has no place in the log"),
            "{why:#}"
        );
        assert!(
            format!("{why:#}").contains("already listed, by entry 0"),
            "{why:#}"
        );
        // A revocation nobody signed, written into the file by hand: the
        // whole log is refused, not that one entry passed over.
        let why = Listing::of(&[list_a.clone(), forged, list_b.clone()]).unwrap_err();
        assert!(
            format!("{why:#}").contains("entry 1 has no place in the log"),
            "{why:#}"
        );
        assert!(
            format!("{why:#}").contains("not one its organization signed"),
            "{why:#}"
        );
        let why = Listing::of(&[list_a, vec![0u8; 68]]).unwrap_err();
        assert!(format!("{why:#}").contains("entry 1"), "{why:#}");
    }

    #[test]
    fn an_entry_is_added_to_the_files_only_in_its_place() {
        let bench = &*BENCH;
        let dir = TempDir::new();
        let log = dir.0.join("log");
        assert_eq!(add_entry(&log, &Entry::list(&bench.a), 4).unwrap(), 0);
        assert_eq!(add_entry(&log, &Entry::list(&bench.b), 4).unwrap(), 1);
        let why = add_entry(&log, &Entry::list(&bench.a), 4).unwrap_err();
        assert!(format!("{why:#}").contains("already listed"), "{why:#}");

        let mut forged = bench.revoke_a.clone();
        forged.signature[100] ^= 1;
        let why = add_entry(&log, &Entry::Revoke(forged), 4).unwrap_err();
        assert!(
            format!("{why:#}").contains("not one its organization signed"),
            "{why:#}"
        );
        // An entry made by hand that breaks a rule of its own fields.
        let mut wordy = bench.revoke_a.clone();
        wordy.revocation.reason = "x".repeat(MAX_REASON_BYTES + 1);
        let why = add_entry(&log, &Entry::Revoke(wordy), 4).unwrap_err();
        assert!(format!("{why:#}").contains("is not added"), "{why:#}");
        assert_eq!(read_entries(&log).unwrap().len(), 2);

        assert_eq!(
            add_entry(&log, &Entry::Revoke(bench.revoke_a.clone()), 4).unwrap(),
            2
        );
        let why = add_entry(&log, &Entry::list(&bench.a), 4).unwrap_err();
        assert!(format!("{why:#}").contains("not listed again"), "{why:#}");
        assert_eq!(add_entry(&log, &Entry::list(&bench.other), 4).unwrap(), 3);
        // The store's own limit still holds.
        let why = add_entry(&log, &Entry::Revoke(bench.stranger_on_a.clone()), 4).unwrap_err();
        assert!(format!("{why:#}").contains("the log is full"), "{why:#}");

        // What is in the files reads as the log that was built.
        let listing = Listing::of(&read_entries(&log).unwrap()).unwrap();
        assert_eq!(listing.size(), 4);
        assert!(matches!(
            listing.status(&bench.a),
            RecordStatus::Revoked { index: 2, .. }
        ));
        assert_eq!(listing.status(&bench.b), RecordStatus::Listed { index: 1 });
        assert_eq!(
            listing.status(&bench.other),
            RecordStatus::Listed { index: 3 }
        );

        // A file that does not read as a log takes no entry: bytes written
        // past the functions above stop the next addition.
        let other_log = dir.0.join("other");
        append_entry(&other_log, &[0u8; 68], 4, |_| Ok(())).unwrap();
        let why = add_entry(&other_log, &Entry::list(&bench.a), 4).unwrap_err();
        assert!(
            format!("{why:#}").contains("do not read as a log"),
            "{why:#}"
        );
        assert_eq!(read_entries(&other_log).unwrap().len(), 1);
    }
}
