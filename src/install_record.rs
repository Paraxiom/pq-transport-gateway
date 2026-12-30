//! The record of an install: who it is, signed by its organization.
//!
//! Until now an install said who it was by itself: its keys, and whoever
//! pinned them. A record is the same statement made by someone else. The
//! organization that runs the install signs, with a key of its own:
//!
//! ```text
//! organization   the key that signs: its fingerprint (SLH-DSA-SHAKE-256s)
//! install_id     the install's identifier, the 32 bytes of its key store
//! serial         1 for the first record of an install, then 2, 3, ...
//! parent         the identifier of the record before this one; none for the first
//! issued_at      when it was signed, and
//! not_after      the last second it holds (seconds since 1970-01-01 00:00:00 UTC)
//! name           a name for people
//! keys           the install's keys: role, algorithm, fingerprint, end of validity
//! sae_ids        the SAE IDs it serves
//! key_manager    the key manager it stands in front of, as the organization names it
//! ```
//!
//! Someone who holds the organization's public key, pinned once, can then
//! check any install's record, and take the install's keys from it. When a
//! key of the install is replaced, the organization signs the next record,
//! which points at the one before; nobody pins again.
//!
//! **What is signed.** Not the written form. The fields are laid out as
//! bytes, one way ([`InstallRecord::parts`]), and
//!
//! ```text
//! message    = H(D[install/v1/record],    parts)     what the organization signs
//! record id  = H(D[install/v1/record-id], parts)     what `parent` points at, and what a log lists
//! ```
//!
//! with `H` the hash of the key schedule (`kdf::hash`). The identifier is of
//! the statement, not of a signature: the same record signed twice has two
//! signatures and one identifier.
//!
//! **One way to write a record.** The keys are in order (role, algorithm,
//! fingerprint), the SAE IDs are in order, nothing is listed twice, and a
//! key has one role. So two records that say the same thing are the same
//! bytes. [`InstallRecord::check`] holds these rules; nothing is signed, and
//! nothing read is handed on, that does not pass it.
//!
//! **The written record carries the organization's public key** (64
//! bytes), beside the record and outside what is signed. It counts only
//! because its fingerprint is the one the record names, which is signed,
//! and which whoever checks was given ([`SignedRecord::verify_pinned`]). So
//! a record is checked with the organization's fingerprint alone, as an
//! audit log is with its audit key's (`src/audit.rs`).
//!
//! **The request.** An install does not write its own record. It states
//! what only it knows, its identifier and its keys ([`InstallRequest`]).
//! The organization says the rest, its own key, the serial, the record
//! before, the dates, the name, the SAE IDs and the key manager
//! ([`record_for_request`]), and signs. A request carries no proof that the
//! install holds the keys it lists: whoever brings it to the organization
//! answers for that.
//!
//! **The organization's key** is a key of the key store with the role
//! `organization` (`src/keystore.rs`), SLH-DSA-SHAKE-256s, category 5: a
//! record is meant to last. It signs through `src/signing.rs`, at a site of
//! its own, like every signature of PQTG. It does not belong on an install.
//! A signature is 29,792 bytes, so a record never travels in a handshake:
//! it is fetched once and kept.
//!
//! **The revocation.** Only the organization that signed a record takes it
//! back (decided 2026-11-16). It signs a second statement, with the same
//! key ([`Revocation`], [`revoke`]):
//!
//! ```text
//! organization   the key that signs: its fingerprint
//! record_id      the identifier of the record taken back
//! revoked_at     when the organization says so (seconds since 1970)
//! reason         a line for people, which may be empty
//!
//! message = H(D[install/v1/revocation], parts)
//! ```
//!
//! A revocation names one record, by its identifier. It says nothing of
//! the record before or the record after: each record of an install that
//! has not ended is taken back by a statement of its own. Whoever keeps a
//! log lists the statement and cannot make one.
//!
//! **Model.** The shape, a first record, a pointer to the record before, an
//! identifier that belongs to the installation and outlives its keys, is
//! that of S. Cormier, "Identity as Accountability Chain: A Post-Quantum
//! Architecture for Persistent Identity Across Human, Machine, and AI Agent
//! Substrates", version 1.1, Zenodo, 2026, doi:10.5281/zenodo.22945750 (see
//! that work's own notice for its attribution). The format and the code
//! here are PQTG's own.
//!
//! **Not here.**
//! - No handshake reads a record yet. The commands that ask for one, sign
//!   one and check one are in `src/recordcli.rs`.
//! - Whether a record still holds. A record says who an install was when it
//!   was signed. That it has not been revoked since is the status log's
//!   part (`src/statuslog`), whose entries list record identifiers and carry
//!   revocations (`src/statuslog/entry.rs`).
//! - The links an install terminates (which other installs it is chained
//!   to). They come with the map, as a next version of this format.
//! - A change of the organization's own key. [`InstallRecord::follows`]
//!   wants the same organization key from one record to the next.

use crate::kdf::{self, INSTALL_V1_RECORD, INSTALL_V1_RECORD_ID, INSTALL_V1_REVOCATION};
use crate::keystore::{self, KeyAlg, KeyStore, Role, StoredKey};
use crate::provider;
use crate::qkd_client::validate_sae_id;
use crate::signing::{self, SignSite};
use crate::statuslog::{hex, unhex, unhex32};
use anyhow::{anyhow, bail, Context, Result};
use serde::{Deserialize, Serialize};

/// What a written record says it is.
pub const RECORD_KIND: &str = "pqtg-install-record-v1";
/// What a written request says it is.
pub const REQUEST_KIND: &str = "pqtg-install-request-v1";
/// The version of the layout that is signed.
pub const RECORD_VERSION: u16 = 1;
/// The algorithm of the organization's key.
pub const ORGANIZATION_ALGORITHM: KeyAlg = KeyAlg::SlhDsaShake256s;
/// The length of a signature of [`ORGANIZATION_ALGORITHM`].
pub const ORGANIZATION_SIGNATURE_LEN: usize = 29_792;
/// Longest name of an install, in bytes.
pub const MAX_NAME_BYTES: usize = 64;
/// Most keys a record lists.
pub const MAX_KEYS: usize = 16;
/// Most SAE IDs a record lists.
pub const MAX_SAE_IDS: usize = 64;
/// Longest name of a key manager, in bytes.
pub const MAX_KEY_MANAGER_BYTES: usize = 128;

/// One key of the install, as its record lists it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordKey {
    pub role: Role,
    pub algorithm: KeyAlg,
    /// The fingerprint of the public key (`keystore::fingerprint`).
    pub fingerprint: [u8; 32],
    /// The last second the key is valid.
    pub not_after: u64,
}

impl RecordKey {
    /// The key of a key store, as a record lists it.
    pub fn of(key: &StoredKey) -> Self {
        Self {
            role: key.role,
            algorithm: key.algorithm,
            fingerprint: key.fingerprint,
            not_after: key.not_after,
        }
    }

    /// The fingerprint as it is printed (`keystore::format_fingerprint`).
    pub fn printed_fingerprint(&self) -> String {
        keystore::format_fingerprint(self.algorithm, &self.fingerprint)
    }

    /// Where this key goes among a record's keys.
    fn place(&self) -> (u8, u16, [u8; 32]) {
        (self.role.id(), self.algorithm.id(), self.fingerprint)
    }
}

/// What an organization states about one install. Not signed by itself: see
/// [`SignedRecord`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstallRecord {
    /// The fingerprint of the organization's key, which is of
    /// [`ORGANIZATION_ALGORITHM`].
    pub organization: [u8; 32],
    pub install_id: [u8; 32],
    pub serial: u64,
    pub parent: Option<[u8; 32]>,
    pub issued_at: u64,
    pub not_after: u64,
    pub name: String,
    pub keys: Vec<RecordKey>,
    pub sae_ids: Vec<String>,
    pub key_manager: Option<String>,
}

/// Why a record is not taken.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum RecordError {
    #[error("the record is not written as a record is: {0}")]
    Malformed(String),
    #[error("the record names another organization key than the one it is checked with")]
    WrongOrganization,
    #[error("the organization's signature on the record does not verify")]
    Signature,
    #[error("the record holds from {issued_at}, and it is {now}")]
    NotYetValid { issued_at: u64, now: u64 },
    #[error("the record held until {not_after}, and it is {now}")]
    Expired { not_after: u64, now: u64 },
    #[error("the record does not follow the one before it: {0}")]
    DoesNotFollow(String),
}

/// A name for people: 1 to [`MAX_NAME_BYTES`] ASCII letters, digits, `.`,
/// `_` or `-`, the first a letter or a digit.
fn check_name(name: &str) -> Result<()> {
    if name.is_empty() {
        bail!("the install has no name");
    }
    if name.len() > MAX_NAME_BYTES {
        bail!(
            "the install's name is {} bytes long (at most {MAX_NAME_BYTES})",
            name.len()
        );
    }
    if !name.as_bytes()[0].is_ascii_alphanumeric() {
        bail!("an install's name starts with a letter or a digit, not {name:?}");
    }
    if let Some(bad) = name
        .chars()
        .find(|c| !(c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-')))
    {
        bail!("an install's name holds letters, digits, '.', '_' and '-', not {bad:?}");
    }
    Ok(())
}

/// The name of a key manager: 1 to [`MAX_KEY_MANAGER_BYTES`] printable ASCII
/// characters, with no space.
fn check_key_manager(name: &str) -> Result<()> {
    if name.is_empty() {
        bail!("the key manager's name is empty (leave it out instead)");
    }
    if name.len() > MAX_KEY_MANAGER_BYTES {
        bail!(
            "the key manager's name is {} bytes long (at most {MAX_KEY_MANAGER_BYTES})",
            name.len()
        );
    }
    if let Some(bad) = name.chars().find(|c| !c.is_ascii_graphic()) {
        bail!("a key manager's name holds printable ASCII with no space, not {bad:?}");
    }
    Ok(())
}

/// The rules the keys of a record follow, and those of a request (`what`
/// says which, for the refusal): 1 to [`MAX_KEYS`] keys, no organization
/// key, each of an algorithm its role takes, in order, none twice, and a
/// key under one role.
fn check_keys(keys: &[RecordKey], what: &str) -> Result<()> {
    if keys.is_empty() {
        bail!("the {what} lists no key");
    }
    if keys.len() > MAX_KEYS {
        bail!("the {what} lists {} keys (at most {MAX_KEYS})", keys.len());
    }
    for key in keys {
        if key.role == Role::Organization {
            bail!(
                "the {what} lists an organization key ({}): an install holds none",
                key.printed_fingerprint()
            );
        }
        if !key.role.takes(key.algorithm) {
            bail!(
                "a {} key is not a {} key ({})",
                key.role.name(),
                key.algorithm.name(),
                key.printed_fingerprint()
            );
        }
    }
    for pair in keys.windows(2) {
        if pair[0].place() >= pair[1].place() {
            bail!(
                "the keys are not in order, or one is listed twice ({} before {})",
                pair[0].printed_fingerprint(),
                pair[1].printed_fingerprint()
            );
        }
    }
    // A key has one role: the same key under two roles is two entries that
    // the order above lets through.
    for (i, a) in keys.iter().enumerate() {
        for b in &keys[..i] {
            if (a.algorithm, a.fingerprint) == (b.algorithm, b.fingerprint) {
                bail!(
                    "the key {} is listed under two roles: a key has one role",
                    a.printed_fingerprint()
                );
            }
        }
    }
    Ok(())
}

impl InstallRecord {
    /// The rules every record follows, whoever signed it. See the module
    /// docs: one way to write a record.
    pub fn check(&self) -> Result<()> {
        if self.serial == 0 {
            bail!("the serial starts at 1");
        }
        match (self.serial, &self.parent) {
            (1, Some(_)) => bail!("the first record of an install has no parent"),
            (1, None) => {}
            (_, None) => bail!("record {} of an install names no parent", self.serial),
            (_, Some(_)) => {}
        }
        if self.issued_at > self.not_after {
            bail!(
                "the record ends ({}) before it starts ({})",
                self.not_after,
                self.issued_at
            );
        }
        check_name(&self.name)?;
        check_keys(&self.keys, "record")?;
        for key in &self.keys {
            if key.not_after < self.issued_at {
                bail!(
                    "the key {} had ended ({}) when the record starts ({})",
                    key.printed_fingerprint(),
                    key.not_after,
                    self.issued_at
                );
            }
        }
        if self.sae_ids.len() > MAX_SAE_IDS {
            bail!(
                "the record lists {} SAE IDs (at most {MAX_SAE_IDS})",
                self.sae_ids.len()
            );
        }
        for sae_id in &self.sae_ids {
            validate_sae_id(sae_id).with_context(|| format!("the SAE ID {sae_id:?}"))?;
        }
        for pair in self.sae_ids.windows(2) {
            if pair[0] >= pair[1] {
                bail!(
                    "the SAE IDs are not in order, or one is listed twice ({:?} before {:?})",
                    pair[0],
                    pair[1]
                );
            }
        }
        if let Some(name) = &self.key_manager {
            check_key_manager(name)?;
        }
        Ok(())
    }

    /// The fields as bytes, in the one order they are hashed in:
    ///
    /// ```text
    /// 0  be16(1)                                     the layout's version
    /// 1  be16(algorithm id) ‖ fingerprint            the organization's key
    /// 2  install_id
    /// 3  be64(serial)
    /// 4  parent's record id, or nothing
    /// 5  be64(issued_at) ‖ be64(not_after)
    /// 6  name
    /// 7  be16(count) ‖ for each key: role id ‖ be16(algorithm id) ‖ fingerprint ‖ be64(not_after)
    /// 8  be16(count) ‖ for each SAE ID: be16(length) ‖ the SAE ID
    /// 9  the key manager's name, or nothing
    /// ```
    ///
    /// `kdf::hash` puts a length in front of each part. The counts and
    /// lengths inside parts 7 and 8 fit their two bytes for any record that
    /// passes [`InstallRecord::check`].
    pub fn parts(&self) -> Vec<Vec<u8>> {
        let mut organization = ORGANIZATION_ALGORITHM.id().to_be_bytes().to_vec();
        organization.extend_from_slice(&self.organization);
        let mut dates = self.issued_at.to_be_bytes().to_vec();
        dates.extend_from_slice(&self.not_after.to_be_bytes());
        let mut keys = (self.keys.len() as u16).to_be_bytes().to_vec();
        for key in &self.keys {
            keys.push(key.role.id());
            keys.extend_from_slice(&key.algorithm.id().to_be_bytes());
            keys.extend_from_slice(&key.fingerprint);
            keys.extend_from_slice(&key.not_after.to_be_bytes());
        }
        let mut sae_ids = (self.sae_ids.len() as u16).to_be_bytes().to_vec();
        for sae_id in &self.sae_ids {
            sae_ids.extend_from_slice(&(sae_id.len() as u16).to_be_bytes());
            sae_ids.extend_from_slice(sae_id.as_bytes());
        }
        vec![
            RECORD_VERSION.to_be_bytes().to_vec(),
            organization,
            self.install_id.to_vec(),
            self.serial.to_be_bytes().to_vec(),
            self.parent.map(|p| p.to_vec()).unwrap_or_default(),
            dates,
            self.name.as_bytes().to_vec(),
            keys,
            sae_ids,
            self.key_manager
                .as_ref()
                .map(|k| k.as_bytes().to_vec())
                .unwrap_or_default(),
        ]
    }

    fn hashed(&self, domain: &kdf::Domain) -> [u8; 32] {
        let parts = self.parts();
        let parts: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        kdf::hash(domain, &parts)
    }

    /// The 32 bytes the organization signs.
    pub fn message(&self) -> [u8; 32] {
        self.hashed(&INSTALL_V1_RECORD)
    }

    /// The identifier of this record: what the next record's `parent` holds.
    pub fn id(&self) -> [u8; 32] {
        self.hashed(&INSTALL_V1_RECORD_ID)
    }

    /// The fingerprint of the organization's key as it is printed.
    pub fn printed_organization(&self) -> String {
        keystore::format_fingerprint(ORGANIZATION_ALGORITHM, &self.organization)
    }

    /// Is `now` inside the time this record holds for?
    pub fn valid_at(&self, now: u64) -> Result<(), RecordError> {
        if now < self.issued_at {
            return Err(RecordError::NotYetValid {
                issued_at: self.issued_at,
                now,
            });
        }
        if now > self.not_after {
            return Err(RecordError::Expired {
                not_after: self.not_after,
                now,
            });
        }
        Ok(())
    }

    /// Is this the record that comes after `previous` for the same install?
    /// The same install and the same organization key, the next serial, a
    /// parent that is `previous`, and a date that does not go back.
    pub fn follows(&self, previous: &InstallRecord) -> Result<(), RecordError> {
        let no = |why: String| Err(RecordError::DoesNotFollow(why));
        if self.install_id != previous.install_id {
            return no("it is the record of another install".into());
        }
        if self.organization != previous.organization {
            return no("it is signed for another organization key".into());
        }
        if previous.serial.checked_add(1) != Some(self.serial) {
            return no(format!(
                "its serial is {}, after {}",
                self.serial, previous.serial
            ));
        }
        if self.parent != Some(previous.id()) {
            return no("its parent is not the record before it".into());
        }
        if self.issued_at < previous.issued_at {
            return no(format!(
                "it is dated {}, before the record it follows ({})",
                self.issued_at, previous.issued_at
            ));
        }
        Ok(())
    }

    /// The keys of `store` that an install's record lists at `now`: every
    /// key that has not ended, except an organization key (a store that
    /// holds one is the organization's, and that key is nobody's install
    /// key), in the record's order.
    pub fn keys_of(store: &KeyStore, now: u64) -> Vec<RecordKey> {
        let mut keys: Vec<RecordKey> = store
            .keys()
            .iter()
            .filter(|key| key.role != Role::Organization && !key.ended_at(now))
            .map(RecordKey::of)
            .collect();
        keys.sort_by_key(RecordKey::place);
        keys
    }
}

/// A record with the organization's signature on it, and the organization's
/// public key beside it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedRecord {
    pub record: InstallRecord,
    /// The organization's public key, as the written record carries it. It
    /// is outside what is signed, and counts only when its fingerprint is
    /// the one the record names.
    pub organization_public: Vec<u8>,
    pub signature: Vec<u8>,
}

/// Sign `record` as the organization, with an `organization` key of the key
/// store. Refused, with no signature made: a key of any other role, a record
/// that names another organization key than this one, and a record that
/// does not pass [`InstallRecord::check`].
pub fn sign(organization: &StoredKey, record: InstallRecord) -> Result<SignedRecord> {
    if organization.role != Role::Organization {
        bail!(
            "a {} key does not sign as organization: a key has one role (key {})",
            organization.role.name(),
            organization.printed_fingerprint()
        );
    }
    if organization.algorithm != ORGANIZATION_ALGORITHM {
        bail!(
            "a record is signed with {}, and key {} is not of that algorithm",
            ORGANIZATION_ALGORITHM.name(),
            organization.printed_fingerprint()
        );
    }
    if record.organization != organization.fingerprint {
        bail!(
            "the record names the organization key {}, and this key is {}",
            record.printed_organization(),
            organization.printed_fingerprint()
        );
    }
    record
        .check()
        .context("the record is not signed: it is not written as a record is")?;
    let signature = signing::sign(
        organization.handle(),
        &record.message(),
        SignSite::InstallRecord,
    )?;
    Ok(SignedRecord {
        record,
        organization_public: organization.public.clone(),
        signature,
    })
}

impl SignedRecord {
    /// Is this a record the organization signed? `organization` is the
    /// fingerprint of the organization's key, as whoever checks pinned it.
    /// The record must name that key, carry a public key with that
    /// fingerprint, be written as a record is, and carry a signature of
    /// that key over its message. Whether it holds today is
    /// [`InstallRecord::valid_at`]'s to say, and whether it has been revoked
    /// since is not answered here at all.
    pub fn verify_pinned(&self, organization: &[u8; 32]) -> Result<(), RecordError> {
        if self.record.organization != *organization {
            return Err(RecordError::WrongOrganization);
        }
        self.carries_the_key_it_names()?;
        self.signed_by(&self.organization_public)
    }

    /// The same for whoever holds the organization's public key itself: the
    /// record must name that key and carry a key with its fingerprint, and
    /// the signature is checked with the key given.
    pub fn verify(&self, organization_public: &[u8]) -> Result<(), RecordError> {
        let fingerprint = keystore::fingerprint(ORGANIZATION_ALGORITHM, organization_public)
            .map_err(|_| RecordError::WrongOrganization)?;
        if fingerprint != self.record.organization {
            return Err(RecordError::WrongOrganization);
        }
        self.carries_the_key_it_names()?;
        self.signed_by(organization_public)
    }

    /// The public key beside the record is the one the record names.
    fn carries_the_key_it_names(&self) -> Result<(), RecordError> {
        match keystore::fingerprint(ORGANIZATION_ALGORITHM, &self.organization_public) {
            Ok(fingerprint) if fingerprint == self.record.organization => Ok(()),
            _ => Err(RecordError::Malformed(
                "the key it carries is not the organization key it names".into(),
            )),
        }
    }

    /// The record is written as a record is, and `public` signed it.
    fn signed_by(&self, public: &[u8]) -> Result<(), RecordError> {
        self.record
            .check()
            .map_err(|why| RecordError::Malformed(format!("{why:#}")))?;
        if self.signature.len() != ORGANIZATION_SIGNATURE_LEN {
            return Err(RecordError::Signature);
        }
        match provider::current().verify(
            ORGANIZATION_ALGORITHM.sign_algorithm(),
            public,
            &self.record.message(),
            &self.signature,
        ) {
            Ok(true) => Ok(()),
            _ => Err(RecordError::Signature),
        }
    }

    /// The record as it is written: JSON, the fingerprints in their printed
    /// form (`<algorithm>:SHA3-256:<base64>`), the 32-byte values in 64
    /// lowercase hex digits, the organization's public key in lowercase hex
    /// with its algorithm's name, the signature in base64.
    pub fn to_json(&self) -> String {
        use base64::engine::general_purpose::STANDARD;
        use base64::Engine as _;
        let r = &self.record;
        let written = Written {
            kind: RECORD_KIND.to_string(),
            record: WrittenRecord {
                organization: r.printed_organization(),
                install_id: hex(&r.install_id),
                serial: r.serial,
                parent: r.parent.map(|p| hex(&p)),
                issued_at: r.issued_at,
                not_after: r.not_after,
                name: r.name.clone(),
                keys: written_keys(&r.keys),
                sae_ids: r.sae_ids.clone(),
                key_manager: r.key_manager.clone(),
            },
            organization_key: WrittenOrganizationKey {
                alg: ORGANIZATION_ALGORITHM.name().to_string(),
                public: hex(&self.organization_public),
            },
            signature: STANDARD.encode(&self.signature),
        };
        serde_json::to_string_pretty(&written).expect("a record is plain values")
    }

    /// Read a written record. What comes back passes
    /// [`InstallRecord::check`] and carries the key it names; its signature
    /// has NOT been verified, and nothing says yet that the organization is
    /// the one the reader trusts: that is [`SignedRecord::verify_pinned`].
    pub fn from_json(text: &str) -> Result<SignedRecord, RecordError> {
        use base64::engine::general_purpose::STANDARD;
        use base64::Engine as _;
        let bad = |why: String| RecordError::Malformed(why);
        let written: Written = serde_json::from_str(text).map_err(|e| bad(e.to_string()))?;
        if written.kind != RECORD_KIND {
            return Err(bad(format!(
                "it says it is {:?}, not {RECORD_KIND:?}",
                written.kind
            )));
        }
        let w = written.record;
        let (algorithm, organization) = keystore::parse_fingerprint(&w.organization)
            .map_err(|e| bad(format!("the organization's key: {e:#}")))?;
        if algorithm != ORGANIZATION_ALGORITHM {
            return Err(bad(format!(
                "the organization's key is a {} key, and a record is signed with {}",
                algorithm.name(),
                ORGANIZATION_ALGORITHM.name()
            )));
        }
        let hex32 = |what: &str, text: &str| {
            unhex32(text).ok_or_else(|| bad(format!("{what} is not 64 lowercase hex digits")))
        };
        let keys = read_keys(&w.keys)?;
        let record = InstallRecord {
            organization,
            install_id: hex32("the install's identifier", &w.install_id)?,
            serial: w.serial,
            parent: match &w.parent {
                Some(p) => Some(hex32("the parent", p)?),
                None => None,
            },
            issued_at: w.issued_at,
            not_after: w.not_after,
            name: w.name,
            keys,
            sae_ids: w.sae_ids,
            key_manager: w.key_manager,
        };
        record.check().map_err(|why| bad(format!("{why:#}")))?;
        let carried = written.organization_key;
        if carried.alg != ORGANIZATION_ALGORITHM.name() {
            return Err(bad(format!(
                "the key it carries is a {:?} key, and a record is signed with {}",
                carried.alg,
                ORGANIZATION_ALGORITHM.name()
            )));
        }
        let len = ORGANIZATION_ALGORITHM.public_len();
        let organization_public = unhex(&carried.public, len).ok_or_else(|| {
            bad(format!(
                "the key it carries is not {len} bytes in lowercase hex"
            ))
        })?;
        let signature = STANDARD
            .decode(written.signature.as_bytes())
            .map_err(|e| bad(format!("the signature is not base64: {e}")))?;
        let signed = SignedRecord {
            record,
            organization_public,
            signature,
        };
        signed.carries_the_key_it_names()?;
        Ok(signed)
    }
}

/// The keys of a record or a request, as they are written.
fn written_keys(keys: &[RecordKey]) -> Vec<WrittenKey> {
    keys.iter()
        .map(|k| WrittenKey {
            role: k.role.name().to_string(),
            key: k.printed_fingerprint(),
            not_after: k.not_after,
        })
        .collect()
}

/// The keys of a written record or request. Their rules are not checked
/// here.
fn read_keys(written: &[WrittenKey]) -> Result<Vec<RecordKey>, RecordError> {
    let bad = |why: String| RecordError::Malformed(why);
    let mut keys = Vec::with_capacity(written.len().min(MAX_KEYS + 1));
    for k in written {
        let role = Role::from_name(&k.role).map_err(|e| bad(format!("{e:#}")))?;
        let (algorithm, fingerprint) =
            keystore::parse_fingerprint(&k.key).map_err(|e| bad(format!("{e:#}")))?;
        keys.push(RecordKey {
            role,
            algorithm,
            fingerprint,
            not_after: k.not_after,
        });
    }
    Ok(keys)
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Written {
    kind: String,
    record: WrittenRecord,
    organization_key: WrittenOrganizationKey,
    signature: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenOrganizationKey {
    alg: String,
    public: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenRequest {
    kind: String,
    install_id: String,
    keys: Vec<WrittenKey>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenRecord {
    organization: String,
    install_id: String,
    serial: u64,
    parent: Option<String>,
    issued_at: u64,
    not_after: u64,
    name: String,
    keys: Vec<WrittenKey>,
    sae_ids: Vec<String>,
    key_manager: Option<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenKey {
    role: String,
    key: String,
    not_after: u64,
}

/// What an install states about itself, for its organization to vouch for:
/// its identifier and its keys. Everything else in a record is the
/// organization's to say. Not signed: see the module docs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstallRequest {
    pub install_id: [u8; 32],
    pub keys: Vec<RecordKey>,
}

impl InstallRequest {
    /// The request of the install whose key store this is, at `now`: its
    /// identifier, and its keys that have not ended. Refused: a store with
    /// no key to list.
    pub fn of_store(store: &KeyStore, now: u64) -> Result<Self> {
        let keys = InstallRecord::keys_of(store, now);
        if keys.is_empty() {
            return Err(anyhow!(
                "the key store {} holds no key that a record can list at {now}",
                store.folder().display()
            ));
        }
        let request = Self {
            install_id: *store.install_id(),
            keys,
        };
        request.check()?;
        Ok(request)
    }

    /// The rules a request follows: those of a record's keys.
    pub fn check(&self) -> Result<()> {
        check_keys(&self.keys, "request")
    }

    /// The request as it is written: JSON, the identifier in 64 lowercase
    /// hex digits, the keys as a record writes them.
    pub fn to_json(&self) -> String {
        let written = WrittenRequest {
            kind: REQUEST_KIND.to_string(),
            install_id: hex(&self.install_id),
            keys: written_keys(&self.keys),
        };
        serde_json::to_string_pretty(&written).expect("a request is plain values")
    }

    /// Read a written request. What comes back passes
    /// [`InstallRequest::check`]. Nothing in it is proved: it is what an
    /// install says of itself.
    pub fn from_json(text: &str) -> Result<InstallRequest, RecordError> {
        let bad = |why: String| RecordError::Malformed(why);
        let written: WrittenRequest = serde_json::from_str(text).map_err(|e| bad(e.to_string()))?;
        if written.kind != REQUEST_KIND {
            return Err(bad(format!(
                "it says it is {:?}, not {REQUEST_KIND:?}",
                written.kind
            )));
        }
        let install_id = unhex32(&written.install_id)
            .ok_or_else(|| bad("the install's identifier is not 64 lowercase hex digits".into()))?;
        let request = InstallRequest {
            install_id,
            keys: read_keys(&written.keys)?,
        };
        request.check().map_err(|why| bad(format!("{why:#}")))?;
        Ok(request)
    }
}

/// The record an organization makes from an install's request: the
/// install's identifier and keys as the request gives them, and the rest as
/// the organization says it. Refused: a request or a record that breaks one
/// of its rules ([`InstallRequest::check`], [`InstallRecord::check`]), which
/// includes a key of the request that has ended at `issued_at`.
#[allow(clippy::too_many_arguments)]
pub fn record_for_request(
    request: &InstallRequest,
    organization: [u8; 32],
    name: &str,
    serial: u64,
    parent: Option<[u8; 32]>,
    issued_at: u64,
    not_after: u64,
    sae_ids: Vec<String>,
    key_manager: Option<String>,
) -> Result<InstallRecord> {
    request.check()?;
    let mut sae_ids = sae_ids;
    sae_ids.sort();
    let record = InstallRecord {
        organization,
        install_id: request.install_id,
        serial,
        parent,
        issued_at,
        not_after,
        name: name.to_string(),
        keys: request.keys.clone(),
        sae_ids,
        key_manager,
    };
    record.check()?;
    Ok(record)
}

/// The same from the install's own key store, where one machine holds both:
/// the request the store gives at `issued_at`, then
/// [`record_for_request`]. Refused as well: a store with no key to list.
#[allow(clippy::too_many_arguments)]
pub fn record_of_store(
    store: &KeyStore,
    organization: [u8; 32],
    name: &str,
    serial: u64,
    parent: Option<[u8; 32]>,
    issued_at: u64,
    not_after: u64,
    sae_ids: Vec<String>,
    key_manager: Option<String>,
) -> Result<InstallRecord> {
    record_for_request(
        &InstallRequest::of_store(store, issued_at)?,
        organization,
        name,
        serial,
        parent,
        issued_at,
        not_after,
        sae_ids,
        key_manager,
    )
}

// ---------------------------------------------------------------------------
// The revocation of a record
// ---------------------------------------------------------------------------

/// The version of the layout a revocation is signed over.
pub const REVOCATION_VERSION: u16 = 1;
/// Longest reason of a revocation, in bytes.
pub const MAX_REASON_BYTES: usize = 256;

/// What an organization states when it takes a record back. Not signed by
/// itself: see [`SignedRevocation`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Revocation {
    /// The fingerprint of the organization's key, which is of
    /// [`ORGANIZATION_ALGORITHM`]: the key that signed the record.
    pub organization: [u8; 32],
    /// The identifier of the record taken back ([`InstallRecord::id`]).
    pub record_id: [u8; 32],
    /// When the organization says so. A line for people: a revocation
    /// counts from the moment a log lists it, whatever this date.
    pub revoked_at: u64,
    /// A line for people: 0 to [`MAX_REASON_BYTES`] printable ASCII
    /// characters and spaces.
    pub reason: String,
}

/// Why a revocation is not taken.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum RevocationError {
    #[error("the revocation is not written as a revocation is: {0}")]
    Malformed(String),
    #[error("the revocation names another organization key than the one it is checked with")]
    WrongOrganization,
    #[error("the organization's signature on the revocation does not verify")]
    Signature,
}

impl Revocation {
    /// The statement that takes `record` back: its organization and its
    /// identifier.
    pub fn of(record: &InstallRecord, revoked_at: u64, reason: &str) -> Self {
        Self {
            organization: record.organization,
            record_id: record.id(),
            revoked_at,
            reason: reason.to_string(),
        }
    }

    /// The one rule of a revocation's fields: its reason is 0 to
    /// [`MAX_REASON_BYTES`] bytes of printable ASCII and spaces.
    pub fn check(&self) -> Result<()> {
        if self.reason.len() > MAX_REASON_BYTES {
            bail!(
                "the reason is {} bytes long (at most {MAX_REASON_BYTES})",
                self.reason.len()
            );
        }
        if let Some(bad) = self
            .reason
            .chars()
            .find(|c| !(c.is_ascii_graphic() || *c == ' '))
        {
            bail!("a reason holds printable ASCII and spaces, not {bad:?}");
        }
        Ok(())
    }

    /// The fields as bytes, in the one layout that is signed:
    ///
    /// ```text
    /// 0  be16(1)                                    the version of this layout
    /// 1  be16(algorithm id) ‖ organization (32)     the key that signs
    /// 2  record_id (32)
    /// 3  be64(revoked_at)
    /// 4  the reason, or nothing
    /// ```
    pub fn parts(&self) -> Vec<Vec<u8>> {
        let mut organization = ORGANIZATION_ALGORITHM.id().to_be_bytes().to_vec();
        organization.extend_from_slice(&self.organization);
        vec![
            REVOCATION_VERSION.to_be_bytes().to_vec(),
            organization,
            self.record_id.to_vec(),
            self.revoked_at.to_be_bytes().to_vec(),
            self.reason.as_bytes().to_vec(),
        ]
    }

    /// The 32 bytes the organization signs.
    pub fn message(&self) -> [u8; 32] {
        let parts = self.parts();
        let parts: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        kdf::hash(&INSTALL_V1_REVOCATION, &parts)
    }

    /// The fingerprint of the organization's key as it is printed.
    pub fn printed_organization(&self) -> String {
        keystore::format_fingerprint(ORGANIZATION_ALGORITHM, &self.organization)
    }
}

/// A revocation with the organization's signature on it, and the
/// organization's public key beside it, as a signed record has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedRevocation {
    pub revocation: Revocation,
    /// The organization's public key. It is outside what is signed, and
    /// counts only when its fingerprint is the one the revocation names.
    pub organization_public: Vec<u8>,
    pub signature: Vec<u8>,
}

/// Sign `revocation` as the organization, with an `organization` key of the
/// key store. Refused, with no signature made: a key of any other role or
/// algorithm, a revocation that names another organization key than this
/// one, and one that does not pass [`Revocation::check`].
pub fn revoke(organization: &StoredKey, revocation: Revocation) -> Result<SignedRevocation> {
    if organization.role != Role::Organization {
        bail!(
            "a {} key does not sign as organization: a key has one role (key {})",
            organization.role.name(),
            organization.printed_fingerprint()
        );
    }
    if organization.algorithm != ORGANIZATION_ALGORITHM {
        bail!(
            "a revocation is signed with {}, and key {} is not of that algorithm",
            ORGANIZATION_ALGORITHM.name(),
            organization.printed_fingerprint()
        );
    }
    if revocation.organization != organization.fingerprint {
        bail!(
            "the revocation names the organization key {}, and this key is {}: \
             only the organization that signed a record takes it back",
            revocation.printed_organization(),
            organization.printed_fingerprint()
        );
    }
    revocation
        .check()
        .context("the revocation is not signed: it is not written as a revocation is")?;
    let signature = signing::sign(
        organization.handle(),
        &revocation.message(),
        SignSite::RecordRevocation,
    )?;
    Ok(SignedRevocation {
        revocation,
        organization_public: organization.public.clone(),
        signature,
    })
}

impl SignedRevocation {
    /// Did the organization it names sign this? The public key beside it
    /// must have the fingerprint the revocation names, the fields must pass
    /// [`Revocation::check`], and the signature must be that key's over the
    /// message. Whether that organization is the one that signed a given
    /// record is [`SignedRevocation::revokes`]'s to say.
    pub fn verify(&self) -> Result<(), RevocationError> {
        self.carries_the_key_it_names()?;
        self.revocation
            .check()
            .map_err(|why| RevocationError::Malformed(format!("{why:#}")))?;
        if self.signature.len() != ORGANIZATION_SIGNATURE_LEN {
            return Err(RevocationError::Signature);
        }
        match provider::current().verify(
            ORGANIZATION_ALGORITHM.sign_algorithm(),
            &self.organization_public,
            &self.revocation.message(),
            &self.signature,
        ) {
            Ok(true) => Ok(()),
            _ => Err(RevocationError::Signature),
        }
    }

    /// The same for whoever pinned the organization's fingerprint: the
    /// revocation must name that key.
    pub fn verify_pinned(&self, organization: &[u8; 32]) -> Result<(), RevocationError> {
        if self.revocation.organization != *organization {
            return Err(RevocationError::WrongOrganization);
        }
        self.verify()
    }

    /// Is this a statement about `record`, by the organization `record`
    /// names? The same organization key and the record's identifier. It
    /// verifies no signature: see [`SignedRevocation::verify`].
    pub fn revokes(&self, record: &InstallRecord) -> bool {
        self.revocation.organization == record.organization
            && self.revocation.record_id == record.id()
    }

    /// The public key beside the revocation is the one it names.
    pub(crate) fn carries_the_key_it_names(&self) -> Result<(), RevocationError> {
        match keystore::fingerprint(ORGANIZATION_ALGORITHM, &self.organization_public) {
            Ok(fingerprint) if fingerprint == self.revocation.organization => Ok(()),
            _ => Err(RevocationError::Malformed(
                "the key it carries is not the organization key it names".into(),
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keystore::KeyRecord;
    use crate::signing::sites;

    const NOW: u64 = 1_794_700_000;
    const YEAR: u64 = 365 * 86_400;

    /// A folder of its own under the system's temporary folder, removed
    /// when dropped.
    struct TempDir(std::path::PathBuf);

    impl TempDir {
        fn new() -> Self {
            Self(
                std::env::temp_dir()
                    .join(format!("pqtg-install-record-test-{}", uuid::Uuid::new_v4())),
            )
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn add(store: &mut KeyStore, algorithm: KeyAlg, role: Role, not_after: u64) -> [u8; 32] {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(algorithm.sign_algorithm())
            .unwrap();
        let record = KeyRecord {
            algorithm,
            role,
            created: NOW - 86_400,
            not_after,
            secret: provider.export_signing_key(&key).unwrap(),
            public,
        };
        store.add(&record).unwrap().fingerprint
    }

    /// The organization's key store (one organization key, and a key of
    /// another role), and an install's key store with three keys.
    struct Bench {
        _org_dir: TempDir,
        _install_dir: TempDir,
        org: KeyStore,
        install: KeyStore,
        org_key: [u8; 32],
    }

    impl Bench {
        fn new() -> Self {
            let org_dir = TempDir::new();
            let install_dir = TempDir::new();
            let mut org = KeyStore::create(&org_dir.0).unwrap();
            let org_key = add(
                &mut org,
                ORGANIZATION_ALGORITHM,
                Role::Organization,
                NOW + 10 * YEAR,
            );
            let mut install = KeyStore::create(&install_dir.0).unwrap();
            add(
                &mut install,
                KeyAlg::MlDsa87,
                Role::GatewayHandshake,
                NOW + YEAR,
            );
            add(
                &mut install,
                KeyAlg::MlDsa65,
                Role::RelayHandshake,
                NOW + YEAR,
            );
            add(
                &mut install,
                KeyAlg::MlDsa87,
                Role::StatusLogWitness,
                NOW + YEAR,
            );
            Self {
                _org_dir: org_dir,
                _install_dir: install_dir,
                org,
                install,
                org_key,
            }
        }

        fn org_key(&self) -> &StoredKey {
            self.org
                .find(Role::Organization, ORGANIZATION_ALGORITHM, &self.org_key)
                .unwrap()
        }

        fn org_public(&self) -> &[u8] {
            &self.org_key().public
        }

        /// The first record of the install, as its key store gives it.
        fn first(&self) -> InstallRecord {
            record_of_store(
                &self.install,
                self.org_key,
                "site-a-gateway",
                1,
                None,
                NOW,
                NOW + YEAR,
                vec!["sae-b".into(), "sae-a".into()],
                Some("kme-site-a".into()),
            )
            .unwrap()
        }
    }

    /// A record with made-up fingerprints: enough for the rules that read
    /// no key.
    fn plain() -> InstallRecord {
        InstallRecord {
            organization: [9; 32],
            install_id: [1; 32],
            serial: 1,
            parent: None,
            issued_at: NOW,
            not_after: NOW + YEAR,
            name: "site-a-gateway".into(),
            keys: vec![
                RecordKey {
                    role: Role::GatewayHandshake,
                    algorithm: KeyAlg::MlDsa65,
                    fingerprint: [2; 32],
                    not_after: NOW + YEAR,
                },
                RecordKey {
                    role: Role::RelayHandshake,
                    algorithm: KeyAlg::MlDsa65,
                    fingerprint: [3; 32],
                    not_after: NOW + YEAR,
                },
            ],
            sae_ids: vec!["sae-a".into(), "sae-b".into()],
            key_manager: Some("kme-site-a".into()),
        }
    }

    fn refused(change: impl FnOnce(&mut InstallRecord), what: &str) {
        let mut r = plain();
        change(&mut r);
        let why = format!("{:#}", r.check().unwrap_err());
        assert!(why.contains(what), "expected `{what}` in: {why}");
    }

    #[test]
    fn each_rule_of_a_record_has_its_refusal() {
        plain().check().unwrap();
        refused(|r| r.serial = 0, "the serial starts at 1");
        refused(|r| r.parent = Some([7; 32]), "has no parent");
        refused(|r| r.serial = 2, "names no parent");
        refused(|r| r.not_after = NOW - 1, "ends");
        refused(|r| r.name = String::new(), "has no name");
        refused(|r| r.name = "x".repeat(MAX_NAME_BYTES + 1), "bytes long");
        refused(
            |r| r.name = "-site".into(),
            "starts with a letter or a digit",
        );
        refused(|r| r.name = "site a".into(), "not ' '");
        refused(|r| r.name = "sité".into(), "not 'é'");
        refused(|r| r.keys.clear(), "lists no key");
        refused(
            |r| {
                r.keys = (0..=MAX_KEYS as u8)
                    .map(|i| RecordKey {
                        role: Role::GatewayHandshake,
                        algorithm: KeyAlg::MlDsa65,
                        fingerprint: [i; 32],
                        not_after: NOW + YEAR,
                    })
                    .collect()
            },
            "at most 16",
        );
        refused(
            |r| r.keys[0].role = Role::Organization,
            "an install holds none",
        );
        refused(
            |r| {
                r.keys[0].algorithm = KeyAlg::SlhDsaShake256s;
                r.keys[0].role = Role::RelayHandshake;
            },
            "is not a slh-dsa-shake-256s key",
        );
        refused(|r| r.keys[1].not_after = NOW - 1, "had ended");
        refused(|r| r.keys.swap(0, 1), "not in order");
        refused(|r| r.keys[1] = r.keys[0].clone(), "listed twice");
        refused(
            |r| r.keys[1].fingerprint = r.keys[0].fingerprint,
            "under two roles",
        );
        refused(
            |r| r.sae_ids = (0..=MAX_SAE_IDS).map(|i| format!("sae-{i:03}")).collect(),
            "at most 64",
        );
        refused(|r| r.sae_ids = vec!["sae a".into()], "the SAE ID");
        refused(|r| r.sae_ids = vec![String::new()], "the SAE ID");
        refused(|r| r.sae_ids.swap(0, 1), "not in order");
        refused(|r| r.sae_ids[1] = "sae-a".into(), "listed twice");
        refused(|r| r.key_manager = Some(String::new()), "is empty");
        refused(|r| r.key_manager = Some("kme a".into()), "no space");
        refused(
            |r| r.key_manager = Some("k".repeat(MAX_KEY_MANAGER_BYTES + 1)),
            "bytes long",
        );
        // What may be left out, and the edges that pass.
        let mut bare = plain();
        bare.sae_ids.clear();
        bare.key_manager = None;
        bare.not_after = bare.issued_at;
        bare.keys.truncate(1);
        bare.keys[0].not_after = bare.issued_at;
        bare.name = "x".repeat(MAX_NAME_BYTES);
        bare.check().unwrap();
        let mut second = plain();
        second.serial = 2;
        second.parent = Some([7; 32]);
        second.check().unwrap();
    }

    #[test]
    fn the_message_and_the_identifier_bind_every_field() {
        let base = plain();
        let (message, id) = (base.message(), base.id());
        assert_ne!(message, id, "two domains");
        assert_eq!((plain().message(), plain().id()), (message, id));
        type Change = Box<dyn Fn(&mut InstallRecord)>;
        let changes: Vec<(&str, Change)> = vec![
            ("organization", Box::new(|r| r.organization[0] ^= 1)),
            ("install_id", Box::new(|r| r.install_id[31] ^= 1)),
            ("serial", Box::new(|r| r.serial = 2)),
            ("parent", Box::new(|r| r.parent = Some([0; 32]))),
            ("issued_at", Box::new(|r| r.issued_at -= 1)),
            ("not_after", Box::new(|r| r.not_after += 1)),
            ("name", Box::new(|r| r.name.push('x'))),
            ("a key's role", Box::new(|r| r.keys[0].role = Role::Legacy)),
            (
                "a key's algorithm",
                Box::new(|r| r.keys[0].algorithm = KeyAlg::Falcon512),
            ),
            (
                "a key's fingerprint",
                Box::new(|r| r.keys[1].fingerprint[5] ^= 1),
            ),
            ("a key's end", Box::new(|r| r.keys[1].not_after += 1)),
            ("one key fewer", Box::new(|r| r.keys.truncate(1))),
            ("an SAE ID", Box::new(|r| r.sae_ids[0].push('x'))),
            ("one SAE ID fewer", Box::new(|r| r.sae_ids.truncate(1))),
            ("no SAE ID", Box::new(|r| r.sae_ids.clear())),
            (
                "the key manager",
                Box::new(|r| r.key_manager = Some("kme-site-b".into())),
            ),
            ("no key manager", Box::new(|r| r.key_manager = None)),
        ];
        let mut seen = vec![(message, id)];
        for (what, change) in changes {
            let mut r = plain();
            change(&mut r);
            let pair = (r.message(), r.id());
            assert!(!seen.contains(&pair), "{what} changes nothing");
            assert_ne!(pair.0, message, "{what}");
            assert_ne!(pair.1, id, "{what}");
            seen.push(pair);
        }
        // Text does not move from one field to the next: the parts are
        // counted and cut.
        let mut a = plain();
        a.sae_ids = vec!["ab".into(), "c".into()];
        let mut b = plain();
        b.sae_ids = vec!["a".into(), "bc".into()];
        assert_ne!(a.message(), b.message());
        let mut a = plain();
        a.name = "site".into();
        a.key_manager = Some("akme".into());
        let mut b = plain();
        b.name = "sitea".into();
        b.key_manager = Some("kme".into());
        assert_ne!(a.message(), b.message());
        // An absent parent is not a parent of zeros, and an absent key
        // manager is refused as an empty one, so neither has two forms.
        let mut zero = plain();
        zero.serial = 2;
        zero.parent = Some([0; 32]);
        let mut none = plain();
        none.serial = 2;
        assert_ne!(zero.message(), none.message());
    }

    #[test]
    fn the_organization_signs_a_record_and_anyone_with_its_key_checks_it() {
        let b = Bench::new();
        let record = b.first();
        // The key store's keys, in the record's order, with the SAE IDs
        // sorted.
        assert_eq!(record.install_id, *b.install.install_id());
        assert_eq!(record.keys.len(), 3);
        let roles: Vec<Role> = record.keys.iter().map(|k| k.role).collect();
        assert_eq!(
            roles,
            [
                Role::GatewayHandshake,
                Role::RelayHandshake,
                Role::StatusLogWitness
            ]
        );
        assert_eq!(record.sae_ids, ["sae-a", "sae-b"]);
        for key in &record.keys {
            let stored = b
                .install
                .find(key.role, key.algorithm, &key.fingerprint)
                .unwrap();
            assert_eq!(key.printed_fingerprint(), stored.printed_fingerprint());
        }

        let (signed, signed_at) = sites::during(|| sign(b.org_key(), record.clone()).unwrap());
        assert_eq!(signed_at, vec![SignSite::InstallRecord]);
        assert_eq!(signed.record, record);
        assert_eq!(signed.signature.len(), ORGANIZATION_SIGNATURE_LEN);
        // It carries the organization's public key, and is checked with
        // that key or with its fingerprint alone.
        assert_eq!(signed.organization_public, b.org_public());
        assert_eq!(signed.verify(b.org_public()), Ok(()));
        assert_eq!(signed.verify_pinned(&b.org_key), Ok(()));
        assert_eq!(signed.record.valid_at(NOW), Ok(()));
        assert_eq!(signed.record.valid_at(NOW + YEAR), Ok(()));
        assert_eq!(
            signed.record.valid_at(NOW - 1),
            Err(RecordError::NotYetValid {
                issued_at: NOW,
                now: NOW - 1
            })
        );
        assert_eq!(
            signed.record.valid_at(NOW + YEAR + 1),
            Err(RecordError::Expired {
                not_after: NOW + YEAR,
                now: NOW + YEAR + 1
            })
        );

        // Any field changed after the signature: refused.
        let mut moved = signed.clone();
        moved.record.sae_ids.push("sae-c".into());
        assert_eq!(moved.verify(b.org_public()), Err(RecordError::Signature));
        let mut moved = signed.clone();
        moved.record.keys[0].not_after += 1;
        assert_eq!(moved.verify(b.org_public()), Err(RecordError::Signature));
        let mut moved = signed.clone();
        moved.record.name = "site-b-gateway".into();
        assert_eq!(moved.verify(b.org_public()), Err(RecordError::Signature));
        assert_eq!(moved.verify_pinned(&b.org_key), Err(RecordError::Signature));
        // A signature that is not one: cut short, empty, of another length.
        for signature in [
            Vec::new(),
            signed.signature[..100].to_vec(),
            vec![0x5a; ORGANIZATION_SIGNATURE_LEN],
            vec![0x5a; 17_088],
        ] {
            let bad = SignedRecord {
                record: signed.record.clone(),
                organization_public: signed.organization_public.clone(),
                signature,
            };
            assert_eq!(bad.verify(b.org_public()), Err(RecordError::Signature));
            assert_eq!(bad.verify_pinned(&b.org_key), Err(RecordError::Signature));
        }
        // A record that is signed and not written as a record is: the
        // structure is refused before the signature is looked at.
        let mut odd = signed.clone();
        odd.record.name = "site a".into();
        assert!(matches!(
            odd.verify(b.org_public()),
            Err(RecordError::Malformed(_))
        ));
        // Checked with another organization's key, or with bytes that are
        // no key.
        let other = Bench::new();
        assert_eq!(
            signed.verify(other.org_public()),
            Err(RecordError::WrongOrganization)
        );
        assert_eq!(
            signed.verify(&[0u8; 10]),
            Err(RecordError::WrongOrganization)
        );
        assert_eq!(
            signed.verify_pinned(&other.org_key),
            Err(RecordError::WrongOrganization)
        );

        // The key a record carries counts only as the key it names. With
        // another key put beside the same record: refused as not written as
        // a record is, whichever way it is checked, and before any
        // signature is looked at.
        let not_named = |why: RecordError| {
            assert_eq!(
                why,
                RecordError::Malformed(
                    "the key it carries is not the organization key it names".into()
                )
            );
        };
        for carried in [
            other.org_public().to_vec(),
            Vec::new(),
            b.org_public()[1..].to_vec(),
        ] {
            let mut swapped = signed.clone();
            swapped.organization_public = carried;
            not_named(swapped.verify_pinned(&b.org_key).unwrap_err());
            not_named(swapped.verify(b.org_public()).unwrap_err());
        }
        // Someone else's whole record for the same install, signed with
        // their own key and carrying it: it verifies for whoever pinned
        // THAT key, and is another organization's for whoever pinned this
        // one. The pin decides, not what the record carries.
        let mut theirs = record.clone();
        theirs.organization = other.org_key;
        let forged = sign(other.org_key(), theirs).unwrap();
        assert_eq!(forged.verify_pinned(&other.org_key), Ok(()));
        assert_eq!(
            forged.verify_pinned(&b.org_key),
            Err(RecordError::WrongOrganization)
        );
        assert_eq!(
            forged.verify(b.org_public()),
            Err(RecordError::WrongOrganization)
        );
        // And a record that names this organization while carrying their
        // key and their signature.
        let mut passed_off = forged.clone();
        passed_off.record.organization = b.org_key;
        not_named(passed_off.verify_pinned(&b.org_key).unwrap_err());
    }

    #[test]
    fn only_the_organization_key_the_record_names_signs_it() {
        let b = Bench::new();
        let record = b.first();
        // A key of another role, from the install's own store: an install
        // does not sign its own record.
        for key in b.install.keys() {
            let (answer, signed_at) = sites::during(|| sign(key, record.clone()));
            let why = answer.unwrap_err().to_string();
            assert!(why.contains("does not sign as organization"), "{why}");
            assert_eq!(signed_at, vec![]);
        }
        // Another organization's key: the record names this one.
        let other = Bench::new();
        let (answer, signed_at) = sites::during(|| sign(other.org_key(), record.clone()));
        let why = answer.unwrap_err().to_string();
        assert!(
            why.contains("the record names the organization key"),
            "{why}"
        );
        assert_eq!(signed_at, vec![]);
        // A record that is not written as one is not signed.
        let mut odd = record.clone();
        odd.keys.swap(0, 1);
        let (answer, signed_at) = sites::during(|| sign(b.org_key(), odd));
        let why = format!("{:#}", answer.unwrap_err());
        assert!(why.contains("the record is not signed"), "{why}");
        assert!(why.contains("not in order"), "{why}");
        assert_eq!(signed_at, vec![]);
    }

    #[test]
    fn a_record_is_written_and_read_back_and_what_is_not_one_is_refused() {
        let b = Bench::new();
        let signed = sign(b.org_key(), b.first()).unwrap();
        let text = signed.to_json();
        let back = SignedRecord::from_json(&text).unwrap();
        assert_eq!(back, signed);
        assert_eq!(back.verify(b.org_public()), Ok(()));
        assert_eq!(back.verify_pinned(&b.org_key), Ok(()));

        let v: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(v["kind"], RECORD_KIND);
        assert_eq!(
            v["record"]["organization"],
            b.org_key().printed_fingerprint()
        );
        assert_eq!(v["record"]["install_id"], b.install.printed_install_id());
        assert_eq!(v["record"]["serial"], 1);
        assert!(v["record"]["parent"].is_null());
        assert_eq!(v["record"]["keys"][0]["role"], "gateway-handshake");
        assert!(v["record"]["keys"][0]["key"]
            .as_str()
            .unwrap()
            .starts_with("ml-dsa-87:SHA3-256:"));
        assert_eq!(v["record"]["sae_ids"][1], "sae-b");
        assert_eq!(v["record"]["key_manager"], "kme-site-a");
        assert_eq!(v["organization_key"]["alg"], "slh-dsa-shake-256s");
        let carried = hex(b.org_public());
        assert_eq!(v["organization_key"]["public"], carried.as_str());
        assert_eq!(carried.len(), 128);

        let refused = |from: &str, to: &str, what: &str| {
            assert!(text.contains(from), "{from}");
            let changed = text.replacen(from, to, 1);
            let why = SignedRecord::from_json(&changed).unwrap_err();
            let RecordError::Malformed(why) = why else {
                panic!("{why}");
            };
            assert!(why.contains(what), "expected `{what}` in: {why}");
        };
        refused(RECORD_KIND, "pqtg-install-record-v2", "it says it is");
        refused(
            "\"serial\": 1",
            "\"serial\": 1, \"extra\": 0",
            "unknown field",
        );
        refused("\"serial\": 1", "\"serial\": \"1\"", "invalid type");
        refused("\"serial\": 1", "\"serial\": 2", "names no parent");
        refused(
            "slh-dsa-shake-256s:SHA3-256:",
            "ml-dsa-65:SHA3-256:",
            "the organization's key is a ml-dsa-65 key",
        );
        refused(
            "slh-dsa-shake-256s:SHA3-256:",
            "SHA3-256:",
            "the organization's key",
        );
        refused(
            "\"role\": \"gateway-handshake\"",
            "\"role\": \"gateway\"",
            "unknown key role",
        );
        refused(
            "\"role\": \"gateway-handshake\"",
            "\"role\": \"audit\"",
            "is not a ml-dsa-87 key",
        );
        refused("\"sae-a\"", "\"sae-z\"", "not in order");
        refused(
            &b.install.printed_install_id(),
            &b.install.printed_install_id().to_uppercase(),
            "the install's identifier is not 64 lowercase hex digits",
        );
        refused("\"signature\": \"", "\"signature\": \"*", "not base64");
        // The key it carries: of the organization's algorithm, 64 bytes in
        // lowercase hex, and the key the record names.
        refused(
            "\"alg\": \"slh-dsa-shake-256s\"",
            "\"alg\": \"slh-dsa-shake-128f\"",
            "the key it carries is a \"slh-dsa-shake-128f\" key",
        );
        refused(
            &carried,
            &carried.to_uppercase(),
            "the key it carries is not 64 bytes in lowercase hex",
        );
        refused(
            &carried,
            &carried[2..],
            "the key it carries is not 64 bytes in lowercase hex",
        );
        let other_digit = if carried.starts_with('0') { "1" } else { "0" };
        refused(
            &carried,
            &format!("{other_digit}{}", &carried[1..]),
            "the key it carries is not the organization key it names",
        );
        refused(
            "\"organization_key\"",
            "\"organisation_key\"",
            "unknown field",
        );
        // Read, and still to be verified: a signature of the right form
        // over another record comes back from the reader and fails the
        // check.
        let renamed = text.replacen("site-a-gateway", "site-b-gateway", 1);
        let read = SignedRecord::from_json(&renamed).unwrap();
        assert_eq!(read.verify(b.org_public()), Err(RecordError::Signature));
    }

    /// What an install asks for: its identifier and its keys, written and
    /// read back, and the record the organization makes from it.
    #[test]
    fn an_install_states_its_identifier_and_its_keys_and_the_organization_the_rest() {
        let b = Bench::new();
        let request = InstallRequest::of_store(&b.install, NOW).unwrap();
        assert_eq!(request.install_id, *b.install.install_id());
        assert_eq!(request.keys, InstallRecord::keys_of(&b.install, NOW));
        assert_eq!(request.keys.len(), 3);

        let text = request.to_json();
        assert_eq!(InstallRequest::from_json(&text), Ok(request.clone()));
        let v: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(v["kind"], REQUEST_KIND);
        assert_eq!(v["install_id"], b.install.printed_install_id());
        assert_eq!(v["keys"][0]["role"], "gateway-handshake");
        // Nothing of a record that is the organization's to say.
        let fields: Vec<&String> = v.as_object().unwrap().keys().collect();
        assert_eq!(fields, ["install_id", "keys", "kind"]);

        // The record made from it is the one the store gives directly.
        let made = |request: &InstallRequest| {
            record_for_request(
                request,
                b.org_key,
                "site-a-gateway",
                1,
                None,
                NOW,
                NOW + YEAR,
                vec!["sae-b".into(), "sae-a".into()],
                Some("kme-site-a".into()),
            )
        };
        assert_eq!(made(&request).unwrap(), b.first());
        // A request made earlier whose keys have ended since is not turned
        // into a record, and neither is one that breaks a rule.
        let mut stale = request.clone();
        stale.keys[0].not_after = NOW - 1;
        let why = format!("{:#}", made(&stale).unwrap_err());
        assert!(why.contains("had ended"), "{why}");
        let mut odd = request.clone();
        odd.keys.swap(0, 1);
        let why = format!("{:#}", made(&odd).unwrap_err());
        assert!(why.contains("not in order"), "{why}");

        // What is not a request is refused, with the reason.
        let refused = |from: &str, to: &str, what: &str| {
            assert!(text.contains(from), "{from}");
            let changed = text.replacen(from, to, 1);
            let why = InstallRequest::from_json(&changed).unwrap_err();
            let RecordError::Malformed(why) = why else {
                panic!("{why}");
            };
            assert!(why.contains(what), "expected `{what}` in: {why}");
        };
        refused(REQUEST_KIND, RECORD_KIND, "it says it is");
        refused(
            "\"install_id\"",
            "\"extra\": 0, \"install_id\"",
            "unknown field",
        );
        refused(
            &b.install.printed_install_id(),
            &b.install.printed_install_id().to_uppercase(),
            "the install's identifier is not 64 lowercase hex digits",
        );
        refused(
            "\"role\": \"gateway-handshake\"",
            "\"role\": \"organization\"",
            "the request lists an organization key",
        );
        refused(
            "\"role\": \"gateway-handshake\"",
            "\"role\": \"audit\"",
            "is not a ml-dsa-87 key",
        );
        refused(
            "\"role\": \"gateway-handshake\"",
            "\"role\": \"status-log-writer\"",
            "not in order",
        );
        // A signed record is not a request, and a request is not a record.
        let signed = sign(b.org_key(), b.first()).unwrap().to_json();
        assert!(InstallRequest::from_json(&signed).is_err());
        assert!(SignedRecord::from_json(&text).is_err());
        // No key, and too many.
        let none = InstallRequest {
            install_id: [1; 32],
            keys: Vec::new(),
        };
        let why = none.check().unwrap_err().to_string();
        assert!(why.contains("the request lists no key"), "{why}");
        assert!(InstallRequest::from_json(&none.to_json()).is_err());
        let many = InstallRequest {
            install_id: [1; 32],
            keys: (0..=MAX_KEYS as u8)
                .map(|i| RecordKey {
                    role: Role::GatewayHandshake,
                    algorithm: KeyAlg::MlDsa65,
                    fingerprint: [i; 32],
                    not_after: NOW + YEAR,
                })
                .collect(),
        };
        let why = many.check().unwrap_err().to_string();
        assert!(
            why.contains("the request lists 17 keys (at most 16)"),
            "{why}"
        );
        // The organization's own store has nothing to ask for.
        let why = InstallRequest::of_store(&b.org, NOW)
            .unwrap_err()
            .to_string();
        assert!(why.contains("holds no key that a record can list"), "{why}");
    }

    #[test]
    fn the_next_record_follows_the_one_before_and_nothing_else_does() {
        let b = Bench::new();
        let first = b.first();
        let next = |change: &dyn Fn(&mut InstallRecord)| {
            let mut r = first.clone();
            r.serial = 2;
            r.parent = Some(first.id());
            r.issued_at = NOW + 1_000;
            r.sae_ids.push("sae-c".into());
            change(&mut r);
            r
        };
        let second = next(&|_| {});
        second.check().unwrap();
        assert_eq!(second.follows(&first), Ok(()));
        // Signed like any record, and its identifier is another.
        let signed = sign(b.org_key(), second.clone()).unwrap();
        assert_eq!(signed.verify(b.org_public()), Ok(()));
        assert_ne!(second.id(), first.id());

        let no = |r: InstallRecord, what: &str| {
            let Err(RecordError::DoesNotFollow(why)) = r.follows(&first) else {
                panic!("it follows: {what}");
            };
            assert!(why.contains(what), "expected `{what}` in: {why}");
        };
        no(next(&|r| r.install_id[0] ^= 1), "another install");
        no(
            next(&|r| r.organization[0] ^= 1),
            "another organization key",
        );
        no(next(&|r| r.serial = 3), "its serial is 3, after 1");
        no(next(&|r| r.parent = Some([7; 32])), "its parent is not");
        no(
            next(&|r| r.issued_at = NOW - 1),
            "before the record it follows",
        );
        // The first record follows nothing, itself included, and a record
        // does not follow the one after it.
        no(first.clone(), "its serial is 1, after 1");
        assert!(first.follows(&second).is_err());
        // A third follows the second and not the first.
        let mut third = second.clone();
        third.serial = 3;
        third.parent = Some(second.id());
        assert_eq!(third.follows(&second), Ok(()));
        assert!(third.follows(&first).is_err());
        // The largest serial has no next one.
        let mut last = first.clone();
        last.serial = u64::MAX;
        last.parent = Some([1; 32]);
        let mut after = last.clone();
        after.serial = 0;
        after.parent = Some(last.id());
        assert!(after.follows(&last).is_err());
    }

    #[test]
    fn a_record_lists_the_keys_that_have_not_ended_and_no_organization_key() {
        let b = Bench::new();
        // The organization's own store: its organization key is not an
        // install's key, so that store has nothing to list.
        assert!(InstallRecord::keys_of(&b.org, NOW).is_empty());
        let why = record_of_store(
            &b.org,
            b.org_key,
            "org",
            1,
            None,
            NOW,
            NOW + YEAR,
            Vec::new(),
            None,
        )
        .unwrap_err()
        .to_string();
        assert!(why.contains("holds no key that a record can list"), "{why}");
        // A key that has ended is left out; one that ends this very second
        // is still listed.
        assert_eq!(InstallRecord::keys_of(&b.install, NOW + YEAR).len(), 3);
        assert_eq!(InstallRecord::keys_of(&b.install, NOW + YEAR + 1).len(), 0);
        // What the caller gives wrong is refused by the record's own rules.
        let why = record_of_store(
            &b.install,
            b.org_key,
            "site a",
            1,
            None,
            NOW,
            NOW + YEAR,
            Vec::new(),
            None,
        )
        .unwrap_err()
        .to_string();
        assert!(why.contains("an install's name holds"), "{why}");
    }

    #[test]
    fn only_the_organization_takes_a_record_back_and_anyone_checks_that_it_did() {
        let b = Bench::new();
        let record = b.first();
        let statement = Revocation::of(&record, NOW + 60, "key lost at site A");
        assert_eq!(statement.organization, b.org_key);
        assert_eq!(statement.record_id, record.id());

        let (signed, signed_at) = sites::during(|| revoke(b.org_key(), statement.clone()).unwrap());
        assert_eq!(signed_at, vec![SignSite::RecordRevocation]);
        assert_eq!(signed.revocation, statement);
        assert_eq!(signed.signature.len(), ORGANIZATION_SIGNATURE_LEN);
        assert_eq!(signed.organization_public, b.org_public());
        assert_eq!(signed.verify(), Ok(()));
        assert_eq!(signed.verify_pinned(&b.org_key), Ok(()));
        assert!(signed.revokes(&record));
        // Pinned to another organization: not that one's statement.
        assert_eq!(
            signed.verify_pinned(&[7; 32]),
            Err(RevocationError::WrongOrganization)
        );
        // A statement about one record says nothing of another.
        let mut next = record.clone();
        next.name = "site-b-gateway".into();
        assert!(!signed.revokes(&next));

        // What is signed is not what a record's signature is over: the
        // signature of a record does not take the record back.
        assert_ne!(statement.message(), record.message());
        let over_the_record = sign(b.org_key(), record.clone()).unwrap();
        let mut reused = signed.clone();
        reused.signature = over_the_record.signature;
        assert_eq!(reused.verify(), Err(RevocationError::Signature));

        // Any field changed after the signature: refused.
        let mut moved = signed.clone();
        moved.revocation.revoked_at += 1;
        assert_eq!(moved.verify(), Err(RevocationError::Signature));
        let mut moved = signed.clone();
        moved.revocation.reason.push('!');
        assert_eq!(moved.verify(), Err(RevocationError::Signature));
        let mut moved = signed.clone();
        moved.revocation.record_id[0] ^= 1;
        assert_eq!(moved.verify(), Err(RevocationError::Signature));
        // Another organization named, with the first one's key beside it.
        let mut moved = signed.clone();
        moved.revocation.organization[0] ^= 1;
        assert!(matches!(moved.verify(), Err(RevocationError::Malformed(_))));
        // A signature that is not one.
        for signature in [
            Vec::new(),
            signed.signature[..100].to_vec(),
            vec![0x5a; ORGANIZATION_SIGNATURE_LEN],
        ] {
            let mut bad = signed.clone();
            bad.signature = signature;
            assert_eq!(bad.verify(), Err(RevocationError::Signature));
        }

        // Refused, with no signature made: a key of another role, a
        // statement that names another organization, a reason that breaks
        // its rule.
        let refused = |key: &StoredKey, statement: Revocation, what: &str| {
            let (result, signed_at) = sites::during(|| revoke(key, statement));
            assert_eq!(signed_at, Vec::<SignSite>::new(), "{what}");
            let why = format!("{:#}", result.unwrap_err());
            assert!(why.contains(what), "expected `{what}` in: {why}");
        };
        refused(
            &b.install.keys()[0],
            statement.clone(),
            "does not sign as organization",
        );
        let mut another = statement.clone();
        another.organization = [7; 32];
        refused(
            b.org_key(),
            another,
            "only the organization that signed a record takes it back",
        );
        let mut wordy = statement.clone();
        wordy.reason = "x".repeat(MAX_REASON_BYTES + 1);
        refused(b.org_key(), wordy, "at most 256");
        let mut lines = statement.clone();
        lines.reason = "two\nlines".into();
        refused(b.org_key(), lines, "printable ASCII and spaces");
        let mut accent = statement.clone();
        accent.reason = "clé perdue".into();
        refused(b.org_key(), accent, "printable ASCII and spaces");
        // No reason is a reason, and so is the longest.
        let mut silent = statement.clone();
        silent.reason = String::new();
        silent.check().unwrap();
        let mut longest = statement;
        longest.reason = "x".repeat(MAX_REASON_BYTES);
        longest.check().unwrap();
    }

    #[test]
    fn the_layout_of_a_revocation_is_the_one_the_docs_give() {
        let statement = Revocation {
            organization: [9; 32],
            record_id: [4; 32],
            revoked_at: 0x0102_0304_0506_0708,
            reason: "why".into(),
        };
        let parts = statement.parts();
        assert_eq!(parts.len(), 5);
        assert_eq!(parts[0], [0, 1]);
        assert_eq!(parts[1][..2], [0x02, 0x04]);
        assert_eq!(parts[1][2..], [9; 32]);
        assert_eq!(parts[2], [4; 32]);
        assert_eq!(parts[3], [1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!(parts[4], b"why");
        let parts: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        assert_eq!(
            statement.message(),
            kdf::hash(&INSTALL_V1_REVOCATION, &parts)
        );
        // Each field is in the message.
        let base = statement.message();
        let mut other = statement.clone();
        other.organization[31] ^= 1;
        assert_ne!(other.message(), base);
        let mut other = statement.clone();
        other.record_id[31] ^= 1;
        assert_ne!(other.message(), base);
        let mut other = statement.clone();
        other.revoked_at ^= 1;
        assert_ne!(other.message(), base);
        let mut other = statement.clone();
        other.reason = "whY".into();
        assert_ne!(other.message(), base);
    }
}
