//! Key store, version 2: one key per file, and each key says what it is.
//!
//! Today an identity is one file with a Falcon-512 key and an
//! SLH-DSA-SHAKE-128f key, and the gateway, the relay and the audit log all
//! use it (`crypto::PqKeyExchange`, file format version 1). The key store
//! gives every use a key of its own. A key records its algorithm, its role,
//! when it was made and when it stops being valid, so that an ML-DSA-65
//! identity can sit next to a Falcon one, the relay can have its own key,
//! and the audit log can sign with a key of category 5.
//!
//! **This file is the record, its bytes, the file on disk, the fingerprint,
//! and the folder of keys.** The command line makes, brings in and lists
//! keys with it (`src/keycli.rs`), and the gateway signs its audit log with
//! the folder's audit key (`src/audit.rs`). The handshake of wire 4.0 signs
//! with its keys: a gateway with its `gateway-handshake` keys
//! (`ProxyServer::handshake_v4`), a client with its `gateway-client` key
//! (`src/client4.rs`). Wire 2.1 and 3.2 still sign with the identity file,
//! and the relay does not open the store. The parts to come are phase 3 of
//! the work plan.
//!
//! The rules of the format:
//!
//! 1. **One key, one file.** A file holds one record and nothing after it.
//! 2. **Nothing is guessed.** The algorithm and the role are identifiers
//!    with fixed values. An unknown one is refused, and so is a role with an
//!    algorithm it does not take.
//! 3. **Lengths are exact.** Each algorithm has one length for its secret
//!    key and one for its public key. A record with any other length is
//!    refused, before anything is done with the bytes. So the length of a
//!    whole file is known from its algorithm, and reading one never adds a
//!    length taken from the file to anything.
//! 4. **Version 1 files are not version 2 files.** Both start with `PQTG`;
//!    the next byte tells them apart, and each reader refuses the other's.
//!
//! And of the file on disk:
//!
//! 5. **A key file is its owner's alone.** It is made with mode 0600 before
//!    a byte is written, and one that group or others can read is refused.
//! 6. **A key file is never replaced.** Writing one where a file exists is
//!    refused: a new key gets a new file.
//! 7. **A key is tried when it is loaded.** It signs a fixed message and the
//!    signature is checked under the public key of the same file, so a file
//!    whose two keys do not belong together is refused at the start, not at
//!    the first handshake.
//!
//! And of what a peer pins:
//!
//! 8. **A fingerprint is of one key of one algorithm.** The algorithm's
//!    identifier is inside the hash and its name is in front of the printed
//!    form (`ml-dsa-65:SHA3-256:...`), so a fingerprint of this version is
//!    never taken for one of today's (`SHA3-256:...`), which covers the two
//!    keys of an identity together.
//!
//! And of the folder the key files are in ([`KeyStore`]):
//!
//! 9. **The folder is its owner's alone** (mode 0700), like each file in it.
//! 10. **It holds key files, its own identifier, and nothing else.** Every
//!     entry but `install.id` (rule 13) is a regular file whose name ends in
//!     `.key`, and every one of them loads. A link, a folder, a note or a
//!     backup copy stops the start: a secret that lies around is found, not
//!     skipped.
//! 11. **No key is there twice in one role.**
//! 12. **One key of a role and an algorithm signs.** Of those that have not
//!     ended, it is the one made first ([`KeyStore::signer`]). The next one
//!     takes over when it ends or when its file is removed, which gives the
//!     overlap a rotation needs: the next key is in the folder, and pinned
//!     by the peers, before the current one stops. A policy may later name
//!     a key by its fingerprint instead; none is built yet.
//! 13. **The folder says which install it is.** Making the folder draws 32
//!     random bytes and writes them once, as 64 hexadecimal characters, in
//!     `install.id`. They are not a secret and not a key: they name this
//!     install, stay the same when its keys change, and differ on a copy
//!     made by installing again. A folder without the file, or with one
//!     that is not exactly that, does not open. (A disk image copied whole
//!     carries the same identifier: that is what lets a console see two
//!     installs that claim to be one.)

use crate::kdf;
use crate::provider::{self, KeyHandle};
use crate::signing::{self, SignSite};
use anyhow::{anyhow, bail, Context, Result};
use paraxiom_pqc::sign::SignAlgorithm;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use zeroize::Zeroizing;

/// The four bytes every PQTG key file starts with, in both versions.
pub const MAGIC: &[u8; 4] = b"PQTG";
/// The version byte of this format. Version 1 is the identity file of
/// `crypto::PqKeyExchange`.
pub const FORMAT_VERSION: u8 = 2;

/// Bytes before the secret key: magic (4), version (1), algorithm (2),
/// role (1), made at (8), valid until (8), length of the secret key (4).
const HEADER_LEN: usize = 4 + 1 + 2 + 1 + 8 + 8 + 4;
/// Bytes between the secret key and the public key: the length of the
/// public key.
const PUBLIC_LEN_FIELD: usize = 4;

/// The message a key signs when its file is loaded ([`load`]).
const LOAD_CHECK_MESSAGE: &[u8] = b"pqtg key store: a key signs this when it is loaded";

/// The first byte of an encoded Falcon-512 secret key, and of a public key.
const FALCON_512_SECRET_HEADER: u8 = 0x59;
const FALCON_512_PUBLIC_HEADER: u8 = 0x09;

/// The algorithms a stored key can be for.
///
/// The three a handshake can offer have the identifiers of `src/suite.rs`.
/// The two hash-based ones sign what must last (the audit log, the record of
/// an install) and are never in a handshake.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KeyAlg {
    /// ML-DSA-87 (FIPS 204), category 5. The standard handshake signature,
    /// by default since 15 November 2026.
    MlDsa87,
    /// ML-DSA-65 (FIPS 204), category 3. The lighter standard handshake
    /// signature.
    MlDsa65,
    /// Falcon-512, round 3 form, category 1. The compact handshake signature.
    Falcon512,
    /// SLH-DSA-SHAKE-128f (FIPS 205), category 1. The second key of a
    /// version 1 identity, which signs the audit log's checkpoints today.
    SlhDsaShake128f,
    /// SLH-DSA-SHAKE-256s (FIPS 205), category 5. The audit key.
    SlhDsaShake256s,
    /// SLH-DSA-SHAKE-256f (FIPS 205), category 5: the fast form, with the
    /// larger signature. A handshake key of the hash profile, and nothing
    /// else.
    SlhDsaShake256f,
}

impl KeyAlg {
    /// Every algorithm, in the order of their identifiers.
    pub const ALL: [KeyAlg; 6] = [
        KeyAlg::SlhDsaShake128f,
        KeyAlg::SlhDsaShake256s,
        KeyAlg::Falcon512,
        KeyAlg::SlhDsaShake256f,
        KeyAlg::MlDsa65,
        KeyAlg::MlDsa87,
    ];

    /// The identifier written in a key file, most significant byte first.
    pub const fn id(self) -> u16 {
        match self {
            KeyAlg::SlhDsaShake128f => 0x0203,
            KeyAlg::SlhDsaShake256s => 0x0204,
            KeyAlg::Falcon512 => 0x0205,
            KeyAlg::SlhDsaShake256f => 0x0206,
            KeyAlg::MlDsa65 => 0x0211,
            KeyAlg::MlDsa87 => 0x0212,
        }
    }

    /// The algorithm with this identifier.
    pub fn from_id(id: u16) -> Result<KeyAlg> {
        match id {
            0x0203 => Ok(KeyAlg::SlhDsaShake128f),
            0x0204 => Ok(KeyAlg::SlhDsaShake256s),
            0x0205 => Ok(KeyAlg::Falcon512),
            0x0206 => Ok(KeyAlg::SlhDsaShake256f),
            0x0211 => Ok(KeyAlg::MlDsa65),
            0x0212 => Ok(KeyAlg::MlDsa87),
            other => Err(anyhow!("unknown key algorithm 0x{other:04x}")),
        }
    }

    /// The name printed with a key and with its fingerprint.
    pub const fn name(self) -> &'static str {
        match self {
            KeyAlg::MlDsa87 => "ml-dsa-87",
            KeyAlg::MlDsa65 => "ml-dsa-65",
            KeyAlg::Falcon512 => "falcon-512",
            KeyAlg::SlhDsaShake128f => "slh-dsa-shake-128f",
            KeyAlg::SlhDsaShake256s => "slh-dsa-shake-256s",
            KeyAlg::SlhDsaShake256f => "slh-dsa-shake-256f",
        }
    }

    /// The algorithm with this name, written as [`KeyAlg::name`] writes it.
    pub fn from_name(name: &str) -> Result<KeyAlg> {
        KeyAlg::ALL
            .into_iter()
            .find(|algorithm| algorithm.name() == name)
            .ok_or_else(|| anyhow!("unknown key algorithm {name:?}"))
    }

    /// The library's name for it.
    pub const fn sign_algorithm(self) -> SignAlgorithm {
        match self {
            KeyAlg::MlDsa87 => SignAlgorithm::MlDsa87,
            KeyAlg::MlDsa65 => SignAlgorithm::MlDsa65,
            KeyAlg::Falcon512 => SignAlgorithm::Falcon512,
            KeyAlg::SlhDsaShake128f => SignAlgorithm::SlhDsaShake128f,
            KeyAlg::SlhDsaShake256s => SignAlgorithm::SlhDsaShake256s,
            KeyAlg::SlhDsaShake256f => SignAlgorithm::SlhDsaShake256f,
        }
    }

    /// Length of a public key, in bytes.
    pub const fn public_len(self) -> usize {
        match self {
            KeyAlg::MlDsa87 => 2592,
            KeyAlg::MlDsa65 => 1952,
            KeyAlg::Falcon512 => 897,
            KeyAlg::SlhDsaShake128f => 32,
            KeyAlg::SlhDsaShake256s | KeyAlg::SlhDsaShake256f => 64,
        }
    }

    /// Length of a secret key as the library holds it, in bytes. For ML-DSA
    /// that is the 32-byte seed the key is made from, not the expanded key.
    pub const fn secret_len(self) -> usize {
        match self {
            KeyAlg::MlDsa87 | KeyAlg::MlDsa65 => 32,
            KeyAlg::Falcon512 => 1281,
            KeyAlg::SlhDsaShake128f => 64,
            KeyAlg::SlhDsaShake256s | KeyAlg::SlhDsaShake256f => 128,
        }
    }

    /// Length of a key file for this algorithm: every file of one algorithm
    /// has the same.
    pub const fn file_len(self) -> usize {
        HEADER_LEN + self.secret_len() + PUBLIC_LEN_FIELD + self.public_len()
    }
}

/// What a key is for. A key has one role and is never used for another.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    /// It signs the gateway's handshake transcripts of the next wire
    /// version.
    GatewayHandshake,
    /// The same for the relay, which never shares a key with the gateway.
    RelayHandshake,
    /// It signs what must last: the audit log's checkpoints.
    Audit,
    /// One of the two keys of a version 1 identity, kept as they are so
    /// that every pin made on them still matches. It serves the wire
    /// versions of today until they are off.
    Legacy,
    /// It signs the heads of a status log this install writes
    /// (`statuslog::head::sign_head`).
    StatusLogWriter,
    /// It cosigns the heads of a status log this install witnesses
    /// (`statuslog::head::cosign`). Never the writer's key: a writer that
    /// witnessed its own log would cosign its own heads.
    StatusLogWitness,
    /// The organization's key: it signs the record of each install
    /// (`install_record::sign`). It does not belong on an install: it is
    /// kept offline, or in a hardware module, in a key store of its own.
    Organization,
    /// A client's key for wire 4.0: it signs the client's hello to a
    /// gateway (`handshake4::ClientHandshake`). On a client's install, never
    /// the key a gateway or a relay answers with.
    GatewayClient,
}

impl Role {
    /// Every role, in the order of their identifiers.
    pub const ALL: [Role; 8] = [
        Role::GatewayHandshake,
        Role::RelayHandshake,
        Role::Audit,
        Role::Legacy,
        Role::StatusLogWriter,
        Role::StatusLogWitness,
        Role::Organization,
        Role::GatewayClient,
    ];

    /// The identifier written in a key file. Zero is not a role.
    pub const fn id(self) -> u8 {
        match self {
            Role::GatewayHandshake => 1,
            Role::RelayHandshake => 2,
            Role::Audit => 3,
            Role::Legacy => 4,
            Role::StatusLogWriter => 5,
            Role::StatusLogWitness => 6,
            Role::Organization => 7,
            Role::GatewayClient => 8,
        }
    }

    /// The role with this identifier.
    pub fn from_id(id: u8) -> Result<Role> {
        match id {
            1 => Ok(Role::GatewayHandshake),
            2 => Ok(Role::RelayHandshake),
            3 => Ok(Role::Audit),
            4 => Ok(Role::Legacy),
            5 => Ok(Role::StatusLogWriter),
            6 => Ok(Role::StatusLogWitness),
            7 => Ok(Role::Organization),
            8 => Ok(Role::GatewayClient),
            other => Err(anyhow!("unknown key role {other}")),
        }
    }

    /// The name used on the command line and in what is printed.
    pub const fn name(self) -> &'static str {
        match self {
            Role::GatewayHandshake => "gateway-handshake",
            Role::RelayHandshake => "relay-handshake",
            Role::Audit => "audit",
            Role::Legacy => "legacy",
            Role::StatusLogWriter => "status-log-writer",
            Role::StatusLogWitness => "status-log-witness",
            Role::Organization => "organization",
            Role::GatewayClient => "gateway-client",
        }
    }

    /// The role with this name, written as [`Role::name`] writes it.
    pub fn from_name(name: &str) -> Result<Role> {
        Role::ALL
            .into_iter()
            .find(|role| role.name() == name)
            .ok_or_else(|| anyhow!("unknown key role {name:?}"))
    }

    /// Whether a key of this role may be of this algorithm.
    ///
    /// - A handshake key, a gateway's or a client's, is of an algorithm a
    ///   suite of wire 4.0 signs with: ML-DSA, Falcon-512, or SLH-DSA (the
    ///   hash profile). A relay's key is one of the first three: `relay-7`
    ///   has no hash profile.
    /// - An audit key is SLH-DSA-SHAKE-256s, category 5: it signs what must
    ///   last. The SLH-DSA-SHAKE-128f key a version 1 identity brings with
    ///   it is a legacy key and is never the audit key: a key has one role,
    ///   and that one is part of every pin made on the identity.
    /// - A legacy key is one of the two of a version 1 identity.
    /// - A status log key, the writer's or a witness's, is ML-DSA-87, the
    ///   one algorithm a head is signed with (`statuslog::head`).
    /// - The organization's key is SLH-DSA-SHAKE-256s, category 5, like the
    ///   audit key: a record it signs is meant to last.
    pub const fn takes(self, algorithm: KeyAlg) -> bool {
        match self {
            Role::GatewayHandshake | Role::RelayHandshake | Role::GatewayClient => {
                matches!(
                    algorithm,
                    KeyAlg::MlDsa87 | KeyAlg::MlDsa65 | KeyAlg::Falcon512
                ) || (!matches!(self, Role::RelayHandshake)
                    && matches!(
                        algorithm,
                        KeyAlg::SlhDsaShake256s | KeyAlg::SlhDsaShake256f | KeyAlg::SlhDsaShake128f
                    ))
            }
            Role::Audit => matches!(algorithm, KeyAlg::SlhDsaShake256s),
            Role::Legacy => matches!(algorithm, KeyAlg::Falcon512 | KeyAlg::SlhDsaShake128f),
            Role::StatusLogWriter | Role::StatusLogWitness => {
                matches!(algorithm, KeyAlg::MlDsa87)
            }
            Role::Organization => matches!(algorithm, KeyAlg::SlhDsaShake256s),
        }
    }
}

/// Check the form of a public key of `algorithm`: its exact length, and for
/// Falcon-512 its header byte. It does not show that the bytes are a key
/// some secret key belongs to; a signature that verifies shows that.
///
/// Used for a key file's public key and for a public key listed in
/// `authorized_keys` (`src/policy.rs`).
pub fn check_public_key(algorithm: KeyAlg, public: &[u8]) -> Result<()> {
    if public.len() != algorithm.public_len() {
        bail!(
            "a {} public key is {} bytes, not {}",
            algorithm.name(),
            algorithm.public_len(),
            public.len()
        );
    }
    if algorithm == KeyAlg::Falcon512 && public[0] != FALCON_512_PUBLIC_HEADER {
        bail!("a falcon-512 public key does not start with its header byte");
    }
    Ok(())
}

/// One stored key: what it is, and its bytes.
///
/// The secret key is wiped when the record is dropped. `Debug` shows the
/// lengths, never the bytes.
pub struct KeyRecord {
    pub algorithm: KeyAlg,
    pub role: Role,
    /// When the key was made, in seconds since 1970-01-01 00:00:00 UTC.
    pub created: u64,
    /// The last second it is valid, on the same scale. Not before `created`.
    pub not_after: u64,
    pub secret: Zeroizing<Vec<u8>>,
    pub public: Vec<u8>,
}

impl std::fmt::Debug for KeyRecord {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KeyRecord")
            .field("algorithm", &self.algorithm)
            .field("role", &self.role)
            .field("created", &self.created)
            .field("not_after", &self.not_after)
            .field("secret_len", &self.secret.len())
            .field("public_len", &self.public.len())
            .finish()
    }
}

impl KeyRecord {
    /// Check a record against the rules of the format: the role takes the
    /// algorithm, the validity does not end before it starts, and the two
    /// keys have the algorithm's lengths (and, for Falcon-512, its first
    /// bytes). Called before a record is written and after one is read.
    pub fn check(&self) -> Result<()> {
        let alg = self.algorithm;
        if !self.role.takes(alg) {
            bail!("a {} key cannot be a {} key", self.role.name(), alg.name());
        }
        if self.not_after < self.created {
            bail!("the key's validity ends before the key was made");
        }
        if self.secret.len() != alg.secret_len() {
            bail!(
                "a {} secret key is {} bytes, not {}",
                alg.name(),
                alg.secret_len(),
                self.secret.len()
            );
        }
        check_public_key(alg, &self.public)?;
        if alg == KeyAlg::Falcon512 && self.secret[0] != FALCON_512_SECRET_HEADER {
            bail!("a falcon-512 secret key does not start with its header byte");
        }
        Ok(())
    }

    /// The bytes of the key file for this record.
    ///
    /// ```text
    /// "PQTG" | 2 | algorithm (2) | role (1) | made at (8) | valid until (8)
    ///        | length (4) | secret key | length (4) | public key
    /// ```
    ///
    /// Numbers have their most significant byte first. The buffer is wiped
    /// when dropped, since it holds the secret key.
    pub fn encode(&self) -> Result<Zeroizing<Vec<u8>>> {
        self.check()?;
        let alg = self.algorithm;
        let mut out = Zeroizing::new(Vec::with_capacity(alg.file_len()));
        out.extend_from_slice(MAGIC);
        out.push(FORMAT_VERSION);
        out.extend_from_slice(&alg.id().to_be_bytes());
        out.push(self.role.id());
        out.extend_from_slice(&self.created.to_be_bytes());
        out.extend_from_slice(&self.not_after.to_be_bytes());
        // The lengths fit: `check` held them to the algorithm's, which are
        // small constants.
        out.extend_from_slice(&(alg.secret_len() as u32).to_be_bytes());
        out.extend_from_slice(&self.secret);
        out.extend_from_slice(&(alg.public_len() as u32).to_be_bytes());
        out.extend_from_slice(&self.public);
        debug_assert_eq!(out.len(), alg.file_len());
        Ok(out)
    }

    /// Read the bytes of a key file. Every rule of the format is checked,
    /// and the first one broken is the error.
    ///
    /// The algorithm is read from a fixed place; it gives the length the
    /// whole file must have, and the two length fields must say what the
    /// algorithm says. No length read from the file is added to anything.
    pub fn decode(bytes: &[u8]) -> Result<KeyRecord> {
        // Enough for the magic and the version: tell the two formats apart
        // before anything else.
        if bytes.len() < MAGIC.len() + 1 {
            bail!("too short to be a PQTG key file");
        }
        if &bytes[..MAGIC.len()] != MAGIC {
            bail!("not a PQTG key file");
        }
        match bytes[MAGIC.len()] {
            FORMAT_VERSION => {}
            1 => bail!(
                "this is a version 1 identity file, not a version 2 key file; \
                 it has to be migrated first"
            ),
            other => bail!("unknown key file version {other}"),
        }
        if bytes.len() < HEADER_LEN {
            bail!("the key file stops inside its header");
        }
        let algorithm = KeyAlg::from_id(u16::from_be_bytes([bytes[5], bytes[6]]))?;
        let role = Role::from_id(bytes[7])?;
        if bytes.len() != algorithm.file_len() {
            bail!(
                "a {} key file is {} bytes, not {}",
                algorithm.name(),
                algorithm.file_len(),
                bytes.len()
            );
        }
        let created = u64::from_be_bytes(field(bytes, 8));
        let not_after = u64::from_be_bytes(field(bytes, 16));

        let secret_len = u32::from_be_bytes(field(bytes, 24));
        if u64::from(secret_len) != algorithm.secret_len() as u64 {
            bail!(
                "the key file says its secret key is {secret_len} bytes; a {} one is {}",
                algorithm.name(),
                algorithm.secret_len()
            );
        }
        let secret_end = HEADER_LEN + algorithm.secret_len();
        let secret = Zeroizing::new(bytes[HEADER_LEN..secret_end].to_vec());

        let public_len = u32::from_be_bytes(field(bytes, secret_end));
        if u64::from(public_len) != algorithm.public_len() as u64 {
            bail!(
                "the key file says its public key is {public_len} bytes; a {} one is {}",
                algorithm.name(),
                algorithm.public_len()
            );
        }
        let public = bytes[secret_end + PUBLIC_LEN_FIELD..].to_vec();

        let record = KeyRecord {
            algorithm,
            role,
            created,
            not_after,
            secret,
            public,
        };
        record.check()?;
        Ok(record)
    }
}

impl KeyRecord {
    /// Write this record as a new key file at `path`.
    ///
    /// The file is created with mode 0600, and only then written, so its
    /// bytes are never readable by anyone else. A file already at `path` is
    /// not replaced: the call fails and that file is left as it is. If the
    /// write fails part way, what was written is removed.
    ///
    /// A crash in the middle can leave a file that is too short. It is not
    /// a key file ([`KeyRecord::decode`] refuses its length), and the key in
    /// it was never used: make a new key in a new file.
    pub fn write_new(&self, path: &Path) -> Result<()> {
        let bytes = self.encode()?;
        let mut options = std::fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let mut file = options
            .open(path)
            .with_context(|| format!("creating the key file {}", path.display()))?;
        let written = file.write_all(&bytes).and_then(|()| file.sync_all());
        drop(file);
        if let Err(e) = written {
            // Not a key file as it stands, and this call made it: remove it.
            let _ = std::fs::remove_file(path);
            return Err(anyhow!(e).context(format!("writing the key file {}", path.display())));
        }
        // The new name is in the folder for good only once the folder is
        // synced too.
        #[cfg(unix)]
        {
            let folder = match path.parent() {
                Some(p) if !p.as_os_str().is_empty() => p,
                _ => Path::new("."),
            };
            std::fs::File::open(folder)
                .and_then(|f| f.sync_all())
                .with_context(|| format!("syncing the folder of {}", path.display()))?;
        }
        Ok(())
    }

    /// Read the key file at `path`.
    ///
    /// Refused before a byte is read: anything that is not a regular file,
    /// a file that group or others have any permission on, and a file
    /// longer than a key file can be. Then every rule of the format
    /// ([`KeyRecord::decode`]). The permissions are read from the open
    /// file, not from its name, so the file checked is the file read.
    pub fn read(path: &Path) -> Result<KeyRecord> {
        let file = std::fs::File::open(path)
            .with_context(|| format!("opening the key file {}", path.display()))?;
        let meta = file
            .metadata()
            .with_context(|| format!("looking at the key file {}", path.display()))?;
        if !meta.is_file() {
            bail!("{} is not a regular file", path.display());
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = meta.permissions().mode() & 0o777;
            if mode & 0o077 != 0 {
                bail!(
                    "the key file {} can be reached by group or others (mode {mode:#o}); \
                     a key file is its owner's alone (0600)",
                    path.display()
                );
            }
        }
        if meta.len() > MAX_FILE_LEN as u64 {
            bail!(
                "{} is {} bytes, more than any key file",
                path.display(),
                meta.len()
            );
        }
        // One byte more than the longest key file, at most: a file that
        // grew after the check above is still refused, by its length.
        let mut bytes = Zeroizing::new(Vec::with_capacity(MAX_FILE_LEN + 1));
        file.take(MAX_FILE_LEN as u64 + 1)
            .read_to_end(&mut bytes)
            .with_context(|| format!("reading the key file {}", path.display()))?;
        KeyRecord::decode(&bytes).with_context(|| format!("the key file {}", path.display()))
    }
}

/// The name of the hash in a printed fingerprint.
const FINGERPRINT_HASH: &str = "SHA3-256";

/// The fingerprint of a public key, version 2: what a peer pins.
///
/// ```text
/// SHA3-256(D ‖ be32(2) ‖ id ‖ be32(len) ‖ public key)
/// ```
///
/// with `D` the domain `identity/v2/fingerprint` and `id` the algorithm's
/// identifier on two bytes, most significant first (`kdf::hash`, which puts
/// its length in front of every part). The public key must have the
/// algorithm's length.
pub fn fingerprint(algorithm: KeyAlg, public: &[u8]) -> Result<[u8; 32]> {
    if public.len() != algorithm.public_len() {
        bail!(
            "a {} public key is {} bytes, not {}",
            algorithm.name(),
            algorithm.public_len(),
            public.len()
        );
    }
    Ok(kdf::hash(
        &kdf::IDENTITY_V2_FINGERPRINT,
        &[&algorithm.id().to_be_bytes(), public],
    ))
}

/// A fingerprint as it is printed and written in a configuration:
/// `<algorithm>:SHA3-256:<base64>`, the base64 in the standard alphabet and
/// without padding, 43 characters for the 32 bytes.
pub fn format_fingerprint(algorithm: KeyAlg, fingerprint: &[u8; 32]) -> String {
    use base64::engine::general_purpose::STANDARD_NO_PAD;
    use base64::Engine as _;
    format!(
        "{}:{FINGERPRINT_HASH}:{}",
        algorithm.name(),
        STANDARD_NO_PAD.encode(fingerprint)
    )
}

/// Read a printed fingerprint back. Only the exact form
/// [`format_fingerprint`] writes is taken: a known algorithm name, the hash
/// name, and 32 bytes in base64 written the one way they can be. A
/// fingerprint of today's form, with no algorithm in front, is refused by
/// name.
pub fn parse_fingerprint(text: &str) -> Result<(KeyAlg, [u8; 32])> {
    use base64::engine::general_purpose::STANDARD_NO_PAD;
    use base64::Engine as _;
    let fields: Vec<&str> = text.split(':').collect();
    if fields.len() == 2 && fields[0] == FINGERPRINT_HASH {
        bail!(
            "this is a version 1 fingerprint (no algorithm in front of it); \
             a version 2 one is written <algorithm>:{FINGERPRINT_HASH}:<base64>"
        );
    }
    let [name, hash, encoded] = fields[..] else {
        bail!("a fingerprint is written <algorithm>:{FINGERPRINT_HASH}:<base64>");
    };
    let algorithm = KeyAlg::from_name(name)?;
    if hash != FINGERPRINT_HASH {
        bail!("a fingerprint's hash is {FINGERPRINT_HASH}, not {hash:?}");
    }
    let bytes = STANDARD_NO_PAD
        .decode(encoded)
        .map_err(|e| anyhow!("the fingerprint's base64 does not decode: {e}"))?;
    let fingerprint: [u8; 32] = bytes
        .try_into()
        .map_err(|b: Vec<u8>| anyhow!("a fingerprint is 32 bytes, not {}", b.len()))?;
    // One way to write it, so that two texts are the same fingerprint only
    // when they are the same text.
    if STANDARD_NO_PAD.encode(fingerprint) != encoded {
        bail!("the fingerprint's base64 is not written the standard way");
    }
    Ok((algorithm, fingerprint))
}

/// The longest key file there is, over all the algorithms.
const MAX_FILE_LEN: usize = {
    let mut longest = 0;
    let mut i = 0;
    while i < KeyAlg::ALL.len() {
        let len = KeyAlg::ALL[i].file_len();
        if len > longest {
            longest = len;
        }
        i += 1;
    }
    longest
};

/// A key loaded from its file and held by the cryptographic provider: what
/// it is, a handle to sign with, and its public key. The secret key's bytes
/// are not kept here.
pub struct StoredKey {
    pub algorithm: KeyAlg,
    pub role: Role,
    /// When the key was made, in seconds since 1970-01-01 00:00:00 UTC.
    pub created: u64,
    /// The last second it is valid, on the same scale.
    pub not_after: u64,
    pub public: Vec<u8>,
    /// The fingerprint of `public` ([`fingerprint`]).
    pub fingerprint: [u8; 32],
    /// The file it was loaded from.
    pub file: PathBuf,
    handle: KeyHandle,
}

impl std::fmt::Debug for StoredKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StoredKey")
            .field("algorithm", &self.algorithm)
            .field("role", &self.role)
            .field("created", &self.created)
            .field("not_after", &self.not_after)
            .field("public_len", &self.public.len())
            .field(
                "fingerprint",
                &format_fingerprint(self.algorithm, &self.fingerprint),
            )
            .field("file", &self.file)
            .finish()
    }
}

impl StoredKey {
    /// The fingerprint as it is printed ([`format_fingerprint`]).
    pub fn printed_fingerprint(&self) -> String {
        format_fingerprint(self.algorithm, &self.fingerprint)
    }

    /// The handle to sign with, through `crate::signing`.
    pub fn handle(&self) -> &KeyHandle {
        &self.handle
    }

    /// Whether the key's validity has ended at `now` (seconds since
    /// 1970-01-01 00:00:00 UTC). Loading a key does not look at the clock:
    /// what to do with a key past its end is for the caller to say.
    pub fn ended_at(&self, now: u64) -> bool {
        now > self.not_after
    }
}

/// Read the key file at `path` ([`KeyRecord::read`]), hand its secret key
/// to the cryptographic provider, and try it: the key signs a fixed message
/// and the signature must verify under the public key of the same file.
///
/// Refused: a file [`KeyRecord::read`] refuses, an algorithm the provider
/// does not offer, and a file whose two keys do not belong together.
pub fn load(path: &Path) -> Result<StoredKey> {
    let record = KeyRecord::read(path)?;
    let name = record.algorithm.name();
    let library = record.algorithm.sign_algorithm();
    let provider = provider::current();
    let handle = provider
        .import_signing_key(library, &record.secret)
        .with_context(|| {
            format!(
                "the key file {}: the cryptographic provider does not take a {name} key",
                path.display()
            )
        })?;
    let signature = signing::sign(&handle, LOAD_CHECK_MESSAGE, SignSite::KeyFileCheck)
        .with_context(|| format!("the key file {}: its key does not sign", path.display()))?;
    let verified = provider
        .verify(library, &record.public, LOAD_CHECK_MESSAGE, &signature)
        .with_context(|| {
            format!(
                "the key file {}: its public key does not check a signature",
                path.display()
            )
        })?;
    if !verified {
        bail!(
            "the key file {}: its secret key and its public key do not belong together",
            path.display()
        );
    }
    // The key has signed and its signature has verified: from here it may
    // sign for real, also when its algorithm is one the check at startup
    // leaves out (`signing::sign`).
    handle.mark_tried();
    Ok(StoredKey {
        algorithm: record.algorithm,
        role: record.role,
        created: record.created,
        not_after: record.not_after,
        fingerprint: fingerprint(record.algorithm, &record.public)?,
        public: record.public.clone(),
        file: path.to_path_buf(),
        handle,
    })
}

/// What every key file's name ends with in a key store folder.
const KEY_FILE_SUFFIX: &str = ".key";

/// The one file of a key store folder that is not a key file: the install's
/// identifier (rule 13).
pub const INSTALL_ID_FILE: &str = "install.id";

/// Length of the identifier file: 64 hexadecimal characters and a line end.
const INSTALL_ID_FILE_LEN: usize = 65;

/// The identifier as it is written and printed: 64 lowercase hexadecimal
/// characters.
fn printed_id(id: &[u8; 32]) -> String {
    id.iter().map(|b| format!("{b:02x}")).collect()
}

/// Draw a new identifier and write it as the new file `path`, for its owner
/// alone. A file already there is not replaced.
fn write_new_install_id(path: &Path) -> Result<[u8; 32]> {
    let mut id = [0u8; 32];
    provider::current()
        .fill_random(&mut id)
        .context("drawing the install's identifier")?;
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options
        .open(path)
        .with_context(|| format!("creating {}", path.display()))?;
    let line = format!("{}\n", printed_id(&id));
    file.write_all(line.as_bytes())
        .and_then(|()| file.sync_all())
        .with_context(|| format!("writing {}", path.display()))?;
    Ok(id)
}

/// Read the identifier file at `path`: a regular file of its owner alone
/// that holds exactly 64 lowercase hexadecimal characters and a line end.
fn read_install_id(path: &Path) -> Result<[u8; 32]> {
    let file = std::fs::File::open(path).with_context(|| format!("opening {}", path.display()))?;
    let meta = file
        .metadata()
        .with_context(|| format!("looking at {}", path.display()))?;
    if !meta.is_file() {
        bail!("{} is not a regular file", path.display());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = meta.permissions().mode() & 0o777;
        if mode & 0o077 != 0 {
            bail!(
                "{} can be reached by group or others (mode {mode:#o}); it is its owner's \
                 alone (0600)",
                path.display()
            );
        }
    }
    // One byte more than the file may hold, so that a longer one is seen.
    let mut bytes = Vec::with_capacity(INSTALL_ID_FILE_LEN + 1);
    file.take(INSTALL_ID_FILE_LEN as u64 + 1)
        .read_to_end(&mut bytes)
        .with_context(|| format!("reading {}", path.display()))?;
    let wrong = || {
        anyhow!(
            "{} is not an install identifier (64 lowercase hexadecimal characters and a \
             line end)",
            path.display()
        )
    };
    if bytes.len() != INSTALL_ID_FILE_LEN || bytes[INSTALL_ID_FILE_LEN - 1] != b'\n' {
        return Err(wrong());
    }
    let mut id = [0u8; 32];
    for (byte, pair) in id.iter_mut().zip(bytes[..64].as_chunks::<2>().0) {
        let digit = |c: u8| match c {
            b'0'..=b'9' => Some(c - b'0'),
            b'a'..=b'f' => Some(c - b'a' + 10),
            _ => None,
        };
        match (digit(pair[0]), digit(pair[1])) {
            (Some(high), Some(low)) => *byte = high << 4 | low,
            _ => return Err(wrong()),
        }
    }
    Ok(id)
}

/// A folder of key files, opened: every key in it is loaded, tried, and held
/// by the cryptographic provider.
///
/// The folder's rules are 9 to 13 at the top of this file.
#[derive(Debug)]
pub struct KeyStore {
    folder: PathBuf,
    /// The install's identifier, read from the folder's `install.id`.
    install_id: [u8; 32],
    /// In the order of role, algorithm, the time each was made, fingerprint.
    keys: Vec<StoredKey>,
}

impl KeyStore {
    /// Make a new key store folder, for its owner alone (mode 0700), with
    /// its identifier (rule 13) and no key. Fails if anything is at `folder`
    /// already; the folder above it must exist.
    pub fn create(folder: &Path) -> Result<KeyStore> {
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder
            .create(folder)
            .with_context(|| format!("making the key store folder {}", folder.display()))?;
        let id_file = folder.join(INSTALL_ID_FILE);
        if let Err(e) = write_new_install_id(&id_file) {
            // This call made the folder, and it is not a key store without
            // its identifier: leave nothing behind.
            let _ = std::fs::remove_file(&id_file);
            let _ = std::fs::remove_dir(folder);
            return Err(e);
        }
        KeyStore::open(folder)
    }

    /// Open the key store folder at `folder` and load every key in it
    /// ([`load`]).
    ///
    /// Refused: a folder group or others have any permission on, a folder
    /// without its identifier or with one that does not read (rule 13), any
    /// other entry that is not a regular file named `*.key`, a key file
    /// that does not load, and a key that is there twice in one role.
    pub fn open(folder: &Path) -> Result<KeyStore> {
        let meta = std::fs::metadata(folder)
            .with_context(|| format!("looking at the key store folder {}", folder.display()))?;
        if !meta.is_dir() {
            bail!("the key store {} is not a folder", folder.display());
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = meta.permissions().mode() & 0o777;
            if mode & 0o077 != 0 {
                bail!(
                    "the key store folder {} can be reached by group or others (mode {mode:#o}); \
                     it is its owner's alone (0700)",
                    folder.display()
                );
            }
        }
        // The names first, in order, so that what is refused does not depend
        // on the order the system lists them in.
        let mut names = Vec::new();
        let mut has_id = false;
        for entry in std::fs::read_dir(folder)
            .with_context(|| format!("listing the key store folder {}", folder.display()))?
        {
            let entry = entry
                .with_context(|| format!("listing the key store folder {}", folder.display()))?;
            let shown = entry.file_name().to_string_lossy().into_owned();
            // The kind of the entry itself: a link is a link, whatever it
            // points to.
            let kind = entry
                .file_type()
                .with_context(|| format!("looking at {shown} in the key store folder"))?;
            let name = entry.file_name().into_string().ok();
            if kind.is_file() && name.as_deref() == Some(INSTALL_ID_FILE) {
                has_id = true;
                continue;
            }
            let is_key_file = kind.is_file()
                && name.as_deref().is_some_and(|n| {
                    n.len() > KEY_FILE_SUFFIX.len() && n.ends_with(KEY_FILE_SUFFIX)
                });
            if !is_key_file {
                bail!(
                    "{shown} is in the key store folder {} and is not a key file \
                     (a regular file named *{KEY_FILE_SUFFIX}) or the folder's \
                     {INSTALL_ID_FILE}",
                    folder.display()
                );
            }
            names.push(shown);
        }
        names.sort();
        if !has_id {
            bail!(
                "the key store folder {} has no {INSTALL_ID_FILE}: it was not made by this \
                 program, or the file was removed",
                folder.display()
            );
        }
        let mut store = KeyStore {
            folder: folder.to_path_buf(),
            install_id: read_install_id(&folder.join(INSTALL_ID_FILE))?,
            keys: Vec::with_capacity(names.len()),
        };
        for name in names {
            let key = load(&folder.join(&name))?;
            store.refuse_if_held(key.role, key.algorithm, &key.fingerprint, &name)?;
            store.keys.push(key);
        }
        store.sort();
        Ok(store)
    }

    /// Write `record` as a new key file in the folder, load it back
    /// ([`load`], which tries the key), and keep it.
    ///
    /// The file is named after what the key is,
    /// `<role>-<algorithm>-<start of its fingerprint>.key`, for whoever
    /// lists the folder. Nothing reads the name back: what a key is comes
    /// from inside its file. A key that does not load is not left in the
    /// folder.
    pub fn add(&mut self, record: &KeyRecord) -> Result<&StoredKey> {
        record.check()?;
        let print = fingerprint(record.algorithm, &record.public)?;
        let start: String = print[..8].iter().map(|b| format!("{b:02x}")).collect();
        let name = format!(
            "{}-{}-{start}{KEY_FILE_SUFFIX}",
            record.role.name(),
            record.algorithm.name()
        );
        self.refuse_if_held(record.role, record.algorithm, &print, &name)?;
        let path = self.folder.join(&name);
        record.write_new(&path)?;
        let key = match load(&path) {
            Ok(key) => key,
            Err(e) => {
                // This call made the file, and it is not a key that loads.
                let _ = std::fs::remove_file(&path);
                return Err(e);
            }
        };
        self.keys.push(key);
        self.sort();
        Ok(self
            .keys
            .iter()
            .find(|k| k.file == path)
            .expect("the key just added"))
    }

    /// The folder.
    pub fn folder(&self) -> &Path {
        &self.folder
    }

    /// The install's identifier (rule 13).
    pub fn install_id(&self) -> &[u8; 32] {
        &self.install_id
    }

    /// The install's identifier, read from the folder without opening the
    /// keys: for what needs to know which gateway this is and signs nothing
    /// (`src/suite_order.rs`).
    pub fn install_id_of(folder: &Path) -> Result<[u8; 32]> {
        read_install_id(&folder.join(INSTALL_ID_FILE))
    }

    /// The identifier as it is printed: 64 lowercase hexadecimal characters.
    pub fn printed_install_id(&self) -> String {
        printed_id(&self.install_id)
    }

    /// Every key, in the order of role, algorithm, the time each was made,
    /// fingerprint.
    pub fn keys(&self) -> &[StoredKey] {
        &self.keys
    }

    /// The keys of one role, oldest first within an algorithm.
    pub fn with_role(&self, role: Role) -> impl Iterator<Item = &StoredKey> {
        self.keys.iter().filter(move |k| k.role == role)
    }

    /// The key of this role and algorithm that signs at `now` (seconds since
    /// 1970-01-01 00:00:00 UTC): of those that have not ended, the one made
    /// first, and of two made in the same second the one with the smaller
    /// fingerprint (rule 12). None when the store has no such key, or when
    /// every one of them has ended.
    pub fn signer(&self, role: Role, algorithm: KeyAlg, now: u64) -> Option<&StoredKey> {
        // `keys` is in the order of role, algorithm, the time each was
        // made, fingerprint (`sort`), so the first that fits is the one.
        self.keys
            .iter()
            .find(|k| k.role == role && k.algorithm == algorithm && !k.ended_at(now))
    }

    /// Of the keys of this role and algorithm that have ended at `now`, the
    /// one that ended last, and of two that ended in the same second the one
    /// with the smaller fingerprint. None when none has ended.
    ///
    /// For a use that must go on when every key of its role has ended, and
    /// says so: the audit log, which is better signed by a key past its date
    /// than not signed. [`KeyStore::signer`] never answers with an ended key.
    pub fn last_ended(&self, role: Role, algorithm: KeyAlg, now: u64) -> Option<&StoredKey> {
        self.keys
            .iter()
            .filter(|k| k.role == role && k.algorithm == algorithm && k.ended_at(now))
            .max_by(|a, b| {
                a.not_after
                    .cmp(&b.not_after)
                    .then_with(|| b.fingerprint.cmp(&a.fingerprint))
            })
    }

    /// The key of this role with this fingerprint, if the store has it.
    pub fn find(&self, role: Role, algorithm: KeyAlg, print: &[u8; 32]) -> Option<&StoredKey> {
        self.keys
            .iter()
            .find(|k| k.role == role && k.algorithm == algorithm && &k.fingerprint == print)
    }

    fn sort(&mut self) {
        self.keys
            .sort_by_key(|k| (k.role.id(), k.algorithm.id(), k.created, k.fingerprint));
    }

    /// Rule 11: no key twice in one role.
    fn refuse_if_held(
        &self,
        role: Role,
        algorithm: KeyAlg,
        print: &[u8; 32],
        name: &str,
    ) -> Result<()> {
        if let Some(held) = self.find(role, algorithm, print) {
            bail!(
                "{name}: the key store folder {} already has this {} key as a {} key, in {}",
                self.folder.display(),
                algorithm.name(),
                role.name(),
                held.file.file_name().map_or_else(
                    || held.file.display().to_string(),
                    |n| n.to_string_lossy().into_owned()
                )
            );
        }
        Ok(())
    }
}

/// `N` bytes of `bytes` from `at`. The callers have checked the length of
/// `bytes` against the algorithm's file length, so the range is inside it.
fn field<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    let mut out = [0u8; N];
    out.copy_from_slice(&bytes[at..at + N]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::provider;

    /// A record with bytes of the right lengths that are not a real key:
    /// the format does not look inside them, except for Falcon's first byte.
    fn record(algorithm: KeyAlg, role: Role) -> KeyRecord {
        let mut secret = vec![0xa5u8; algorithm.secret_len()];
        let mut public = vec![0x5au8; algorithm.public_len()];
        if algorithm == KeyAlg::Falcon512 {
            secret[0] = FALCON_512_SECRET_HEADER;
            public[0] = FALCON_512_PUBLIC_HEADER;
        }
        KeyRecord {
            algorithm,
            role,
            created: 1_794_000_000,
            not_after: 1_794_000_000 + 365 * 86_400,
            secret: Zeroizing::new(secret),
            public,
        }
    }

    /// Every pair of a role and an algorithm that goes together.
    fn pairs() -> Vec<(KeyAlg, Role)> {
        let mut out = Vec::new();
        for algorithm in KeyAlg::ALL {
            for role in Role::ALL {
                if role.takes(algorithm) {
                    out.push((algorithm, role));
                }
            }
        }
        out
    }

    #[test]
    fn the_identifiers_are_the_ones_of_the_design_and_none_is_shared() {
        assert_eq!(KeyAlg::SlhDsaShake128f.id(), 0x0203);
        assert_eq!(KeyAlg::SlhDsaShake256s.id(), 0x0204);
        assert_eq!(KeyAlg::Falcon512.id(), 0x0205);
        assert_eq!(KeyAlg::MlDsa65.id(), 0x0211);
        // The two a handshake can offer are the registry's.
        assert_eq!(KeyAlg::Falcon512.id(), crate::suite::SigAlg::Falcon512.id());
        assert_eq!(KeyAlg::MlDsa65.id(), crate::suite::SigAlg::MlDsa65.id());
        for algorithm in KeyAlg::ALL {
            assert_eq!(KeyAlg::from_id(algorithm.id()).unwrap(), algorithm);
        }
        for role in Role::ALL {
            assert_eq!(Role::from_id(role.id()).unwrap(), role);
            assert_eq!(Role::from_name(role.name()).unwrap(), role);
        }
        for algorithm in KeyAlg::ALL {
            assert_eq!(KeyAlg::from_name(algorithm.name()).unwrap(), algorithm);
        }
        // A name is taken as it is written, and no other way.
        for name in [
            "",
            "Audit",
            "audit ",
            "gateway",
            "legacy-pair",
            "ML-DSA-65",
            "ML-DSA-87",
            "ml-dsa-44",
        ] {
            assert!(Role::from_name(name).is_err(), "{name:?}");
            assert!(KeyAlg::from_name(name).is_err(), "{name:?}");
        }
        // What is not an algorithm or a role is refused.
        for id in [
            0x0000u16, 0x0111, 0x0112, 0x0202, 0x0207, 0x0210, 0x0213, 0x0220, 0x1001, 0x1002,
            0xffff,
        ] {
            assert!(KeyAlg::from_id(id).is_err(), "{id:#06x}");
        }
        // SLH-DSA-SHAKE-256f came after the design, which reserved no
        // identifier for it: 0x0206, the next free one of the signatures.
        assert_eq!(KeyAlg::SlhDsaShake256f.id(), 0x0206);
        assert_eq!(
            KeyAlg::SlhDsaShake256f.id(),
            crate::suite::SigAlg::SlhDsaShake256f.id()
        );
        // ML-DSA-87 has the identifier the design reserved for it, and the
        // three a handshake can offer have the registry's.
        assert_eq!(KeyAlg::MlDsa87.id(), 0x0212);
        assert_eq!(KeyAlg::MlDsa87.id(), crate::suite::SigAlg::MlDsa87.id());
        assert_eq!(KeyAlg::MlDsa87.public_len(), 2592);
        assert_eq!(
            KeyAlg::MlDsa87.public_len(),
            crate::suite::SigAlg::MlDsa87.vk_len()
        );
        for id in [0u8, 9, 0xff] {
            assert!(Role::from_id(id).is_err(), "{id}");
        }
        // The identifiers written in key files, which never change.
        let ids: Vec<u8> = Role::ALL.into_iter().map(Role::id).collect();
        assert_eq!(ids, [1, 2, 3, 4, 5, 6, 7, 8]);
    }

    #[test]
    fn a_role_takes_the_algorithms_it_is_for_and_no_other() {
        let takes = |role: Role| -> Vec<KeyAlg> {
            KeyAlg::ALL.into_iter().filter(|a| role.takes(*a)).collect()
        };
        // Since the hash profile, a gateway's handshake key and a client's
        // may be an SLH-DSA key. A relay's key (relay-7) may not.
        let handshake = [
            KeyAlg::SlhDsaShake128f,
            KeyAlg::SlhDsaShake256s,
            KeyAlg::Falcon512,
            KeyAlg::SlhDsaShake256f,
            KeyAlg::MlDsa65,
            KeyAlg::MlDsa87,
        ];
        assert_eq!(takes(Role::GatewayHandshake), handshake);
        assert_eq!(
            takes(Role::RelayHandshake),
            [KeyAlg::Falcon512, KeyAlg::MlDsa65, KeyAlg::MlDsa87]
        );
        assert_eq!(takes(Role::Audit), [KeyAlg::SlhDsaShake256s]);
        assert_eq!(
            takes(Role::Legacy),
            [KeyAlg::SlhDsaShake128f, KeyAlg::Falcon512]
        );
        assert_eq!(takes(Role::StatusLogWriter), [KeyAlg::MlDsa87]);
        assert_eq!(takes(Role::StatusLogWitness), [KeyAlg::MlDsa87]);
        assert_eq!(takes(Role::Organization), [KeyAlg::SlhDsaShake256s]);
        assert_eq!(takes(Role::GatewayClient), handshake);
    }

    /// The lengths written here are the library's, for every algorithm of a
    /// key file: the provider offers them all.
    #[test]
    fn the_key_lengths_are_the_library_s() {
        let provider = provider::current();
        let mut compared = 0;
        for algorithm in KeyAlg::ALL {
            let library = algorithm.sign_algorithm();
            assert!(
                provider.signature_algorithms().contains(&library),
                "{algorithm:?} is not offered"
            );
            let (key, public) = provider.generate_signing_key(library).unwrap();
            let secret = provider.export_signing_key(&key).unwrap();
            assert_eq!(secret.len(), algorithm.secret_len(), "{algorithm:?} secret");
            assert_eq!(public.len(), algorithm.public_len(), "{algorithm:?} public");
            if algorithm == KeyAlg::Falcon512 {
                assert_eq!(secret[0], FALCON_512_SECRET_HEADER);
                assert_eq!(public[0], FALCON_512_PUBLIC_HEADER);
            }
            compared += 1;
        }
        assert!(compared >= 3, "only {compared} algorithms compared");
    }

    #[test]
    fn a_record_comes_back_from_its_bytes_as_it_was() {
        for (algorithm, role) in pairs() {
            let before = record(algorithm, role);
            let bytes = before.encode().unwrap();
            assert_eq!(bytes.len(), algorithm.file_len(), "{algorithm:?}");
            assert_eq!(&bytes[..4], b"PQTG");
            assert_eq!(bytes[4], 2);
            assert_eq!(bytes[5..7], algorithm.id().to_be_bytes());
            assert_eq!(bytes[7], role.id());
            let after = KeyRecord::decode(&bytes).unwrap();
            assert_eq!(after.algorithm, algorithm);
            assert_eq!(after.role, role);
            assert_eq!(after.created, before.created);
            assert_eq!(after.not_after, before.not_after);
            assert_eq!(*after.secret, *before.secret);
            assert_eq!(after.public, before.public);
            // And the bytes of what came back are the same bytes.
            assert_eq!(*after.encode().unwrap(), *bytes);
        }
    }

    /// The layout, byte for byte, for the smallest record: so that a change
    /// of the format is seen as one.
    #[test]
    fn the_layout_is_fixed() {
        let mut r = record(KeyAlg::SlhDsaShake128f, Role::Legacy);
        r.created = 0x0102_0304_0506_0708;
        r.not_after = 0x1112_1314_1516_1718;
        let bytes = r.encode().unwrap();
        let mut expected = Vec::new();
        expected.extend_from_slice(b"PQTG");
        expected.extend_from_slice(&[2, 0x02, 0x03, 4]);
        expected.extend_from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]);
        expected.extend_from_slice(&[0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18]);
        expected.extend_from_slice(&[0, 0, 0, 64]);
        expected.extend_from_slice(&[0xa5; 64]);
        expected.extend_from_slice(&[0, 0, 0, 32]);
        expected.extend_from_slice(&[0x5a; 32]);
        assert_eq!(*bytes, expected);
        assert_eq!(KeyAlg::SlhDsaShake128f.file_len(), 28 + 64 + 4 + 32);
    }

    #[test]
    fn a_role_with_an_algorithm_it_does_not_take_is_refused_both_ways() {
        for algorithm in KeyAlg::ALL {
            for role in Role::ALL {
                if role.takes(algorithm) {
                    continue;
                }
                // Writing it.
                let wrong = record(algorithm, role);
                assert!(wrong.encode().is_err(), "{algorithm:?} as {role:?}");
                // Reading it: a good record with the role byte changed.
                let good_role = Role::ALL.into_iter().find(|r| r.takes(algorithm)).unwrap();
                let mut bytes = record(algorithm, good_role).encode().unwrap().to_vec();
                bytes[7] = role.id();
                let err = KeyRecord::decode(&bytes).unwrap_err().to_string();
                assert!(
                    err.contains("cannot be"),
                    "{algorithm:?} as {role:?}: {err}"
                );
            }
        }
    }

    #[test]
    fn a_file_cut_short_or_with_a_byte_more_is_refused_at_every_length() {
        for (algorithm, role) in pairs() {
            let bytes = record(algorithm, role).encode().unwrap().to_vec();
            for len in 0..bytes.len() {
                assert!(
                    KeyRecord::decode(&bytes[..len]).is_err(),
                    "{algorithm:?}: {len} bytes of {}",
                    bytes.len()
                );
            }
            let mut longer = bytes.clone();
            longer.push(0);
            let err = KeyRecord::decode(&longer).unwrap_err().to_string();
            assert!(err.contains("bytes, not"), "{err}");
        }
    }

    #[test]
    fn each_rule_of_the_format_has_its_refusal() {
        let good = record(KeyAlg::MlDsa65, Role::GatewayHandshake)
            .encode()
            .unwrap()
            .to_vec();
        let refused = |change: &dyn Fn(&mut Vec<u8>), what: &str| {
            let mut bytes = good.clone();
            change(&mut bytes);
            let err = KeyRecord::decode(&bytes).unwrap_err().to_string();
            assert!(err.contains(what), "expected `{what}` in: {err}");
        };
        refused(&|b| b[0] = b'X', "not a PQTG key file");
        refused(&|b| b[4] = 1, "version 1 identity file");
        refused(&|b| b[4] = 3, "unknown key file version 3");
        refused(&|b| b[4] = 0, "unknown key file version 0");
        refused(
            &|b| b[5..7].copy_from_slice(&[0x02, 0x13]),
            "unknown key algorithm 0x0213",
        );
        // The identifier of another algorithm that exists: the file then
        // has the wrong length for what it says it is.
        refused(
            &|b| b[5..7].copy_from_slice(&[0x02, 0x12]),
            "a ml-dsa-87 key file is 2656 bytes, not 2016",
        );
        refused(
            &|b| b[5..7].copy_from_slice(&[0x09, 0x99]),
            "unknown key algorithm",
        );
        refused(&|b| b[7] = 0, "unknown key role 0");
        refused(&|b| b[7] = 9, "unknown key role 9");
        // Another algorithm's identifier: the file no longer has its length.
        refused(&|b| b[5..7].copy_from_slice(&[0x02, 0x05]), "bytes, not");
        // The validity ends before it starts.
        refused(
            &|b| b[16..24].copy_from_slice(&0u64.to_be_bytes()),
            "ends before",
        );
        // A length field that does not say what the algorithm says.
        refused(&|b| b[27] ^= 1, "says its secret key is");
        refused(
            &|b| {
                let at = 28 + KeyAlg::MlDsa65.secret_len();
                b[at + 3] ^= 1;
            },
            "says its public key is",
        );
        // The largest value of a length field, where a sum would overflow
        // a 32-bit length.
        refused(
            &|b| b[24..28].copy_from_slice(&u32::MAX.to_be_bytes()),
            "says its secret key is",
        );
    }

    #[test]
    fn a_falcon_key_without_its_header_byte_is_refused() {
        for role in [Role::GatewayHandshake, Role::RelayHandshake, Role::Legacy] {
            let mut no_secret_header = record(KeyAlg::Falcon512, role);
            no_secret_header.secret[0] = 0;
            assert!(no_secret_header.encode().is_err());
            let mut no_public_header = record(KeyAlg::Falcon512, role);
            no_public_header.public[0] = 0;
            assert!(no_public_header.encode().is_err());

            let mut bytes = record(KeyAlg::Falcon512, role).encode().unwrap().to_vec();
            bytes[28] = 0;
            let err = KeyRecord::decode(&bytes).unwrap_err().to_string();
            assert!(err.contains("header byte"), "{err}");
        }
    }

    /// A version 1 identity file, as `crypto::PqKeyExchange` writes it, is
    /// refused here with the reason, and a version 2 file is refused there.
    #[test]
    fn the_two_file_formats_refuse_each_other() {
        let identity = crate::crypto::PqKeyExchange::new().unwrap();
        let v1 = identity.encode().unwrap();
        let err = KeyRecord::decode(&v1).unwrap_err().to_string();
        assert!(err.contains("version 1 identity file"), "{err}");

        let v2 = record(KeyAlg::Falcon512, Role::Legacy).encode().unwrap();
        let err = match crate::crypto::PqKeyExchange::decode(&v2) {
            Ok(_) => panic!("a version 2 key file was read as a version 1 identity"),
            Err(e) => e.to_string(),
        };
        assert!(err.contains("Unsupported identity format version"), "{err}");
    }

    /// A folder of its own under the system's temporary folder, removed
    /// when dropped.
    struct TempDir(std::path::PathBuf);

    impl TempDir {
        fn new() -> Self {
            let dir =
                std::env::temp_dir().join(format!("pqtg-keystore-test-{}", uuid::Uuid::new_v4()));
            std::fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }

        fn join(&self, name: &str) -> std::path::PathBuf {
            self.0.join(name)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// A record with a real key pair, made by the provider.
    fn real_record(algorithm: KeyAlg, role: Role) -> KeyRecord {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(algorithm.sign_algorithm())
            .unwrap();
        let secret = provider.export_signing_key(&key).unwrap();
        KeyRecord {
            algorithm,
            role,
            created: 1_794_000_000,
            not_after: 1_794_000_000 + 365 * 86_400,
            secret,
            public,
        }
    }

    /// The names in a folder, in order.
    fn names_in(folder: &Path) -> Vec<String> {
        let mut names: Vec<String> = std::fs::read_dir(folder)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        names
    }

    /// The one key file of a folder that holds one.
    fn the_key_file_in(folder: &Path) -> PathBuf {
        let keys: Vec<String> = names_in(folder)
            .into_iter()
            .filter(|n| n.ends_with(KEY_FILE_SUFFIX))
            .collect();
        assert_eq!(keys.len(), 1, "{keys:?}");
        folder.join(&keys[0])
    }

    #[cfg(unix)]
    fn mode_of(path: &Path) -> u32 {
        use std::os::unix::fs::PermissionsExt;
        std::fs::metadata(path).unwrap().permissions().mode() & 0o777
    }

    #[cfg(unix)]
    fn set_mode(path: &Path, mode: u32) {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).unwrap();
    }

    #[test]
    fn a_key_file_is_made_for_its_owner_alone_and_read_back() {
        let dir = TempDir::new();
        for (n, (algorithm, role)) in pairs().into_iter().enumerate() {
            let path = dir.join(&format!("key-{n}"));
            let before = record(algorithm, role);
            before.write_new(&path).unwrap();
            #[cfg(unix)]
            assert_eq!(mode_of(&path), 0o600, "{algorithm:?}");
            assert_eq!(
                std::fs::metadata(&path).unwrap().len(),
                algorithm.file_len() as u64
            );
            let after = KeyRecord::read(&path).unwrap();
            assert_eq!((after.algorithm, after.role), (algorithm, role));
            assert_eq!(*after.secret, *before.secret);
            assert_eq!(after.public, before.public);
        }
    }

    #[test]
    fn a_key_file_is_never_replaced() {
        let dir = TempDir::new();
        let path = dir.join("gateway.key");
        let first = record(KeyAlg::MlDsa65, Role::GatewayHandshake);
        first.write_new(&path).unwrap();
        let bytes = std::fs::read(&path).unwrap();

        let mut second = record(KeyAlg::MlDsa65, Role::GatewayHandshake);
        second.created += 1;
        let err = second.write_new(&path).unwrap_err();
        assert!(
            format!("{err:#}").contains("creating the key file"),
            "{err:#}"
        );
        assert_eq!(
            std::fs::read(&path).unwrap(),
            bytes,
            "the first file was touched"
        );

        // Something that is not a key file is not replaced either.
        let other = dir.join("notes.txt");
        std::fs::write(&other, b"not a key").unwrap();
        assert!(first.write_new(&other).is_err());
        assert_eq!(std::fs::read(&other).unwrap(), b"not a key");
    }

    /// A record the format refuses is not written at all: no file is left.
    #[test]
    fn a_record_the_format_refuses_leaves_no_file() {
        let dir = TempDir::new();
        let path = dir.join("wrong.key");
        let wrong = record(KeyAlg::MlDsa65, Role::Audit);
        assert!(wrong.write_new(&path).is_err());
        assert!(!path.exists());
        // And a folder that does not exist is an error, not a folder made.
        let nowhere = dir.join("no-such-folder").join("k");
        assert!(record(KeyAlg::MlDsa65, Role::GatewayHandshake)
            .write_new(&nowhere)
            .is_err());
        assert!(!dir.join("no-such-folder").exists());
    }

    #[cfg(unix)]
    #[test]
    fn a_key_file_group_or_others_can_reach_is_refused() {
        let dir = TempDir::new();
        let path = dir.join("relay.key");
        record(KeyAlg::Falcon512, Role::RelayHandshake)
            .write_new(&path)
            .unwrap();
        for mode in [
            0o640,
            0o604,
            0o660,
            0o606,
            0o644,
            0o666,
            0o610,
            0o601,
            0o700 | 0o020,
        ] {
            set_mode(&path, mode);
            let err = KeyRecord::read(&path).unwrap_err();
            assert!(
                format!("{err:#}").contains("group or others"),
                "mode {mode:#o}: {err:#}"
            );
            assert!(load(&path).is_err(), "mode {mode:#o}");
        }
        // The owner's own bits do not matter to this rule.
        for mode in [0o600, 0o400] {
            set_mode(&path, mode);
            KeyRecord::read(&path).unwrap();
        }
    }

    #[test]
    fn what_is_not_a_key_file_is_refused_before_it_is_read() {
        let dir = TempDir::new();
        // No such file.
        assert!(KeyRecord::read(&dir.join("absent")).is_err());
        // A folder.
        let folder = dir.join("a-folder");
        std::fs::create_dir(&folder).unwrap();
        #[cfg(unix)]
        set_mode(&folder, 0o700);
        let err = KeyRecord::read(&folder).unwrap_err();
        assert!(format!("{err:#}").contains("not a regular file"), "{err:#}");
        // A file longer than any key file.
        let long = dir.join("long");
        std::fs::write(&long, vec![0u8; MAX_FILE_LEN + 1]).unwrap();
        #[cfg(unix)]
        set_mode(&long, 0o600);
        let err = KeyRecord::read(&long).unwrap_err();
        assert!(
            format!("{err:#}").contains("more than any key file"),
            "{err:#}"
        );
        // An empty file, and one that is only a header.
        for (name, len) in [("empty", 0usize), ("header", HEADER_LEN)] {
            let path = dir.join(name);
            let bytes = record(KeyAlg::MlDsa65, Role::GatewayHandshake)
                .encode()
                .unwrap();
            std::fs::write(&path, &bytes[..len]).unwrap();
            #[cfg(unix)]
            set_mode(&path, 0o600);
            assert!(KeyRecord::read(&path).is_err(), "{name}");
        }
        // The longest key file is ML-DSA-87's, by its public key; Falcon's
        // comes next, by its secret key.
        assert_eq!(MAX_FILE_LEN, KeyAlg::MlDsa87.file_len());
        assert_eq!(MAX_FILE_LEN, 2656);
        assert_eq!(KeyAlg::Falcon512.file_len(), 2210);
    }

    /// An audit key of SLH-DSA-SHAKE-256s is tried when it is loaded, and
    /// only then: a key of that algorithm that did not come through the key
    /// store signs nothing, and the loaded one signs a checkpoint.
    #[test]
    fn a_loaded_audit_key_has_made_its_trial_and_signs() {
        let dir = TempDir::new();
        let path = dir.join("audit.key");
        let before = real_record(KeyAlg::SlhDsaShake256s, Role::Audit);
        before.write_new(&path).unwrap();
        let provider = provider::current();
        // The same secret key, taken straight to the provider: not tried.
        let direct = provider
            .import_signing_key(SignAlgorithm::SlhDsaShake256s, &before.secret)
            .unwrap();
        assert!(!direct.is_tried());
        assert!(signing::sign(&direct, b"a checkpoint", SignSite::AuditCheckpoint).is_err());
        // Loaded from its file: tried, and it signs.
        let key = load(&path).unwrap();
        assert!(key.handle().is_tried());
        let signature =
            signing::sign(key.handle(), b"a checkpoint", SignSite::AuditCheckpoint).unwrap();
        assert_eq!(signature.len(), 29_792);
        assert!(provider
            .verify(
                SignAlgorithm::SlhDsaShake256s,
                &key.public,
                b"a checkpoint",
                &signature
            )
            .unwrap());
    }

    /// A key loaded from its file signs, and what it signs verifies under
    /// the public key of the file: for each algorithm the provider offers.
    #[test]
    fn a_loaded_key_signs_and_its_public_key_verifies() {
        let dir = TempDir::new();
        let provider = provider::current();
        let mut loaded = 0;
        for (n, (algorithm, role)) in pairs().into_iter().enumerate() {
            let library = algorithm.sign_algorithm();
            if !provider.signature_algorithms().contains(&library) {
                continue;
            }
            let path = dir.join(&format!("key-{n}"));
            let before = real_record(algorithm, role);
            before.write_new(&path).unwrap();
            let key = load(&path).unwrap();
            assert_eq!((key.algorithm, key.role), (algorithm, role));
            assert_eq!(key.public, before.public);
            assert_eq!(
                (key.created, key.not_after),
                (before.created, before.not_after)
            );
            let signature =
                signing::sign(key.handle(), b"a message", SignSite::KeyFileCheck).unwrap();
            assert!(provider
                .verify(library, &key.public, b"a message", &signature)
                .unwrap());
            assert!(!format!("{key:?}").contains("handle"));
            loaded += 1;
        }
        assert!(loaded >= 6, "only {loaded} keys loaded");
    }

    #[test]
    fn a_file_whose_two_keys_do_not_belong_together_is_refused() {
        let dir = TempDir::new();
        for (n, algorithm) in [KeyAlg::MlDsa65, KeyAlg::Falcon512].into_iter().enumerate() {
            let one = real_record(algorithm, Role::GatewayHandshake);
            let other = real_record(algorithm, Role::GatewayHandshake);
            let mixed = KeyRecord {
                algorithm,
                role: Role::GatewayHandshake,
                created: one.created,
                not_after: one.not_after,
                secret: one.secret.clone(),
                public: other.public.clone(),
            };
            let path = dir.join(&format!("mixed-{n}"));
            // The format has nothing against it: the lengths are right.
            mixed.write_new(&path).unwrap();
            KeyRecord::read(&path).unwrap();
            let err = load(&path).unwrap_err();
            assert!(
                format!("{err:#}").contains("do not belong together"),
                "{algorithm:?}: {err:#}"
            );
        }
    }

    /// An audit key file whose bytes have the lengths of SLH-DSA-SHAKE-256s
    /// and are not a key pair: the file is read, the key makes its trial
    /// signature, and the signature does not verify under the file's public
    /// key, so nothing is loaded.
    #[test]
    fn an_audit_key_file_that_is_not_a_key_pair_does_not_load() {
        let dir = TempDir::new();
        let path = dir.join("audit.key");
        record(KeyAlg::SlhDsaShake256s, Role::Audit)
            .write_new(&path)
            .unwrap();
        KeyRecord::read(&path).unwrap();
        let err = load(&path).unwrap_err();
        assert!(
            format!("{err:#}").contains("do not belong together"),
            "{err:#}"
        );
    }

    #[test]
    fn a_key_s_end_is_the_last_second_it_is_valid() {
        let dir = TempDir::new();
        let path = dir.join("k");
        let r = real_record(KeyAlg::Falcon512, Role::Legacy);
        r.write_new(&path).unwrap();
        let key = load(&path).unwrap();
        assert!(!key.ended_at(key.created));
        assert!(!key.ended_at(key.not_after));
        assert!(key.ended_at(key.not_after + 1));
    }

    #[test]
    fn a_fingerprint_is_of_one_key_of_one_algorithm() {
        for algorithm in KeyAlg::ALL {
            let public: Vec<u8> = (0..algorithm.public_len())
                .map(|i| (i * 7 + 3) as u8)
                .collect();
            let fp = fingerprint(algorithm, &public).unwrap();
            // The same key, the same fingerprint.
            assert_eq!(fingerprint(algorithm, &public).unwrap(), fp);
            // One bit of the key changed, at each end: another fingerprint.
            for at in [0, public.len() - 1] {
                let mut other = public.clone();
                other[at] ^= 1;
                assert_ne!(fingerprint(algorithm, &other).unwrap(), fp, "{algorithm:?}");
            }
            // A key of another length is not this algorithm's.
            assert!(fingerprint(algorithm, &public[1..]).is_err());
            let mut longer = public.clone();
            longer.push(0);
            assert!(fingerprint(algorithm, &longer).is_err());
            // It is the hash the key schedule document gives, and the
            // identifier is in it: with another one, another value.
            let by_hand =
                |id: u16| kdf::hash(&kdf::IDENTITY_V2_FINGERPRINT, &[&id.to_be_bytes(), &public]);
            assert_eq!(by_hand(algorithm.id()), fp);
            assert_ne!(by_hand(algorithm.id() ^ 1), fp);
        }
    }

    #[test]
    fn a_fingerprint_is_read_back_from_what_is_printed_and_from_nothing_else() {
        for algorithm in KeyAlg::ALL {
            let public = vec![0x42u8; algorithm.public_len()];
            let fp = fingerprint(algorithm, &public).unwrap();
            let printed = format_fingerprint(algorithm, &fp);
            assert!(
                printed.starts_with(&format!("{}:SHA3-256:", algorithm.name())),
                "{printed}"
            );
            assert_eq!(
                printed.len(),
                algorithm.name().len() + ":SHA3-256:".len() + 43
            );
            assert_eq!(parse_fingerprint(&printed).unwrap(), (algorithm, fp));
            assert_eq!(KeyAlg::from_name(algorithm.name()).unwrap(), algorithm);
        }
        let fp = [7u8; 32];
        let good = format_fingerprint(KeyAlg::MlDsa65, &fp);
        let encoded = good.rsplit(':').next().unwrap().to_owned();
        let refused = |text: &str, what: &str| {
            let err = parse_fingerprint(text).unwrap_err().to_string();
            assert!(err.contains(what), "{text:?}: expected `{what}` in: {err}");
        };
        // Today's form, as `crypto::format_fingerprint` writes it.
        refused(
            &crate::crypto::format_fingerprint(&fp),
            "version 1 fingerprint",
        );
        refused(&format!("SHA3-256:{encoded}"), "version 1 fingerprint");
        // Not three fields.
        refused("", "is written");
        refused(&encoded, "is written");
        refused(&format!("{good}:more"), "is written");
        // The algorithm: unknown, in other letters, or with a space.
        refused(
            &format!("ml-dsa-44:SHA3-256:{encoded}"),
            "unknown key algorithm",
        );
        refused(
            &format!("ML-DSA-65:SHA3-256:{encoded}"),
            "unknown key algorithm",
        );
        refused(
            &format!(" ml-dsa-65:SHA3-256:{encoded}"),
            "unknown key algorithm",
        );
        // The hash.
        refused(&format!("ml-dsa-65:SHA-256:{encoded}"), "hash is SHA3-256");
        refused(&format!("ml-dsa-65:sha3-256:{encoded}"), "hash is SHA3-256");
        // The base64: padded, cut, lengthened, with a space or a newline,
        // in the other alphabet, or not the one way to write these bytes.
        refused(&format!("ml-dsa-65:SHA3-256:{encoded}="), "does not decode");
        refused(
            &format!("ml-dsa-65:SHA3-256:{}", &encoded[..42]),
            "32 bytes, not 31",
        );
        refused(
            &format!("ml-dsa-65:SHA3-256:{}", &encoded[..40]),
            "32 bytes, not 30",
        );
        refused(
            &format!("ml-dsa-65:SHA3-256:{encoded}AAAA"),
            "32 bytes, not 35",
        );
        refused(&format!("ml-dsa-65:SHA3-256:{encoded} "), "does not decode");
        refused(
            &format!("ml-dsa-65:SHA3-256:{encoded}\n"),
            "does not decode",
        );
        refused(
            &format!("ml-dsa-65:SHA3-256:{}", encoded.replace('B', "-")),
            "does not decode",
        );
        let mut loose = encoded.clone().into_bytes();
        let last = loose.len() - 1;
        // The last character of 43 carries four bits of the key and two that
        // must be zero: the next letter of the alphabet sets one of them.
        loose[last] += 1;
        let loose = String::from_utf8(loose).unwrap();
        assert!(parse_fingerprint(&format!("ml-dsa-65:SHA3-256:{loose}")).is_err());
    }

    #[test]
    fn a_loaded_key_carries_the_fingerprint_of_its_public_key() {
        let dir = TempDir::new();
        let path = dir.join("k");
        let r = real_record(KeyAlg::MlDsa65, Role::RelayHandshake);
        r.write_new(&path).unwrap();
        let key = load(&path).unwrap();
        assert_eq!(
            key.fingerprint,
            fingerprint(KeyAlg::MlDsa65, &r.public).unwrap()
        );
        assert!(key.printed_fingerprint().starts_with("ml-dsa-65:SHA3-256:"));
        assert!(format!("{key:?}").contains(&key.printed_fingerprint()));
    }

    #[test]
    fn a_new_key_store_folder_is_its_owner_s_alone_and_empty() {
        let dir = TempDir::new();
        let folder = dir.join("keys");
        let store = KeyStore::create(&folder).unwrap();
        assert!(store.keys().is_empty());
        assert_eq!(store.folder(), folder);
        #[cfg(unix)]
        assert_eq!(mode_of(&folder), 0o700);
        // Its identifier is the one thing in it.
        assert_eq!(names_in(&folder), [INSTALL_ID_FILE]);
        // It is not made twice, and not made over something else.
        assert!(KeyStore::create(&folder).is_err());
        let file = dir.join("a-file");
        std::fs::write(&file, b"x").unwrap();
        assert!(KeyStore::create(&file).is_err());
        assert_eq!(std::fs::read(&file).unwrap(), b"x");
        // Nor under a folder that is not there.
        assert!(KeyStore::create(&dir.join("absent").join("keys")).is_err());
        assert!(!dir.join("absent").exists());
    }

    #[test]
    fn keys_added_to_a_folder_come_back_when_it_is_opened_again() {
        let dir = TempDir::new();
        let folder = dir.join("keys");
        let mut store = KeyStore::create(&folder).unwrap();
        let records = [
            real_record(KeyAlg::Falcon512, Role::Legacy),
            real_record(KeyAlg::SlhDsaShake128f, Role::Legacy),
            real_record(KeyAlg::MlDsa65, Role::GatewayHandshake),
            real_record(KeyAlg::MlDsa65, Role::RelayHandshake),
            real_record(KeyAlg::Falcon512, Role::RelayHandshake),
        ];
        for r in &records {
            let key = store.add(r).unwrap();
            assert_eq!((key.algorithm, key.role), (r.algorithm, r.role));
            let name = key.file.file_name().unwrap().to_str().unwrap().to_owned();
            let start: String = key.fingerprint[..8]
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            assert_eq!(
                name,
                format!("{}-{}-{start}.key", r.role.name(), r.algorithm.name())
            );
            #[cfg(unix)]
            assert_eq!(mode_of(&key.file), 0o600);
        }
        assert_eq!(store.keys().len(), records.len());

        let again = KeyStore::open(&folder).unwrap();
        let prints = |s: &KeyStore| -> Vec<(u8, u16, [u8; 32])> {
            s.keys()
                .iter()
                .map(|k| (k.role.id(), k.algorithm.id(), k.fingerprint))
                .collect()
        };
        assert_eq!(prints(&again), prints(&store));
        // In the order of role, then algorithm.
        let order: Vec<(u8, u16)> = again
            .keys()
            .iter()
            .map(|k| (k.role.id(), k.algorithm.id()))
            .collect();
        let mut sorted = order.clone();
        sorted.sort();
        assert_eq!(order, sorted);

        // Looked up by role, and by role and fingerprint.
        assert_eq!(again.with_role(Role::Legacy).count(), 2);
        assert_eq!(again.with_role(Role::RelayHandshake).count(), 2);
        assert_eq!(again.with_role(Role::GatewayHandshake).count(), 1);
        assert_eq!(again.with_role(Role::Audit).count(), 0);
        for r in &records {
            let print = fingerprint(r.algorithm, &r.public).unwrap();
            let found = again.find(r.role, r.algorithm, &print).unwrap();
            assert_eq!(found.public, r.public);
            // Not under any other role, whether that role takes the
            // algorithm or not.
            for other in Role::ALL.into_iter().filter(|x| *x != r.role) {
                assert!(again.find(other, r.algorithm, &print).is_none());
            }
        }
        // A key from the reopened store signs.
        let key = again.with_role(Role::GatewayHandshake).next().unwrap();
        let signature = signing::sign(key.handle(), b"m", SignSite::KeyFileCheck).unwrap();
        assert!(provider::current()
            .verify(SignAlgorithm::MlDsa65, &key.public, b"m", &signature)
            .unwrap());
    }

    #[cfg(unix)]
    /// Rule 13: making a folder writes its identifier once, for its owner
    /// alone; opening the folder reads the same one back; adding keys does
    /// not change it; and two folders do not share one.
    #[test]
    fn a_folder_is_made_with_an_identifier_of_its_own_that_does_not_change() {
        let dir = TempDir::new();
        let folder = dir.join("keys");
        let mut store = KeyStore::create(&folder).unwrap();
        let id = *store.install_id();
        let file = folder.join(INSTALL_ID_FILE);
        let text = std::fs::read_to_string(&file).unwrap();
        assert_eq!(text.len(), 65);
        assert_eq!(text, format!("{}\n", store.printed_install_id()));
        assert!(text[..64]
            .bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)));
        assert_ne!(id, [0u8; 32]);
        #[cfg(unix)]
        assert_eq!(mode_of(&file), 0o600);
        store
            .add(&real_record(KeyAlg::MlDsa65, Role::GatewayHandshake))
            .unwrap();
        assert_eq!(*store.install_id(), id);
        let again = KeyStore::open(&folder).unwrap();
        assert_eq!(*again.install_id(), id);
        assert_eq!(std::fs::read_to_string(&file).unwrap(), text);
        // Another folder is another install.
        let other = KeyStore::create(&dir.join("other")).unwrap();
        assert_ne!(*other.install_id(), id);
    }

    /// Rule 13, the refusals: a folder without its identifier does not
    /// open, nor one whose identifier is not exactly 64 lowercase
    /// hexadecimal characters and a line end, nor one others can read, nor
    /// one that is a link or a folder.
    #[test]
    fn a_folder_without_its_identifier_or_with_a_wrong_one_does_not_open() {
        let refused = |put: &dyn Fn(&Path), what: &str| {
            let dir = TempDir::new();
            let folder = dir.join("keys");
            KeyStore::create(&folder).unwrap();
            put(&folder.join(INSTALL_ID_FILE));
            let err = KeyStore::open(&folder).unwrap_err();
            assert!(
                format!("{err:#}").contains(what),
                "expected `{what}` in: {err:#}"
            );
        };
        refused(
            &|file| std::fs::remove_file(file).unwrap(),
            "has no install.id",
        );
        let good = "0123456789abcdef".repeat(4);
        let rewrite = |file: &Path, text: &str| {
            std::fs::remove_file(file).unwrap();
            std::fs::write(file, text).unwrap();
            #[cfg(unix)]
            set_mode(file, 0o600);
        };
        // The form itself is accepted when it is right.
        {
            let dir = TempDir::new();
            let folder = dir.join("keys");
            KeyStore::create(&folder).unwrap();
            rewrite(&folder.join(INSTALL_ID_FILE), &format!("{good}\n"));
            let store = KeyStore::open(&folder).unwrap();
            assert_eq!(store.printed_install_id(), good);
        }
        for wrong in [
            String::new(),
            good.clone(),                         // no line end
            format!("{}\n", &good[..62]),         // too short
            format!("{good}00\n"),                // too long
            format!("{good}\n\n"),                // a second line
            format!("{}\n", good.to_uppercase()), // capitals
            format!("{}zz\n", &good[..62]),       // not hexadecimal
            format!(" {}\n", &good[..63]),        // a space
        ] {
            refused(
                &|file| rewrite(file, &wrong),
                "is not an install identifier",
            );
        }
        #[cfg(unix)]
        refused(&|file| set_mode(file, 0o644), "group or others");
        // A folder or a link in its place is not the identifier.
        refused(
            &|file| {
                std::fs::remove_file(file).unwrap();
                std::fs::create_dir(file).unwrap();
            },
            "is not a key file",
        );
        #[cfg(unix)]
        refused(
            &|file| {
                // The real file kept outside the folder, a link in its place.
                let kept = file
                    .parent()
                    .and_then(Path::parent)
                    .unwrap()
                    .join("kept-elsewhere");
                std::fs::rename(file, &kept).unwrap();
                std::os::unix::fs::symlink(&kept, file).unwrap();
            },
            "is not a key file",
        );
    }

    #[test]
    fn a_folder_group_or_others_can_reach_is_refused() {
        let dir = TempDir::new();
        let folder = dir.join("keys");
        KeyStore::create(&folder).unwrap();
        for mode in [0o750, 0o705, 0o755, 0o770, 0o777, 0o710, 0o701] {
            set_mode(&folder, mode);
            let err = KeyStore::open(&folder).unwrap_err();
            assert!(
                format!("{err:#}").contains("group or others"),
                "mode {mode:#o}: {err:#}"
            );
        }
        set_mode(&folder, 0o700);
        KeyStore::open(&folder).unwrap();
        // Not a folder, and not there.
        let file = dir.join("a-file");
        std::fs::write(&file, b"x").unwrap();
        set_mode(&file, 0o600);
        let err = KeyStore::open(&file).unwrap_err();
        assert!(format!("{err:#}").contains("is not a folder"), "{err:#}");
        assert!(KeyStore::open(&dir.join("absent")).is_err());
    }

    #[test]
    fn anything_in_the_folder_that_is_not_a_key_file_stops_the_opening() {
        let refused = |put: &dyn Fn(&Path), what: &str| {
            let dir = TempDir::new();
            let folder = dir.join("keys");
            let mut store = KeyStore::create(&folder).unwrap();
            store
                .add(&real_record(KeyAlg::Falcon512, Role::GatewayHandshake))
                .unwrap();
            KeyStore::open(&folder).unwrap();
            put(&folder);
            let err = KeyStore::open(&folder).unwrap_err();
            assert!(
                format!("{err:#}").contains(what),
                "expected `{what}` in: {err:#}"
            );
        };
        // A note, a backup copy, a hidden file, a name that is only the
        // suffix.
        for name in [
            "notes.txt",
            "gateway.key~",
            "gateway.key.bak",
            ".DS_Store",
            ".key",
            "key",
        ] {
            refused(
                &|folder| std::fs::write(folder.join(name), b"x").unwrap(),
                "is not a key file",
            );
        }
        // A folder, even one named like a key file.
        refused(
            &|folder| std::fs::create_dir(folder.join("old.key")).unwrap(),
            "is not a key file",
        );
        // A link, even to a key file that loads.
        #[cfg(unix)]
        refused(
            &|folder| {
                let target = the_key_file_in(folder);
                std::os::unix::fs::symlink(target, folder.join("link.key")).unwrap();
            },
            "is not a key file",
        );
        // A file named like a key file that is not one.
        refused(
            &|folder| {
                let path = folder.join("empty.key");
                std::fs::write(&path, b"").unwrap();
                #[cfg(unix)]
                set_mode(&path, 0o600);
            },
            "too short to be a PQTG key file",
        );
        // A key file others can reach.
        #[cfg(unix)]
        refused(
            &|folder| set_mode(&the_key_file_in(folder), 0o640),
            "group or others",
        );
        // The same key twice in the same role: its file copied.
        refused(
            &|folder| {
                let path = the_key_file_in(folder);
                let copy = folder.join("zz-copy.key");
                std::fs::copy(&path, &copy).unwrap();
                #[cfg(unix)]
                set_mode(&copy, 0o600);
            },
            "already has this falcon-512 key as a gateway-handshake key",
        );
    }

    #[test]
    fn a_key_is_not_added_twice_and_one_that_does_not_load_leaves_no_file() {
        let dir = TempDir::new();
        let folder = dir.join("keys");
        let mut store = KeyStore::create(&folder).unwrap();
        let r = real_record(KeyAlg::MlDsa65, Role::GatewayHandshake);
        store.add(&r).unwrap();
        let count = || names_in(&folder).len() - 1; // without the identifier
        assert_eq!(count(), 1);

        // The same key in the same role again.
        let err = store.add(&r).unwrap_err();
        assert!(format!("{err:#}").contains("already has this"), "{err:#}");
        assert_eq!((count(), store.keys().len()), (1, 1));

        // A record the format refuses.
        assert!(store.add(&record(KeyAlg::MlDsa65, Role::Audit)).is_err());
        // Two keys that do not belong together.
        let other = real_record(KeyAlg::MlDsa65, Role::GatewayHandshake);
        let mixed = KeyRecord {
            algorithm: KeyAlg::MlDsa65,
            role: Role::GatewayHandshake,
            created: r.created,
            not_after: r.not_after,
            secret: r.secret.clone(),
            public: other.public.clone(),
        };
        let err = store.add(&mixed).unwrap_err();
        assert!(
            format!("{err:#}").contains("do not belong together"),
            "{err:#}"
        );
        // Bytes of the right lengths for an audit key that are not a key
        // pair.
        let err = store
            .add(&record(KeyAlg::SlhDsaShake256s, Role::Audit))
            .unwrap_err();
        assert!(
            format!("{err:#}").contains("do not belong together"),
            "{err:#}"
        );
        // None of them left a file, and the folder still opens.
        assert_eq!((count(), store.keys().len()), (1, 1));
        assert_eq!(KeyStore::open(&folder).unwrap().keys().len(), 1);
    }

    /// A real key of this role and algorithm, made at `created` and valid
    /// through `not_after`.
    fn dated(algorithm: KeyAlg, role: Role, created: u64, not_after: u64) -> KeyRecord {
        KeyRecord {
            created,
            not_after,
            ..real_record(algorithm, role)
        }
    }

    /// Rule 12, the rotation: of two keys of a role and an algorithm, the
    /// one made first signs through its last second, then the next one, and
    /// when both have ended nothing signs.
    #[test]
    fn of_two_keys_the_one_made_first_signs_until_it_ends() {
        let dir = TempDir::new();
        let folder = dir.join("keys");
        let mut store = KeyStore::create(&folder).unwrap();
        let (role, algorithm) = (Role::GatewayHandshake, KeyAlg::MlDsa65);
        // Added in the other order, to show that the order of adding does
        // not decide.
        let next = store
            .add(&dated(algorithm, role, 1_500, 3_000))
            .unwrap()
            .fingerprint;
        let current = store
            .add(&dated(algorithm, role, 1_000, 2_000))
            .unwrap()
            .fingerprint;
        assert_ne!(current, next);
        let signer =
            |store: &KeyStore, now| store.signer(role, algorithm, now).map(|k| k.fingerprint);
        assert_eq!(signer(&store, 1_600), Some(current));
        assert_eq!(signer(&store, 2_000), Some(current), "its last second");
        assert_eq!(signer(&store, 2_001), Some(next));
        assert_eq!(signer(&store, 3_000), Some(next));
        assert_eq!(signer(&store, 3_001), None, "both have ended");
        // The folder read again says the same.
        let reopened = KeyStore::open(&folder).unwrap();
        assert_eq!(signer(&reopened, 1_600), Some(current));
        assert_eq!(signer(&reopened, 2_001), Some(next));
        // The current key's file removed: the next one signs at once.
        let file = store.find(role, algorithm, &current).unwrap().file.clone();
        std::fs::remove_file(file).unwrap();
        let without = KeyStore::open(&folder).unwrap();
        assert_eq!(signer(&without, 1_600), Some(next));
    }

    /// Rule 12 looks at one role and one algorithm: a key of another role
    /// or of another algorithm never signs in its place, however old.
    /// For the use that goes on past every key's end (the audit log): of the
    /// keys that have ended, the one that ended last; none while one of them
    /// has still to end is not asked here, `signer` answers that.
    #[test]
    fn the_key_that_ended_last_is_found_only_among_those_that_have_ended() {
        let dir = TempDir::new();
        let mut store = KeyStore::create(&dir.join("keys")).unwrap();
        let role = Role::GatewayHandshake;
        let alg = KeyAlg::MlDsa65;
        let early = store.add(&dated(alg, role, 100, 200)).unwrap().fingerprint;
        let a = store.add(&dated(alg, role, 110, 300)).unwrap().fingerprint;
        let b = store.add(&dated(alg, role, 120, 300)).unwrap().fingerprint;
        let print_at = |now: u64| store.last_ended(role, alg, now).map(|k| k.fingerprint);

        // None has ended, through the last second of the first to end.
        assert_eq!(print_at(150), None);
        assert_eq!(print_at(200), None);
        // One has ended.
        assert_eq!(print_at(201), Some(early));
        assert_eq!(print_at(300), Some(early));
        // All have ended: of the two that ended in the same second, the one
        // with the smaller fingerprint, whichever was made first.
        assert_eq!(print_at(301), Some(a.min(b)));
        assert_eq!(print_at(u64::MAX), Some(a.min(b)));
        // `signer` never answers with one of them.
        assert!(store.signer(role, alg, 301).is_none());
        // Another role or algorithm has no key that ended.
        assert!(store.last_ended(Role::RelayHandshake, alg, 301).is_none());
        assert!(store.last_ended(role, KeyAlg::Falcon512, 301).is_none());
        assert!(store
            .last_ended(Role::Audit, KeyAlg::SlhDsaShake256s, 301)
            .is_none());
    }

    #[test]
    fn a_key_of_another_role_or_algorithm_does_not_sign_in_its_place() {
        let dir = TempDir::new();
        let mut store = KeyStore::create(&dir.join("keys")).unwrap();
        store
            .add(&dated(KeyAlg::Falcon512, Role::GatewayHandshake, 10, 9_000))
            .unwrap();
        store
            .add(&dated(KeyAlg::MlDsa65, Role::RelayHandshake, 20, 9_000))
            .unwrap();
        assert!(store
            .signer(Role::GatewayHandshake, KeyAlg::MlDsa65, 100)
            .is_none());
        let mine = store
            .add(&dated(KeyAlg::MlDsa65, Role::GatewayHandshake, 500, 9_000))
            .unwrap()
            .fingerprint;
        let signer = store
            .signer(Role::GatewayHandshake, KeyAlg::MlDsa65, 600)
            .unwrap();
        assert_eq!(signer.fingerprint, mine);
        assert_eq!(
            store
                .signer(Role::GatewayHandshake, KeyAlg::Falcon512, 600)
                .unwrap()
                .created,
            10
        );
        assert!(store
            .signer(Role::Audit, KeyAlg::SlhDsaShake256s, 600)
            .is_none());
    }

    /// Two keys made in the same second: the one with the smaller
    /// fingerprint signs, whatever the order they were added in, so two
    /// starts of the same folder never choose differently.
    #[test]
    fn of_two_keys_made_in_the_same_second_the_smaller_fingerprint_signs() {
        let dir = TempDir::new();
        let (role, algorithm) = (Role::RelayHandshake, KeyAlg::MlDsa65);
        let a = dated(algorithm, role, 1_000, 2_000);
        let b = dated(algorithm, role, 1_000, 2_000);
        let smaller = fingerprint(algorithm, &a.public)
            .unwrap()
            .min(fingerprint(algorithm, &b.public).unwrap());
        for (n, pair) in [[&a, &b], [&b, &a]].into_iter().enumerate() {
            let mut store = KeyStore::create(&dir.join(&format!("keys-{n}"))).unwrap();
            for record in pair {
                store.add(record).unwrap();
            }
            assert_eq!(
                store.signer(role, algorithm, 1_500).unwrap().fingerprint,
                smaller
            );
        }
    }

    #[test]
    fn what_a_record_shows_of_itself_has_no_key_bytes() {
        let r = record(KeyAlg::Falcon512, Role::RelayHandshake);
        let shown = format!("{r:?}");
        assert!(shown.contains("secret_len: 1281"), "{shown}");
        assert!(shown.contains("public_len: 897"), "{shown}");
        // 0xa5 is 165, the filler of the secret key; 0x5a is 90.
        assert!(!shown.contains("165") && !shown.contains("a5"), "{shown}");
    }
}
