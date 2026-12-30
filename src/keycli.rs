//! The key commands of the command line, over the key store
//! (`src/keystore.rs`).
//!
//! Three commands. Each is a function here that returns what the command
//! prints, so that the tests call them without starting a process:
//!
//! - `--generate-keys --alg A --role R [--days N]` makes one key
//!   ([`generate`]);
//! - `--migrate-identity` copies today's identity into the store as its
//!   legacy pair ([`migrate`]);
//! - `--print-keys` lists the identity file and the store ([`list`]).
//!
//! **One source for key paths.** All three read the daemon's own
//! configuration file (`config::daemon_config_path`): its
//! `security.key_store` names the folder, and its
//! `security.proxy_private_key` names today's identity file. Nothing here
//! reads `PQTG_IDENTITY_KEY`. The file is parsed and not validated
//! (`Config::parse`): validating opens the relay's pad and takes its lock,
//! which a running relay holds.
//!
//! **What does not change yet.** The gateway and the relay still load
//! today's identity file, and the handshakes of wire 2.1 and 3.2 and of the
//! relay sign with it. Only the handshake of wire 4.0 signs with keys of
//! the store (`gateway-handshake`, `gateway-client`). So
//! `--migrate-identity` copies, and leaves the identity file where it is.
//! One key of the store is used: the audit key, which signs the gateway's
//! audit log from the next start (`src/audit.rs`).
//! `--generate-keys` with no option and `--print-fingerprint` are as they
//! were: the install kit reads the one line the second prints.
//!
//! **Every command here signs.** A key is tried when it is loaded
//! (`keystore::load`), and opening the store loads every key. The binary
//! therefore looks for a signing fault record before it runs one of them
//! (`signing::check_fault_record_at_startup`), as it does before it serves.

use crate::config::Config;
use crate::crypto::{compute_identity_fingerprint, format_fingerprint, PqKeyExchange};
use crate::keystore::{KeyAlg, KeyRecord, KeyStore, Role, StoredKey};
use crate::provider;
use anyhow::{anyhow, bail, Context, Result};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// How long a new key is valid when the command line does not say: one year
/// (decided on 2026-10-22 for the identity key: one year, then
/// rotate). The legacy pair gets the same, counted from the day it is
/// brought in: a version 1 file does not say when its keys were made.
pub const DEFAULT_VALID_DAYS: u64 = 365;

/// The longest validity the command line takes: ten years.
pub const MAX_VALID_DAYS: u64 = 3_650;

const DAY: u64 = 86_400;

/// What the commands say when their options are not understood.
pub const USAGE: &str = "\
usage:
  pq-qkd-proxy --generate-keys --alg ALGORITHM --role ROLE [--days N]
      make one key in the key store
      ALGORITHM and ROLE: ml-dsa-87, ml-dsa-65 or falcon-512 with gateway-handshake,
                          relay-handshake or gateway-client (ml-dsa-87 is the default of
                          wire 4.0),
                          slh-dsa-shake-256s, slh-dsa-shake-256f or slh-dsa-shake-128f with
                          gateway-handshake or gateway-client (the hash profile of wire 4.0),
                          slh-dsa-shake-256s with audit,
                          ml-dsa-87 with status-log-writer or status-log-witness,
                          slh-dsa-shake-256s with organization (not on an install)
      N: days the key is valid, from 1 to 3650; 365 unless given
  pq-qkd-proxy --migrate-identity
      copy today's identity into the key store as its legacy pair; the identity file stays
  pq-qkd-proxy --print-keys
      list today's identity and every key of the key store
The key store is the folder key_store names under [security] in the daemon's configuration
(the file PQ_QKD_PROXY_CONFIG names, or /etc/pq-qkd-proxy/config.toml). Today's identity is
the file proxy_private_key names there.";

/// One of the key commands, as the command line asked for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeyCommand {
    /// `--generate-keys --alg A --role R [--days N]`.
    Generate {
        algorithm: String,
        role: String,
        days: u64,
    },
    /// `--migrate-identity`.
    Migrate,
    /// `--print-keys`.
    List,
}

/// Read the arguments that follow the program's name.
///
/// `Ok(None)` when they are not one of the commands here: no argument, any
/// other first argument, and `--generate-keys` alone, which makes today's
/// identity file as it always did. An error when the first argument is one
/// of the commands and the rest is not understood: nothing is guessed, and an
/// option given twice or left without its value is refused.
pub fn parse(args: &[String]) -> Result<Option<KeyCommand>> {
    let Some((first, rest)) = args.split_first() else {
        return Ok(None);
    };
    match first.as_str() {
        "--generate-keys" if rest.is_empty() => Ok(None),
        "--generate-keys" => {
            let (mut algorithm, mut role, mut days) = (None, None, None);
            let mut rest = rest.iter();
            while let Some(option) = rest.next() {
                let slot = match option.as_str() {
                    "--alg" => &mut algorithm,
                    "--role" => &mut role,
                    "--days" => &mut days,
                    other => bail!("--generate-keys does not take {other:?}\n{USAGE}"),
                };
                let value: &String = rest
                    .next()
                    .ok_or_else(|| anyhow!("{option} needs a value\n{USAGE}"))?;
                if slot.replace(value.clone()).is_some() {
                    bail!("{option} is given twice\n{USAGE}");
                }
            }
            let (Some(algorithm), Some(role)) = (algorithm, role) else {
                bail!("--generate-keys with an option needs both --alg and --role\n{USAGE}");
            };
            let days = match days {
                None => DEFAULT_VALID_DAYS,
                // Digits only: `parse` alone would take a leading `+`.
                Some(text) => text
                    .parse::<u64>()
                    .ok()
                    .filter(|_| text.bytes().all(|b| b.is_ascii_digit()))
                    .ok_or_else(|| {
                        anyhow!("--days takes a whole number of days, not {text:?}\n{USAGE}")
                    })?,
            };
            Ok(Some(KeyCommand::Generate {
                algorithm,
                role,
                days,
            }))
        }
        "--migrate-identity" | "--print-keys" => {
            if let Some(extra) = rest.first() {
                bail!("{first} takes no argument, and got {extra:?}\n{USAGE}");
            }
            Ok(Some(if first == "--migrate-identity" {
                KeyCommand::Migrate
            } else {
                KeyCommand::List
            }))
        }
        _ => Ok(None),
    }
}

/// Run `command` against `config` at the time `now` (seconds since
/// 1970-01-01 00:00:00 UTC), and return what it prints.
pub fn run(config: &Config, command: &KeyCommand, now: u64) -> Result<String> {
    match command {
        KeyCommand::Generate {
            algorithm,
            role,
            days,
        } => generate(config, algorithm, role, *days, now),
        KeyCommand::Migrate => migrate(config, now),
        KeyCommand::List => list(config, now),
    }
}

/// The folder `security.key_store` names, if it names one.
fn named_folder(config: &Config) -> Option<PathBuf> {
    config
        .security
        .key_store
        .as_deref()
        .filter(|folder| !folder.trim().is_empty())
        .map(PathBuf::from)
}

/// The folder `security.key_store` names, for a command that needs one.
fn store_folder(config: &Config) -> Result<PathBuf> {
    named_folder(config).ok_or_else(|| {
        anyhow!(
            "the configuration names no key store folder: set key_store under [security]. The \
             folder above it must exist; this command makes the folder itself"
        )
    })
}

/// Open the key store, or make it when nothing is at its path yet. Says
/// whether it was made.
fn open_or_make(folder: &Path) -> Result<(KeyStore, bool)> {
    // `symlink_metadata`, so that a link counts as something at the path:
    // the store is then opened through it and judged by its own rules, and
    // never made beside it.
    if folder.symlink_metadata().is_ok() {
        Ok((KeyStore::open(folder)?, false))
    } else {
        Ok((KeyStore::create(folder)?, true))
    }
}

/// A time as it is printed: UTC, to the second.
pub(crate) fn printed_time(seconds: u64) -> String {
    i64::try_from(seconds)
        .ok()
        .and_then(|s| chrono::DateTime::from_timestamp(s, 0))
        .map_or_else(
            || format!("second {seconds} since 1970"),
            |t| t.format("%Y-%m-%d %H:%M:%S UTC").to_string(),
        )
}

/// The file name of a key, for whoever lists the folder.
fn file_name(key: &StoredKey) -> String {
    key.file.file_name().map_or_else(
        || key.file.display().to_string(),
        |n| n.to_string_lossy().into_owned(),
    )
}

/// Where a key stands at `now` among those of its role and algorithm
/// (`KeyStore::signer`, rule 12 of the key store): `ended`, `current` for
/// the one the rule picks, `next` for one that waits behind it. A legacy key
/// is not picked that way, the pair serving as a pair: it is `ended` or
/// nothing.
fn standing(store: &KeyStore, key: &StoredKey, now: u64) -> &'static str {
    if key.ended_at(now) {
        ", ended"
    } else if key.role == Role::Legacy {
        ""
    } else if store
        .signer(key.role, key.algorithm, now)
        .is_some_and(|signer| signer.fingerprint == key.fingerprint)
    {
        ", current"
    } else {
        ", next"
    }
}

/// What the commands print about one key.
fn describe(out: &mut String, store: &KeyStore, key: &StoredKey, now: u64) {
    let _ = writeln!(
        out,
        "  {} key, {}{}",
        key.role.name(),
        key.algorithm.name(),
        standing(store, key, now)
    );
    let _ = writeln!(out, "      fingerprint   {}", key.printed_fingerprint());
    let _ = writeln!(out, "      made          {}", printed_time(key.created));
    let _ = writeln!(out, "      valid through {}", printed_time(key.not_after));
    let _ = writeln!(out, "      file          {}", file_name(key));
}

/// The first lines of what the commands print about a store: the folder, and
/// which install it is.
fn heading(out: &mut String, store: &KeyStore, made: bool) {
    let _ = writeln!(
        out,
        "Key store{}: {}",
        if made { " made" } else { "" },
        store.folder().display()
    );
    let _ = writeln!(out, "Install:   {}", store.printed_install_id());
}

/// The last second a key made at `now` for `days` days is valid.
fn end_of_validity(now: u64, days: u64) -> Result<u64> {
    days.checked_mul(DAY)
        .and_then(|seconds| now.checked_add(seconds))
        .ok_or_else(|| anyhow!("the clock reads {now}: no end of validity fits after it"))
}

/// `--generate-keys --alg A --role R [--days N]`: make one key of this role
/// and algorithm in the key store, valid `days` days from `now`.
///
/// The folder is made if nothing is at its path. The key is made by the
/// cryptographic provider, written as a new file (never over another), read
/// back and tried (`KeyStore::add`). Refused before anything is made: a name
/// that is not an algorithm or a role, a role with an algorithm it does not
/// take, the legacy role, and a validity of no day or of more than
/// [`MAX_VALID_DAYS`].
pub fn generate(
    config: &Config,
    algorithm: &str,
    role: &str,
    days: u64,
    now: u64,
) -> Result<String> {
    let algorithm = KeyAlg::from_name(algorithm).map_err(|e| {
        anyhow!(
            "{e}: a key is made as ml-dsa-87, ml-dsa-65, falcon-512, slh-dsa-shake-256s, \
             slh-dsa-shake-256f or slh-dsa-shake-128f (handshake keys), as slh-dsa-shake-256s (the audit key, the \
             organization's key) or as ml-dsa-87 (status log keys)"
        )
    })?;
    let role = Role::from_name(role).map_err(|e| {
        anyhow!(
            "{e}: a key is made as gateway-handshake, relay-handshake, gateway-client, audit, \
             status-log-writer, status-log-witness or organization"
        )
    })?;
    if role == Role::Legacy {
        bail!(
            "a legacy key is not made: the legacy pair is today's identity, brought in by \
             --migrate-identity"
        );
    }
    if !role.takes(algorithm) {
        bail!(
            "a {} key is not a {} key: a handshake key is ml-dsa-87, ml-dsa-65 or \
             falcon-512, the audit key and the organization's key are slh-dsa-shake-256s, \
             and a status log key is ml-dsa-87",
            role.name(),
            algorithm.name()
        );
    }
    if days == 0 || days > MAX_VALID_DAYS {
        bail!("a key is valid from 1 to {MAX_VALID_DAYS} days, not {days}");
    }
    let not_after = end_of_validity(now, days)?;
    let folder = store_folder(config)?;
    let (mut store, made) = open_or_make(&folder)?;

    let provider = provider::current();
    let (handle, public) = provider
        .generate_signing_key(algorithm.sign_algorithm())
        .with_context(|| format!("making a {} key", algorithm.name()))?;
    let record = KeyRecord {
        algorithm,
        role,
        created: now,
        not_after,
        secret: provider.export_signing_key(&handle)?,
        public,
    };
    let fingerprint = store.add(&record)?.fingerprint;

    let mut out = String::new();
    heading(&mut out, &store, made);
    let _ = writeln!(out, "Key made:");
    let key = store
        .find(role, algorithm, &fingerprint)
        .expect("the key just added");
    describe(&mut out, &store, key, now);
    if let Some(current) = store
        .signer(role, algorithm, now)
        .filter(|current| current.fingerprint != fingerprint)
    {
        let _ = writeln!(
            out,
            "It is not the current {} key of this algorithm: {} was made first and stays the \
             current one until it ends or its file is removed.",
            role.name(),
            file_name(current)
        );
    }
    let _ = writeln!(
        out,
        "{}",
        match role {
            Role::Audit => {
                "The gateway signs its audit log with the current audit key from its next \
                 start. Give this key's fingerprint to whoever checks the log \
                 (--verify-audit-log ... --audit-key FINGERPRINT)."
            }
            Role::StatusLogWriter | Role::StatusLogWitness => {
                "Nothing uses this key yet: this build runs no status log. The heads of a \
                 status log name its writer and its witnesses by these fingerprints."
            }
            Role::GatewayHandshake => {
                "A gateway whose proxy.versions lists \"4.0\" signs its handshakes of that \
                 version with this key, from its next start. Give its clients this key's \
                 fingerprint and the install's identifier above."
            }
            Role::GatewayClient => {
                "A client of wire 4.0 signs its hello with this key (--fetch-keys). The \
                 gateway's operator adds the line below to authorized_keys, with the name \
                 the client is to have."
            }
            Role::Organization => {
                "This key signs the record of each install. It does not belong on an \
                 install: keep this key store offline, or the key in a hardware module. Give \
                 its fingerprint to whoever checks a record. No command signs a record yet."
            }
            _ => {
                "Nothing uses this key yet: the relay still loads the identity file."
            }
        }
    );
    if role == Role::GatewayClient {
        use base64::{engine::general_purpose, Engine as _};
        let _ = writeln!(
            out,
            "{} {} client=NAME",
            algorithm.name(),
            general_purpose::STANDARD.encode(&key.public)
        );
    }
    Ok(out)
}

/// `--migrate-identity`: copy the two keys of today's identity
/// (`security.proxy_private_key`) into the key store as its legacy pair, each
/// in its own file, unchanged, so that every pin made on the identity still
/// matches the pair.
///
/// The identity file is left where it is: the gateway and the relay still
/// load it. The pair's SLH-DSA key is a legacy key and nothing else: the
/// audit key is a key of its own (`--generate-keys --alg slh-dsa-shake-256s
/// --role audit`).
///
/// It can be run again. A key of the pair that the store already holds is
/// left as it is, and one that is missing is added, so a run that was cut
/// short between the two files is finished by the next. Refused: no identity
/// file, and a store whose legacy keys are not this identity's (the identity
/// file was replaced since they were brought in; nothing is removed here, a
/// key file is taken out by hand). If a key cannot be added, those this run
/// added are taken out again.
pub fn migrate(config: &Config, now: u64) -> Result<String> {
    let path = &config.security.proxy_private_key;
    let identity = PqKeyExchange::load_if_present(path)
        .with_context(|| format!("reading the identity file {path}"))?
        .ok_or_else(|| anyhow!("no identity file at {path}: there is nothing to bring in"))?;
    let not_after = end_of_validity(now, DEFAULT_VALID_DAYS)?;
    let folder = store_folder(config)?;
    let (mut store, made) = open_or_make(&folder)?;

    let pair = [
        (KeyAlg::Falcon512, identity.falcon_pk_bytes()),
        (KeyAlg::SlhDsaShake128f, identity.slh_dsa_pk_bytes()),
    ];
    for held in store.with_role(Role::Legacy) {
        let of_this_identity = pair
            .iter()
            .any(|(algorithm, public)| held.algorithm == *algorithm && held.public == *public);
        if !of_this_identity {
            bail!(
                "the key store folder {} holds a legacy key that is not of the identity at \
                 {path} ({}): the identity file was replaced since a pair was brought in. \
                 Nothing was changed. A key file is not removed by this program: take the \
                 legacy files out by hand, then run this again",
                folder.display(),
                file_name(held)
            );
        }
    }
    let missing: Vec<KeyAlg> = pair
        .iter()
        .map(|(algorithm, _)| *algorithm)
        .filter(|algorithm| {
            !store
                .with_role(Role::Legacy)
                .any(|k| k.algorithm == *algorithm)
        })
        .collect();

    let provider = provider::current();
    let mut added: Vec<PathBuf> = Vec::new();
    let take_out = |added: &[PathBuf]| {
        for file in added {
            let _ = std::fs::remove_file(file);
        }
    };
    for algorithm in &missing {
        let (secret, public) = match algorithm {
            KeyAlg::Falcon512 => (identity.falcon_signing_key(), identity.falcon_pk_bytes()),
            _ => (identity.hash_signing_key(), identity.slh_dsa_pk_bytes()),
        };
        let added_key = provider.export_signing_key(secret).and_then(|secret| {
            store
                .add(&KeyRecord {
                    algorithm: *algorithm,
                    role: Role::Legacy,
                    created: now,
                    not_after,
                    secret,
                    public: public.to_vec(),
                })
                .map(|key| key.file.clone())
        });
        match added_key {
            Ok(file) => added.push(file),
            Err(e) => {
                take_out(&added);
                return Err(e.context(
                    "the identity was not brought in; the key files this run added were taken \
                     out again",
                ));
            }
        }
    }
    // The pin today's clients hold covers the two public keys together: the
    // pair as the store holds it must give that same pin.
    let public_of = |algorithm| {
        store
            .with_role(Role::Legacy)
            .find(|k| k.algorithm == algorithm)
            .map(|k| k.public.clone())
            .expect("a legacy key of each algorithm is in the store by now")
    };
    let pin = compute_identity_fingerprint(
        &public_of(KeyAlg::Falcon512),
        &public_of(KeyAlg::SlhDsaShake128f),
    );
    if pin != identity.identity_fingerprint() {
        take_out(&added);
        bail!(
            "the pair read back from the key store does not give the identity's fingerprint; \
             the key files this run added were taken out again"
        );
    }

    let mut out = String::new();
    heading(&mut out, &store, made);
    let _ = match missing.len() {
        0 => writeln!(
            out,
            "The legacy pair of {path} was in the key store already; nothing was changed:"
        ),
        2 => writeln!(out, "Legacy pair brought in from {path}:"),
        _ => writeln!(
            out,
            "Legacy pair of {path}: one key was in the key store already, the other was added:"
        ),
    };
    // In the order of the identity: the Falcon key, then the SLH-DSA key.
    for (algorithm, _) in &pair {
        let key = store
            .with_role(Role::Legacy)
            .find(|k| k.algorithm == *algorithm)
            .expect("a legacy key of each algorithm is in the store by now");
        describe(&mut out, &store, key, now);
    }
    let _ = writeln!(
        out,
        "Fingerprint of the pair, as today's clients pin it: {}",
        format_fingerprint(&pin)
    );
    let _ = writeln!(
        out,
        "The identity file is left where it is: the gateway and the relay still load it."
    );
    let _ = writeln!(
        out,
        "The pair's SLH-DSA key is not the audit key. That one is made with:\n  \
         --generate-keys --alg slh-dsa-shake-256s --role audit"
    );
    Ok(out)
}

/// `--print-keys`: today's identity file with its fingerprint, then the key
/// store with its identifier and every key in it: role, algorithm, where it
/// stands, fingerprint, the two dates, its file. For the legacy pair, also
/// the fingerprint today's clients pin.
///
/// Opening the store loads and tries every key, so a listing that comes back
/// also says that every key file in the folder is sound.
pub fn list(config: &Config, now: u64) -> Result<String> {
    let mut out = String::new();
    let path = &config.security.proxy_private_key;
    match PqKeyExchange::load_if_present(path)
        .with_context(|| format!("reading the identity file {path}"))?
    {
        Some(identity) => {
            let _ = writeln!(out, "Identity file: {path}");
            let _ = writeln!(
                out,
                "  fingerprint   {}  (what the gateway and the relay use today)",
                format_fingerprint(&identity.identity_fingerprint())
            );
        }
        None => {
            let _ = writeln!(out, "Identity file: none at {path}");
        }
    }
    let Some(folder) = named_folder(config) else {
        let _ = writeln!(
            out,
            "Key store: none named in the configuration (key_store under [security])"
        );
        return Ok(out);
    };
    if folder.symlink_metadata().is_err() {
        let _ = writeln!(out, "Key store: not made yet ({})", folder.display());
        return Ok(out);
    }
    let store = KeyStore::open(&folder)?;
    heading(&mut out, &store, false);
    if store.keys().is_empty() {
        let _ = writeln!(out, "  no key");
    }
    for key in store.keys() {
        describe(&mut out, &store, key, now);
    }
    let legacy = |algorithm| {
        store
            .with_role(Role::Legacy)
            .find(|k| k.algorithm == algorithm)
    };
    if let (Some(falcon), Some(slh)) = (legacy(KeyAlg::Falcon512), legacy(KeyAlg::SlhDsaShake128f))
    {
        let _ = writeln!(
            out,
            "Fingerprint of the legacy pair, as today's clients pin it: {}",
            format_fingerprint(&compute_identity_fingerprint(&falcon.public, &slh.public))
        );
    }
    if !store.keys().is_empty() {
        let _ = writeln!(
            out,
            "Every key above was loaded and tried: it signed, and its public key checked the \
             signature."
        );
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signing::{self, SignSite};

    /// A directory under the system temporary directory, removed on drop.
    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            let dir = std::env::temp_dir().join(format!("pqtg-keycli-{}", uuid::Uuid::new_v4()));
            std::fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }

        fn join(&self, name: &str) -> PathBuf {
            self.0.join(name)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// A configuration whose identity file and key store are in `dir`. The
    /// identity file is `proxy.key` and is not made here; the folder is
    /// `keys` and is not made here either.
    fn config_in(dir: &TempDir) -> Config {
        let mut config = Config::default();
        config.security.proxy_private_key = dir.join("proxy.key").display().to_string();
        config.security.key_store = Some(dir.join("keys").display().to_string());
        config
    }

    /// A new version 1 identity, saved where `config` says today's is.
    fn identity_for(config: &Config) -> PqKeyExchange {
        let identity = PqKeyExchange::new().unwrap();
        identity.save(&config.security.proxy_private_key).unwrap();
        identity
    }

    /// The names in `folder`, in order.
    fn names_in(folder: &Path) -> Vec<String> {
        let mut names: Vec<String> = std::fs::read_dir(folder)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        names.sort();
        names
    }

    fn args(words: &[&str]) -> Vec<String> {
        words.iter().map(|w| (*w).to_owned()).collect()
    }

    const NOW: u64 = 1_800_000_000;

    #[test]
    fn the_command_line_is_read_as_it_is_written_and_nothing_is_guessed() {
        // Not a key command: left to the rest of `main`.
        for other in [
            &[][..],
            &["--generate-keys"],
            &["--print-fingerprint"],
            &["--verify-audit-log", "audit.log"],
            &["--generate-pad", "p", "--pad-keys", "8"],
            &["--alg", "ml-dsa-65"],
        ] {
            assert_eq!(parse(&args(other)).unwrap(), None, "{other:?}");
        }
        // The options in either order; 365 days unless said.
        let made = |algorithm: &str, role: &str, days| {
            Some(KeyCommand::Generate {
                algorithm: algorithm.to_owned(),
                role: role.to_owned(),
                days,
            })
        };
        assert_eq!(
            parse(&args(&[
                "--generate-keys",
                "--alg",
                "ml-dsa-65",
                "--role",
                "gateway-handshake"
            ]))
            .unwrap(),
            made("ml-dsa-65", "gateway-handshake", DEFAULT_VALID_DAYS)
        );
        assert_eq!(DEFAULT_VALID_DAYS, 365);
        assert_eq!(
            parse(&args(&[
                "--generate-keys",
                "--days",
                "30",
                "--role",
                "audit",
                "--alg",
                "slh-dsa-shake-256s"
            ]))
            .unwrap(),
            made("slh-dsa-shake-256s", "audit", 30)
        );
        // The names are not judged here: `generate` refuses what is not one.
        assert_eq!(
            parse(&args(&["--generate-keys", "--alg", "x", "--role", "y"])).unwrap(),
            made("x", "y", DEFAULT_VALID_DAYS)
        );
        assert_eq!(
            parse(&args(&["--migrate-identity"])).unwrap(),
            Some(KeyCommand::Migrate)
        );
        assert_eq!(
            parse(&args(&["--print-keys"])).unwrap(),
            Some(KeyCommand::List)
        );

        // What is refused, and with what words.
        for (words, why) in [
            (&["--generate-keys", "--alg", "ml-dsa-65"][..], "needs both"),
            (&["--generate-keys", "--role", "audit"], "needs both"),
            (&["--generate-keys", "--days", "30"], "needs both"),
            (&["--generate-keys", "ml-dsa-65"], "does not take"),
            (
                &[
                    "--generate-keys",
                    "--alg",
                    "ml-dsa-65",
                    "--role",
                    "audit",
                    "--force",
                ],
                "does not take",
            ),
            (&["--generate-keys", "--alg"], "needs a value"),
            (
                &["--generate-keys", "--alg", "ml-dsa-65", "--role"],
                "needs a value",
            ),
            (
                &[
                    "--generate-keys",
                    "--alg",
                    "a",
                    "--alg",
                    "b",
                    "--role",
                    "audit",
                ],
                "given twice",
            ),
            (
                &[
                    "--generate-keys",
                    "--alg",
                    "a",
                    "--role",
                    "r",
                    "--days",
                    "1",
                    "--days",
                    "1",
                ],
                "given twice",
            ),
            (&["--migrate-identity", "--force"], "takes no argument"),
            (&["--print-keys", "all"], "takes no argument"),
        ] {
            let err = parse(&args(words)).unwrap_err().to_string();
            assert!(err.contains(why), "{words:?}: {err}");
            assert!(err.contains("usage:"), "{words:?}: {err}");
        }
        // A number of days is digits and nothing else.
        for days in [
            "",
            "+3",
            "-1",
            "3.5",
            "1e3",
            " 30",
            "30 ",
            "0x10",
            "thirty",
            "99999999999999999999999",
        ] {
            let err = parse(&args(&[
                "--generate-keys",
                "--alg",
                "ml-dsa-65",
                "--role",
                "audit",
                "--days",
                days,
            ]))
            .unwrap_err()
            .to_string();
            assert!(err.contains("whole number of days"), "{days:?}: {err}");
        }
    }

    #[test]
    fn a_client_key_is_made_with_the_line_for_the_gateways_operator() {
        use base64::{engine::general_purpose, Engine as _};
        let dir = TempDir::new();
        let config = config_in(&dir);
        let said = generate(&config, "falcon-512", "gateway-client", 30, NOW).unwrap();
        let store = KeyStore::open(&dir.join("keys")).unwrap();
        let [key] = store.keys() else {
            panic!("one key was made");
        };
        assert_eq!(
            (key.algorithm, key.role),
            (KeyAlg::Falcon512, Role::GatewayClient)
        );
        // The line is one the gateway's registry reads, once named.
        let line = format!(
            "falcon-512 {} client=NAME",
            general_purpose::STANDARD.encode(&key.public)
        );
        assert!(said.contains(&line), "{said}");
        let registry = crate::policy::ClientRegistry::parse(&format!(
            "{} profile=compact\n",
            line.replace("NAME", "site-7")
        ));
        assert!(registry.refused().is_empty(), "{:?}", registry.refused());
        assert_eq!(registry.key_count(), 1);
        // A client key is of an algorithm a suite signs with, and no other.
        assert!(generate(&config, "ml-dsa-44", "gateway-client", 30, NOW).is_err());
    }

    #[test]
    fn a_key_is_made_in_its_role_written_for_its_owner_and_listed() {
        let dir = TempDir::new();
        let config = config_in(&dir);
        let folder = dir.join("keys");
        let said = generate(&config, "ml-dsa-65", "gateway-handshake", 30, NOW).unwrap();

        let store = KeyStore::open(&folder).unwrap();
        let [key] = store.keys() else {
            panic!("one key was made, the store holds {}", store.keys().len());
        };
        assert_eq!(
            (key.algorithm, key.role),
            (KeyAlg::MlDsa65, Role::GatewayHandshake)
        );
        assert_eq!((key.created, key.not_after), (NOW, NOW + 30 * 86_400));
        // What was printed is what the store holds.
        assert!(said.contains("Key store made: "), "{said}");
        assert!(said.contains(&key.printed_fingerprint()), "{said}");
        assert!(said.contains(&store.printed_install_id()), "{said}");
        assert!(
            said.contains("gateway-handshake key, ml-dsa-65, current"),
            "{said}"
        );
        assert!(
            said.contains("made          2027-01-15 08:00:00 UTC"),
            "{said}"
        );
        assert!(
            said.contains("valid through 2027-02-14 08:00:00 UTC"),
            "{said}"
        );
        // It says what is true today: a gateway that lists wire 4.0 signs
        // with it, and its clients need the fingerprint.
        assert!(said.contains("proxy.versions lists \"4.0\""), "{said}");
        // And it prints no line for authorized_keys: that is a client's.
        assert!(!said.contains("client=NAME"), "{said}");
        // No key byte is printed: the secret key is in the file alone.
        let secret = KeyRecord::read(&key.file).unwrap().secret.clone();
        let hex: String = secret.iter().map(|b| format!("{b:02x}")).collect();
        assert!(!said.contains(&hex[..32]), "{said}");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = |p: &Path| std::fs::metadata(p).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode(&folder), 0o700);
            assert_eq!(mode(&key.file), 0o600);
        }

        // The listing shows it, and the folder as it was found.
        let listed = list(&config, NOW).unwrap();
        assert!(listed.contains("Identity file: none at "), "{listed}");
        assert!(listed.contains(&key.printed_fingerprint()), "{listed}");
        assert!(listed.contains("loaded and tried"), "{listed}");
        assert!(!listed.contains("Key store made"), "{listed}");

        // A second key of the same role and algorithm waits behind the first.
        let second = generate(&config, "ml-dsa-65", "gateway-handshake", 365, NOW + 5).unwrap();
        assert!(
            second.contains("gateway-handshake key, ml-dsa-65, next"),
            "{second}"
        );
        assert!(second.contains("It is not the current"), "{second}");
        assert!(second.contains("Key store: "), "{second}");
        assert_eq!(KeyStore::open(&folder).unwrap().keys().len(), 2);
    }

    #[test]
    fn the_audit_key_is_made_in_category_5_and_nothing_else_is_an_audit_key() {
        let dir = TempDir::new();
        let config = config_in(&dir);
        let said = generate(&config, "slh-dsa-shake-256s", "audit", 365, NOW).unwrap();
        assert!(
            said.contains("audit key, slh-dsa-shake-256s, current"),
            "{said}"
        );
        let store = KeyStore::open(&dir.join("keys")).unwrap();
        let key = store
            .signer(Role::Audit, KeyAlg::SlhDsaShake256s, NOW)
            .expect("the audit key");
        // Loaded, so tried, so it signs a checkpoint.
        let signature =
            signing::sign(key.handle(), b"a checkpoint", SignSite::AuditCheckpoint).unwrap();
        assert!(provider::current()
            .verify(
                KeyAlg::SlhDsaShake256s.sign_algorithm(),
                &key.public,
                b"a checkpoint",
                &signature
            )
            .unwrap());
    }

    /// The default of the next wire version and the status log's two roles:
    /// an `ml-dsa-87` key is made, listed, loaded and signs. A gateway may
    /// hold one beside an `ml-dsa-65` key of the same role: each is the
    /// current key of its own algorithm.
    #[test]
    fn ml_dsa_87_keys_are_made_for_the_handshake_roles_and_the_status_log() {
        let dir = TempDir::new();
        let config = config_in(&dir);
        let roles = [
            ("gateway-handshake", Role::GatewayHandshake),
            ("relay-handshake", Role::RelayHandshake),
            ("status-log-writer", Role::StatusLogWriter),
            ("status-log-witness", Role::StatusLogWitness),
        ];
        for (name, _) in roles {
            let said = generate(&config, "ml-dsa-87", name, 365, NOW).unwrap();
            assert!(
                said.contains(&format!("{name} key, ml-dsa-87, current")),
                "{said}"
            );
        }
        // The lighter key of the same role stands beside it, current too.
        let lighter = generate(&config, "ml-dsa-65", "gateway-handshake", 365, NOW).unwrap();
        assert!(
            lighter.contains("gateway-handshake key, ml-dsa-65, current"),
            "{lighter}"
        );

        let store = KeyStore::open(&dir.join("keys")).unwrap();
        assert_eq!(store.keys().len(), 5);
        for (name, role) in roles {
            let key = store
                .signer(role, KeyAlg::MlDsa87, NOW)
                .unwrap_or_else(|| panic!("the {name} key"));
            assert_eq!(key.public.len(), 2592, "{name}");
            assert!(
                key.printed_fingerprint().starts_with("ml-dsa-87:SHA3-256:"),
                "{name}"
            );
            // Loaded, so tried, so it signs, with a signature of FIPS 204's
            // length for this parameter set.
            let signature =
                signing::sign(key.handle(), b"a message", SignSite::SuiteSignature).unwrap();
            assert_eq!(signature.len(), 4627, "{name}");
            assert!(provider::current()
                .verify(
                    KeyAlg::MlDsa87.sign_algorithm(),
                    &key.public,
                    b"a message",
                    &signature
                )
                .unwrap());
        }
        assert!(store
            .signer(Role::GatewayHandshake, KeyAlg::MlDsa65, NOW)
            .is_some());
        // The status log has no key of the lighter size.
        for role in [Role::StatusLogWriter, Role::StatusLogWitness] {
            assert!(store.signer(role, KeyAlg::MlDsa65, NOW).is_none());
        }
        let listed = list(&config, NOW).unwrap();
        for needle in [
            "  gateway-handshake key, ml-dsa-87, current\n",
            "  gateway-handshake key, ml-dsa-65, current\n",
            "  relay-handshake key, ml-dsa-87, current\n",
            "  status-log-writer key, ml-dsa-87, current\n",
            "  status-log-witness key, ml-dsa-87, current\n",
        ] {
            assert!(listed.contains(needle), "{needle:?} missing in:\n{listed}");
        }
    }

    #[test]
    fn what_cannot_be_made_is_refused_and_nothing_is_made() {
        let dir = TempDir::new();
        let config = config_in(&dir);
        for (algorithm, role, days, why) in [
            (
                "ml-dsa-44",
                "gateway-handshake",
                365,
                "unknown key algorithm",
            ),
            ("ml-dsa-87", "audit", 365, "is not a ml-dsa-87 key"),
            (
                "ml-dsa-65",
                "status-log-writer",
                365,
                "is not a ml-dsa-65 key",
            ),
            (
                "ml-dsa-65",
                "status-log-witness",
                365,
                "is not a ml-dsa-65 key",
            ),
            (
                "ML-DSA-65",
                "gateway-handshake",
                365,
                "unknown key algorithm",
            ),
            ("", "audit", 365, "unknown key algorithm"),
            ("ml-dsa-65", "gateway", 365, "unknown key role"),
            ("ml-dsa-65", "", 365, "unknown key role"),
            ("falcon-512", "legacy", 365, "a legacy key is not made"),
            (
                "slh-dsa-shake-128f",
                "legacy",
                365,
                "a legacy key is not made",
            ),
            ("ml-dsa-65", "audit", 365, "is not a ml-dsa-65 key"),
            ("ml-dsa-65", "status-log", 365, "unknown key role"),
            ("ml-dsa-65", "organization", 365, "is not a ml-dsa-65 key"),
            (
                "slh-dsa-shake-128f",
                "organization",
                365,
                "is not a slh-dsa-shake-128f key",
            ),
            (
                "falcon-512",
                "status-log-writer",
                365,
                "is not a falcon-512 key",
            ),
            (
                "slh-dsa-shake-256s",
                "status-log-witness",
                365,
                "is not a slh-dsa-shake-256s key",
            ),
            ("falcon-512", "audit", 365, "is not a falcon-512 key"),
            (
                "slh-dsa-shake-128f",
                "audit",
                365,
                "is not a slh-dsa-shake-128f key",
            ),
            (
                "slh-dsa-shake-256s",
                "status-log-writer",
                365,
                "is not a slh-dsa-shake-256s key",
            ),
            (
                "slh-dsa-shake-256s",
                "relay-handshake",
                365,
                "is not a slh-dsa-shake-256s key",
            ),
            (
                "slh-dsa-shake-128f",
                "relay-handshake",
                365,
                "is not a slh-dsa-shake-128f key",
            ),
            ("ml-dsa-65", "gateway-handshake", 0, "from 1 to 3650 days"),
            (
                "ml-dsa-65",
                "gateway-handshake",
                3_651,
                "from 1 to 3650 days",
            ),
            (
                "ml-dsa-65",
                "gateway-handshake",
                u64::MAX,
                "from 1 to 3650 days",
            ),
        ] {
            let err = generate(&config, algorithm, role, days, NOW).unwrap_err();
            assert!(
                format!("{err:#}").contains(why),
                "{algorithm} as {role} for {days} days: {err:#}"
            );
        }
        // A clock at the end of time.
        let err = generate(&config, "ml-dsa-65", "gateway-handshake", 1, u64::MAX).unwrap_err();
        assert!(format!("{err:#}").contains("no end of validity"), "{err:#}");
        // No folder was made by any of them.
        assert_eq!(names_in(&dir.0), Vec::<String>::new());

        // No folder named: said, for the two commands that need one.
        let mut unnamed = config_in(&dir);
        for none in [None, Some(String::new()), Some("  ".to_owned())] {
            unnamed.security.key_store = none;
            let err = generate(&unnamed, "ml-dsa-65", "gateway-handshake", 365, NOW).unwrap_err();
            assert!(
                format!("{err:#}").contains("names no key store folder"),
                "{err:#}"
            );
            identity_for(&unnamed);
            let err = migrate(&unnamed, NOW).unwrap_err();
            assert!(
                format!("{err:#}").contains("names no key store folder"),
                "{err:#}"
            );
            std::fs::remove_file(dir.join("proxy.key")).unwrap();
        }
        assert_eq!(names_in(&dir.0), Vec::<String>::new());

        // The folder above the key store must exist: it is not made too.
        let mut deep = config_in(&dir);
        deep.security.key_store = Some(dir.join("no/such/keys").display().to_string());
        let err = generate(&deep, "ml-dsa-65", "gateway-handshake", 365, NOW).unwrap_err();
        assert!(
            format!("{err:#}").contains("making the key store folder"),
            "{err:#}"
        );
        assert_eq!(names_in(&dir.0), Vec::<String>::new());
    }

    #[test]
    fn today_s_identity_is_brought_in_as_the_legacy_pair_and_its_pin_stays() {
        let dir = TempDir::new();
        let config = config_in(&dir);
        let identity = identity_for(&config);
        let file_before = std::fs::read(dir.join("proxy.key")).unwrap();
        let pin = format_fingerprint(&identity.identity_fingerprint());

        let said = migrate(&config, NOW).unwrap();

        // The pair is in the store, each key in its own file, as legacy keys
        // and as nothing else.
        let store = KeyStore::open(&dir.join("keys")).unwrap();
        assert_eq!(store.keys().len(), 2);
        let of = |algorithm| {
            store
                .with_role(Role::Legacy)
                .find(|k| k.algorithm == algorithm)
                .expect("a legacy key of this algorithm")
        };
        let (falcon, slh) = (of(KeyAlg::Falcon512), of(KeyAlg::SlhDsaShake128f));
        assert_eq!(falcon.public, identity.falcon_pk_bytes());
        assert_eq!(slh.public, identity.slh_dsa_pk_bytes());
        assert_eq!(store.with_role(Role::Audit).count(), 0);
        for key in [falcon, slh] {
            assert_eq!(
                (key.created, key.not_after),
                (NOW, NOW + DEFAULT_VALID_DAYS * 86_400)
            );
        }
        // They are the same keys: what each signs verifies under the
        // identity's public key.
        let message = b"signed by the key in the store";
        let signature = signing::sign(falcon.handle(), message, SignSite::LibraryCaller).unwrap();
        assert!(
            PqKeyExchange::verify_falcon(message, &signature, identity.falcon_pk_bytes()).unwrap()
        );
        let signature = signing::sign(slh.handle(), message, SignSite::LibraryCaller).unwrap();
        assert!(
            PqKeyExchange::verify_slh_dsa(message, &signature, identity.slh_dsa_pk_bytes())
                .unwrap()
        );
        // The pin today's clients hold is the pair's.
        assert_eq!(
            format_fingerprint(&compute_identity_fingerprint(&falcon.public, &slh.public)),
            pin
        );
        assert!(
            said.contains(&format!("as today's clients pin it: {pin}")),
            "{said}"
        );
        assert!(said.contains("Legacy pair brought in from"), "{said}");
        assert!(said.contains("is not the audit key"), "{said}");
        // The Falcon key is shown first, as in the identity.
        assert!(
            said.find("legacy key, falcon-512").unwrap()
                < said.find("legacy key, slh-dsa-shake-128f").unwrap(),
            "{said}"
        );
        // The identity file is as it was, and still loads.
        assert_eq!(std::fs::read(dir.join("proxy.key")).unwrap(), file_before);
        assert!(
            said.contains("The identity file is left where it is"),
            "{said}"
        );

        // The listing shows the file, the pair and the same pin twice.
        let listed = list(&config, NOW).unwrap();
        assert_eq!(listed.matches(pin.as_str()).count(), 2, "{listed}");
        assert!(listed.contains("legacy key, falcon-512\n"), "{listed}");
        assert!(
            listed.contains("legacy key, slh-dsa-shake-128f\n"),
            "{listed}"
        );
        // A year and a second later the pair is shown as ended. Nothing is
        // refused: what an ended key may still do is for its user to say.
        let later = list(&config, NOW + DEFAULT_VALID_DAYS * 86_400 + 1).unwrap();
        assert_eq!(later.matches(", ended\n").count(), 2, "{later}");
    }

    #[test]
    fn bringing_the_identity_in_again_changes_nothing_and_finishes_a_run_cut_short() {
        let dir = TempDir::new();
        let config = config_in(&dir);
        let identity = identity_for(&config);
        let folder = dir.join("keys");
        migrate(&config, NOW).unwrap();
        let names = names_in(&folder);
        assert_eq!(names.len(), 3, "{names:?}"); // two keys and the identifier
        let bytes_of = |name: &String| std::fs::read(folder.join(name)).unwrap();
        let before: Vec<Vec<u8>> = names.iter().map(bytes_of).collect();

        // Again, later: no error, and no byte of the folder changes.
        let again = migrate(&config, NOW + 1_000).unwrap();
        assert!(
            again.contains("was in the key store already; nothing was changed"),
            "{again}"
        );
        assert_eq!(names_in(&folder), names);
        assert_eq!(names.iter().map(bytes_of).collect::<Vec<_>>(), before);

        // A run cut short between the two files leaves one key. The next
        // run adds the other, and the pair gives the identity's pin again.
        for cut in ["legacy-falcon-512-", "legacy-slh-dsa-shake-128f-"] {
            let gone = names.iter().find(|n| n.starts_with(cut)).unwrap();
            std::fs::remove_file(folder.join(gone)).unwrap();
            let finished = migrate(&config, NOW + 2_000).unwrap();
            assert!(
                finished.contains("one key was in the key store already, the other was added"),
                "{finished}"
            );
            assert_eq!(names_in(&folder), names);
            let store = KeyStore::open(&folder).unwrap();
            let public = |algorithm| {
                store
                    .with_role(Role::Legacy)
                    .find(|k| k.algorithm == algorithm)
                    .unwrap()
                    .public
                    .clone()
            };
            assert_eq!(
                compute_identity_fingerprint(
                    &public(KeyAlg::Falcon512),
                    &public(KeyAlg::SlhDsaShake128f)
                ),
                identity.identity_fingerprint()
            );
        }
    }

    #[test]
    fn a_store_with_another_identity_s_pair_is_refused_and_left_as_it_is() {
        let dir = TempDir::new();
        let config = config_in(&dir);
        identity_for(&config);
        let folder = dir.join("keys");
        migrate(&config, NOW).unwrap();
        let names = names_in(&folder);

        // The identity file is replaced by a new identity.
        std::fs::remove_file(dir.join("proxy.key")).unwrap();
        identity_for(&config);
        let err = migrate(&config, NOW + 10).unwrap_err();
        let err = format!("{err:#}");
        assert!(
            err.contains("holds a legacy key that is not of the identity"),
            "{err}"
        );
        assert!(err.contains("Nothing was changed"), "{err}");
        assert_eq!(names_in(&folder), names);

        // One key of the old pair alone is refused the same way: the new
        // identity's keys are not added beside it.
        let gone = names
            .iter()
            .find(|n| n.starts_with("legacy-falcon-512-"))
            .unwrap();
        std::fs::remove_file(folder.join(gone)).unwrap();
        let left = names_in(&folder);
        let err = migrate(&config, NOW + 20).unwrap_err();
        assert!(
            format!("{err:#}").contains("holds a legacy key that is not of the identity"),
            "{err:#}"
        );
        assert_eq!(names_in(&folder), left);
    }

    #[test]
    fn with_no_identity_file_nothing_is_brought_in_and_no_folder_is_made() {
        let dir = TempDir::new();
        let config = config_in(&dir);
        let err = migrate(&config, NOW).unwrap_err();
        assert!(
            format!("{err:#}").contains("no identity file at"),
            "{err:#}"
        );
        assert_eq!(names_in(&dir.0), Vec::<String>::new());

        // An identity file that group or others can read is not read.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            identity_for(&config);
            let file = dir.join("proxy.key");
            std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o644)).unwrap();
            let err = migrate(&config, NOW).unwrap_err();
            assert!(
                format!("{err:#}").contains("reading the identity file"),
                "{err:#}"
            );
            assert_eq!(names_in(&dir.0), ["proxy.key"]);
        }
    }

    #[test]
    fn the_listing_says_what_is_there_and_where_each_key_stands() {
        let dir = TempDir::new();
        let mut config = config_in(&dir);

        // Nothing yet.
        let listed = list(&config, NOW).unwrap();
        assert!(listed.contains("Identity file: none at "), "{listed}");
        assert!(listed.contains("Key store: not made yet ("), "{listed}");
        // No folder named.
        config.security.key_store = None;
        let listed = list(&config, NOW).unwrap();
        assert!(
            listed.contains("Key store: none named in the configuration"),
            "{listed}"
        );
        // Listing makes nothing.
        assert_eq!(names_in(&dir.0), Vec::<String>::new());

        // Two keys of one role and algorithm: the first for a day, the
        // second for ten.
        let config = config_in(&dir);
        generate(&config, "falcon-512", "relay-handshake", 1, NOW).unwrap();
        generate(&config, "falcon-512", "relay-handshake", 10, NOW + 60).unwrap();
        let standings = |now: u64| -> Vec<String> {
            list(&config, now)
                .unwrap()
                .lines()
                .filter(|l| l.starts_with("  relay-handshake key, falcon-512"))
                .map(|l| {
                    l.trim_start_matches("  relay-handshake key, falcon-512")
                        .to_owned()
                })
                .collect()
        };
        assert_eq!(standings(NOW + 120), [", current", ", next"]);
        // The first key's last second, then the one after it.
        assert_eq!(standings(NOW + 86_400), [", current", ", next"]);
        assert_eq!(standings(NOW + 86_401), [", ended", ", current"]);
        // When both have ended, none is current.
        assert_eq!(
            standings(NOW + 60 + 10 * 86_400 + 1),
            [", ended", ", ended"]
        );

        // An empty store says so.
        let empty = TempDir::new();
        let config = config_in(&empty);
        KeyStore::create(&empty.join("keys")).unwrap();
        let listed = list(&config, NOW).unwrap();
        assert!(listed.contains("  no key\n"), "{listed}");
        assert!(!listed.contains("loaded and tried"), "{listed}");

        // A folder that is not a key store is refused, not listed.
        let other = TempDir::new();
        let config = config_in(&other);
        std::fs::create_dir(other.join("keys")).unwrap();
        assert!(list(&config, NOW).is_err());
        assert!(generate(&config, "ml-dsa-65", "gateway-handshake", 365, NOW).is_err());
        assert_eq!(names_in(&other.join("keys")), Vec::<String>::new());
    }

    #[test]
    fn a_time_is_printed_in_utc_to_the_second() {
        assert_eq!(printed_time(0), "1970-01-01 00:00:00 UTC");
        assert_eq!(printed_time(NOW), "2027-01-15 08:00:00 UTC");
        assert_eq!(printed_time(1_794_700_800), "2026-11-15 00:00:00 UTC");
        // A time the calendar does not reach is still printed.
        assert_eq!(
            printed_time(u64::MAX),
            format!("second {} since 1970", u64::MAX)
        );
    }
}
