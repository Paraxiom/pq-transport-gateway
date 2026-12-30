//! The record commands of the command line, over the record of an install
//! (`src/install_record.rs`).
//!
//! Three commands, for three places. Each is a function here that returns
//! what the command prints, so that the tests call them without starting a
//! process:
//!
//! - `--print-install-request`, on an install: what the install states
//!   about itself, its identifier and its keys, for its organization to
//!   vouch for ([`request`]). It prints the request and nothing else, so
//!   its output can be sent to a file;
//! - `--sign-install-record REQUEST --name NAME --out RECORD [--days N]
//!   [--sae A,B] [--key-manager K] [--after PREVIOUS]`, where the
//!   organization's key is: the organization says the rest, signs, and the
//!   record is written as a new file ([`sign_record`]);
//! - `--check-install-record RECORD --organization FINGERPRINT [--after
//!   PREVIOUS]`, anywhere: is this a record that organization signed, and
//!   does it hold now ([`check_record`]). It reads no key store and no
//!   configuration, and makes no signature.
//!
//! **Who says what.** The install says what only it knows. The organization
//! says everything else at the moment it signs: its own key, the serial and
//! the record before, the two dates, the name, the SAE IDs, the key
//! manager. No field of a record has two sources.
//!
//! **What the organization remembers** is the files it keeps. The first
//! record of an install has serial 1. The next is signed with `--after` and
//! the record before it, which is checked first, and gets the next serial.
//! Nothing here stops an organization from signing two first records for
//! one install: until the status log lists record identifiers, the
//! operator's files are the memory.
//!
//! **Not here.** A proof that the install holds the keys its request lists:
//! whoever brings the request to the organization answers for that. Whether
//! a record was revoked since it was signed: the status log's part. A
//! change of the organization's own key.

use crate::config::Config;
use crate::install_record::{
    self, InstallRecord, InstallRequest, RecordError, SignedRecord, ORGANIZATION_ALGORITHM,
};
use crate::keycli::{printed_time, DEFAULT_VALID_DAYS, MAX_VALID_DAYS};
use crate::keystore::{self, KeyStore, Role};
use crate::statuslog::hex;
use anyhow::{anyhow, bail, Context, Result};
use std::fmt::Write as _;
use std::io::Read as _;
use std::path::{Path, PathBuf};

const DAY: u64 = 86_400;

/// The longest request file that is read: a request of the most keys is
/// under 4 KiB.
const MAX_REQUEST_BYTES: u64 = 64 * 1024;

/// The longest record file that is read: a record is about 41 KiB, most of
/// it the signature.
const MAX_RECORD_BYTES: u64 = 256 * 1024;

/// What the commands say when their options are not understood.
pub const USAGE: &str = "\
usage:
  pq-qkd-proxy --print-install-request
      on an install: print what it asks its organization to vouch for, its identifier and
      the keys of its key store that have not ended. Send the output to a file
  pq-qkd-proxy --sign-install-record REQUEST --name NAME --out RECORD
               [--days N] [--sae ID,ID] [--key-manager NAME] [--after PREVIOUS]
      where the organization's key is: sign the record of the install whose request is the
      file REQUEST, and write it as the new file RECORD
      NAME: a name for the install; N: days the record holds, from 1 to 3650, 365 unless given
      --sae: the SAE IDs the install serves; --key-manager: the key manager it stands in front of
      --after: the record of this install signed before this one; without it, a first record
  pq-qkd-proxy --check-install-record RECORD --organization FINGERPRINT [--after PREVIOUS]
      anywhere: check that the file RECORD is a record signed by the organization key with this
      fingerprint (slh-dsa-shake-256s:SHA3-256:...), and that it holds now
      --after: check too that it follows the record PREVIOUS
The first two read the key store the daemon's configuration names (key_store under [security]
in the file PQ_QKD_PROXY_CONFIG names, or /etc/pq-qkd-proxy/config.toml). The third reads only
the files it is given.";

/// What `--sign-install-record` was asked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignOptions {
    /// The install's request, a file.
    pub request: PathBuf,
    /// The name the organization gives the install.
    pub name: String,
    /// Where the record is written, as a new file.
    pub out: PathBuf,
    /// How many days the record holds.
    pub days: u64,
    /// The SAE IDs the install serves.
    pub sae_ids: Vec<String>,
    /// The key manager it stands in front of.
    pub key_manager: Option<String>,
    /// The record of this install signed before this one.
    pub after: Option<PathBuf>,
}

/// One of the record commands, as the command line asked for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordCommand {
    /// `--print-install-request`.
    Request,
    /// `--sign-install-record REQUEST ...`.
    Sign(SignOptions),
    /// `--check-install-record RECORD --organization FINGERPRINT [--after
    /// PREVIOUS]`.
    Check {
        record: PathBuf,
        organization: String,
        after: Option<PathBuf>,
    },
}

/// The file a command names first, and the options after it.
fn file_first<'a>(command: &str, rest: &'a [String]) -> Result<(&'a String, &'a [String])> {
    match rest.split_first() {
        Some((file, options)) if !file.starts_with("--") => Ok((file, options)),
        _ => bail!("{command} names a file first\n{USAGE}"),
    }
}

/// The options after a command's file: each is a name of `allowed` and a
/// value, and none is given twice.
fn options<'a>(
    command: &str,
    rest: &'a [String],
    allowed: &[&str],
) -> Result<Vec<(&'a str, &'a str)>> {
    let mut found: Vec<(&str, &str)> = Vec::new();
    let mut rest = rest.iter();
    while let Some(option) = rest.next() {
        if !allowed.contains(&option.as_str()) {
            bail!("{command} does not take {option:?}\n{USAGE}");
        }
        let value = rest
            .next()
            .ok_or_else(|| anyhow!("{option} needs a value\n{USAGE}"))?;
        if found.iter().any(|(name, _)| name == option) {
            bail!("{option} is given twice\n{USAGE}");
        }
        found.push((option, value));
    }
    Ok(found)
}

/// The value of the option `name`, if it was given.
fn value_of<'a>(found: &[(&'a str, &'a str)], name: &str) -> Option<&'a str> {
    found
        .iter()
        .find(|(option, _)| *option == name)
        .map(|(_, value)| *value)
}

/// Read the arguments that follow the program's name.
///
/// `Ok(None)` when they are not one of the commands here. An error when the
/// first argument is one of the commands and the rest is not understood:
/// nothing is guessed, and an option given twice or left without its value
/// is refused. What the values say is judged when the command runs.
pub fn parse(args: &[String]) -> Result<Option<RecordCommand>> {
    let Some((first, rest)) = args.split_first() else {
        return Ok(None);
    };
    match first.as_str() {
        "--print-install-request" => {
            if let Some(extra) = rest.first() {
                bail!("{first} takes no argument, and got {extra:?}\n{USAGE}");
            }
            Ok(Some(RecordCommand::Request))
        }
        "--sign-install-record" => {
            let (request, rest) = file_first(first, rest)?;
            let found = options(
                first,
                rest,
                &[
                    "--name",
                    "--out",
                    "--days",
                    "--sae",
                    "--key-manager",
                    "--after",
                ],
            )?;
            let (Some(name), Some(out)) = (value_of(&found, "--name"), value_of(&found, "--out"))
            else {
                bail!("{first} needs both --name and --out\n{USAGE}");
            };
            let days = match value_of(&found, "--days") {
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
            Ok(Some(RecordCommand::Sign(SignOptions {
                request: PathBuf::from(request),
                name: name.to_owned(),
                out: PathBuf::from(out),
                days,
                sae_ids: value_of(&found, "--sae")
                    .map(|ids| ids.split(',').map(str::to_owned).collect())
                    .unwrap_or_default(),
                key_manager: value_of(&found, "--key-manager").map(str::to_owned),
                after: value_of(&found, "--after").map(PathBuf::from),
            })))
        }
        "--check-install-record" => {
            let (record, rest) = file_first(first, rest)?;
            let found = options(first, rest, &["--organization", "--after"])?;
            let Some(organization) = value_of(&found, "--organization") else {
                bail!(
                    "{first} needs --organization: a record is checked against the fingerprint \
                     of the organization key you trust, not against the key it carries\n{USAGE}"
                );
            };
            Ok(Some(RecordCommand::Check {
                record: PathBuf::from(record),
                organization: organization.to_owned(),
                after: value_of(&found, "--after").map(PathBuf::from),
            }))
        }
        _ => Ok(None),
    }
}

/// Does this command open a key store, and so load keys, each of which
/// signs once when it is loaded? The binary looks for a signing fault
/// record before it runs one that does.
pub fn opens_a_key_store(command: &RecordCommand) -> bool {
    !matches!(command, RecordCommand::Check { .. })
}

/// Run `command` at the time `now` (seconds since 1970-01-01 00:00:00 UTC),
/// and return what it prints. `config` is the daemon's configuration, for
/// the two commands that read a key store; the third does not look at it.
pub fn run(config: Option<&Config>, command: &RecordCommand, now: u64) -> Result<String> {
    let configured = || {
        config.ok_or_else(|| anyhow!("this command reads the key store the configuration names"))
    };
    match command {
        RecordCommand::Request => request(configured()?, now),
        RecordCommand::Sign(options) => sign_record(configured()?, options, now),
        RecordCommand::Check {
            record,
            organization,
            after,
        } => check_record(record, organization, after.as_deref(), now),
    }
}

/// The key store the configuration names, opened. These commands make no
/// key store.
fn open_store(config: &Config) -> Result<KeyStore> {
    let folder = config
        .security
        .key_store
        .as_deref()
        .filter(|folder| !folder.trim().is_empty())
        .map(PathBuf::from)
        .ok_or_else(|| {
            anyhow!("the configuration names no key store folder: set key_store under [security]")
        })?;
    KeyStore::open(&folder)
}

/// The text of the file at `path`, which is at most `most` bytes long.
fn read_file(path: &Path, what: &str, most: u64) -> Result<String> {
    let said = || format!("reading the {what} {}", path.display());
    let file = std::fs::File::open(path).with_context(said)?;
    let mut bytes = Vec::new();
    // One byte more than allowed, so that a longer file is seen as one.
    file.take(most + 1)
        .read_to_end(&mut bytes)
        .with_context(said)?;
    if bytes.len() as u64 > most {
        bail!(
            "the {what} {} is more than {most} bytes long: it is not one",
            path.display()
        );
    }
    String::from_utf8(bytes).map_err(|_| anyhow!("the {what} {} is not text", path.display()))
}

/// The record in the file at `path`, read and not yet verified.
fn read_record(path: &Path, what: &str) -> Result<SignedRecord> {
    let text = read_file(path, what, MAX_RECORD_BYTES)?;
    SignedRecord::from_json(&text).map_err(|why| anyhow!("the {what} {}: {why}", path.display()))
}

/// `signed` is a record of the organization whose key has the fingerprint
/// `organization`.
fn verified(signed: &SignedRecord, organization: &[u8; 32], what: &str) -> Result<()> {
    signed.verify_pinned(organization).map_err(|why| match why {
        RecordError::WrongOrganization => anyhow!(
            "{what} names the organization key {}, and it is checked against {}",
            signed.record.printed_organization(),
            keystore::format_fingerprint(ORGANIZATION_ALGORITHM, organization)
        ),
        other => anyhow!("{what}: {other}"),
    })
}

/// Write `bytes` as the new file `path`: never over another file.
fn write_new(path: &Path, bytes: &[u8]) -> Result<()> {
    use std::io::Write as _;
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .with_context(|| {
            format!(
                "could not make {}: a record is written as a new file, never over another",
                path.display()
            )
        })?;
    if let Err(e) = file.write_all(bytes).and_then(|()| file.sync_all()) {
        drop(file);
        let _ = std::fs::remove_file(path);
        return Err(anyhow!(e).context(format!("could not write {}", path.display())));
    }
    Ok(())
}

/// What the commands print about a record.
fn describe(out: &mut String, record: &InstallRecord) {
    let _ = writeln!(out, "  record        {}", hex(&record.id()));
    let _ = writeln!(out, "  organization  {}", record.printed_organization());
    let _ = writeln!(out, "  install       {}", hex(&record.install_id));
    let _ = writeln!(out, "  name          {}", record.name);
    match &record.parent {
        None => {
            let _ = writeln!(
                out,
                "  serial        {} (the first record of this install)",
                record.serial
            );
        }
        Some(parent) => {
            let _ = writeln!(
                out,
                "  serial        {}, after the record {}",
                record.serial,
                hex(parent)
            );
        }
    }
    let _ = writeln!(out, "  holds from    {}", printed_time(record.issued_at));
    let _ = writeln!(out, "  holds through {}", printed_time(record.not_after));
    let _ = writeln!(out, "  keys");
    for key in &record.keys {
        let _ = writeln!(
            out,
            "      {} {}, valid through {}",
            key.role.name(),
            key.printed_fingerprint(),
            printed_time(key.not_after)
        );
    }
    let _ = writeln!(
        out,
        "  SAE IDs       {}",
        if record.sae_ids.is_empty() {
            "none".to_owned()
        } else {
            record.sae_ids.join(", ")
        }
    );
    let _ = writeln!(
        out,
        "  key manager   {}",
        record.key_manager.as_deref().unwrap_or("none")
    );
}

/// `--print-install-request`: what the install whose key store the
/// configuration names asks its organization to vouch for, at `now`. The
/// written request and a line end, nothing else.
///
/// Refused: no key store, and a key store with no key that a record lists
/// (an organization's own store, or one whose keys have all ended).
pub fn request(config: &Config, now: u64) -> Result<String> {
    let store = open_store(config)?;
    let mut written = InstallRequest::of_store(&store, now)?.to_json();
    written.push('\n');
    Ok(written)
}

/// `--sign-install-record`: make the record of the install whose request is
/// `options.request`, sign it with the organization key of the key store
/// the configuration names, and write it as the new file `options.out`.
///
/// The record is dated `now` and holds `options.days` days. Without
/// `options.after` it is the install's first record. With it, the record
/// given is checked against this store's organization key, and the new one
/// follows it: the same install, the next serial, that record as parent.
///
/// Refused before any signature: a validity of no day or of more than
/// [`MAX_VALID_DAYS`]; something already at `options.out`; a store with no
/// organization key that has not ended; a request that is not one, or one
/// of whose keys has ended; a previous record that is not this
/// organization's or not this install's; a name, an SAE ID or a key manager
/// that a record does not take. A record that does not verify once signed
/// is not written.
pub fn sign_record(config: &Config, options: &SignOptions, now: u64) -> Result<String> {
    if options.days == 0 || options.days > MAX_VALID_DAYS {
        bail!(
            "a record holds from 1 to {MAX_VALID_DAYS} days, not {}",
            options.days
        );
    }
    let not_after = options
        .days
        .checked_mul(DAY)
        .and_then(|seconds| now.checked_add(seconds))
        .ok_or_else(|| anyhow!("the clock reads {now}: no end of validity fits after it"))?;
    if options.out.symlink_metadata().is_ok() {
        bail!(
            "there is already something at {}: a record is written as a new file, never over \
             another",
            options.out.display()
        );
    }

    let store = open_store(config)?;
    let organization = store
        .signer(Role::Organization, ORGANIZATION_ALGORITHM, now)
        .ok_or_else(|| {
            anyhow!(
                "the key store {} holds no organization key that has not ended. An \
                 organization key is made with --generate-keys --alg {} --role organization, \
                 in a key store of its own, not on an install",
                store.folder().display(),
                ORGANIZATION_ALGORITHM.name()
            )
        })?;

    let text = read_file(&options.request, "request", MAX_REQUEST_BYTES)?;
    let request = InstallRequest::from_json(&text)
        .map_err(|why| anyhow!("the request {}: {why}", options.request.display()))?;

    let previous = match &options.after {
        None => None,
        Some(path) => {
            let previous = read_record(path, "record given with --after")?;
            verified(
                &previous,
                &organization.fingerprint,
                "the record given with --after",
            )
            .context(
                "a record follows one that the same organization key signed (a change of the \
                 organization's key is not built yet)",
            )?;
            Some(previous)
        }
    };
    let (serial, parent) = match &previous {
        None => (1, None),
        Some(previous) => (
            previous.record.serial.checked_add(1).ok_or_else(|| {
                anyhow!("the record given with --after has the last serial there is")
            })?,
            Some(previous.record.id()),
        ),
    };

    let record = install_record::record_for_request(
        &request,
        organization.fingerprint,
        &options.name,
        serial,
        parent,
        now,
        not_after,
        options.sae_ids.clone(),
        options.key_manager.clone(),
    )
    .context("no record is signed")?;
    if let Some(previous) = &previous {
        record
            .follows(&previous.record)
            .map_err(|why| anyhow!("no record is signed: {why}"))?;
    }

    let signed = install_record::sign(organization, record)?;
    // Nothing is handed out that would not pass the check it is meant for.
    verified(&signed, &organization.fingerprint, "the record just signed")
        .context("nothing is written")?;
    let mut written = signed.to_json();
    written.push('\n');
    write_new(&options.out, written.as_bytes())?;

    let mut out = String::new();
    let _ = writeln!(out, "Record signed: {}", options.out.display());
    describe(&mut out, &signed.record);
    let _ = writeln!(
        out,
        "Whoever checks it needs the organization's fingerprint, from you and not from the \
         record:"
    );
    let _ = writeln!(
        out,
        "  pq-qkd-proxy --check-install-record {} --organization {}",
        options.out.display(),
        organization.printed_fingerprint()
    );
    let _ = writeln!(
        out,
        "The request carried no proof that the install holds these keys: whoever brought it \
         answers for that."
    );
    let _ = writeln!(
        out,
        "Keep this file: the install's next record is signed with --after it."
    );
    Ok(out)
}

/// `--check-install-record`: is the file `record` a record signed by the
/// organization key whose fingerprint is `organization`, and does it hold at
/// `now`? With `after`, also: is that file a record of the same
/// organization, and does `record` follow it?
///
/// An error for everything else: a fingerprint that is not one of an
/// organization key, a file that is not a record, another organization, a
/// signature that does not verify, a record that does not follow, and a
/// record that does not hold at `now`.
pub fn check_record(
    record: &Path,
    organization: &str,
    after: Option<&Path>,
    now: u64,
) -> Result<String> {
    let (algorithm, pinned) = keystore::parse_fingerprint(organization)
        .with_context(|| format!("--organization {organization:?}"))?;
    if algorithm != ORGANIZATION_ALGORITHM {
        bail!(
            "--organization {organization:?} is the fingerprint of a {} key, and an \
             organization key is {}",
            algorithm.name(),
            ORGANIZATION_ALGORITHM.name()
        );
    }
    let signed = read_record(record, "record")?;
    verified(&signed, &pinned, "the record")?;
    let previous = match after {
        None => None,
        Some(path) => {
            let previous = read_record(path, "record given with --after")?;
            verified(&previous, &pinned, "the record given with --after")?;
            signed
                .record
                .follows(&previous.record)
                .map_err(|why| anyhow!("the record is the organization's, and {why}"))?;
            Some(previous)
        }
    };
    signed.record.valid_at(now).map_err(|why| {
        anyhow!("the record is the organization's, and it does not hold now: {why}")
    })?;

    let mut out = String::new();
    let _ = writeln!(out, "Record verified: {}", record.display());
    let _ = writeln!(
        out,
        "  signed by the organization key given, and it holds now ({})",
        printed_time(now)
    );
    describe(&mut out, &signed.record);
    if let Some(previous) = &previous {
        let _ = writeln!(
            out,
            "  it follows the record {} given with --after",
            hex(&previous.record.id())
        );
    }
    let _ = writeln!(
        out,
        "Not checked: whether the record was revoked since it was signed, and whether it is \
         the install's latest."
    );
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keycli;

    /// A directory under the system temporary directory, removed on drop.
    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            let dir = std::env::temp_dir().join(format!("pqtg-recordcli-{}", uuid::Uuid::new_v4()));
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

    const NOW: u64 = 1_800_000_000;
    const YEAR: u64 = 365 * DAY;

    fn args(words: &[&str]) -> Vec<String> {
        words.iter().map(|w| (*w).to_owned()).collect()
    }

    /// A configuration whose key store is the folder `keys` of `dir`.
    fn config_in(dir: &TempDir) -> Config {
        let mut config = Config::default();
        config.security.proxy_private_key = dir.join("proxy.key").display().to_string();
        config.security.key_store = Some(dir.join("keys").display().to_string());
        config
    }

    /// An organization with its key, and an install with two keys, each in
    /// a folder of its own, and a third folder for the files that travel.
    struct Bench {
        _org_dir: TempDir,
        _install_dir: TempDir,
        files: TempDir,
        org: Config,
        install: Config,
        /// The organization key's fingerprint, as it is printed.
        organization: String,
    }

    impl Bench {
        fn new() -> Self {
            let org_dir = TempDir::new();
            let install_dir = TempDir::new();
            let org = config_in(&org_dir);
            let install = config_in(&install_dir);
            keycli::generate(&org, "slh-dsa-shake-256s", "organization", 3650, NOW - DAY).unwrap();
            keycli::generate(&install, "ml-dsa-87", "gateway-handshake", 365, NOW - DAY).unwrap();
            keycli::generate(&install, "ml-dsa-65", "relay-handshake", 365, NOW - DAY).unwrap();
            let organization = open_store(&org)
                .unwrap()
                .signer(Role::Organization, ORGANIZATION_ALGORITHM, NOW)
                .unwrap()
                .printed_fingerprint();
            Self {
                _org_dir: org_dir,
                _install_dir: install_dir,
                files: TempDir::new(),
                org,
                install,
                organization,
            }
        }

        /// The install's request at `now`, written to the file `name`.
        fn request(&self, name: &str, now: u64) -> PathBuf {
            let path = self.files.join(name);
            std::fs::write(&path, request(&self.install, now).unwrap()).unwrap();
            path
        }

        /// What the organization is asked for `request`, to write `out`.
        fn options(&self, request: &Path, out: &str) -> SignOptions {
            SignOptions {
                request: request.to_path_buf(),
                name: "site-a-gateway".into(),
                out: self.files.join(out),
                days: 365,
                sae_ids: vec!["sae-b".into(), "sae-a".into()],
                key_manager: Some("kme-site-a".into()),
                after: None,
            }
        }
    }

    #[test]
    fn the_command_line_is_read_as_it_is_written_and_nothing_is_guessed() {
        // Not a record command: left to the rest of `main`.
        for other in [
            &[][..],
            &["--print-keys"],
            &["--generate-keys", "--alg", "x", "--role", "y"],
            &["--name", "a"],
            &["request.json", "--sign-install-record"],
        ] {
            assert_eq!(parse(&args(other)).unwrap(), None, "{other:?}");
        }
        assert_eq!(
            parse(&args(&["--print-install-request"])).unwrap(),
            Some(RecordCommand::Request)
        );
        // The options in any order; 365 days, no SAE ID, no key manager and
        // a first record unless said.
        assert_eq!(
            parse(&args(&[
                "--sign-install-record",
                "request.json",
                "--out",
                "record.json",
                "--name",
                "site-a",
            ]))
            .unwrap(),
            Some(RecordCommand::Sign(SignOptions {
                request: "request.json".into(),
                name: "site-a".into(),
                out: "record.json".into(),
                days: DEFAULT_VALID_DAYS,
                sae_ids: Vec::new(),
                key_manager: None,
                after: None,
            }))
        );
        assert_eq!(
            parse(&args(&[
                "--sign-install-record",
                "request.json",
                "--name",
                "site-a",
                "--after",
                "first.json",
                "--key-manager",
                "kme-a",
                "--sae",
                "sae-b,sae-a",
                "--days",
                "30",
                "--out",
                "record.json",
            ]))
            .unwrap(),
            Some(RecordCommand::Sign(SignOptions {
                request: "request.json".into(),
                name: "site-a".into(),
                out: "record.json".into(),
                days: 30,
                sae_ids: vec!["sae-b".into(), "sae-a".into()],
                key_manager: Some("kme-a".into()),
                after: Some("first.json".into()),
            }))
        );
        assert_eq!(
            parse(&args(&[
                "--check-install-record",
                "record.json",
                "--after",
                "first.json",
                "--organization",
                "slh-dsa-shake-256s:SHA3-256:x",
            ]))
            .unwrap(),
            Some(RecordCommand::Check {
                record: "record.json".into(),
                // Not judged here: the command refuses what is not one.
                organization: "slh-dsa-shake-256s:SHA3-256:x".into(),
                after: Some("first.json".into()),
            })
        );
        // Which of them loads keys, and so signs.
        assert!(opens_a_key_store(&RecordCommand::Request));
        assert!(!opens_a_key_store(&RecordCommand::Check {
            record: "r".into(),
            organization: "o".into(),
            after: None,
        }));

        // What is refused, and with what words.
        for (words, why) in [
            (&["--print-install-request", "now"][..], "takes no argument"),
            (&["--sign-install-record"], "names a file first"),
            (
                &["--sign-install-record", "--name", "a", "--out", "b"],
                "names a file first",
            ),
            (
                &["--sign-install-record", "r.json", "--name", "a"],
                "needs both --name and --out",
            ),
            (
                &["--sign-install-record", "r.json", "--out", "b"],
                "needs both --name and --out",
            ),
            (
                &["--sign-install-record", "r.json", "--name", "a", "--out"],
                "--out needs a value",
            ),
            (
                &[
                    "--sign-install-record",
                    "r.json",
                    "--name",
                    "a",
                    "--out",
                    "b",
                    "--name",
                    "c",
                ],
                "--name is given twice",
            ),
            (
                &[
                    "--sign-install-record",
                    "r.json",
                    "--name",
                    "a",
                    "--out",
                    "b",
                    "--organization",
                    "x",
                ],
                "does not take \"--organization\"",
            ),
            (
                &[
                    "--sign-install-record",
                    "r.json",
                    "--name",
                    "a",
                    "--out",
                    "b",
                    "extra",
                ],
                "does not take \"extra\"",
            ),
            (&["--check-install-record"], "names a file first"),
            (
                &["--check-install-record", "r.json"],
                "needs --organization",
            ),
            (
                &["--check-install-record", "r.json", "--after", "p.json"],
                "needs --organization",
            ),
            (
                &[
                    "--check-install-record",
                    "r.json",
                    "--organization",
                    "x",
                    "--name",
                    "a",
                ],
                "does not take \"--name\"",
            ),
        ] {
            let err = parse(&args(words)).unwrap_err().to_string();
            assert!(err.contains(why), "{words:?}: {err}");
            assert!(err.contains("usage:"), "{words:?}: {err}");
        }
        for days in [
            "",
            "+3",
            "-1",
            "3.5",
            " 30",
            "thirty",
            "99999999999999999999999",
        ] {
            let err = parse(&args(&[
                "--sign-install-record",
                "r.json",
                "--name",
                "a",
                "--out",
                "b",
                "--days",
                days,
            ]))
            .unwrap_err()
            .to_string();
            assert!(err.contains("whole number of days"), "{days:?}: {err}");
        }
    }

    /// The three commands in a row, each on its own folder: the install
    /// asks, the organization signs, and the record is checked with the
    /// organization's fingerprint and the file alone.
    #[test]
    fn an_install_asks_its_organization_signs_and_anyone_checks() {
        let b = Bench::new();
        let asked = b.request("request.json", NOW);
        // The request is the written request and a line end.
        let text = std::fs::read_to_string(&asked).unwrap();
        assert!(text.ends_with("}\n"), "{text}");
        let request = InstallRequest::from_json(&text).unwrap();
        assert_eq!(request.keys.len(), 2);

        let options = b.options(&asked, "record.json");
        let said = sign_record(&b.org, &options, NOW).unwrap();
        let signed =
            SignedRecord::from_json(&std::fs::read_to_string(&options.out).unwrap()).unwrap();
        // The install's part is the request's, the rest is the
        // organization's.
        let record = &signed.record;
        assert_eq!(record.install_id, request.install_id);
        assert_eq!(record.keys, request.keys);
        assert_eq!(record.printed_organization(), b.organization);
        assert_eq!((record.serial, record.parent), (1, None));
        assert_eq!((record.issued_at, record.not_after), (NOW, NOW + YEAR));
        assert_eq!(record.name, "site-a-gateway");
        assert_eq!(record.sae_ids, ["sae-a", "sae-b"]);
        assert_eq!(record.key_manager.as_deref(), Some("kme-site-a"));
        for needle in [
            format!("Record signed: {}\n", options.out.display()),
            format!("  record        {}\n", hex(&record.id())),
            format!("  organization  {}\n", b.organization),
            "  name          site-a-gateway\n".to_owned(),
            "  serial        1 (the first record of this install)\n".to_owned(),
            "  holds from    2027-01-15 08:00:00 UTC\n".to_owned(),
            "  holds through 2028-01-15 08:00:00 UTC\n".to_owned(),
            format!(
                "      gateway-handshake {}, valid through 2028-01-14 08:00:00 UTC\n",
                record.keys[0].printed_fingerprint()
            ),
            "  SAE IDs       sae-a, sae-b\n".to_owned(),
            "  key manager   kme-site-a\n".to_owned(),
            format!(
                "  pq-qkd-proxy --check-install-record {} --organization {}\n",
                options.out.display(),
                b.organization
            ),
            "carried no proof that the install holds these keys".to_owned(),
        ] {
            assert!(said.contains(&needle), "{needle:?} missing in:\n{said}");
        }

        // Checked with the fingerprint and the file alone.
        let checked = check_record(&options.out, &b.organization, None, NOW + DAY).unwrap();
        for needle in [
            format!("Record verified: {}\n", options.out.display()),
            "  signed by the organization key given, and it holds now (2027-01-16 08:00:00 UTC)\n"
                .to_owned(),
            format!("  record        {}\n", hex(&record.id())),
            "Not checked: whether the record was revoked since it was signed".to_owned(),
        ] {
            assert!(
                checked.contains(&needle),
                "{needle:?} missing in:\n{checked}"
            );
        }
        // Through `run`, which is what the binary calls: the same answers.
        let through = run(
            None,
            &RecordCommand::Check {
                record: options.out.clone(),
                organization: b.organization.clone(),
                after: None,
            },
            NOW + DAY,
        )
        .unwrap();
        assert_eq!(through, checked);
        assert_eq!(
            run(Some(&b.install), &RecordCommand::Request, NOW).unwrap(),
            text
        );
        let err = run(None, &RecordCommand::Request, NOW).unwrap_err();
        assert!(err.to_string().contains("reads the key store"), "{err}");

        // It holds on its first and last second, and not outside them.
        check_record(&options.out, &b.organization, None, NOW).unwrap();
        check_record(&options.out, &b.organization, None, NOW + YEAR).unwrap();
        for (now, why) in [
            (NOW - 1, "it does not hold now: the record holds from"),
            (
                NOW + YEAR + 1,
                "it does not hold now: the record held until",
            ),
        ] {
            let err = check_record(&options.out, &b.organization, None, now).unwrap_err();
            assert!(err.to_string().contains(why), "{err}");
        }
    }

    #[test]
    fn a_record_is_checked_against_the_fingerprint_given_and_not_the_key_it_carries() {
        let b = Bench::new();
        let asked = b.request("request.json", NOW);
        let options = b.options(&asked, "record.json");
        sign_record(&b.org, &options, NOW).unwrap();
        let text = std::fs::read_to_string(&options.out).unwrap();

        // Another organization signs a record for the same request. Each
        // record verifies against its own organization's fingerprint only.
        let other = Bench::new();
        let theirs = b.options(&asked, "theirs.json");
        sign_record(&other.org, &theirs, NOW).unwrap();
        check_record(&theirs.out, &other.organization, None, NOW).unwrap();
        let err = check_record(&theirs.out, &b.organization, None, NOW).unwrap_err();
        let said = err.to_string();
        assert!(
            said.contains(&format!(
                "the record names the organization key {}, and it is checked against {}",
                other.organization, b.organization
            )),
            "{said}"
        );
        check_record(&options.out, &other.organization, None, NOW).unwrap_err();

        // What is not a fingerprint of an organization key.
        for (given, why) in [
            ("", "--organization \"\""),
            ("SHA3-256:abc", "--organization \"SHA3-256:abc\""),
            (
                "ml-dsa-87:SHA3-256:AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA",
                "is the fingerprint of a ml-dsa-87 key, and an organization key is \
                 slh-dsa-shake-256s",
            ),
        ] {
            let err = check_record(&options.out, given, None, NOW).unwrap_err();
            assert!(format!("{err:#}").contains(why), "{given:?}: {err:#}");
        }

        // A file changed after it was signed, or that is not a record.
        let changed = |name: &str, from: &str, to: &str| {
            assert!(text.contains(from), "{from}");
            let path = b.files.join(name);
            std::fs::write(&path, text.replacen(from, to, 1)).unwrap();
            format!(
                "{:#}",
                check_record(&path, &b.organization, None, NOW).unwrap_err()
            )
        };
        let why = changed("renamed.json", "site-a-gateway", "site-b-gateway");
        assert!(
            why.contains("signature on the record does not verify"),
            "{why}"
        );
        let why = changed("more.json", "\"sae-b\"", "\"sae-b\", \"sae-c\"");
        assert!(
            why.contains("signature on the record does not verify"),
            "{why}"
        );
        let why = changed(
            "kind.json",
            "pqtg-install-record-v1",
            "pqtg-install-record-v2",
        );
        assert!(why.contains("it says it is"), "{why}");
        // Their key and their signature under a record that names ours.
        let theirs_text = std::fs::read_to_string(&theirs.out).unwrap();
        let passed_off = b.files.join("passed-off.json");
        std::fs::write(
            &passed_off,
            theirs_text.replacen(&other.organization, &b.organization, 1),
        )
        .unwrap();
        let why = format!(
            "{:#}",
            check_record(&passed_off, &b.organization, None, NOW).unwrap_err()
        );
        assert!(
            why.contains("the key it carries is not the organization key it names"),
            "{why}"
        );
        // The request is not a record, nor is a missing file, nor one that
        // is too long to be one.
        let why = format!(
            "{:#}",
            check_record(&asked, &b.organization, None, NOW).unwrap_err()
        );
        assert!(why.contains("the record"), "{why}");
        let why = format!(
            "{:#}",
            check_record(&b.files.join("none.json"), &b.organization, None, NOW).unwrap_err()
        );
        assert!(why.contains("reading the record"), "{why}");
        let long = b.files.join("long.json");
        std::fs::write(&long, vec![b' '; MAX_RECORD_BYTES as usize + 1]).unwrap();
        let why = format!(
            "{:#}",
            check_record(&long, &b.organization, None, NOW).unwrap_err()
        );
        assert!(why.contains("more than 262144 bytes long"), "{why}");
    }

    #[test]
    fn the_next_record_is_signed_after_the_one_before_and_checked_with_it() {
        let b = Bench::new();
        let first_request = b.request("request-1.json", NOW);
        let first = b.options(&first_request, "record-1.json");
        sign_record(&b.org, &first, NOW).unwrap();
        let first_record =
            SignedRecord::from_json(&std::fs::read_to_string(&first.out).unwrap()).unwrap();

        // The install gets a new relay key; its next request lists three.
        keycli::generate(&b.install, "falcon-512", "relay-handshake", 365, NOW + DAY).unwrap();
        let second_request = b.request("request-2.json", NOW + 2 * DAY);
        let mut second = b.options(&second_request, "record-2.json");
        second.after = Some(first.out.clone());
        let said = sign_record(&b.org, &second, NOW + 2 * DAY).unwrap();
        let second_record =
            SignedRecord::from_json(&std::fs::read_to_string(&second.out).unwrap()).unwrap();
        assert_eq!(second_record.record.serial, 2);
        assert_eq!(second_record.record.parent, Some(first_record.record.id()));
        assert_eq!(second_record.record.keys.len(), 3);
        assert_eq!(second_record.record.follows(&first_record.record), Ok(()));
        assert!(
            said.contains(&format!(
                "  serial        2, after the record {}\n",
                hex(&first_record.record.id())
            )),
            "{said}"
        );

        // Checked alone, and with the record before it.
        check_record(&second.out, &b.organization, None, NOW + 2 * DAY).unwrap();
        let checked = check_record(
            &second.out,
            &b.organization,
            Some(&first.out),
            NOW + 2 * DAY,
        )
        .unwrap();
        assert!(
            checked.contains(&format!(
                "  it follows the record {} given with --after\n",
                hex(&first_record.record.id())
            )),
            "{checked}"
        );
        // The record given with --after is checked like the record itself:
        // the same statement under a signature that is not one is refused,
        // though the new record's parent is its identifier.
        let first_text = std::fs::read_to_string(&first.out).unwrap();
        let at = first_text.find("\"signature\": \"").unwrap() + 20;
        let other = if &first_text[at..=at] == "A" {
            "B"
        } else {
            "A"
        };
        let unsigned = b.files.join("first-unsigned.json");
        std::fs::write(
            &unsigned,
            format!("{}{other}{}", &first_text[..at], &first_text[at + 1..]),
        )
        .unwrap();
        let read = SignedRecord::from_json(&std::fs::read_to_string(&unsigned).unwrap()).unwrap();
        assert_eq!(read.record, first_record.record);
        let err =
            check_record(&second.out, &b.organization, Some(&unsigned), NOW + 2 * DAY).unwrap_err();
        assert!(
            err.to_string().contains(
                "the record given with --after: the organization's signature on the record \
                 does not verify"
            ),
            "{err}"
        );
        // And the organization does not sign after it either.
        let mut after_unsigned = b.options(&second_request, "after-unsigned.json");
        after_unsigned.after = Some(unsigned.clone());
        let err = format!(
            "{:#}",
            sign_record(&b.org, &after_unsigned, NOW + 2 * DAY).unwrap_err()
        );
        assert!(
            err.contains("the organization's signature on the record does not verify"),
            "{err}"
        );
        assert!(!after_unsigned.out.exists());

        // The other way round, or after itself: it does not follow.
        for (record, after) in [(&first.out, &second.out), (&second.out, &second.out)] {
            let err =
                check_record(record, &b.organization, Some(after), NOW + 2 * DAY).unwrap_err();
            assert!(
                err.to_string()
                    .contains("the record is the organization's, and the record does not follow"),
                "{err}"
            );
        }

        // What the organization does not sign after another record.
        let refused = |change: &dyn Fn(&mut SignOptions), now: u64, why: &str| {
            let mut options = b.options(&second_request, "refused.json");
            options.after = Some(first.out.clone());
            change(&mut options);
            let err = format!("{:#}", sign_record(&b.org, &options, now).unwrap_err());
            assert!(err.contains(why), "expected `{why}` in: {err}");
            assert!(!options.out.exists(), "{why}: a record was written");
        };
        // A clock that went back behind the record before.
        refused(&|_| {}, NOW - 1, "before the record it follows");
        // The record of another install of the same organization.
        let other_install = TempDir::new();
        let other_config = config_in(&other_install);
        keycli::generate(&other_config, "ml-dsa-87", "gateway-handshake", 365, NOW).unwrap();
        let other_request = b.files.join("other-request.json");
        std::fs::write(&other_request, request(&other_config, NOW).unwrap()).unwrap();
        refused(
            &|o| o.request = other_request.clone(),
            NOW + DAY,
            "it is the record of another install",
        );
        // A record another organization signed.
        let other = Bench::new();
        let theirs = b.options(&first_request, "theirs.json");
        sign_record(&other.org, &theirs, NOW).unwrap();
        refused(
            &|o| o.after = Some(theirs.out.clone()),
            NOW + DAY,
            "a record follows one that the same organization key signed",
        );
        // A file that is not a record.
        refused(
            &|o| o.after = Some(first_request.clone()),
            NOW + DAY,
            "the record given with --after",
        );
    }

    #[test]
    fn what_cannot_be_signed_is_refused_and_nothing_is_written() {
        let b = Bench::new();
        let asked = b.request("request.json", NOW);
        let refused = |config: &Config, change: &dyn Fn(&mut SignOptions), now: u64, why: &str| {
            let mut options = b.options(&asked, "refused.json");
            change(&mut options);
            let err = format!("{:#}", sign_record(config, &options, now).unwrap_err());
            assert!(err.contains(why), "expected `{why}` in: {err}");
            assert!(!options.out.exists(), "{why}: a record was written");
        };
        // The validity.
        refused(&b.org, &|o| o.days = 0, NOW, "from 1 to 3650 days, not 0");
        refused(&b.org, &|o| o.days = 3651, NOW, "from 1 to 3650 days");
        refused(&b.org, &|_| {}, u64::MAX, "no end of validity fits");
        // What the organization says.
        refused(
            &b.org,
            &|o| o.name = "site a".into(),
            NOW,
            "an install's name holds",
        );
        refused(
            &b.org,
            &|o| o.name = String::new(),
            NOW,
            "the install has no name",
        );
        refused(
            &b.org,
            &|o| o.sae_ids = vec!["sae a".into()],
            NOW,
            "the SAE ID",
        );
        refused(
            &b.org,
            &|o| o.sae_ids = vec!["sae-a".into(), "sae-a".into()],
            NOW,
            "listed twice",
        );
        refused(
            &b.org,
            &|o| o.key_manager = Some("kme a".into()),
            NOW,
            "no space",
        );
        // The request: missing, not one, too long, or with keys that have
        // ended when the record would start.
        refused(
            &b.org,
            &|o| o.request = b.files.join("none.json"),
            NOW,
            "reading the request",
        );
        let not_one = b.files.join("not-one.json");
        std::fs::write(&not_one, "{}").unwrap();
        refused(&b.org, &|o| o.request = not_one.clone(), NOW, "the request");
        let long = b.files.join("long.json");
        std::fs::write(&long, vec![b' '; MAX_REQUEST_BYTES as usize + 1]).unwrap();
        refused(
            &b.org,
            &|o| o.request = long.clone(),
            NOW,
            "more than 65536 bytes long",
        );
        refused(&b.org, &|_| {}, NOW + 2 * YEAR, "had ended");
        // A store with no organization key: the install's own.
        refused(
            &b.install,
            &|_| {},
            NOW,
            "holds no organization key that has not ended",
        );
        // An organization key that has ended.
        refused(
            &b.org,
            &|_| {},
            NOW + 11 * YEAR,
            "holds no organization key that has not ended",
        );
        // No key store named, or none there.
        let mut unnamed = b.org.clone();
        unnamed.security.key_store = None;
        refused(&unnamed, &|_| {}, NOW, "names no key store folder");
        let nowhere = TempDir::new();
        refused(&config_in(&nowhere), &|_| {}, NOW, "key store folder");

        // Something already where the record would go: left as it is.
        let taken = b.options(&asked, "taken.json");
        std::fs::write(&taken.out, "mine").unwrap();
        let err = sign_record(&b.org, &taken, NOW).unwrap_err().to_string();
        assert!(err.contains("there is already something at"), "{err}");
        assert_eq!(std::fs::read_to_string(&taken.out).unwrap(), "mine");
        // And a record once written is not written again.
        let options = b.options(&asked, "record.json");
        sign_record(&b.org, &options, NOW).unwrap();
        let before = std::fs::read(&options.out).unwrap();
        let err = sign_record(&b.org, &options, NOW + 1)
            .unwrap_err()
            .to_string();
        assert!(err.contains("there is already something at"), "{err}");
        assert_eq!(std::fs::read(&options.out).unwrap(), before);
    }

    #[test]
    fn what_has_nothing_to_ask_for_is_refused() {
        let b = Bench::new();
        // The organization's own store lists no key of an install.
        let err = request(&b.org, NOW).unwrap_err().to_string();
        assert!(err.contains("holds no key that a record can list"), "{err}");
        // Every key of the install has ended.
        let err = request(&b.install, NOW + 2 * YEAR).unwrap_err().to_string();
        assert!(err.contains("holds no key that a record can list"), "{err}");
        // No key store named, or none there.
        let mut unnamed = b.install.clone();
        unnamed.security.key_store = Some("  ".into());
        let err = request(&unnamed, NOW).unwrap_err().to_string();
        assert!(err.contains("names no key store folder"), "{err}");
        let nowhere = TempDir::new();
        assert!(request(&config_in(&nowhere), NOW).is_err());
        // Asking makes nothing in the store's folder.
        let folder = PathBuf::from(b.install.security.key_store.clone().unwrap());
        let count = || std::fs::read_dir(&folder).unwrap().count();
        let before = count();
        request(&b.install, NOW).unwrap();
        assert_eq!(count(), before);
    }
}
