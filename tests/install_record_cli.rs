//! The record commands of the binary itself (`src/recordcli.rs`,
//! `src/main.rs`). The unit tests in `src/recordcli.rs` call the commands'
//! functions; these run the binary, so they pin what `main` does around
//! them:
//!
//! - an install prints its request, its organization signs it into a file,
//!   and the record is checked with the organization's fingerprint by a
//!   run of the binary that has no configuration at all;
//! - what the binary wrote is a record the library reads and verifies;
//! - with a signing fault record, the two commands that load keys stop with
//!   exit code 86 and make nothing, and the one that checks a record still
//!   runs: it makes no signature;
//! - a command line that is not understood is an error (exit code 1) with
//!   the usage text, and makes nothing; a record that does not verify is
//!   exit code 1 with the reason.

use pq_qkd_proxy::install_record::{InstallRequest, SignedRecord, ORGANIZATION_ALGORITHM};
use pq_qkd_proxy::keystore::{KeyStore, Role};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// A directory under the system temporary directory, removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("{tag}-{}", uuid::Uuid::new_v4()));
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

/// What a run of the binary left.
struct Run {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

impl std::fmt::Display for Run {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "exit code {:?}\nstandard output:\n{}\nstandard error:\n{}",
            self.code, self.stdout, self.stderr
        )
    }
}

/// Run the binary with `args`, its configuration at `config`, and the
/// variables of `env` set. `PQTG_FAULT_RECORD` and `PQTG_IDENTITY_KEY` are
/// taken out first, so that neither leaks in from the shell that runs the
/// tests.
fn run(config: &Path, env: &[(&str, &Path)], args: &[&str]) -> Run {
    let mut command = Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"));
    command
        .args(args)
        .env("PQ_QKD_PROXY_CONFIG", config)
        .env("NO_COLOR", "1")
        .env_remove("PQTG_FAULT_RECORD")
        .env_remove("PQTG_IDENTITY_KEY")
        .stdin(Stdio::null());
    for (name, value) in env {
        command.env(name, value);
    }
    let output = command.output().unwrap();
    Run {
        code: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

/// A gateway configuration in `dir` whose key store is the folder `keys`,
/// not made here.
fn configuration(dir: &TempDir) -> PathBuf {
    let path = dir.join("config.toml");
    std::fs::write(
        &path,
        format!(
            r#"
[proxy]
listen = "127.0.0.1:0"

[qkd]
vendor_api = "https://localhost:9"
default_slave_sae_id = "sae-b"
default_master_sae_id = "sae-a"

[security]
authorized_keys = '{}'
proxy_private_key = '{}'
proxy_certificate = '{}'
key_store = '{}'
audit_log = '{}'

[performance]
"#,
            dir.join("authorized_keys").display(),
            dir.join("proxy.key").display(),
            dir.join("proxy.pub").display(),
            dir.join("keys").display(),
            dir.join("audit.log").display(),
        ),
    )
    .unwrap();
    path
}

/// The record of an earlier signing fault, as `src/signing.rs` leaves one.
const EARLIER_RECORD: &str = "PQTG signing fault record\n\
                              time (UTC): 2026-11-05T12:34:56.789Z\n\
                              process id: 4242\n\
                              role: relay server\n\
                              kind: fault_detected\n\
                              exit code: 86\n";

/// An organization and an install, each with its configuration and its key
/// store made through the binary, and a folder for the files that travel.
struct Bench {
    org_dir: TempDir,
    install_dir: TempDir,
    files: TempDir,
    org: PathBuf,
    install: PathBuf,
    /// The organization key's fingerprint, as it is printed.
    organization: String,
}

impl Bench {
    fn new(tag: &str) -> Self {
        let org_dir = TempDir::new(&format!("{tag}-org"));
        let install_dir = TempDir::new(&format!("{tag}-install"));
        let org = configuration(&org_dir);
        let install = configuration(&install_dir);
        for (config, algorithm, role) in [
            (&org, "slh-dsa-shake-256s", "organization"),
            (&install, "ml-dsa-87", "gateway-handshake"),
            (&install, "ml-dsa-65", "relay-handshake"),
        ] {
            let made = run(
                config,
                &[],
                &["--generate-keys", "--alg", algorithm, "--role", role],
            );
            assert_eq!(made.code, Some(0), "{made}");
        }
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_secs();
        let organization = KeyStore::open(&org_dir.join("keys"))
            .unwrap()
            .signer(Role::Organization, ORGANIZATION_ALGORITHM, now)
            .unwrap()
            .printed_fingerprint();
        Self {
            org_dir,
            install_dir,
            files: TempDir::new(&format!("{tag}-files")),
            org,
            install,
            organization,
        }
    }

    /// The install's request, through the binary, written to `name`.
    fn request(&self, name: &str) -> PathBuf {
        let asked = run(&self.install, &[], &["--print-install-request"]);
        assert_eq!(asked.code, Some(0), "{asked}");
        assert_eq!(asked.stderr, "", "{asked}");
        let path = self.files.join(name);
        std::fs::write(&path, &asked.stdout).unwrap();
        path
    }
}

fn text(path: &Path) -> &str {
    path.to_str().unwrap()
}

/// The three commands through the binary alone, then the record read by the
/// library.
#[test]
fn the_binary_asks_signs_and_checks_a_record() {
    let b = Bench::new("pqtg-record-cli");
    let request = b.request("request.json");
    // What the install printed is its request and nothing else.
    let asked = InstallRequest::from_json(&std::fs::read_to_string(&request).unwrap()).unwrap();
    let install = KeyStore::open(&b.install_dir.join("keys")).unwrap();
    assert_eq!(asked.install_id, *install.install_id());
    assert_eq!(asked.keys.len(), 2);

    let record = b.files.join("record.json");
    let signed = run(
        &b.org,
        &[],
        &[
            "--sign-install-record",
            text(&request),
            "--name",
            "site-a-gateway",
            "--sae",
            "sae-b,sae-a",
            "--key-manager",
            "kme-site-a",
            "--days",
            "30",
            "--out",
            text(&record),
        ],
    );
    assert_eq!(signed.code, Some(0), "{signed}");
    for needle in [
        format!("Record signed: {}\n", record.display()),
        format!("  organization  {}\n", b.organization),
        "  name          site-a-gateway\n".to_owned(),
        "  serial        1 (the first record of this install)\n".to_owned(),
        "  SAE IDs       sae-a, sae-b\n".to_owned(),
        "  key manager   kme-site-a\n".to_owned(),
    ] {
        assert!(
            signed.stdout.contains(&needle),
            "{needle:?} missing: {signed}"
        );
    }

    // The library reads what the binary wrote, and it verifies against the
    // organization's fingerprint.
    let read = SignedRecord::from_json(&std::fs::read_to_string(&record).unwrap()).unwrap();
    let organization = KeyStore::open(&b.org_dir.join("keys")).unwrap();
    let key = &organization.keys()[0];
    assert_eq!(read.verify_pinned(&key.fingerprint), Ok(()));
    assert_eq!(read.record.install_id, asked.install_id);
    assert_eq!(read.record.keys, asked.keys);
    assert_eq!(
        read.record.not_after - read.record.issued_at,
        30 * 86_400,
        "thirty days"
    );

    // Checked by a run that has no configuration: the file named does not
    // exist, and the command does not look for it.
    let nowhere = b.files.join("no-such-config.toml");
    let check = |organization: &str, file: &Path| {
        run(
            &nowhere,
            &[],
            &[
                "--check-install-record",
                text(file),
                "--organization",
                organization,
            ],
        )
    };
    let checked = check(&b.organization, &record);
    assert_eq!(checked.code, Some(0), "{checked}");
    for needle in [
        format!("Record verified: {}\n", record.display()),
        "  signed by the organization key given, and it holds now (".to_owned(),
        format!("  organization  {}\n", b.organization),
        "Not checked: whether the record was revoked since it was signed".to_owned(),
    ] {
        assert!(
            checked.stdout.contains(&needle),
            "{needle:?} missing: {checked}"
        );
    }

    // Against another organization's fingerprint: exit code 1, the reason,
    // and nothing on standard output.
    let other = Bench::new("pqtg-record-cli-other");
    let refused = check(&other.organization, &record);
    assert_eq!(refused.code, Some(1), "{refused}");
    assert_eq!(refused.stdout, "", "{refused}");
    assert!(
        refused.stderr.contains(&format!(
            "the record names the organization key {}, and it is checked against {}",
            b.organization, other.organization
        )),
        "{refused}"
    );
    // A record changed after it was signed.
    let changed = b.files.join("changed.json");
    std::fs::write(
        &changed,
        std::fs::read_to_string(&record)
            .unwrap()
            .replacen("site-a-gateway", "site-b-gateway", 1),
    )
    .unwrap();
    let refused = check(&b.organization, &changed);
    assert_eq!(refused.code, Some(1), "{refused}");
    assert!(
        refused
            .stderr
            .contains("signature on the record does not verify"),
        "{refused}"
    );

    // The next record of the install, signed after the first and checked
    // with it.
    let made = run(
        &b.install,
        &[],
        &[
            "--generate-keys",
            "--alg",
            "falcon-512",
            "--role",
            "relay-handshake",
        ],
    );
    assert_eq!(made.code, Some(0), "{made}");
    let request_2 = b.request("request-2.json");
    let record_2 = b.files.join("record-2.json");
    let signed = run(
        &b.org,
        &[],
        &[
            "--sign-install-record",
            text(&request_2),
            "--name",
            "site-a-gateway",
            "--out",
            text(&record_2),
            "--after",
            text(&record),
        ],
    );
    assert_eq!(signed.code, Some(0), "{signed}");
    assert!(
        signed
            .stdout
            .contains("  serial        2, after the record "),
        "{signed}"
    );
    let followed = run(
        &nowhere,
        &[],
        &[
            "--check-install-record",
            text(&record_2),
            "--organization",
            &b.organization,
            "--after",
            text(&record),
        ],
    );
    assert_eq!(followed.code, Some(0), "{followed}");
    assert!(
        followed.stdout.contains("  it follows the record "),
        "{followed}"
    );
    // The file is never written over.
    let again = run(
        &b.org,
        &[],
        &[
            "--sign-install-record",
            text(&request_2),
            "--name",
            "site-a-gateway",
            "--out",
            text(&record_2),
        ],
    );
    assert_eq!(again.code, Some(1), "{again}");
    assert!(
        again.stderr.contains("there is already something at"),
        "{again}"
    );
}

/// A key signs once when it is loaded. The two commands that open a key
/// store therefore stop on a signing fault record, with exit code 86, and
/// make nothing. The one that checks a record makes no signature and runs.
#[test]
fn with_a_signing_fault_record_only_the_check_runs() {
    use std::os::unix::fs::DirBuilderExt;

    let b = Bench::new("pqtg-record-cli-fault");
    let request = b.request("request.json");
    let record = b.files.join("record.json");
    let sign: Vec<&str> = vec![
        "--sign-install-record",
        text(&request),
        "--name",
        "site-a",
        "--out",
        text(&record),
    ];
    let signed = run(&b.org, &[], &sign);
    assert_eq!(signed.code, Some(0), "{signed}");

    let fault = b.files.join("fault");
    std::fs::DirBuilder::new()
        .mode(0o700)
        .create(&fault)
        .unwrap();
    let fault_record = fault.join("signing-fault");
    std::fs::write(&fault_record, EARLIER_RECORD).unwrap();
    let env: &[(&str, &Path)] = &[("PQTG_FAULT_RECORD", &fault_record)];

    let second = b.files.join("second.json");
    let sign_again: Vec<&str> = vec![
        "--sign-install-record",
        text(&request),
        "--name",
        "site-a",
        "--out",
        text(&second),
    ];
    for (config, command) in [
        (&b.install, vec!["--print-install-request"]),
        (&b.org, sign_again.clone()),
    ] {
        let stopped = run(config, env, &command);
        assert_eq!(stopped.code, Some(86), "{command:?}: {stopped}");
        assert!(
            stopped
                .stderr
                .contains("SIGNING FAULT RECORD: a signing fault in an earlier run left a record"),
            "{command:?}: {stopped}"
        );
        assert_eq!(stopped.stdout, "", "{command:?}: {stopped}");
    }
    assert!(
        !second.exists(),
        "a record was signed with a fault record present"
    );

    let checked = run(
        &b.files.join("no-such-config.toml"),
        env,
        &[
            "--check-install-record",
            text(&record),
            "--organization",
            &b.organization,
        ],
    );
    assert_eq!(checked.code, Some(0), "{checked}");
    assert!(checked.stdout.contains("Record verified: "), "{checked}");
    assert_eq!(
        std::fs::read_to_string(&fault_record).unwrap(),
        EARLIER_RECORD
    );

    // The control: with the record gone, the two run.
    std::fs::remove_file(&fault_record).unwrap();
    let ran = run(&b.install, env, &["--print-install-request"]);
    assert_eq!(ran.code, Some(0), "{ran}");
    let ran = run(&b.org, env, &sign_again);
    assert_eq!(ran.code, Some(0), "{ran}");
    assert!(second.exists());
}

/// What is not understood is an error with exit code 1 and the usage text,
/// and makes nothing.
#[test]
fn a_command_line_that_is_not_understood_makes_nothing() {
    let dir = TempDir::new("pqtg-record-cli-usage");
    let config = configuration(&dir);
    let out = dir.join("record.json");
    for (args, why) in [
        (vec!["--print-install-request", "now"], "takes no argument"),
        (vec!["--sign-install-record"], "names a file first"),
        (
            vec!["--sign-install-record", "request.json", "--name", "a"],
            "needs both --name and --out",
        ),
        (
            vec![
                "--sign-install-record",
                "request.json",
                "--name",
                "a",
                "--out",
                text(&out),
                "--days",
                "many",
            ],
            "whole number of days",
        ),
        (
            vec!["--check-install-record", "record.json"],
            "needs --organization",
        ),
    ] {
        let refused = run(&config, &[], &args);
        assert_eq!(refused.code, Some(1), "{args:?}: {refused}");
        assert!(refused.stderr.contains(why), "{args:?}: {refused}");
        assert!(refused.stderr.contains("usage:"), "{args:?}: {refused}");
        assert_eq!(refused.stdout, "", "{args:?}: {refused}");
    }
    // Nothing was made: no key store, no record.
    assert!(!dir.join("keys").exists());
    assert!(!out.exists());
    // With no key store there, an install has nothing to ask for.
    let asked = run(&config, &[], &["--print-install-request"]);
    assert_eq!(asked.code, Some(1), "{asked}");
    assert_eq!(asked.stdout, "", "{asked}");
    assert!(!dir.join("keys").exists());
}
