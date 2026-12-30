//! The key commands of the binary itself (`src/keycli.rs`, `src/main.rs`).
//! The unit tests in `src/keycli.rs` call the commands' functions; these run
//! the binary, so they pin what `main` does around them:
//!
//! - the three commands read the daemon's own configuration file, and what
//!   they print is the store as the library then opens it;
//! - `--generate-keys` alone still makes today's identity file where
//!   `PQTG_IDENTITY_KEY` says, and no key store;
//! - the pair `--migrate-identity` brings in has the fingerprint
//!   `--print-fingerprint` prints;
//! - with a signing fault record, each of the three stops with exit code 86
//!   before it makes a folder, a key or a signature;
//! - they run with a configuration the daemon's own checks refuse, because
//!   they parse it and do not validate it;
//! - a command line that is not understood is an error (exit code 1) with
//!   the usage text, and makes nothing;
//! - the gateway itself opens the key store its configuration names, signs
//!   its audit log with the store's audit key, says which key signs, and
//!   does not start on a store that does not open.

use pq_qkd_proxy::keystore::{KeyAlg, KeyRecord, KeyStore, Role};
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

/// A gateway configuration in `dir` whose identity file is `proxy.key` and
/// whose key store is the folder `keys`, neither made here. `extra` goes at
/// the end of the file.
fn configuration(dir: &TempDir, extra: &str) -> PathBuf {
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
{extra}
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

/// The names in a folder, sorted.
fn names(folder: &Path) -> Vec<String> {
    let mut n: Vec<String> = std::fs::read_dir(folder)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    n.sort();
    n
}

/// The key of the default suite of the next wire version.
const GENERATE: &[&str] = &[
    "--generate-keys",
    "--alg",
    "ml-dsa-87",
    "--role",
    "gateway-handshake",
    "--days",
    "30",
];

/// From nothing to a store with today's identity and a new key, through the
/// binary alone, then the store opened by the library.
#[test]
fn the_binary_makes_brings_in_and_lists_keys() {
    let dir = TempDir::new("pqtg-key-cli");
    let config = configuration(&dir, "");
    let key_file = dir.join("proxy.key");
    let identity_env: &[(&str, &Path)] = &[("PQTG_IDENTITY_KEY", &key_file)];

    // Nothing yet: the listing says so, and makes nothing.
    let listed = run(&config, &[], &["--print-keys"]);
    assert_eq!(listed.code, Some(0), "{listed}");
    assert!(
        listed.stdout.contains("Identity file: none at "),
        "{listed}"
    );
    assert!(
        listed.stdout.contains("Key store: not made yet ("),
        "{listed}"
    );
    assert_eq!(names(&dir.0), ["config.toml"]);

    // `--generate-keys` alone is as it was: today's identity file, where
    // PQTG_IDENTITY_KEY says, with its public bundle and the authorized
    // keys template beside it, and no key store.
    let made = run(&config, identity_env, &["--generate-keys"]);
    assert_eq!(made.code, Some(0), "{made}");
    assert_eq!(
        names(&dir.0),
        ["authorized_keys", "config.toml", "proxy.key", "proxy.pub"]
    );
    let printed = run(&config, identity_env, &["--print-fingerprint"]);
    assert_eq!(printed.code, Some(0), "{printed}");
    let pin = printed.stdout.trim().to_owned();
    assert!(
        pin.starts_with("SHA3-256:") && !pin.contains('\n'),
        "{printed}"
    );
    let identity_before = std::fs::read(&key_file).unwrap();

    // The identity is brought in. The pair has the fingerprint that
    // `--print-fingerprint` prints, and the identity file is as it was.
    let brought = run(&config, &[], &["--migrate-identity"]);
    assert_eq!(brought.code, Some(0), "{brought}");
    assert!(brought.stdout.contains("Key store made: "), "{brought}");
    assert!(
        brought
            .stdout
            .contains(&format!("as today's clients pin it: {pin}\n")),
        "{brought}"
    );
    assert_eq!(std::fs::read(&key_file).unwrap(), identity_before);

    // A key is made.
    let key = run(&config, &[], GENERATE);
    assert_eq!(key.code, Some(0), "{key}");
    assert!(
        key.stdout
            .contains("  gateway-handshake key, ml-dsa-87, current\n"),
        "{key}"
    );

    // The store, opened by the library, holds what the binary printed.
    let store = KeyStore::open(&dir.join("keys")).unwrap();
    assert_eq!(store.keys().len(), 3);
    assert_eq!(store.with_role(Role::Legacy).count(), 2);
    let gateway = store
        .with_role(Role::GatewayHandshake)
        .next()
        .expect("the gateway's key");
    assert_eq!(gateway.algorithm, KeyAlg::MlDsa87);
    assert_eq!(gateway.not_after - gateway.created, 30 * 86_400);
    assert!(key.stdout.contains(&gateway.printed_fingerprint()), "{key}");
    assert!(key.stdout.contains(&store.printed_install_id()), "{key}");

    // The listing shows the identity file, the three keys and the pin of
    // the pair, which is the identity file's.
    let listed = run(&config, &[], &["--print-keys"]);
    assert_eq!(listed.code, Some(0), "{listed}");
    for stored in store.keys() {
        assert!(
            listed.stdout.contains(&stored.printed_fingerprint()),
            "{listed}"
        );
    }
    assert_eq!(listed.stdout.matches(pin.as_str()).count(), 2, "{listed}");
    assert!(
        listed.stdout.contains(&store.printed_install_id()),
        "{listed}"
    );
    // Nothing was written beside the store and the files of before.
    assert_eq!(
        names(&dir.0),
        [
            "authorized_keys",
            "config.toml",
            "keys",
            "proxy.key",
            "proxy.pub"
        ]
    );
}

/// The record a fault in an earlier run left, as `src/signing.rs` writes it.
const EARLIER_RECORD: &str = "PQTG signing fault record\n\
                              time (UTC): 2026-11-05T12:34:56.789Z\n\
                              process id: 4242\n\
                              role: relay server\n\
                              kind: fault_detected\n\
                              exit code: 86\n";

/// A key is tried when it is loaded, so each key command signs. With a
/// signing fault record, each stops with exit code 86 before it makes a
/// folder or a key. The control: with the record's path set and no record,
/// the same commands run, and the check leaves nothing in the record's
/// folder.
#[test]
fn with_a_signing_fault_record_no_key_command_runs() {
    use std::os::unix::fs::DirBuilderExt;

    let dir = TempDir::new("pqtg-key-cli-fault");
    let config = configuration(&dir, "");
    let key_file = dir.join("proxy.key");
    let made = run(
        &config,
        &[("PQTG_IDENTITY_KEY", &key_file)],
        &["--generate-keys"],
    );
    assert_eq!(made.code, Some(0), "{made}");
    let fault = dir.join("fault");
    std::fs::DirBuilder::new()
        .mode(0o700)
        .create(&fault)
        .unwrap();
    let record = fault.join("signing-fault");
    let record_env: &[(&str, &Path)] = &[("PQTG_FAULT_RECORD", &record)];
    let commands: [&[&str]; 3] = [GENERATE, &["--migrate-identity"], &["--print-keys"]];

    std::fs::write(&record, EARLIER_RECORD).unwrap();
    for command in commands {
        let stopped = run(&config, record_env, command);
        assert_eq!(stopped.code, Some(86), "{command:?}: {stopped}");
        assert!(
            stopped
                .stderr
                .contains("SIGNING FAULT RECORD: a signing fault in an earlier run left a record"),
            "{command:?}: {stopped}"
        );
        assert_eq!(stopped.stdout, "", "{command:?}: {stopped}");
        assert!(
            !dir.join("keys").exists(),
            "{command:?} made the key store with a fault record present"
        );
    }
    assert_eq!(std::fs::read_to_string(&record).unwrap(), EARLIER_RECORD);

    // The control.
    std::fs::remove_file(&record).unwrap();
    for command in commands {
        let ran = run(&config, record_env, command);
        assert_eq!(ran.code, Some(0), "{command:?}: {ran}");
        assert!(!ran.stderr.contains("SIGNING FAULT"), "{command:?}: {ran}");
    }
    assert_eq!(names(&fault), Vec::<String>::new());
    assert_eq!(KeyStore::open(&dir.join("keys")).unwrap().keys().len(), 3);
}

/// The key commands parse the configuration and do not validate it. This
/// one names a relay server with nothing it needs: the daemon refuses to
/// start on it (the control), and the key commands run.
#[test]
fn the_key_commands_run_on_a_configuration_the_daemon_refuses() {
    let dir = TempDir::new("pqtg-key-cli-relay");
    let config = configuration(&dir, "\n[relay]\nstandalone = true\nmode = \"server\"\n");

    let daemon = run(&config, &[], &[]);
    assert_eq!(daemon.code, Some(1), "{daemon}");
    assert!(daemon.stderr.contains("relay"), "{daemon}");

    let key = run(&config, &[], GENERATE);
    assert_eq!(key.code, Some(0), "{key}");
    let listed = run(&config, &[], &["--print-keys"]);
    assert_eq!(listed.code, Some(0), "{listed}");
    assert!(
        listed
            .stdout
            .contains("  gateway-handshake key, ml-dsa-87, current\n"),
        "{listed}"
    );
}

/// What is not understood is an error with exit code 1 and makes nothing:
/// an option left out or not known, a name that is not an algorithm, a
/// configuration that is not there or names no folder.
#[test]
fn a_command_line_that_is_not_understood_makes_nothing() {
    let dir = TempDir::new("pqtg-key-cli-usage");
    let config = configuration(&dir, "");

    for (args, why, usage) in [
        (
            &["--generate-keys", "--alg", "ml-dsa-65"][..],
            "needs both --alg and --role",
            true,
        ),
        (
            &[
                "--generate-keys",
                "--alg",
                "ml-dsa-65",
                "--role",
                "audit",
                "--force",
            ],
            "does not take \"--force\"",
            true,
        ),
        (&["--print-keys", "all"], "takes no argument", true),
        (&["--migrate-identity", "now"], "takes no argument", true),
        (
            &[
                "--generate-keys",
                "--alg",
                "ml-dsa-44",
                "--role",
                "gateway-handshake",
            ],
            "unknown key algorithm \"ml-dsa-44\"",
            false,
        ),
        (
            &["--generate-keys", "--alg", "ml-dsa-65", "--role", "audit"],
            "a audit key is not a ml-dsa-65 key",
            false,
        ),
        (&["--migrate-identity"], "no identity file at", false),
    ] {
        let refused = run(&config, &[], args);
        assert_eq!(refused.code, Some(1), "{args:?}: {refused}");
        assert!(refused.stderr.contains(why), "{args:?}: {refused}");
        assert_eq!(
            refused.stderr.contains("usage:"),
            usage,
            "{args:?}: {refused}"
        );
        assert_eq!(refused.stdout, "", "{args:?}: {refused}");
        assert_eq!(names(&dir.0), ["config.toml"], "{args:?}");
    }

    // No configuration at the path: said, with the path.
    let missing = dir.join("no-such-config.toml");
    let refused = run(&missing, &[], GENERATE);
    assert_eq!(refused.code, Some(1), "{refused}");
    assert!(
        refused.stderr.contains("reading the configuration file")
            && refused.stderr.contains("no-such-config.toml"),
        "{refused}"
    );

    // A configuration that names no key store folder.
    let unnamed = dir.join("unnamed.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let without: String = text
        .lines()
        .filter(|line| !line.starts_with("key_store"))
        .map(|line| format!("{line}\n"))
        .collect();
    assert_ne!(without.len(), text.len());
    std::fs::write(&unnamed, without).unwrap();
    let refused = run(&unnamed, &[], GENERATE);
    assert_eq!(refused.code, Some(1), "{refused}");
    assert!(
        refused.stderr.contains("names no key store folder"),
        "{refused}"
    );
    let listed = run(&unnamed, &[], &["--print-keys"]);
    assert_eq!(listed.code, Some(0), "{listed}");
    assert!(
        listed
            .stdout
            .contains("Key store: none named in the configuration"),
        "{listed}"
    );
    assert_eq!(names(&dir.0), ["config.toml", "unnamed.toml"]);
}

/// The first line of each run in an audit log: its `segment_start` details.
fn segment_starts(log: &Path) -> Vec<serde_json::Value> {
    std::fs::read_to_string(log)
        .unwrap()
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|line| line["event_type"] == "segment_start")
        .map(|line| line["details"].clone())
        .collect()
}

const AUDIT_KEY: &[&str] = &[
    "--generate-keys",
    "--alg",
    "slh-dsa-shake-256s",
    "--role",
    "audit",
];

/// The gateway and the key store. Each run below starts the real binary as
/// the gateway; its vendor API is not listening, so it stops right after
/// startup, where the audit log is opened.
///
/// - A configuration that names a key store that is not there: no start,
///   and no audit log.
/// - A store with no audit key, and no persisted identity: the log is
///   chained, not signed, and the gateway says why.
/// - A store with an audit key: the run's first line names that key, and
///   the gateway says which key signs.
/// - A store whose only audit key has ended: it still signs, and the
///   gateway says that it has ended.
#[test]
fn the_gateway_signs_its_audit_log_with_the_audit_key_of_its_key_store() {
    let dir = TempDir::new("pqtg-key-cli-gateway");
    let config = configuration(&dir, "");
    std::fs::write(dir.join("authorized_keys"), "").unwrap();
    let log = dir.join("audit.log");

    // The store is named and not made.
    let refused = run(&config, &[], &[]);
    assert_eq!(refused.code, Some(1), "{refused}");
    assert!(
        refused.stderr.contains("opening the key store"),
        "{refused}"
    );
    assert!(
        !log.exists(),
        "the audit log was opened before the key store"
    );

    // A store with a gateway key and no audit key. No identity is persisted.
    let made = run(&config, &[], GENERATE);
    assert_eq!(made.code, Some(0), "{made}");
    let unsigned = run(&config, &[], &[]);
    assert_ne!(unsigned.code, Some(0), "{unsigned}");
    assert!(
        unsigned.stdout.contains(
            "The audit log will not be signed: there is no persisted identity, and the key \
             store holds no audit key."
        ),
        "{unsigned}"
    );
    let starts = segment_starts(&log);
    assert_eq!(starts.len(), 1);
    assert_eq!(starts[0]["signed"], false);
    assert!(starts[0].get("audit_key").is_none(), "{}", starts[0]);

    // An audit key is made: the next run's segment names it.
    let made = run(&config, &[], AUDIT_KEY);
    assert_eq!(made.code, Some(0), "{made}");
    let store = KeyStore::open(&dir.join("keys")).unwrap();
    let audit = store.with_role(Role::Audit).next().expect("the audit key");
    let signed = run(&config, &[], &[]);
    assert_ne!(signed.code, Some(0), "{signed}");
    assert!(
        signed.stdout.contains(&format!(
            "Audit log: checkpoints are signed with the audit key {} (category 5)",
            audit.printed_fingerprint()
        )),
        "{signed}"
    );
    assert!(
        signed
            .stdout
            .contains(&format!("install {}, 2 key(s)", store.printed_install_id())),
        "{signed}"
    );
    let starts = segment_starts(&log);
    assert_eq!(starts.len(), 2);
    assert_eq!(starts[1]["signed"], true);
    assert_eq!(starts[1]["slh_dsa_vk"], serde_json::Value::Null);
    assert_eq!(starts[1]["audit_key"]["alg"], "slh-dsa-shake-256s");
    let public: String = audit.public.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(starts[1]["audit_key"]["public"], public.as_str());

    // The checking command reads the same file: no check fails. The first
    // run was not signed, so the log as a whole is not verified (exit 2).
    let checked = run(
        &config,
        &[],
        &[
            "--verify-audit-log",
            log.to_str().unwrap(),
            "--audit-key",
            &audit.printed_fingerprint(),
        ],
    );
    assert_eq!(checked.code, Some(2), "{checked}");
    assert!(
        checked.stdout.contains("written without a signing key"),
        "{checked}"
    );
    assert!(
        checked.stdout.contains(&format!(
            "signed with the audit key {} (category 5)",
            audit.printed_fingerprint()
        )),
        "{checked}"
    );

    // A store whose only audit key ended long ago: it still signs.
    let old = TempDir::new("pqtg-key-cli-ended");
    let config = configuration(&old, "");
    std::fs::write(old.join("authorized_keys"), "").unwrap();
    let mut store = KeyStore::create(&old.join("keys")).unwrap();
    let provider = pq_qkd_proxy::provider::current();
    let algorithm = KeyAlg::SlhDsaShake256s;
    let (handle, public) = provider
        .generate_signing_key(algorithm.sign_algorithm())
        .unwrap();
    let ended = store
        .add(&KeyRecord {
            algorithm,
            role: Role::Audit,
            created: 86_400,
            not_after: 2 * 86_400,
            secret: provider.export_signing_key(&handle).unwrap(),
            public,
        })
        .unwrap()
        .printed_fingerprint();
    let late = run(&config, &[], &[]);
    assert_ne!(late.code, Some(0), "{late}");
    assert!(
        late.stdout.contains(&format!(
            "Audit log: the audit key {ended} ended on 1970-01-03. It still signs the checkpoints"
        )),
        "{late}"
    );
    let starts = segment_starts(&old.join("audit.log"));
    assert_eq!(starts.len(), 1);
    assert_eq!(starts[0]["signed"], true);
    assert_eq!(starts[0]["audit_key"]["alg"], "slh-dsa-shake-256s");
}
