//! The binary itself and the signing fault record (`src/fault_record.rs`,
//! `signing::check_fault_record_at_startup`, SPECS.md section 10). The unit
//! tests in `src/signing.rs` call the check directly; these run the binary,
//! so they also pin where `main` calls it.
//!
//! - With a record and no configuration at all, it exits with 86: the check
//!   comes before the configuration is read (a check after it would give
//!   exit code 1, as the control shows), so it covers the gateway too.
//! - With a record and a working standalone relay configuration, server and
//!   client, it exits with 86 before it listens or touches its pad.
//! - With no record it starts, and the check leaves nothing in the folder.
//! - With no `PQTG_FAULT_RECORD` it never looks, record or not.
//! - Where a record could not be written, it stops with exit code 1.

use pq_qkd_proxy::physical_pad;
use pq_qkd_proxy::relay::ServerPin;
use pq_qkd_proxy::PqKeyExchange;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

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
        // A folder a test locked must be writable again to be removed.
        use std::os::unix::fs::PermissionsExt;
        let _ =
            std::fs::set_permissions(self.0.join("fault"), std::fs::Permissions::from_mode(0o700));
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A child process, killed and reaped on drop, so that a failing test leaves
/// no relay running.
struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// What a run of the binary left: its exit code (`None` when it was still
/// running and was killed), and its output, standard output and standard
/// error together.
struct Run {
    code: Option<i32>,
    output: String,
}

impl std::fmt::Display for Run {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "exit code {:?}; output:\n{}", self.code, self.output)
    }
}

/// The record a fault in an earlier run left, as `src/signing.rs` writes it.
const EARLIER_RECORD: &str = "PQTG signing fault record\n\
                              time (UTC): 2026-11-05T12:34:56.789Z\n\
                              process id: 4242\n\
                              role: relay server\n\
                              kind: fault_detected\n\
                              exit code: 86\n";

/// Run the binary with the configuration at `config`, and
/// `PQTG_FAULT_RECORD` set to `record` (removed when `None`), its output
/// going to `log`. Returns when it exits, or, when `started` is given, as
/// soon as its output holds that text (it is then killed). Fails the test
/// after 30 seconds rather than hang.
fn run_binary(config: &Path, record: Option<&Path>, log: &Path, started: Option<&str>) -> Run {
    let out = std::fs::File::create(log).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"));
    command
        .env("PQ_QKD_PROXY_CONFIG", config)
        .env("RUST_LOG", "pq_qkd_proxy=info")
        .env("NO_COLOR", "1")
        .stdin(Stdio::null())
        .stdout(out.try_clone().unwrap())
        .stderr(out);
    match record {
        Some(path) => command.env("PQTG_FAULT_RECORD", path),
        None => command.env_remove("PQTG_FAULT_RECORD"),
    };
    let mut running = Running(command.spawn().unwrap());
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        if let Some(status) = running.0.try_wait().unwrap() {
            return Run {
                code: status.code(),
                output: std::fs::read_to_string(log).unwrap_or_default(),
            };
        }
        let output = std::fs::read_to_string(log).unwrap_or_default();
        if started.is_some_and(|marker| output.contains(marker)) {
            return Run { code: None, output };
        }
        assert!(
            Instant::now() < deadline,
            "the binary neither exited nor logged {started:?} within 30 s:\n{output}"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// A standalone relay in `mode` ("server" or "client") with a pad, in
/// `dir`: its identity, an `authorized_keys` file, a pad of 8 keys per side
/// and the configuration. The peer's address is a port nothing listens on;
/// neither end reaches it before a session. Returns the configuration's
/// path and the pad's.
fn standalone_relay(dir: &TempDir, mode: &str) -> (PathBuf, PathBuf) {
    let key = dir.join("relay.key");
    PqKeyExchange::new().unwrap().save(&key).unwrap();
    let peer = ServerPin::of(&PqKeyExchange::new().unwrap());
    let authorized_keys = dir.join("authorized_keys");
    std::fs::write(&authorized_keys, "").unwrap();
    let pad = dir.join("link.pad");
    physical_pad::generate(&pad, 8).unwrap();
    let relay = match mode {
        "server" => format!(
            "mode = \"server\"\nlisten = \"127.0.0.1:0\"\nbackend = \"127.0.0.1:9\"\n\
             authorized_clients = [\"{peer}\"]\n"
        ),
        "client" => format!(
            "mode = \"client\"\nlisten = \"127.0.0.1:0\"\nremote = \"127.0.0.1:9\"\n\
             pin = \"{peer}\"\n"
        ),
        other => panic!("no relay mode {other}"),
    };
    let side = if mode == "server" { "a" } else { "b" };
    let config = dir.join(&format!("{mode}.toml"));
    std::fs::write(
        &config,
        format!(
            r#"
[proxy]
listen = "127.0.0.1:0"

[qkd]
vendor_api = "https://localhost:9"

[security]
authorized_keys = '{}'
proxy_private_key = '{}'
proxy_certificate = '{}'

[relay]
standalone = true
{relay}
[relay.physical]
pad = '{}'
side = "{side}"
policy = "required"
"#,
            authorized_keys.display(),
            key.display(),
            dir.join("unused.pub").display(),
            pad.display(),
        ),
    )
    .unwrap();
    (config, pad)
}

/// The record folder `fault` in `dir`, made with mode 0700, and the record
/// path in it.
fn record_folder(dir: &TempDir) -> PathBuf {
    use std::os::unix::fs::DirBuilderExt;
    let fault = dir.join("fault");
    std::fs::DirBuilder::new()
        .mode(0o700)
        .create(&fault)
        .unwrap();
    fault.join("signing-fault")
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

/// With a record and no configuration at all, the binary stops with 86 and
/// the refusal line: the check comes before the configuration is read. The
/// control: the same run without a record fails on the missing
/// configuration, with exit code 1, which is what a check placed after
/// `Config::load` would give with the record too.
#[test]
fn with_a_record_the_binary_stops_with_86_before_it_reads_its_configuration() {
    let dir = TempDir::new("pqtg-fault-cli-noconfig");
    let record = record_folder(&dir);
    let missing = dir.join("no-such-config.toml");

    let control = run_binary(&missing, Some(&record), &dir.join("control.log"), None);
    assert_eq!(control.code, Some(1), "{control}");
    assert!(!control.output.contains("SIGNING FAULT"), "{control}");
    assert!(names(&dir.join("fault")).is_empty());

    std::fs::write(&record, EARLIER_RECORD).unwrap();
    let run = run_binary(&missing, Some(&record), &dir.join("run.log"), None);
    assert_eq!(run.code, Some(86), "{run}");
    for needle in [
        "ERROR",
        "SIGNING FAULT RECORD: a signing fault in an earlier run left a record",
        record.to_str().unwrap(),
        "begins: PQTG signing fault record | time (UTC): 2026-11-05T12:34:56.789Z",
        "stops now with exit code 86",
    ] {
        assert!(run.output.contains(needle), "{needle:?} missing: {run}");
    }
    assert!(!run.output.contains("Loaded configuration"), "{run}");
    assert_eq!(std::fs::read_to_string(&record).unwrap(), EARLIER_RECORD);
    assert_eq!(names(&dir.join("fault")), ["signing-fault"]);
}

/// A standalone relay server and a relay client, each with a working
/// configuration and a pad: with a record, each stops with 86 before it
/// listens, and its pad is left as it was (a relay that started would have
/// opened it and drawn keys ahead). Without a record, the same
/// configuration starts, and the check leaves nothing in the record folder.
#[test]
fn with_a_record_a_standalone_relay_stops_with_86_before_it_listens_or_draws_a_key() {
    for (mode, listening) in [
        ("server", "relay listening on "),
        ("client", "relay client listening on "),
    ] {
        let dir = TempDir::new(&format!("pqtg-fault-cli-{mode}"));
        let (config, pad) = standalone_relay(&dir, mode);
        let record = record_folder(&dir);
        let pad_before = std::fs::read(&pad).unwrap();

        std::fs::write(&record, EARLIER_RECORD).unwrap();
        let run = run_binary(&config, Some(&record), &dir.join("refused.log"), None);
        assert_eq!(run.code, Some(86), "{mode}: {run}");
        assert!(run.output.contains("SIGNING FAULT RECORD"), "{mode}: {run}");
        assert!(!run.output.contains(listening), "{mode}: {run}");
        assert!(
            !run.output.contains("physical keys from the pad"),
            "{mode}: {run}"
        );
        assert_eq!(
            std::fs::read(&pad).unwrap(),
            pad_before,
            "{mode}: the pad is untouched"
        );
        assert_eq!(std::fs::read_to_string(&record).unwrap(), EARLIER_RECORD);

        // Removed by hand: the same relay starts.
        std::fs::remove_file(&record).unwrap();
        let run = run_binary(
            &config,
            Some(&record),
            &dir.join("started.log"),
            Some(listening),
        );
        assert_eq!(run.code, None, "{mode}: it was still running: {run}");
        assert!(!run.output.contains("SIGNING FAULT"), "{mode}: {run}");
        assert!(
            names(&dir.join("fault")).is_empty(),
            "{mode}: the check left nothing behind: {:?}",
            names(&dir.join("fault"))
        );
    }
}

/// Without `PQTG_FAULT_RECORD` the binary never looks: a record at the
/// kit's place changes nothing, as before the record existed.
#[test]
fn without_the_variable_a_record_changes_nothing() {
    let dir = TempDir::new("pqtg-fault-cli-unset");
    let (config, _) = standalone_relay(&dir, "server");
    let record = record_folder(&dir);
    std::fs::write(&record, EARLIER_RECORD).unwrap();
    let run = run_binary(
        &config,
        None,
        &dir.join("run.log"),
        Some("relay listening on "),
    );
    assert_eq!(run.code, None, "{run}");
    assert!(!run.output.contains("SIGNING FAULT"), "{run}");
    assert_eq!(std::fs::read_to_string(&record).unwrap(), EARLIER_RECORD);
}

/// A record folder the binary cannot write, with no record in it: it stops
/// with exit code 1, never 86, before it listens: a fault in that run could
/// not be recorded.
#[test]
fn where_a_record_could_not_be_written_the_binary_stops_with_1() {
    use std::os::unix::fs::PermissionsExt;
    let dir = TempDir::new("pqtg-fault-cli-locked");
    let (config, _) = standalone_relay(&dir, "server");
    let record = record_folder(&dir);
    let fault = dir.join("fault");
    std::fs::set_permissions(&fault, std::fs::Permissions::from_mode(0o500)).unwrap();
    // Root may write it anyway: then there is nothing to test here.
    if std::fs::write(fault.join("x"), b"").is_ok() {
        return;
    }
    let run = run_binary(&config, Some(&record), &dir.join("run.log"), None);
    assert_eq!(run.code, Some(1), "{run}");
    assert!(
        run.output
            .contains("cannot write a signing fault record in the folder of"),
        "{run}"
    );
    assert!(!run.output.contains("relay listening on "), "{run}");
    assert!(!run.output.contains("SIGNING FAULT RECORD"), "{run}");
}
