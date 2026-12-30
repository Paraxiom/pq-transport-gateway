//! `--print-policy` and the gateway's start, through the binary itself
//! (`src/policy.rs`, `src/auth.rs`, `src/main.rs`). The unit tests in
//! `src/policy.rs` cover the lines one by one; these pin what `main` does
//! with the file:
//!
//! - `--print-policy` reads the daemon's own configuration and prints
//!   today's keys by wire version, the clients of the next wire version with
//!   their profile, fingerprints and SAE IDs, and each refused line;
//! - it makes no signature, so a signing fault record does not stop it;
//! - the gateway, at start, says how many clients of the next wire version
//!   it registered and which lines it refused, and today's keys are counted
//!   as before;
//! - with the audit log on, each start writes one `policy_loaded` line that
//!   names who is let in by fingerprint, and the log still checks.

use base64::{engine::general_purpose::STANDARD, Engine as _};
use pq_qkd_proxy::keystore::{self, KeyAlg};
use pq_qkd_proxy::PqKeyExchange;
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

fn run(config: &Path, env: &[(&str, &Path)], args: &[&str]) -> Run {
    let mut command = Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"));
    command
        .args(args)
        .env("PQ_QKD_PROXY_CONFIG", config)
        .env("RUST_LOG", "pq_qkd_proxy=info")
        .env("NO_COLOR", "1")
        .env_remove("PQTG_FAULT_RECORD")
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

/// A gateway configuration in `dir`. The audit log is off, or on and in
/// `dir`, so that the gateway writes nothing outside `dir`.
fn configuration(dir: &TempDir, audit: bool) -> PathBuf {
    let path = dir.join(if audit {
        "config-audit.toml"
    } else {
        "config.toml"
    });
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
audit_enabled = {audit}
audit_log = '{}'

[performance]
"#,
            dir.join("authorized_keys").display(),
            dir.join("proxy.key").display(),
            dir.join("proxy.pub").display(),
            dir.join("audit.log").display(),
        ),
    )
    .unwrap();
    path
}

#[test]
fn the_binary_prints_the_policy_and_the_gateway_says_what_it_registered() {
    let dir = TempDir::new("pqtg-policy-cli");
    let config = configuration(&dir, false);

    // No file yet.
    let none = run(&config, &[], &["--print-policy"]);
    assert_eq!(none.code, Some(0), "{none}");
    assert!(
        none.stdout
            .contains("the file is not there: nobody is authorized"),
        "{none}"
    );

    // One of today's keys, one client of the next wire version, and one
    // line of the next wire version that does not read.
    let today = PqKeyExchange::new().unwrap();
    let mut pair = today.falcon_pk_bytes().to_vec();
    pair.extend_from_slice(today.slh_dsa_pk_bytes());
    let (_, public) = pq_qkd_proxy::provider::current()
        .generate_signing_key(KeyAlg::MlDsa65.sign_algorithm())
        .unwrap();
    let printed = keystore::format_fingerprint(
        KeyAlg::MlDsa65,
        &keystore::fingerprint(KeyAlg::MlDsa65, &public).unwrap(),
    );
    std::fs::write(
        dir.join("authorized_keys"),
        format!(
            "falcon512+slh-dsa-shake128f {} perm=read sae=sae-7 today@example.com\n\
             ml-dsa-65 {} client=site-102 suites=std-3 sae=sae-102 the site's client\n\
             ml-dsa-65 {} client=site-103 profile=compact\n",
            STANDARD.encode(&pair),
            STANDARD.encode(&public),
            STANDARD.encode(&public),
        ),
    )
    .unwrap();

    let printed_policy = run(&config, &[], &["--print-policy"]);
    assert_eq!(printed_policy.code, Some(0), "{printed_policy}");
    for needle in [
        "Today's wire versions:\n",
        "  1 key(s) for wire 3.2, 0 for wire 2.1; 1 may ask for a QKD key\n",
        "  the gateway speaks: 3.2 (proxy.versions)\n",
        "Wire 4.0 (off: proxy.versions does not list it):\n",
        "  client site-102, profile standard, suites std-3, 1 key(s)\n",
        &format!("      {printed}\n"),
        "          line 2, SAE IDs: sae-102\n",
        "  client site-102 may use the lighter suite, std-3 (ml-dsa-65); the default is \
         std-5 (ml-dsa-87)\n",
        "  REFUSED, line 3: profile=compact on a ml-dsa-65 key, which is of the standard profile\n",
    ] {
        assert!(
            printed_policy.stdout.contains(needle),
            "{needle:?} missing: {printed_policy}"
        );
    }
    assert!(
        !printed_policy.stdout.contains("site-103,"),
        "{printed_policy}"
    );

    // It makes no signature: a signing fault record does not stop it.
    let fault = dir.join("fault");
    std::fs::create_dir(&fault).unwrap();
    let record = fault.join("signing-fault");
    std::fs::write(&record, "PQTG signing fault record\n").unwrap();
    let with_record = run(
        &config,
        &[("PQTG_FAULT_RECORD", &record)],
        &["--print-policy"],
    );
    assert_eq!(with_record.code, Some(0), "{with_record}");
    assert_eq!(with_record.stdout, printed_policy.stdout);

    // It takes no argument.
    let extra = run(&config, &[], &["--print-policy", "all"]);
    assert_eq!(extra.code, Some(1), "{extra}");
    assert!(extra.stderr.contains("takes no argument"), "{extra}");

    // The gateway itself, at start: the vendor API is not listening, so it
    // stops right after it has read the file.
    let gateway = run(&config, &[], &[]);
    assert_ne!(gateway.code, Some(0), "{gateway}");
    for needle in [
        "Loaded 1 authorized keys",
        "authorized_keys line 3 is refused: profile=compact on a ml-dsa-65 key",
        "Wire 4.0: 1 client(s) with 1 key(s) registered (off: proxy.versions does not list 4.0, \
         so none of them is let in)",
        "Wire 4.0: client site-102 may use the lighter suite, std-3 (ml-dsa-65); the \
         default is std-5 (ml-dsa-87)",
    ] {
        assert!(
            gateway.stdout.contains(needle),
            "{needle:?} missing: {gateway}"
        );
    }
    // Today's reader no longer calls the new lines unsupported.
    assert!(
        !gateway.stdout.contains("Unsupported algorithm"),
        "{gateway}"
    );
    // With the audit log off, no audit log.
    assert!(!dir.join("audit.log").exists());

    // With the audit log on: one `policy_loaded` line per start, after the
    // `startup` line, naming who is let in by fingerprint.
    let with_audit = configuration(&dir, true);
    let started = run(&with_audit, &[], &[]);
    assert_ne!(started.code, Some(0), "{started}");
    let lines: Vec<serde_json::Value> = std::fs::read_to_string(dir.join("audit.log"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let events: Vec<&str> = lines
        .iter()
        .map(|line| line["event_type"].as_str().unwrap())
        .collect();
    assert_eq!(events, ["segment_start", "startup", "policy_loaded"]);
    let loaded = &lines[2]["details"];
    assert_eq!(loaded["versions"], serde_json::json!(["3.2"]));
    assert_eq!(loaded["today"].as_array().unwrap().len(), 1);
    assert_eq!(loaded["today"][0]["wire"], "3.2");
    assert_eq!(loaded["today"][0]["sae_ids"], serde_json::json!(["sae-7"]));
    let today_print = pq_qkd_proxy::crypto::format_fingerprint(&today.identity_fingerprint());
    assert_eq!(loaded["today"][0]["fingerprint"], today_print.as_str());
    assert_eq!(
        loaded["next"]["clients"],
        serde_json::json!([{
            "name": "site-102",
            "profile": "standard",
            "suites": ["std-3"],
            "keys": [{ "fingerprint": printed, "sae_ids": ["sae-102"] }],
        }])
    );
    assert_eq!(loaded["next"]["refused"][0]["line"], 3);
    // The log still reads as a chain: nothing fails. It is not signed here
    // (no persisted identity, no key store), so it is not verified either.
    let bundle = dir.join("some.pub");
    std::fs::write(&bundle, &pair).unwrap();
    let checked = run(
        &config,
        &[],
        &[
            "--verify-audit-log",
            dir.join("audit.log").to_str().unwrap(),
            bundle.to_str().unwrap(),
        ],
    );
    assert_eq!(checked.code, Some(2), "{checked}");
    assert!(checked.stdout.contains("Result: NOT VERIFIED"), "{checked}");
}
