//! End to end: the `--verify-audit-log` command accepts a log signed by the
//! identity in `proxy.pub`, exits 1 once a covered line is changed, and exits
//! 2 for a log nothing verifies. A log signed by the key store's audit key
//! is accepted when the command is given that key's fingerprint
//! (`--audit-key`), and refused without it.

use pq_qkd_proxy::audit::{choose_audit_key, AuditKeyChoice, AuditLog, CheckpointSigner};
use pq_qkd_proxy::crypto::PqKeyExchange;
use pq_qkd_proxy::keystore::{self, KeyAlg, KeyStore};
use serde_json::json;
use std::path::Path;
use std::process::Command;
use std::sync::Arc;

fn verify(log: &Path, bundle: &Path) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
        // A record path from the shell that runs the tests must not leak in.
        .env_remove("PQTG_FAULT_RECORD")
        .arg("--verify-audit-log")
        .arg(log)
        .arg(bundle)
        .output()
        .unwrap();
    (
        out.status.code().unwrap(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
    )
}

#[test]
fn verify_command_accepts_a_signed_log_and_rejects_a_changed_one() {
    let dir = std::env::temp_dir().join(format!("pqtg-audit-cli-{}", uuid::Uuid::new_v4()));
    std::fs::create_dir_all(&dir).unwrap();
    let log_path = dir.join("audit.log");
    let bundle_path = dir.join("proxy.pub");

    let key = Arc::new(PqKeyExchange::new().unwrap());
    let mut bundle = key.falcon_pk_bytes().to_vec();
    bundle.extend_from_slice(key.slh_dsa_pk_bytes());
    std::fs::write(&bundle_path, &bundle).unwrap();

    let log = AuditLog::open(&log_path, Some(Arc::clone(&key)), 1000).unwrap();
    for peer in ["10.0.0.1:4000", "10.0.0.2:4000"] {
        log.record("connection", json!({ "peer_address": peer }))
            .unwrap();
    }
    assert!(log.checkpoint_now().unwrap());
    log.record("connection", json!({ "peer_address": "10.0.0.3:4000" }))
        .unwrap();

    let (code, out) = verify(&log_path, &bundle_path);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("Result: OK"), "{out}");
    assert!(
        out.contains("1 event(s) after the last checkpoint"),
        "{out}"
    );

    let text = std::fs::read_to_string(&log_path).unwrap();
    std::fs::write(&log_path, text.replace("10.0.0.2", "10.0.0.9")).unwrap();
    let (code, out) = verify(&log_path, &bundle_path);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("Result: FAILED"), "{out}");

    // A run without a signing key is chained but proves nothing: exit 2.
    let unsigned_path = dir.join("unsigned.log");
    let unsigned = AuditLog::open(&unsigned_path, None, 1000).unwrap();
    unsigned
        .record("connection", json!({ "peer_address": "10.0.0.4:4000" }))
        .unwrap();
    let (code, out) = verify(&unsigned_path, &bundle_path);
    assert_eq!(code, 2, "{out}");
    assert!(out.contains("Result: NOT VERIFIED"), "{out}");

    std::fs::remove_dir_all(dir).ok();
}

/// A log that ends with a signing fault (`src/signing.rs`) verifies as
/// before: the fault line is an ordinary event after the last checkpoint,
/// and the format and the verifier are unchanged.
#[test]
fn verify_command_reads_a_log_that_ends_with_a_signing_fault() {
    let dir = std::env::temp_dir().join(format!("pqtg-audit-cli-{}", uuid::Uuid::new_v4()));
    std::fs::create_dir_all(&dir).unwrap();
    let log_path = dir.join("audit.log");
    let bundle_path = dir.join("proxy.pub");

    let key = Arc::new(PqKeyExchange::new().unwrap());
    let mut bundle = key.falcon_pk_bytes().to_vec();
    bundle.extend_from_slice(key.slh_dsa_pk_bytes());
    std::fs::write(&bundle_path, &bundle).unwrap();

    let log = AuditLog::open(&log_path, Some(Arc::clone(&key)), 1000).unwrap();
    log.record("connection", json!({ "peer_address": "10.0.0.1:4000" }))
        .unwrap();
    assert!(log.checkpoint_now().unwrap());
    log.record_signing_fault(json!({ "role": "relay server", "exit_code": 86 }))
        .unwrap();
    assert!(
        !log.checkpoint_now().unwrap(),
        "no checkpoint after a fault"
    );

    let (code, out) = verify(&log_path, &bundle_path);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("Result: OK"), "{out}");
    assert!(
        out.contains("1 event(s) after the last checkpoint"),
        "{out}"
    );
    let last = std::fs::read_to_string(&log_path).unwrap();
    assert!(
        last.lines().last().unwrap().contains("\"signing_fault\""),
        "{last}"
    );
    std::fs::remove_dir_all(dir).ok();
}

/// Run `--verify-audit-log` with `args`. `PQTG_IDENTITY_PUB` is taken out,
/// so that no bundle leaks in from the shell that runs the tests.
fn verify_args(args: &[&std::ffi::OsStr]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
        .env_remove("PQTG_FAULT_RECORD")
        .env_remove("PQTG_IDENTITY_PUB")
        .arg("--verify-audit-log")
        .args(args)
        .output()
        .unwrap();
    (
        out.status.code().unwrap(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// A log whose first run the identity signed and whose second the audit key
/// of a key store signs. The command accepts it given the bundle and the
/// audit key's fingerprint as `--print-keys` prints it, says which key
/// signed each segment and that one is at category 1, and refuses it when
/// either key is missing or the fingerprint is another's.
#[test]
fn verify_command_takes_the_fingerprint_of_an_audit_key() {
    let dir = std::env::temp_dir().join(format!("pqtg-audit-cli-{}", uuid::Uuid::new_v4()));
    std::fs::create_dir_all(&dir).unwrap();
    let log_path = dir.join("audit.log");
    let bundle_path = dir.join("proxy.pub");

    // First run: the identity signs.
    let identity = Arc::new(PqKeyExchange::new().unwrap());
    let mut bundle = identity.falcon_pk_bytes().to_vec();
    bundle.extend_from_slice(identity.slh_dsa_pk_bytes());
    std::fs::write(&bundle_path, &bundle).unwrap();
    {
        let log = AuditLog::open(&log_path, Some(Arc::clone(&identity)), 1000).unwrap();
        log.record("connection", json!({ "peer_address": "10.0.0.1:4000" }))
            .unwrap();
        assert!(log.checkpoint_now().unwrap());
    }

    // Second run: the audit key of a key store made by the key command.
    let mut config = pq_qkd_proxy::ProxyConfig::default();
    config.security.key_store = Some(dir.join("keys").display().to_string());
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    pq_qkd_proxy::keycli::generate(&config, "slh-dsa-shake-256s", "audit", 365, now).unwrap();
    let store = Arc::new(KeyStore::open(&dir.join("keys")).unwrap());
    let AuditKeyChoice::Current(key) = choose_audit_key(&store, now) else {
        panic!("the audit key just made is the current one");
    };
    let printed = key.printed_fingerprint();
    {
        let log =
            AuditLog::open_with(&log_path, Some(CheckpointSigner::AuditKey(key)), 1000).unwrap();
        log.record("connection", json!({ "peer_address": "10.0.0.2:4000" }))
            .unwrap();
        assert!(log.checkpoint_now().unwrap());
    }

    // Both keys given.
    let (code, out, err) = verify_args(&[
        log_path.as_os_str(),
        bundle_path.as_os_str(),
        "--audit-key".as_ref(),
        printed.as_ref(),
    ]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("Result: OK"), "{out}");
    assert!(out.contains(&format!("Audit key:  {printed}")), "{out}");
    assert!(
        out.contains("signed with an identity's SLH-DSA-SHAKE-128f key (category 1); 1 checkpoint(s) verified"),
        "{out}"
    );
    assert!(
        out.contains(&format!(
            "signed with the audit key {printed} (category 5); 1 checkpoint(s) verified"
        )),
        "{out}"
    );
    assert!(
        out.contains("Note: 1 segment(s) are signed with an identity's"),
        "{out}"
    );
    // The fingerprint may come before the bundle, and twice.
    let (code, out, _) = verify_args(&[
        log_path.as_os_str(),
        "--audit-key".as_ref(),
        printed.as_ref(),
        "--audit-key".as_ref(),
        printed.as_ref(),
        bundle_path.as_os_str(),
    ]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out.matches("Audit key:  ").count(), 1, "{out}");

    // The bundle alone, as the command was used before: the audit key's
    // segment fails.
    let (code, out) = verify(&log_path, &bundle_path);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("Result: FAILED"), "{out}");
    assert!(out.contains("not among those given"), "{out}");
    // Another audit key's fingerprint.
    let other = keystore::format_fingerprint(KeyAlg::SlhDsaShake256s, &[7u8; 32]);
    let (code, out, _) = verify_args(&[
        log_path.as_os_str(),
        bundle_path.as_os_str(),
        "--audit-key".as_ref(),
        other.as_ref(),
    ]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.contains(&format!("not among those given: {printed}")),
        "{out}"
    );

    // What is not the fingerprint of an audit key is refused before the log
    // is read: another algorithm's, today's identity form, no value.
    let gateway = keystore::format_fingerprint(KeyAlg::MlDsa65, &[7u8; 32]);
    for (wrong, why) in [
        (gateway.as_str(), "is the fingerprint of a ml-dsa-65 key"),
        ("SHA3-256:AAAA", "--audit-key \"SHA3-256:AAAA\""),
        ("slh-dsa-shake-256s:SHA3-256:AAAA", "--audit-key"),
    ] {
        let (code, out, err) = verify_args(&[
            log_path.as_os_str(),
            bundle_path.as_os_str(),
            "--audit-key".as_ref(),
            wrong.as_ref(),
        ]);
        assert_eq!(code, 1, "{wrong}: {out}\n{err}");
        assert!(err.contains(why), "{wrong}: {err}");
        assert!(!out.contains("Result:"), "{wrong}: {out}");
    }
    for bad in [
        &[log_path.as_os_str(), "--audit-key".as_ref()][..],
        &[log_path.as_os_str(), "--force".as_ref()],
        &[
            log_path.as_os_str(),
            bundle_path.as_os_str(),
            bundle_path.as_os_str(),
        ],
    ] {
        let (code, out, err) = verify_args(bad);
        assert_eq!(code, 1, "{bad:?}: {out}\n{err}");
        assert!(err.contains("usage: --verify-audit-log"), "{bad:?}: {err}");
    }

    // A log the audit key alone signed needs no bundle. Here the second
    // run's lines are checked as a file of their own: they start with a
    // segment whose link to what came before does not match, which is a
    // failed check, and its checkpoint verifies.
    let text = std::fs::read_to_string(&log_path).unwrap();
    let second_run: Vec<&str> = text
        .lines()
        .skip_while(|line| !line.contains("\"audit_key\""))
        .collect();
    let alone = dir.join("second-run.log");
    std::fs::write(&alone, second_run.join("\n") + "\n").unwrap();
    let (code, out, err) =
        verify_args(&[alone.as_os_str(), "--audit-key".as_ref(), printed.as_ref()]);
    assert_eq!(code, 1, "{out}\n{err}");
    // No bundle was read, unless this machine has one at the built-in path.
    if !Path::new("/etc/pq-qkd-proxy/proxy.pub").exists() {
        assert!(!out.contains("Key:        "), "{out}");
    }
    assert!(out.contains("1 checkpoint(s) verified"), "{out}");
    assert!(out.contains("does not match the line before it"), "{out}");

    std::fs::remove_dir_all(dir).ok();
}
