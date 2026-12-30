//! Audit-trail benchmarks: what a signed checkpoint costs.
//!
//! The audit log signs one checkpoint per `audit_checkpoint_events` events
//! or `audit_checkpoint_secs` seconds, not every line, so the cost per
//! checkpoint is what counts (T9 in `docs/THREAT-MODEL.md`). One of two keys
//! signs it:
//!
//! ```text
//! the identity's key   SLH-DSA-SHAKE-128f   category 1   when the key store holds no audit key
//! an audit key         SLH-DSA-SHAKE-256s   category 5   made with --generate-keys --role audit
//! ```
//!
//! Run with `cargo bench --bench audit`.
//!
//! For the identity's key: a signature on an audit line and its
//! verification. For an audit key, through the code PQTG itself runs:
//!
//! - its key pair, made once per key;
//! - a checkpoint (`AuditLog::checkpoint_now`): one signature through the one
//!   place that signs (`src/signing.rs`), and the line written;
//! - the audit log's verifier on a run of one event and one checkpoint
//!   (`audit::verify_log_with`), which is one verification;
//! - what a start pays (`keystore::load`): the key signs a fixed message and
//!   that signature is verified, before the key signs anything else.
//!
//! One SLH-DSA-SHAKE-256s signature takes about a second on a fast desktop
//! processor and many times that on a small one, so the audit key's group is
//! timed over ten samples, of one signature each where a signature is slow.

use criterion::{black_box, criterion_group, criterion_main, BatchSize, Criterion, SamplingMode};
use pq_qkd_proxy::audit::{self, AuditKeyChoice, AuditLog, CheckpointSigner, TrustedKeys, Verdict};
use pq_qkd_proxy::crypto::PqKeyExchange;
use pq_qkd_proxy::keystore::{self, KeyAlg, KeyRecord, KeyStore, Role};
use pq_qkd_proxy::provider;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// The algorithm of an audit key (`keystore::Role::takes`).
const AUDIT_KEY_ALG: KeyAlg = KeyAlg::SlhDsaShake256s;

fn bench_slh_dsa_sign_audit_line(c: &mut Criterion) {
    let server = PqKeyExchange::new().unwrap();
    let line = b"2026-05-05T18:00:00Z key_request peer=1.2.3.4 size=32 key_id=uuid-1";
    c.bench_function("slh_dsa_sign_audit_line (SLH-DSA-Shake128f)", |b| {
        b.iter(|| {
            let sig = server.sign_hash_based(line).unwrap();
            black_box(sig);
        })
    });
}

fn bench_slh_dsa_verify_audit_line(c: &mut Criterion) {
    let server = PqKeyExchange::new().unwrap();
    let line = b"2026-05-05T18:00:00Z key_request peer=1.2.3.4 size=32 key_id=uuid-1";
    let sig = server.sign_hash_based(line).unwrap();
    let vk = server.slh_dsa_pk_bytes().to_vec();
    c.bench_function("slh_dsa_verify_audit_line (SLH-DSA-Shake128f)", |b| {
        b.iter(|| {
            let ok = PqKeyExchange::verify_slh_dsa(line, &sig, &vk).unwrap();
            black_box(ok);
        })
    });
}

/// A folder of its own under the system's temporary folder, removed when
/// dropped.
struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!("pqtg-bench-audit-{}", uuid::Uuid::new_v4()));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn bench_audit_key(c: &mut Criterion) {
    let provider = provider::current();
    let algorithm = AUDIT_KEY_ALG.sign_algorithm();
    let name = AUDIT_KEY_ALG.name();
    let mut group = c.benchmark_group("audit key");
    // Where one iteration takes seconds, this is ten samples of one
    // iteration each, after a warm-up of one.
    group.sample_size(10);
    group.sampling_mode(SamplingMode::Flat);
    group.warm_up_time(Duration::from_millis(500));
    group.measurement_time(Duration::from_secs(10));

    group.bench_function(format!("sig_keygen ({name})"), |b| {
        b.iter(|| black_box(provider.generate_signing_key(algorithm).unwrap()))
    });

    // A key store that holds one audit key, as `--generate-keys --role audit`
    // makes it: the key is written, read back and tried.
    let dir = TempDir::new();
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let mut store = KeyStore::create(&dir.0.join("keys")).unwrap();
    let (key, public) = provider.generate_signing_key(algorithm).unwrap();
    let record = KeyRecord {
        algorithm: AUDIT_KEY_ALG,
        role: Role::Audit,
        created: now,
        not_after: now + 365 * 86_400,
        secret: provider.export_signing_key(&key).unwrap(),
        public,
    };
    let added = store.add(&record).unwrap();
    let (key_file, fingerprint) = (added.file.clone(), added.fingerprint);
    let store = Arc::new(store);
    let AuditKeyChoice::Current(audit_key) = audit::choose_audit_key(&store, now) else {
        panic!("the store's audit key was not chosen");
    };
    let trusted = TrustedKeys {
        identity_slh_dsa_vk: None,
        audit_keys: vec![fingerprint],
    };
    let verified = |text: &[u8]| {
        let report = audit::verify_log_with(text, &trusted).unwrap();
        assert_eq!(report.verdict(), Verdict::Verified, "{report:?}");
        report
    };

    // A checkpoint. The log is opened as a gateway with an audit key opens
    // it, with no checkpoint asked for by the count of events; each
    // iteration logs one event, which is not timed, and signs it.
    let path = dir.0.join("audit.log");
    let log = AuditLog::open_with(
        &path,
        Some(CheckpointSigner::AuditKey(audit_key.clone())),
        u64::MAX,
    )
    .unwrap();
    group.bench_function(format!("checkpoint ({name})"), |b| {
        b.iter_batched(
            || {
                log.record("bench", serde_json::json!({ "what": "one event" }))
                    .unwrap()
            },
            |()| assert!(log.checkpoint_now().unwrap()),
            BatchSize::PerIteration,
        )
    });
    // What was timed were checkpoints the log's own verifier accepts, under
    // that key and no other.
    let report = verified(&std::fs::read(&path).unwrap());
    assert!(report.segments[0].checkpoints >= 1, "{report:?}");

    // The verifier, on a run of one event and one checkpoint: reading three
    // lines and one verification.
    let one = dir.0.join("one-checkpoint.log");
    let short =
        AuditLog::open_with(&one, Some(CheckpointSigner::AuditKey(audit_key)), u64::MAX).unwrap();
    short
        .record("bench", serde_json::json!({ "what": "one event" }))
        .unwrap();
    assert!(short.checkpoint_now().unwrap());
    let text = std::fs::read(&one).unwrap();
    assert_eq!(verified(&text).segments[0].checkpoints, 1);
    group.bench_function(format!("verify a run of one checkpoint ({name})"), |b| {
        b.iter(|| black_box(verified(black_box(text.as_slice()))))
    });

    // A start: the key store loads the key file, and the key signs a fixed
    // message whose signature is then verified.
    group.bench_function(format!("key store loads the key ({name})"), |b| {
        b.iter(|| black_box(keystore::load(&key_file).unwrap()))
    });
    group.finish();
}

criterion_group!(
    benches,
    bench_slh_dsa_sign_audit_line,
    bench_slh_dsa_verify_audit_line,
    bench_audit_key,
);
criterion_main!(benches);
