//! The one place PQTG signs, and what happens when a signer reports a fault.
//!
//! Every signature the gateway and the relay make, Falcon-512 and
//! SLH-DSA-SHAKE-128f (the Stateless Hash-based Digital Signature Algorithm)
//! alike, goes through [`sign`]. Since `paraxiom-pqc`
//! 0.2.1 (falcon-rs 0.3.1), each new Falcon signature is checked against the
//! public key before it is returned. When that check fails, falcon-rs wipes
//! the signature and `paraxiom-pqc` returns `PqcError::Sign("FaultDetected")`:
//! the computation went wrong between signing and checking, through failing
//! hardware or a fault attack, and a Falcon signature made from a corrupted
//! state can expose the secret key. That signature never leaves the signer,
//! but the host that produced it should not sign again.
//!
//! A signer that panics is treated the same way. falcon-rs panics when the
//! state of its pseudo-random number generator (PRNG) is corrupted ("PRNG
//! corruption: discrete Gaussian sampler failed after 1000 iterations",
//! below 2^-1000 in normal use), and a panic inside a signer has no other
//! expected cause. Without this, the per-connection task would catch the
//! panic and the process would go on signing.
//!
//! On such a fault, [`sign`]:
//!
//! 1. sets a process-wide latch first. From then on this process makes no
//!    signature of any kind: [`sign`] refuses before it reaches the signer,
//!    and drops a signature that another thread finishes after the latch was
//!    set;
//! 2. writes the fault record, a plain-text file, when the environment
//!    variable `PQTG_FAULT_RECORD` names one (`src/fault_record.rs`). The
//!    record keeps the process stopped across restarts and reboots: while it
//!    exists, [`check_fault_record_at_startup`] refuses to start. It comes
//!    before the log line because it is the one record of the fault that
//!    survives a reboot (the journal of a board may live in memory only), so
//!    it is on disk as early as possible, and the log line can say where it
//!    is;
//! 3. logs one ERROR line with the cause, the role and the signature that
//!    faulted (relay client hello, relay server transcript, gateway
//!    transcript, audit checkpoint, and so on), and where the record is, or
//!    why there is none;
//! 4. writes a `signing_fault` event to the audit log if one is running. A
//!    standalone relay has none. Writing it requests no checkpoint, since a
//!    checkpoint is itself an SLH-DSA signature;
//! 5. calls `std::process::exit` with [`FALCON_FAULT_EXIT_CODE`] (86).
//!    Nothing is drained, so no other task gets the chance to sign.
//!
//! Steps 2, 3 and 4 each get at most [`FAULT_REPORT_LIMIT`] (2 seconds): a
//! stalled disk or journal delays the exit by at most about 6 seconds, and
//! the record or line it blocked is then missing or cut short. The latch is
//! already set while they run, and the stop never waits for the record: a
//! record that cannot be written is reported, and the process stops anyway.
//!
//! Any other signing error is an ordinary error and changes nothing here: a
//! malformed key, for one, gives `Sign("FormatError")`, and so does every
//! other code falcon-rs returns, `Sign("SizeError")` included. Only a signer
//! that reports `FaultDetected`, or panics, reaches the response. No flag,
//! configuration key or cargo feature leads to it, and no environment
//! variable: `PQTG_FAULT_RECORD` only names where the record goes, and can
//! neither set the latch nor stop a running process. A record that exists
//! when the binary starts stops that start, with exit code 86, before
//! anything is signed: that is the earlier stop carried over, not a new
//! response. When no record exists, the start also stops, with an ordinary
//! error (exit code 1), if a record could not be written in its folder
//! ([`check_fault_record_at_startup`]). The tests inject the effects
//! ([`FaultEffects`]) and a fake signer instead, so no test sets the
//! process-wide latch or exits the test process (the tests of the
//! production effects run in a child process).
//!
//! A program that links the library gets the same response: its process
//! stops too, and writes a record when `PQTG_FAULT_RECORD` is set. See
//! SPECS.md section 10 and docs/THREAT-MODEL.md T15.

use crate::audit;
pub use crate::fault_record::FAULT_RECORD_ENV;
use crate::fault_record::{self, RecordOutcome};
use crate::provider::{self, CryptoProvider, KeyHandle};
use anyhow::{anyhow, Result};
use chrono::{SecondsFormat, Utc};
use paraxiom_pqc::sign::{SignAlgorithm, Signature};
use paraxiom_pqc::PqcError;
use serde_json::{json, Value};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, Mutex, OnceLock, PoisonError};
use std::time::Duration;
use tracing::error;

/// Exit status of a process that stopped after a signing fault.
///
/// It avoids 0 (success), 1 (`main` returned an error), 2 (the usual code
/// for command-line errors, and `--verify-audit-log` when part of the log
/// cannot be verified), 64 to 78 (the meanings of `sysexits.h`), 101 (a Rust
/// panic) and 126 and up (the shell's "cannot execute" and "not found", and
/// 128 plus a signal number). The board kit's relay unit names it in
/// `RestartPreventExitStatus=`, so that systemd does not restart a relay that
/// stopped this way. A start refused because a fault record exists
/// ([`check_fault_record_at_startup`]) exits with it too.
pub const FALCON_FAULT_EXIT_CODE: i32 = 86;

/// Exit statuses that already mean something else (see above).
const fn reserved_exit_code(code: i32) -> bool {
    matches!(code, i32::MIN..=2 | 64..=78 | 101 | 126..=i32::MAX)
}

const _: () = assert!(!reserved_exit_code(FALCON_FAULT_EXIT_CODE));

/// How long the process waits for each step of the report, the fault
/// record, the ERROR line and the audit record, before it exits anyway.
pub const FAULT_REPORT_LIMIT: Duration = Duration::from_secs(2);

/// The process-wide latch. Only [`ProcessEffects`] reads or sets it.
static FAULT_LATCH: AtomicBool = AtomicBool::new(false);

/// The record path [`check_fault_record_at_startup`] read, so that the
/// record a fault writes later goes where the startup check looked. Unset in
/// a program that never ran the check (a library caller), which reads the
/// environment variable when a fault comes.
static CONFIGURED_RECORD: OnceLock<Option<PathBuf>> = OnceLock::new();

/// How many of the entries that block a start the ERROR line describes.
const SHOWN_AT_START: usize = 3;

/// Which signature is being made, for the ERROR line and the audit record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignSite {
    /// Relay client: the hello it signs with its identity
    /// (`relay::RelayHello::sign`).
    RelayClientHello,
    /// Relay server: the handshake transcript (`relay::answer_client`).
    RelayServerTranscript,
    /// Gateway: the wire 2.1 handshake transcript
    /// (`proxy::ServerHandshake::respond`).
    GatewayV2Transcript,
    /// Gateway: the wire 3.2 handshake transcript
    /// (`proxy::ServerHandshake::respond_v3`).
    GatewayV3Transcript,
    /// Gateway: a key response inside a session
    /// (`crypto::PqSession::sign_and_encrypt` at the server end).
    GatewayKeyResponse,
    /// Gateway client, a library caller: the wire 3.2 hello
    /// (`proxy::ClientHelloV3::sign`).
    GatewayClientHello,
    /// Gateway client, a library caller: a request inside a session
    /// (`crypto::PqSession::sign_and_encrypt` at the client end).
    GatewayClientRequest,
    /// Audit log: a checkpoint over the chain head, with the SLH-DSA key
    /// (`crypto::PqKeyExchange::sign_hash_based`).
    AuditCheckpoint,
    /// A library caller of `crypto::PqKeyExchange::sign_transcript`.
    LibraryCaller,
    /// The signing layer of wire 4.0 called directly
    /// (`suite::SigIdentity::sign`): ML-DSA, Falcon-512 or SLH-DSA,
    /// with the algorithm and a domain inside the signed bytes. The
    /// handshake of wire 4.0 does not sign through this site: it has the
    /// two sites below.
    /// `#[allow(dead_code)]` because the bin has no `suite` module: only the
    /// library signs through this site.
    #[allow(dead_code)]
    SuiteSignature,
    /// Gateway client, a library caller: the wire 4.0 hello
    /// (`wire4::ClientHelloV4::sign`, `sign_with_key`).
    GatewayV4ClientHello,
    /// Gateway: the wire 4.0 handshake transcript
    /// (`wire4::ServerHelloV4::sign`).
    #[allow(dead_code)]
    GatewayV4Transcript,
    /// The check at startup that the provider signs and verifies with every
    /// algorithm it offers ([`provider_startup_check`]), on throwaway keys.
    ProviderStartupCheck,
    /// The key store: the trial signature a key makes when its file is
    /// loaded, to show that the secret key and the public key in the file
    /// belong together (`keystore::load`).
    KeyFileCheck,
    /// The status log's writer: its signature on a tree head
    /// (`statuslog::head::sign_head`). Nothing in the gateway or the relay
    /// runs a status log yet.
    StatusLogHead,
    /// A status log witness: its cosignature on a head the writer signed
    /// (`statuslog::head::cosign`).
    StatusLogCosign,
    /// The organization: its signature on the record of an install
    /// (`install_record::sign`), made by `--sign-install-record`
    /// (`src/recordcli.rs`).
    InstallRecord,
    /// The organization: its signature on the statement that takes a record
    /// back (`install_record::revoke`). No command makes one yet.
    RecordRevocation,
}

impl SignSite {
    /// Who signs.
    pub fn role(self) -> &'static str {
        match self {
            Self::RelayClientHello => "relay client",
            Self::RelayServerTranscript => "relay server",
            Self::GatewayV2Transcript | Self::GatewayV3Transcript | Self::GatewayKeyResponse => {
                "gateway"
            }
            Self::GatewayV4Transcript => "gateway",
            Self::GatewayClientHello | Self::GatewayClientRequest | Self::GatewayV4ClientHello => {
                "gateway client"
            }
            Self::AuditCheckpoint => "audit log",
            Self::LibraryCaller => "library caller",
            Self::SuiteSignature => "suite signing layer",
            Self::ProviderStartupCheck => "startup check",
            Self::KeyFileCheck => "key store",
            Self::StatusLogHead => "status log writer",
            Self::StatusLogCosign => "status log witness",
            Self::InstallRecord | Self::RecordRevocation => "organization",
        }
    }

    /// Which signature.
    pub fn signature(self) -> &'static str {
        match self {
            Self::RelayClientHello => "hello signature",
            Self::RelayServerTranscript => "handshake transcript signature",
            Self::GatewayV2Transcript => "handshake transcript signature (wire 2.1)",
            Self::GatewayV3Transcript => "handshake transcript signature (wire 3.2)",
            Self::GatewayKeyResponse => "key response signature",
            Self::GatewayClientHello => "hello signature (wire 3.2)",
            Self::GatewayClientRequest => "request signature",
            Self::GatewayV4ClientHello => "hello signature (wire 4.0)",
            Self::GatewayV4Transcript => "handshake transcript signature (wire 4.0)",
            Self::AuditCheckpoint => "checkpoint signature",
            Self::LibraryCaller => "signature (PqKeyExchange::sign_transcript)",
            Self::SuiteSignature => "signature (suite::SigIdentity::sign)",
            Self::ProviderStartupCheck => "trial signature of the cryptographic provider",
            Self::KeyFileCheck => "trial signature of a key being loaded",
            Self::StatusLogHead => "signature on a tree head",
            Self::StatusLogCosign => "cosignature on a tree head",
            Self::InstallRecord => "signature on an install's record",
            Self::RecordRevocation => "signature on the revocation of an install's record",
        }
    }
}

fn algorithm_name(algorithm: SignAlgorithm) -> &'static str {
    match algorithm {
        SignAlgorithm::Falcon512 => "Falcon-512",
        SignAlgorithm::Falcon1024 => "Falcon-1024",
        SignAlgorithm::SlhDsaShake128f => "SLH-DSA-SHAKE-128f",
        SignAlgorithm::SlhDsaShake256s => "SLH-DSA-SHAKE-256s",
        SignAlgorithm::SlhDsaShake256f => "SLH-DSA-SHAKE-256f",
        SignAlgorithm::MlDsa44 => "ML-DSA-44",
        SignAlgorithm::MlDsa65 => "ML-DSA-65",
        SignAlgorithm::MlDsa87 => "ML-DSA-87",
    }
}

/// Is this signing error a detected fault? Exactly `Sign("FaultDetected")`:
/// `paraxiom-pqc` 0.2.1 formats falcon-rs 0.3.1's `FalconError` with `{:?}`,
/// and that is how `FalconError::FaultDetected` prints. Nothing else is a
/// fault: `Sign("FormatError")` (a malformed key), `Sign("SizeError")`, wrong
/// lengths and every other error stay ordinary errors. (A signer that panics
/// returns no error at all; [`guard`] treats that as a fault too.)
pub fn is_fault(e: &PqcError) -> bool {
    matches!(e, PqcError::Sign(s) if s == "FaultDetected")
}

/// How the fault showed itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FaultKind {
    /// The signer returned `Sign("FaultDetected")`.
    Detected,
    /// The signer panicked.
    Panicked,
}

/// What the ERROR line and the audit record say about a fault.
#[derive(Debug)]
pub(crate) struct FaultReport {
    site: SignSite,
    algorithm: SignAlgorithm,
    kind: FaultKind,
    /// The signer's error and its sources, outermost first, or the panic.
    cause: String,
    /// The signer's error as `{:?}`, which names the variant, or the panic.
    debug: String,
}

impl FaultReport {
    fn detected(site: SignSite, algorithm: SignAlgorithm, e: &PqcError) -> Self {
        let mut cause = e.to_string();
        let mut source = std::error::Error::source(e);
        while let Some(s) = source {
            cause.push_str(": ");
            cause.push_str(&s.to_string());
            source = s.source();
        }
        Self {
            site,
            algorithm,
            kind: FaultKind::Detected,
            cause,
            debug: format!("{e:?}"),
        }
    }

    fn panicked(site: SignSite, algorithm: SignAlgorithm, message: &str) -> Self {
        Self {
            site,
            algorithm,
            kind: FaultKind::Panicked,
            cause: format!("the signer panicked: {message}"),
            debug: format!("panic({message:?})"),
        }
    }

    /// What happened, in one sentence or two: the first part of the ERROR
    /// line, and of the record's account.
    fn what(&self) -> String {
        match self.kind {
            FaultKind::Detected => format!(
                "the {alg} signer reported a fault while making the {role}'s {sig} and \
                 discarded that signature. Cause: {cause} ({debug}). Failing hardware or a \
                 fault attack can cause this.",
                alg = algorithm_name(self.algorithm),
                role = self.site.role(),
                sig = self.site.signature(),
                cause = self.cause,
                debug = self.debug,
            ),
            FaultKind::Panicked => format!(
                "the {alg} signer panicked while making the {role}'s {sig}, so no signature \
                 was made. Cause: {cause}. A panic inside a signer is taken as a detected \
                 fault: falcon-rs panics like this when the state of its pseudo-random number \
                 generator (PRNG) is corrupted, which failing hardware or a fault attack can \
                 cause.",
                alg = algorithm_name(self.algorithm),
                role = self.site.role(),
                sig = self.site.signature(),
                cause = self.cause,
            ),
        }
    }

    /// The kind, as the audit event and the record name it.
    fn kind_name(&self) -> &'static str {
        match self.kind {
            FaultKind::Detected => "fault_detected",
            FaultKind::Panicked => "signer_panic",
        }
    }

    /// The ERROR line, with what came of the record.
    pub(crate) fn message(&self, record: &RecordOutcome) -> String {
        format!(
            "SIGNING FAULT: {what} This process makes no further signature and stops now with \
             exit code {code}. {record} Do not just restart it: read SPECS.md section 10, \
             \"Signing faults\".",
            what = self.what(),
            code = FALCON_FAULT_EXIT_CODE,
            record = record_sentence(record),
        )
    }

    /// The text of the fault record, written at `time` (Coordinated
    /// Universal Time, UTC, as 2026-11-05T12:34:56.789Z) by process `pid`.
    /// Its first line is `fault_record::RECORD_HEADER`; then one field per
    /// line, `name: value`, with every value on one line
    /// (`fault_record::one_line`); then what happened and what to do.
    pub(crate) fn record_text(&self, time: &str, pid: u32) -> String {
        let one_line = fault_record::one_line;
        let lines = [
            fault_record::RECORD_HEADER.to_owned(),
            format!("time (UTC): {}", one_line(time)),
            format!("process id: {pid}"),
            format!("version: PQTG {} (pq-qkd-proxy)", env!("CARGO_PKG_VERSION")),
            format!("role: {}", self.site.role()),
            format!("signature: {}", self.site.signature()),
            format!("algorithm: {}", algorithm_name(self.algorithm)),
            format!("kind: {}", self.kind_name()),
            format!("cause: {}", one_line(&self.cause)),
            format!("cause (Debug): {}", one_line(&self.debug)),
            format!("exit code: {FALCON_FAULT_EXIT_CODE}"),
            String::new(),
            format!("What happened: {}", one_line(&self.what())),
            String::new(),
            "PQTG made no further signature and stopped. It does not start again while this \
             file exists, even after a reboot, and nothing removes this file for you."
                .to_owned(),
            String::new(),
            "What to do (SPECS.md section 10, \"Signing faults\"):".to_owned(),
            "1. Copy this file off the board, with the system log of the same time (journalctl \
             -b, with any kernel line about memory, power or heat)."
                .to_owned(),
            "2. Decide whether the hardware can be trusted before it signs again; if an attack \
             is possible, rotate the identity and update every peer's pin."
                .to_owned(),
            "3. Remove this file by hand, with every other file in its folder whose name \
             starts with this file's name. Only then does PQTG start again."
                .to_owned(),
        ];
        let mut text = lines.join("\n");
        text.push('\n');
        text
    }

    /// The `details` of the audit event.
    pub(crate) fn audit_details(&self) -> Value {
        json!({
            "kind": self.kind_name(),
            "role": self.site.role(),
            "signature": self.site.signature(),
            "algorithm": algorithm_name(self.algorithm),
            "error": self.cause,
            "error_debug": self.debug,
            "exit_code": FALCON_FAULT_EXIT_CODE,
        })
    }
}

/// The sentence of the ERROR line that says what came of the record.
fn record_sentence(record: &RecordOutcome) -> String {
    let after = "PQTG does not start again while it exists, even after a reboot. Copy it off \
                 this host, then remove it by hand.";
    match record {
        RecordOutcome::NotConfigured => format!(
            "No fault record was written ({FAULT_RECORD_ENV} is not set): nothing on disk keeps \
             this process from being started again, and a supervisor that starts it at boot \
             starts it again after a reboot."
        ),
        RecordOutcome::Unusable(why) => format!(
            "No fault record was written: {FAULT_RECORD_ENV} {why}, so nothing on disk keeps \
             this process from being started again."
        ),
        RecordOutcome::Written { path, problems } if problems.is_empty() => {
            format!("The fault record is {}: {after}", show(path))
        }
        RecordOutcome::Written { path, problems } => format!(
            "The fault record is {} ({}): {after}",
            show(path),
            problems.join("; ")
        ),
        RecordOutcome::NotWritten { path, error } => format!(
            "The fault record {} could not be written: {error}. Nothing on disk keeps this \
             process from being started again.",
            show(path)
        ),
        RecordOutcome::NotConfirmed { path } => format!(
            "The fault record {} was not confirmed within {} s: it may be missing or \
             incomplete.",
            show(path),
            FAULT_REPORT_LIMIT.as_secs()
        ),
    }
}

/// A path, for a log line: on one line, with no control character.
fn show(path: &Path) -> String {
    fault_record::one_line(&path.to_string_lossy())
}

/// What happens around a signature: the latch, the fault record, the ERROR
/// line, the audit record and the exit. Production uses [`ProcessEffects`];
/// the tests inject their own, so no test touches the process-wide latch or
/// exits.
pub(crate) trait FaultEffects {
    /// Has a fault been seen? Then nothing is signed.
    fn latched(&self) -> bool;
    /// Set the latch. True for the one caller that set it; a caller that
    /// finds it already set lost a race with another thread's fault.
    fn latch(&self) -> bool;
    /// Write the fault record, if a record file is configured, and say what
    /// came of it.
    fn persist(&self, report: &FaultReport) -> RecordOutcome;
    /// Log `message` at ERROR.
    fn log(&self, message: &str);
    /// Record the fault in the audit log, if one is running, requesting no
    /// checkpoint.
    fn audit(&self, report: &FaultReport);
    /// Stop the process with `code`. The production effect never returns.
    fn exit(&self, code: i32);
}

/// The effects of a real process: the static latch, the record file
/// `PQTG_FAULT_RECORD` names, `tracing`, the audit log the binary started
/// (`audit::init_signed`), and `std::process::exit`.
pub(crate) struct ProcessEffects;

/// The record path: the one the startup check read, or, in a program that
/// never ran the check (a library caller), the environment variable read
/// now.
fn configured_record() -> Result<Option<PathBuf>, String> {
    match CONFIGURED_RECORD.get() {
        Some(path) => Ok(path.clone()),
        None => fault_record::configured(std::env::var_os(FAULT_RECORD_ENV).as_deref()),
    }
}

/// Test only: a stalled disk under the record. Set only in a child process
/// (`signing::tests`), never in the test process itself.
#[cfg(test)]
static STALL_RECORD_WRITE: AtomicBool = AtomicBool::new(false);

impl FaultEffects for ProcessEffects {
    fn latched(&self) -> bool {
        FAULT_LATCH.load(Ordering::SeqCst)
    }

    fn latch(&self) -> bool {
        FAULT_LATCH
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    }

    fn persist(&self, report: &FaultReport) -> RecordOutcome {
        let path = match configured_record() {
            Ok(Some(path)) => path,
            Ok(None) => return RecordOutcome::NotConfigured,
            Err(why) => return RecordOutcome::Unusable(why),
        };
        let text = report.record_text(
            &Utc::now().to_rfc3339_opts(SecondsFormat::Millis, true),
            std::process::id(),
        );
        let target = path.clone();
        // Bounded, like the log line and the audit record: a stalled disk
        // must not keep this process alive.
        within_value(FAULT_REPORT_LIMIT, move || {
            #[cfg(test)]
            while STALL_RECORD_WRITE.load(Ordering::SeqCst) {
                std::thread::park();
            }
            fault_record::write(&target, text.as_bytes(), fault_record::temp_names(&target))
        })
        .unwrap_or(RecordOutcome::NotConfirmed { path })
    }

    fn log(&self, message: &str) {
        let message = message.to_owned();
        // Bounded: with the journal stalled, a write to standard output
        // blocks, and that must not keep this process alive.
        within(FAULT_REPORT_LIMIT, move || {
            error!("{message}");
            // On a host with no audit log and no record file the journal is
            // the only record, so the line must not depend on the log
            // filter: when the filter (or a program with no subscriber)
            // drops ERROR lines here, write it to standard error instead.
            if !tracing::enabled!(tracing::Level::ERROR) {
                eprintln!("pq-qkd-proxy: {message}");
            }
        });
    }

    fn audit(&self, report: &FaultReport) {
        let details = report.audit_details();
        // Bounded, like the log line: a stalled disk must not keep this
        // process alive.
        within(FAULT_REPORT_LIMIT, move || {
            audit::log_signing_fault(details)
        });
    }

    fn exit(&self, code: i32) {
        // No explicit flush here: `std::process::exit` flushes standard
        // output itself, with a `try_lock`, so a writer stuck on a stalled
        // journal cannot hold it up, where a flush here could block.
        std::process::exit(code);
    }
}

/// Run `work` on a helper thread and wait at most `limit` for it; true when
/// it finished in time. When no thread can be started, `work` runs here,
/// unbounded: the record matters more than the delay.
pub(crate) fn within(limit: Duration, work: impl FnOnce() + Send + 'static) -> bool {
    let job = Arc::new(Mutex::new(Some(work)));
    let (done, finished) = mpsc::channel();
    let helper_job = Arc::clone(&job);
    let spawned = std::thread::Builder::new()
        .name("pqtg-signing-fault".into())
        .spawn(move || {
            let work = helper_job
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .take();
            if let Some(work) = work {
                work();
            }
            let _ = done.send(());
        });
    match spawned {
        Ok(_) => finished.recv_timeout(limit).is_ok(),
        Err(_) => {
            let work = job.lock().unwrap_or_else(PoisonError::into_inner).take();
            if let Some(work) = work {
                work();
            }
            true
        }
    }
}

/// [`within`], for work that gives a value: the value when it finished in
/// time, `None` otherwise.
pub(crate) fn within_value<T: Send + 'static>(
    limit: Duration,
    work: impl FnOnce() -> T + Send + 'static,
) -> Option<T> {
    let slot = Arc::new(Mutex::new(None));
    let out = Arc::clone(&slot);
    let finished = within(limit, move || {
        let value = work();
        *out.lock().unwrap_or_else(PoisonError::into_inner) = Some(value);
    });
    if !finished {
        return None;
    }
    let value = slot.lock().unwrap_or_else(PoisonError::into_inner).take();
    value
}

/// Make one signature with `key` over `msg`, as `site`. This is the one way
/// to a signer in PQTG: every signature goes through here, whatever the
/// algorithm and whatever the provider that holds the key
/// (`tests/fault_stop_sources.rs` checks that). See the module docs for what
/// a fault does.
pub(crate) fn sign(key: &KeyHandle, msg: &[u8], site: SignSite) -> Result<Vec<u8>> {
    #[cfg(test)]
    sites::record(site);
    let provider = provider::current();
    the_first_signature_is_the_trial(provider, key, site)?;
    sign_through(provider, &ProcessEffects, key, msg, site)
}

/// A key of an algorithm the check at startup leaves out
/// (`CryptoProvider::signature_algorithms_tried_with_the_key`) signs nothing
/// but its own trial until that trial has verified: the key store makes the
/// trial when it loads the key (`keystore::load`, site
/// [`SignSite::KeyFileCheck`]) and marks the key. So no algorithm signs for
/// real in this process before it has signed and verified once: at startup
/// for the fast ones, with the key itself for the slow one.
fn the_first_signature_is_the_trial(
    provider: &dyn CryptoProvider,
    key: &KeyHandle,
    site: SignSite,
) -> Result<()> {
    let algorithm = key.algorithm();
    if site == SignSite::KeyFileCheck
        || key.is_tried()
        || !provider
            .signature_algorithms_tried_with_the_key()
            .contains(&algorithm)
    {
        return Ok(());
    }
    Err(anyhow!(
        "the {}'s {} was not made: this {} key has not made its trial signature yet (a key of \
         this algorithm is tried when the key store loads it)",
        site.role(),
        site.signature(),
        algorithm_name(algorithm)
    ))
}

/// [`sign`], over any provider and any effects. The one call to a provider's
/// signer.
pub(crate) fn sign_through<E: FaultEffects>(
    provider: &dyn CryptoProvider,
    effects: &E,
    key: &KeyHandle,
    msg: &[u8],
    site: SignSite,
) -> Result<Vec<u8>> {
    guard(effects, site, key.algorithm(), || {
        provider.raw_sign(key, msg)
    })
}

/// Before this process serves: the provider says what it is, and makes and
/// verifies one signature with every algorithm it offers, on keys made for
/// the occasion and dropped. A provider that cannot do that stops the start
/// with the reason. The trial signatures go through [`sign`] like any other,
/// so a fault here stops the process as a fault later would. Then the
/// provider's own check runs for what it does besides signing
/// (`provider::startup_check`).
///
/// Left out: the algorithms whose one signature takes seconds
/// (`CryptoProvider::signature_algorithms_tried_with_the_key`). Each of
/// their keys is tried when it is loaded instead, and [`sign`] refuses such
/// a key before that.
pub fn provider_startup_check() -> Result<()> {
    let provider = provider::current();
    let info = provider.info();
    tracing::info!(
        "Cryptographic provider: {} {} ({})",
        info.name,
        info.version,
        info.validation
            .map_or("no validation reference".to_string(), |v| format!(
                "validation reference {v}"
            ))
    );
    const TRIAL: &[u8] = b"pqtg provider startup check";
    let with_the_key = provider.signature_algorithms_tried_with_the_key();
    for &algorithm in provider.signature_algorithms() {
        let name = algorithm_name(algorithm);
        if with_the_key.contains(&algorithm) {
            tracing::debug!("Provider startup check: {name} is tried when a key of it is loaded");
            continue;
        }
        let (key, vk) = provider
            .generate_signing_key(algorithm)
            .map_err(|e| anyhow!("provider startup check, {name}: no key: {e:#}"))?;
        let signature = sign(&key, TRIAL, SignSite::ProviderStartupCheck)
            .map_err(|e| anyhow!("provider startup check, {name}: no signature: {e:#}"))?;
        let ok = provider
            .verify(algorithm, &vk, TRIAL, &signature)
            .map_err(|e| anyhow!("provider startup check, {name}: verification failed: {e:#}"))?;
        if !ok {
            return Err(anyhow!(
                "provider startup check, {name}: the provider does not verify its own signature"
            ));
        }
    }
    provider::startup_check(provider)
}

/// The chokepoint, over any effects and any signer. `signer` makes one
/// signature; it is never called once the latch is set.
pub(crate) fn guard<E: FaultEffects>(
    effects: &E,
    site: SignSite,
    algorithm: SignAlgorithm,
    signer: impl FnOnce() -> std::result::Result<Signature, PqcError>,
) -> Result<Vec<u8>> {
    if effects.latched() {
        return Err(refusal(site));
    }
    // The signer runs under `catch_unwind`, so that a panic in it reaches the
    // response below instead of the per-connection task, which would catch
    // it and leave the process signing. Nothing the signer touched is used
    // again after a panic: the latch is set and the process stops.
    match catch_unwind(AssertUnwindSafe(signer)) {
        Ok(Ok(signature)) => {
            // Another thread saw a fault while this signature was being
            // made: drop it rather than hand it out.
            if effects.latched() {
                return Err(refusal(site));
            }
            Ok(signature.bytes)
        }
        Ok(Err(e)) if is_fault(&e) => {
            stop(effects, FaultReport::detected(site, algorithm, &e));
            Err(anyhow::Error::new(e).context(stopping(site, algorithm)))
        }
        Ok(Err(e)) => Err(anyhow!(
            "{} signing failed for the {}'s {}: {e:?}",
            algorithm_name(algorithm),
            site.role(),
            site.signature()
        )),
        Err(payload) => {
            let report = FaultReport::panicked(site, algorithm, &panic_message(payload.as_ref()));
            let cause = report.cause.clone();
            stop(effects, report);
            Err(anyhow!(cause).context(stopping(site, algorithm)))
        }
    }
}

/// The response to a fault. The latch first, so nothing else signs from
/// here on; only the thread that set it writes the record, logs, audits and
/// exits. The record comes before the log line: it is what survives a
/// reboot, and the line then says where it is.
fn stop<E: FaultEffects>(effects: &E, report: FaultReport) {
    if effects.latch() {
        let record = effects.persist(&report);
        effects.log(&report.message(&record));
        effects.audit(&report);
        effects.exit(FALCON_FAULT_EXIT_CODE);
    }
}

/// Before this process signs anything: refuse to start while a signing
/// fault record exists, or while one could not be written.
///
/// Reads `PQTG_FAULT_RECORD` ([`FAULT_RECORD_ENV`]) once. Unset or empty, it
/// returns at once and nothing changes. Set, it lists the record's folder:
/// when any entry there has a name that starts with the record's name (the
/// record, a record written beside it, a temporary file a crash left, or
/// anything else, a symbolic link even to nowhere included;
/// `src/fault_record.rs`), it sets the latch, logs one ERROR line, and stops
/// the process with exit code 86 ([`FALCON_FAULT_EXIT_CODE`]), so that a
/// supervisor that leaves exit 86 alone does not start it again either. The
/// line names up to three entries and counts the rest; it shows the first
/// lines of an entry only when it is a regular file that begins like a
/// record, and of any other only what it is and its size, and it says so
/// when no entry shown begins like a record (the variable may name the
/// wrong place). It never follows a link it sees, opens only what it saw as
/// a regular file, and removes or changes nothing.
///
/// When no such entry exists, it proves that a record could be written
/// there: it creates a small file in the folder, under a name that cannot
/// start with the record's name, and removes it (`fault_record::probe`).
///
/// It returns an error, for the caller to stop on (exit code 1 from the
/// binary's `main`), when the variable is not an absolute path, names a file
/// whose temporary names would not fit in a file name, or names a folder
/// that cannot be read, or where the probe fails or takes longer than
/// [`FAULT_REPORT_LIMIT`]: a fault in this run could then not be recorded,
/// and nothing would keep the next start from happening.
///
/// The binary calls this before it reads its configuration, so before it
/// makes any signature, accepts a connection or draws a pad key, in every
/// mode that serves (gateway, relay server, relay client). A program that
/// links the library and serves can call it the same way.
pub fn check_fault_record_at_startup() -> Result<()> {
    let record = fault_record::configured(std::env::var_os(FAULT_RECORD_ENV).as_deref())
        .map_err(|why| anyhow!("{FAULT_RECORD_ENV} {why}; not starting"))?;
    let _ = CONFIGURED_RECORD.set(record.clone());
    startup_check(&ProcessEffects, record.as_deref())
}

/// [`check_fault_record_at_startup`], over any effects and a record path
/// given rather than read from the environment.
pub(crate) fn startup_check<E: FaultEffects>(effects: &E, record: Option<&Path>) -> Result<()> {
    let Some(path) = record else {
        return Ok(());
    };
    let found = fault_record::find(path).map_err(|e| {
        anyhow!(
            "cannot check for a signing fault record at {} ({FAULT_RECORD_ENV}): {e}; not \
             starting",
            show(path)
        )
    })?;
    if found.is_empty() {
        // No record. Prove that one could be written: where it cannot, a
        // fault in this run would leave nothing to stop the next start.
        // Bounded, like everything here that touches the record's disk.
        let target = path.to_path_buf();
        return match within_value(FAULT_REPORT_LIMIT, move || fault_record::probe(&target)) {
            Some(Ok(())) => Ok(()),
            Some(Err(e)) => Err(anyhow!(
                "cannot write a signing fault record in the folder of {} ({FAULT_RECORD_ENV}): \
                 {e}; not starting, since a signing fault in this run could not be recorded",
                show(path)
            )),
            None => Err(anyhow!(
                "the folder of the signing fault record {} ({FAULT_RECORD_ENV}) did not take a \
                 test file within {} s; not starting, since a signing fault in this run could \
                 not be recorded",
                show(path),
                FAULT_REPORT_LIMIT.as_secs()
            )),
        };
    }
    // Bounded: a record on a stalled disk must not keep this process alive.
    let shown: Vec<PathBuf> = found.iter().take(SHOWN_AT_START).cloned().collect();
    let described = within_value(FAULT_REPORT_LIMIT, move || {
        shown
            .iter()
            .map(|p| (show(p), fault_record::describe(p)))
            .collect::<Vec<_>>()
    });
    let (entries, any_record) = match described {
        Some(described) => (
            described
                .iter()
                .map(|(p, d)| format!("{p} {}", d.text))
                .collect::<Vec<_>>(),
            described.iter().any(|(_, d)| d.looks_like_a_record),
        ),
        None => (
            vec![format!(
                "{} (not read within {} s)",
                show(&found[0]),
                FAULT_REPORT_LIMIT.as_secs()
            )],
            true,
        ),
    };
    let more = match found.len().saturating_sub(SHOWN_AT_START) {
        0 => String::new(),
        n => format!("; and {n} more beside it"),
    };
    let what = if any_record {
        format!(
            "a signing fault in an earlier run left a record, and PQTG does not start while one \
             exists: {}{more}.",
            entries.join("; ")
        )
    } else {
        format!(
            "the folder of the signing fault record holds entries whose names start with the \
             record's name, and PQTG does not start while any does, whatever it is: {}{more}. \
             No entry shown begins like a fault record (\"{}\"): if {FAULT_RECORD_ENV} names \
             the wrong path (it must name a file in a folder of its own), correct it; \
             otherwise treat them as the record of a signing fault.",
            entries.join("; "),
            fault_record::RECORD_HEADER
        )
    };
    let message = format!(
        "SIGNING FAULT RECORD: {what} This process makes no signature and stops now with exit \
         code {code}. Read the record, copy it off this host, and once the fault is understood \
         remove it by hand (SPECS.md section 10, \"Signing faults\"); nothing removes it for \
         you.",
        code = FALCON_FAULT_EXIT_CODE,
    );
    effects.latch();
    effects.log(&message);
    effects.exit(FALCON_FAULT_EXIT_CODE);
    Err(anyhow!(
        "a signing fault record exists at {}; not starting",
        show(&found[0])
    ))
}

/// The context of the error a faulted call returns. Only seen where the exit
/// returns (in tests), or by a thread that lost the race to another thread's
/// fault.
fn stopping(site: SignSite, algorithm: SignAlgorithm) -> String {
    format!(
        "signing fault in the {}'s {} ({}); the process is stopping with exit code {}",
        site.role(),
        site.signature(),
        algorithm_name(algorithm),
        FALCON_FAULT_EXIT_CODE
    )
}

/// The text of a panic, from its payload.
fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_owned()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "a panic with no message".to_owned()
    }
}

fn refusal(site: SignSite) -> anyhow::Error {
    anyhow!(
        "refused to make the {}'s {}: a signing fault was detected in this process, which makes \
         no further signature and is stopping with exit code {}",
        site.role(),
        site.signature(),
        FALCON_FAULT_EXIT_CODE
    )
}

/// Test only: which sites [`sign`] was called for, so tests can check that
/// each signing site names itself correctly.
#[cfg(test)]
pub(crate) mod sites {
    use super::SignSite;
    use std::cell::RefCell;
    use std::future::Future;

    thread_local! {
        static RECORDED: RefCell<Option<Vec<SignSite>>> = const { RefCell::new(None) };
    }

    pub(super) fn record(site: SignSite) {
        RECORDED.with(|r| {
            if let Some(sites) = r.borrow_mut().as_mut() {
                sites.push(site);
            }
        });
    }

    /// The sites signed on this thread while `f` ran.
    pub(crate) fn during<T>(f: impl FnOnce() -> T) -> (T, Vec<SignSite>) {
        RECORDED.with(|r| *r.borrow_mut() = Some(Vec::new()));
        let out = f();
        let sites = RECORDED.with(|r| r.borrow_mut().take().unwrap_or_default());
        (out, sites)
    }

    /// The same for a future, polled on this thread (a current-thread
    /// runtime: `#[tokio::test]`'s default).
    pub(crate) async fn during_async<F: Future>(f: F) -> (F::Output, Vec<SignSite>) {
        RECORDED.with(|r| *r.borrow_mut() = Some(Vec::new()));
        let out = f.await;
        let sites = RECORDED.with(|r| r.borrow_mut().take().unwrap_or_default());
        (out, sites)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::audit::{verify_log, AuditLog, Verdict};
    use crate::crypto::PqKeyExchange;
    use paraxiom_pqc::sign::SigningKey;
    use std::io::BufReader;
    use std::path::{Path, PathBuf};
    use std::sync::atomic::AtomicUsize;
    use std::time::Instant;

    /// Effects that record instead of acting: their own latch, never the
    /// process-wide one, a record file only where a test asks for one, and an
    /// exit that returns.
    #[derive(Default)]
    struct Recorder {
        latch: AtomicBool,
        /// Every effect in the order it happened. For the latch, whether
        /// this call set it; for the others, whether it was already set.
        steps: Mutex<Vec<(&'static str, bool)>>,
        errors: Mutex<Vec<String>>,
        audited: Mutex<Vec<Value>>,
        /// When set, the audit effect writes to this log, through the same
        /// `AuditLog::record_signing_fault` production uses.
        audit_log: Option<Arc<AuditLog>>,
        /// When set, the persist effect writes the record at this path,
        /// through the same `fault_record::write` production uses, as
        /// process [`RECORDER_PID`] at [`RECORDER_TIME`].
        record: Option<PathBuf>,
        exits: Mutex<Vec<i32>>,
    }

    const RECORDER_TIME: &str = "2026-11-05T12:34:56.789Z";
    const RECORDER_PID: u32 = 4242;

    impl FaultEffects for Recorder {
        fn latched(&self) -> bool {
            self.latch.load(Ordering::SeqCst)
        }
        fn latch(&self) -> bool {
            let set = self
                .latch
                .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
                .is_ok();
            self.steps.lock().unwrap().push(("latch", set));
            set
        }
        fn persist(&self, report: &FaultReport) -> RecordOutcome {
            self.steps.lock().unwrap().push(("persist", self.latched()));
            match &self.record {
                Some(path) => fault_record::write(
                    path,
                    report.record_text(RECORDER_TIME, RECORDER_PID).as_bytes(),
                    fault_record::temp_names(path),
                ),
                None => RecordOutcome::NotConfigured,
            }
        }
        fn log(&self, message: &str) {
            self.steps.lock().unwrap().push(("log", self.latched()));
            self.errors.lock().unwrap().push(message.to_owned());
        }
        fn audit(&self, report: &FaultReport) {
            self.steps.lock().unwrap().push(("audit", self.latched()));
            if let Some(log) = &self.audit_log {
                log.record_signing_fault(report.audit_details()).unwrap();
            }
            self.audited.lock().unwrap().push(report.audit_details());
        }
        fn exit(&self, code: i32) {
            self.steps.lock().unwrap().push(("exit", self.latched()));
            self.exits.lock().unwrap().push(code);
        }
    }

    impl Recorder {
        fn steps(&self) -> Vec<(&'static str, bool)> {
            self.steps.lock().unwrap().clone()
        }
        fn exits(&self) -> Vec<i32> {
            self.exits.lock().unwrap().clone()
        }
        fn errors(&self) -> Vec<String> {
            self.errors.lock().unwrap().clone()
        }
        fn audited(&self) -> Vec<Value> {
            self.audited.lock().unwrap().clone()
        }
    }

    /// The whole response, in order: the latch is set first, then the
    /// record, the ERROR line, the audit record and the exit, each with the
    /// latch already set.
    const RESPONSE: [(&str, bool); 5] = [
        ("latch", true),
        ("persist", true),
        ("log", true),
        ("audit", true),
        ("exit", true),
    ];

    /// The start refused because a record exists: the latch, the ERROR line
    /// and the exit, with nothing written.
    const REFUSED_START: [(&str, bool); 3] = [("latch", true), ("log", true), ("exit", true)];

    /// A folder of its own under the temporary folder, removed when dropped,
    /// with the record path the kit uses inside it.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            let dir = std::env::temp_dir().join(format!("pqtg-signing-{}", uuid::Uuid::new_v4()));
            std::fs::create_dir(&dir).unwrap();
            Self(dir)
        }
        fn record(&self) -> PathBuf {
            self.0.join("signing-fault")
        }
        fn names(&self) -> Vec<String> {
            let mut n: Vec<String> = std::fs::read_dir(&self.0)
                .unwrap()
                .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .collect();
            n.sort();
            n
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// A signer that answers from a script and counts its calls.
    struct FakeSigner {
        calls: AtomicUsize,
        script: Mutex<Vec<std::result::Result<Signature, PqcError>>>,
    }

    impl FakeSigner {
        /// Fails with `first`, then signs.
        fn failing_once(first: PqcError) -> Self {
            Self {
                calls: AtomicUsize::new(0),
                script: Mutex::new(vec![Err(first)]),
            }
        }
        fn sign(&self) -> std::result::Result<Signature, PqcError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            let mut script = self.script.lock().unwrap();
            if script.is_empty() {
                Ok(fake_signature())
            } else {
                script.remove(0)
            }
        }
        fn calls(&self) -> usize {
            self.calls.load(Ordering::SeqCst)
        }
    }

    fn fake_signature() -> Signature {
        Signature {
            algorithm: SignAlgorithm::Falcon512,
            bytes: vec![0x5a; 8],
        }
    }

    fn fault() -> PqcError {
        PqcError::Sign("FaultDetected".into())
    }

    /// What falcon-rs 0.3.1 panics with when its sampler state is corrupted.
    const PRNG_PANIC: &str =
        "PRNG corruption: discrete Gaussian sampler failed after 1000 iterations";

    fn temp_log() -> PathBuf {
        std::env::temp_dir().join(format!("pqtg-signing-{}.log", uuid::Uuid::new_v4()))
    }

    fn lines(path: &Path) -> Vec<String> {
        std::fs::read_to_string(path)
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect()
    }

    #[test]
    fn only_fault_detected_is_a_fault() {
        assert!(is_fault(&fault()));
        for ordinary in [
            PqcError::Sign("FormatError".into()),
            PqcError::Sign("SizeError".into()),
            PqcError::Sign("BadArgument".into()),
            PqcError::Sign("InternalError".into()),
            PqcError::Sign("RandomError".into()),
            PqcError::Sign("invalid Falcon signing key for this algorithm".into()),
            PqcError::Sign("faultdetected".into()),
            PqcError::Sign("FaultDetected ".into()),
            PqcError::Sign(" FaultDetected".into()),
            PqcError::Sign("NotFaultDetected".into()),
            PqcError::Sign("XFaultDetected".into()),
            PqcError::Sign("FaultDetectedX".into()),
            PqcError::Sign("Sign(\"FaultDetected\")".into()),
            PqcError::Sign(String::new()),
            PqcError::Verify("FaultDetected".into()),
            PqcError::KeyGen("FaultDetected".into()),
            PqcError::InvalidKeySize {
                got: 1,
                expected: 1281,
            },
            PqcError::InvalidSignatureSize {
                got: 1,
                expected: 666,
            },
        ] {
            assert!(
                !is_fault(&ordinary),
                "{ordinary:?} must not count as a fault"
            );
        }
    }

    /// The whole response, with an audit log that asks for a checkpoint after
    /// every event: latch, one ERROR line naming the cause, role and
    /// signature, one audit event and no checkpoint request, exit 86, in
    /// that order; then the next call is refused without reaching the signer.
    #[tokio::test]
    async fn a_fault_latches_logs_audits_and_exits_86_then_nothing_signs() {
        let path = temp_log();
        let key = Arc::new(PqKeyExchange::new().unwrap());
        let log = AuditLog::open(&path, Some(Arc::clone(&key)), 1).unwrap();
        assert!(
            log.checkpoint_requested().await,
            "positive control: with checkpoint_every = 1 an event asks for a checkpoint"
        );
        log.record("connection", json!({ "peer_address": "10.0.0.1:4000" }))
            .unwrap();
        assert!(log.checkpoint_now().unwrap());
        assert!(
            log.checkpoint_requested().await,
            "the event above asked for one"
        );
        let lines_before = lines(&path).len();

        let effects = Recorder {
            audit_log: Some(Arc::clone(&log)),
            ..Recorder::default()
        };
        let signer = FakeSigner::failing_once(fault());
        let err = guard(
            &effects,
            SignSite::RelayServerTranscript,
            SignAlgorithm::Falcon512,
            || signer.sign(),
        )
        .unwrap_err();
        assert_eq!(signer.calls(), 1);
        assert!(format!("{err:#}").contains("FaultDetected"), "{err:#}");

        // The latch first, then the rest, each with the latch already set.
        assert_eq!(effects.steps(), RESPONSE);
        assert!(effects.latched());
        assert_eq!(effects.exits(), vec![FALCON_FAULT_EXIT_CODE]);
        assert_eq!(FALCON_FAULT_EXIT_CODE, 86);

        // One ERROR line, with the cause, the role and the signature.
        let errors = effects.errors();
        assert_eq!(errors.len(), 1, "{errors:?}");
        for needle in [
            "SIGNING FAULT",
            "signing failed: FaultDetected",
            "Sign(\"FaultDetected\")",
            "Falcon-512",
            "the relay server's handshake transcript signature",
            "exit code 86",
            "Do not just restart it",
        ] {
            assert!(
                errors[0].contains(needle),
                "{needle:?} missing: {}",
                errors[0]
            );
        }

        // One audit line, chained, flushed, and no checkpoint asked for.
        let all = lines(&path);
        assert_eq!(all.len(), lines_before + 1);
        let event: Value = serde_json::from_str(all.last().unwrap()).unwrap();
        assert_eq!(event["event_type"], "signing_fault");
        assert_eq!(event["details"]["kind"], "fault_detected");
        assert_eq!(event["details"]["role"], "relay server");
        assert_eq!(
            event["details"]["signature"],
            "handshake transcript signature"
        );
        assert_eq!(event["details"]["algorithm"], "Falcon-512");
        assert_eq!(event["details"]["error_debug"], "Sign(\"FaultDetected\")");
        assert_eq!(event["details"]["exit_code"], 86);
        assert!(
            !log.checkpoint_requested().await,
            "the fault record must not ask for a checkpoint"
        );
        assert!(
            !log.checkpoint_now().unwrap(),
            "and none is written after it"
        );
        assert_eq!(lines(&path).len(), lines_before + 1);
        let report = verify_log(
            BufReader::new(std::fs::File::open(&path).unwrap()),
            key.slh_dsa_pk_bytes(),
        )
        .unwrap();
        assert!(report.problems.is_empty(), "{:?}", report.problems);
        assert_eq!(report.verdict(), Verdict::Verified);
        assert_eq!(report.segments[0].unsigned_events, 1, "the fault line");

        // Nothing signs any more, of any kind, and the signer is not reached.
        for (site, algorithm) in [
            (SignSite::RelayServerTranscript, SignAlgorithm::Falcon512),
            (SignSite::AuditCheckpoint, SignAlgorithm::SlhDsaShake128f),
        ] {
            let err = guard(&effects, site, algorithm, || signer.sign()).unwrap_err();
            assert!(err.to_string().contains("refused"), "{err}");
        }
        assert_eq!(
            signer.calls(),
            1,
            "a latched chokepoint never calls the signer"
        );
        assert_eq!(effects.steps(), RESPONSE, "nothing more happened");
        assert_eq!(effects.errors().len(), 1);
        assert_eq!(effects.audited().len(), 1);
        std::fs::remove_file(path).ok();
    }

    #[test]
    fn without_an_audit_log_a_fault_still_latches_logs_and_exits() {
        let effects = Recorder::default();
        let signer = FakeSigner::failing_once(fault());
        guard(
            &effects,
            SignSite::RelayClientHello,
            SignAlgorithm::Falcon512,
            || signer.sign(),
        )
        .unwrap_err();
        assert_eq!(effects.steps(), RESPONSE);
        assert_eq!(effects.exits(), vec![86]);
        assert!(effects.errors()[0].contains("the relay client's hello signature"));
    }

    #[test]
    fn an_ordinary_signing_error_neither_latches_nor_exits() {
        for ordinary in ["FormatError", "SizeError"] {
            let effects = Recorder::default();
            let signer = FakeSigner::failing_once(PqcError::Sign(ordinary.into()));
            let err = guard(
                &effects,
                SignSite::GatewayV3Transcript,
                SignAlgorithm::Falcon512,
                || signer.sign(),
            )
            .unwrap_err();
            assert!(
                err.to_string().contains(&format!("Sign(\"{ordinary}\")")),
                "{err}"
            );
            assert!(!effects.latched());
            assert!(effects.steps().is_empty(), "{:?}", effects.steps());
            assert!(effects.exits().is_empty());
            assert!(effects.errors().is_empty());
            assert!(effects.audited().is_empty());
            // The next signature goes through.
            let sig = guard(
                &effects,
                SignSite::GatewayV3Transcript,
                SignAlgorithm::Falcon512,
                || signer.sign(),
            )
            .unwrap();
            assert_eq!(sig, vec![0x5a; 8]);
            assert_eq!(signer.calls(), 2);
        }
    }

    /// The real signer, given a Falcon key with one bit flipped: falcon-rs
    /// refuses the key with `FormatError`, which is an ordinary error.
    #[test]
    fn a_malformed_falcon_key_is_an_ordinary_error_from_the_real_signer() {
        let kp = paraxiom_pqc::sign::keypair(SignAlgorithm::Falcon512).unwrap();
        let mut bytes = kp.sk.bytes.clone();
        bytes[100] ^= 0x01;
        let bad = SigningKey {
            algorithm: SignAlgorithm::Falcon512,
            bytes,
        };
        let Err(raw) = paraxiom_pqc::sign::sign(&bad, b"msg") else {
            panic!("a Falcon key with a bit flipped must not sign");
        };
        assert!(
            matches!(&raw, PqcError::Sign(s) if s == "FormatError"),
            "{raw:?}"
        );
        assert!(!is_fault(&raw));

        let effects = Recorder::default();
        let err = guard(
            &effects,
            SignSite::RelayServerTranscript,
            SignAlgorithm::Falcon512,
            || paraxiom_pqc::sign::sign(&bad, b"msg"),
        )
        .unwrap_err();
        assert!(err.to_string().contains("FormatError"), "{err}");
        assert!(!effects.latched());
        assert!(effects.steps().is_empty());
        assert!(effects.exits().is_empty());
        assert!(effects.errors().is_empty());
    }

    /// A signature that another thread's fault overtakes is dropped.
    #[test]
    fn a_signature_finished_after_the_latch_was_set_is_dropped() {
        let effects = Recorder::default();
        let err = guard(
            &effects,
            SignSite::GatewayKeyResponse,
            SignAlgorithm::Falcon512,
            || {
                assert!(effects.latch(), "another thread's fault, mid-signature");
                Ok(Signature {
                    algorithm: SignAlgorithm::Falcon512,
                    bytes: vec![1, 2, 3],
                })
            },
        )
        .unwrap_err();
        assert!(err.to_string().contains("refused"), "{err}");
        assert_eq!(
            effects.steps(),
            [("latch", true)],
            "the thread that set the latch reports and exits, not this one"
        );
    }

    // ---- through a provider (`src/provider.rs`) -----------------------------

    /// A handle and its verification key, made by the real provider.
    fn provider_key(algorithm: SignAlgorithm) -> (KeyHandle, Vec<u8>) {
        provider::ParaxiomPqc
            .generate_signing_key(algorithm)
            .expect("keygen")
    }

    /// A signature asked through the provider, with every algorithm it
    /// offers, verifies, and nothing in the fault response runs.
    #[test]
    fn a_signature_through_the_provider_verifies_and_touches_no_effect() {
        use provider::fake::{Behaviour, FakeProvider};
        let honest = FakeProvider(Behaviour::Honest);
        for &algorithm in honest.signature_algorithms() {
            let (key, vk) = provider_key(algorithm);
            let effects = Recorder::default();
            let signature = sign_through(
                &honest,
                &effects,
                &key,
                b"through the provider",
                SignSite::LibraryCaller,
            )
            .unwrap();
            assert!(honest
                .verify(algorithm, &vk, b"through the provider", &signature)
                .unwrap());
            assert!(effects.steps().is_empty(), "{algorithm:?}");
        }
    }

    /// A fault reported by a provider gets the whole response: latch,
    /// record, ERROR line, audit record, exit 86. Whatever holds the key, a
    /// signing fault stops the process.
    #[test]
    fn a_fault_from_a_provider_gets_the_whole_response() {
        use provider::fake::{Behaviour, FakeProvider};
        let (key, _) = provider_key(SignAlgorithm::Falcon512);
        let effects = Recorder::default();
        let err = sign_through(
            &FakeProvider(Behaviour::Fault),
            &effects,
            &key,
            b"msg",
            SignSite::GatewayV3Transcript,
        )
        .unwrap_err();
        assert!(format!("{err:#}").contains("FaultDetected"), "{err:#}");
        assert_eq!(effects.steps(), RESPONSE);
        assert_eq!(effects.exits(), [FALCON_FAULT_EXIT_CODE]);

        // And from then on nothing is asked of any provider.
        let err = sign_through(
            &FakeProvider(Behaviour::Panic),
            &effects,
            &key,
            b"msg",
            SignSite::GatewayV3Transcript,
        )
        .unwrap_err();
        assert!(err.to_string().contains("refused"), "{err}");
        assert_eq!(effects.exits(), [FALCON_FAULT_EXIT_CODE], "no second exit");
    }

    /// A provider whose signer panics gets the same response.
    #[test]
    fn a_panic_in_a_provider_gets_the_whole_response() {
        use provider::fake::{Behaviour, FakeProvider};
        let (key, _) = provider_key(SignAlgorithm::SlhDsaShake128f);
        let effects = Recorder::default();
        let err = sign_through(
            &FakeProvider(Behaviour::Panic),
            &effects,
            &key,
            b"msg",
            SignSite::AuditCheckpoint,
        )
        .unwrap_err();
        assert!(format!("{err:#}").contains("panicked"), "{err:#}");
        assert_eq!(effects.steps(), RESPONSE);
        assert_eq!(effects.exits(), [FALCON_FAULT_EXIT_CODE]);
    }

    /// A slow provider's signature that a fault on another thread overtakes
    /// is dropped: the latch is looked at again once the signer returns.
    #[test]
    fn a_slow_providers_signature_overtaken_by_a_fault_is_dropped() {
        use provider::fake::{Behaviour, FakeProvider};
        let (key, _) = provider_key(SignAlgorithm::Falcon512);
        let effects = Arc::new(Recorder::default());
        let slow = FakeProvider(Behaviour::Slow(Duration::from_millis(300)));
        let other = Arc::clone(&effects);
        let fault = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(50));
            assert!(other.latch(), "the other thread's fault, mid-signature");
        });
        let err = sign_through(
            &slow,
            effects.as_ref(),
            &key,
            b"msg",
            SignSite::GatewayKeyResponse,
        )
        .unwrap_err();
        fault.join().unwrap();
        assert!(err.to_string().contains("refused"), "{err}");
        assert!(effects.exits().is_empty(), "this thread does not report");
    }

    /// The check a starting process runs passes on the real provider, and
    /// makes one trial signature for each algorithm it offers, but for the
    /// one whose signature takes seconds.
    #[test]
    fn the_startup_check_signs_once_with_each_offered_algorithm_but_the_slow_one() {
        let provider = provider::current();
        assert!(provider
            .signature_algorithms()
            .contains(&SignAlgorithm::SlhDsaShake256s));
        assert_eq!(
            provider.signature_algorithms_tried_with_the_key(),
            [
                SignAlgorithm::SlhDsaShake256s,
                SignAlgorithm::SlhDsaShake256f
            ]
        );
        let (outcome, sites) = sites::during(provider_startup_check);
        outcome.expect("the real provider passes its own startup check");
        // One trial signature for each algorithm but those two.
        assert_eq!(
            sites,
            vec![SignSite::ProviderStartupCheck; provider.signature_algorithms().len() - 2]
        );
    }

    /// A key of the algorithm the startup check leaves out signs nothing
    /// before its own trial has verified, signs its trial, and signs
    /// anything once it is marked. A key of another algorithm is not asked.
    #[test]
    fn a_key_of_the_slow_algorithm_signs_nothing_before_its_trial() {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(SignAlgorithm::SlhDsaShake256s)
            .unwrap();
        assert!(!key.is_tried());
        for site in [
            SignSite::AuditCheckpoint,
            SignSite::LibraryCaller,
            SignSite::ProviderStartupCheck,
        ] {
            let err = sign(&key, b"a checkpoint", site).unwrap_err();
            assert!(
                err.to_string()
                    .contains("has not made its trial signature yet"),
                "{err}"
            );
        }
        // Its trial is made, and verifies.
        let trial = sign(&key, b"a trial", SignSite::KeyFileCheck).unwrap();
        assert_eq!(trial.len(), 29_792);
        assert!(provider
            .verify(SignAlgorithm::SlhDsaShake256s, &public, b"a trial", &trial)
            .unwrap());
        // Making the trial is not enough: the one who checked it says so.
        assert!(sign(&key, b"a checkpoint", SignSite::AuditCheckpoint).is_err());
        key.mark_tried();
        let signature = sign(&key, b"a checkpoint", SignSite::AuditCheckpoint).unwrap();
        assert!(provider
            .verify(
                SignAlgorithm::SlhDsaShake256s,
                &public,
                b"a checkpoint",
                &signature
            )
            .unwrap());
        // A key of an algorithm tried at startup signs without a mark.
        let (fast, _) = provider
            .generate_signing_key(SignAlgorithm::MlDsa65)
            .unwrap();
        assert!(!fast.is_tried());
        sign(&fast, b"a transcript", SignSite::LibraryCaller).unwrap();
    }

    /// Two faults at once: only the thread that set the latch reports.
    #[test]
    fn a_fault_that_loses_the_race_reports_nothing() {
        let effects = Recorder::default();
        let err = guard(
            &effects,
            SignSite::RelayServerTranscript,
            SignAlgorithm::Falcon512,
            || {
                assert!(effects.latch(), "another thread's fault, first");
                Err(fault())
            },
        )
        .unwrap_err();
        assert!(format!("{err:#}").contains("FaultDetected"), "{err:#}");
        assert_eq!(effects.steps(), [("latch", true), ("latch", false)]);
        assert!(effects.exits().is_empty());
        assert!(effects.errors().is_empty());
        assert!(effects.audited().is_empty());
    }

    /// A signer that panics, as falcon-rs does on a corrupted sampler state,
    /// gets the same response as a reported fault, with the panic's text;
    /// then nothing signs, and the signer is not reached again.
    #[test]
    fn a_panicking_signer_latches_logs_audits_and_exits_86_then_nothing_signs() {
        // falcon-rs panics with a literal, a `&str` payload; a formatted
        // message is a `String` payload. Both are reported with their text.
        // A function, since Rust 1.101 gives a closure that only panics the
        // type `!`, which is not `Fn()`.
        fn panics_with_a_literal() {
            panic!("PRNG corruption: discrete Gaussian sampler failed after 1000 iterations")
        }
        let iterations = 1000;
        for (panics_with, text) in [
            (
                Box::new(panics_with_a_literal) as Box<dyn Fn()>,
                PRNG_PANIC.to_owned(),
            ),
            (
                Box::new(move || panic!("sampler failed after {iterations} iterations")),
                "sampler failed after 1000 iterations".to_owned(),
            ),
        ] {
            let path = temp_log();
            let log = AuditLog::open(&path, None, 1000).unwrap();
            let effects = Recorder {
                audit_log: Some(Arc::clone(&log)),
                ..Recorder::default()
            };
            let calls = AtomicUsize::new(0);
            let err = guard(
                &effects,
                SignSite::GatewayV2Transcript,
                SignAlgorithm::Falcon512,
                || {
                    calls.fetch_add(1, Ordering::SeqCst);
                    panics_with();
                    Ok(fake_signature())
                },
            )
            .unwrap_err();
            assert!(format!("{err:#}").contains(&text), "{err:#}");
            assert_eq!(effects.steps(), RESPONSE);
            assert_eq!(effects.exits(), vec![FALCON_FAULT_EXIT_CODE]);
            let errors = effects.errors();
            assert_eq!(errors.len(), 1, "{errors:?}");
            for needle in [
                "SIGNING FAULT",
                "the Falcon-512 signer panicked while making the gateway's handshake \
                 transcript signature (wire 2.1)",
                &text,
                "pseudo-random number generator (PRNG)",
                "exit code 86",
                "Do not just restart it",
            ] {
                assert!(
                    errors[0].contains(needle),
                    "{needle:?} missing: {}",
                    errors[0]
                );
            }
            let event: Value = serde_json::from_str(lines(&path).last().unwrap()).unwrap();
            assert_eq!(event["event_type"], "signing_fault");
            assert_eq!(event["details"]["kind"], "signer_panic");
            assert_eq!(event["details"]["role"], "gateway");
            assert!(
                event["details"]["error"].as_str().unwrap().contains(&text),
                "{event}"
            );

            let refused = guard(
                &effects,
                SignSite::AuditCheckpoint,
                SignAlgorithm::SlhDsaShake128f,
                || {
                    calls.fetch_add(1, Ordering::SeqCst);
                    Ok(fake_signature())
                },
            )
            .unwrap_err();
            assert!(refused.to_string().contains("refused"), "{refused}");
            assert_eq!(calls.load(Ordering::SeqCst), 1);
            assert_eq!(effects.steps(), RESPONSE, "nothing more happened");
            std::fs::remove_file(path).ok();
        }
    }

    /// A panic that comes after another thread's fault reports nothing.
    #[test]
    fn a_panic_that_loses_the_race_reports_nothing() {
        let effects = Recorder::default();
        let err = guard(
            &effects,
            SignSite::RelayServerTranscript,
            SignAlgorithm::Falcon512,
            || -> std::result::Result<Signature, PqcError> {
                assert!(effects.latch(), "another thread's fault, first");
                panic!("{PRNG_PANIC}")
            },
        )
        .unwrap_err();
        assert!(format!("{err:#}").contains(PRNG_PANIC), "{err:#}");
        assert_eq!(effects.steps(), [("latch", true), ("latch", false)]);
        assert!(effects.exits().is_empty());
    }

    /// On the relay and gateway paths each connection is a tokio task. A
    /// signer that panics in one must not end only that task: the
    /// chokepoint catches the panic, latches and exits, and the task gets an
    /// error instead of a panic.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn a_signer_panic_inside_a_connection_task_reaches_the_response() {
        let effects = Arc::new(Recorder::default());
        let task_effects = Arc::clone(&effects);
        let joined = tokio::spawn(async move {
            guard(
                &*task_effects,
                SignSite::RelayServerTranscript,
                SignAlgorithm::Falcon512,
                || -> std::result::Result<Signature, PqcError> { panic!("{PRNG_PANIC}") },
            )
            .map_err(|e| format!("{e:#}"))
        })
        .await;
        let outcome = joined.expect("the task ends with an error, not a panic");
        assert!(outcome.unwrap_err().contains(PRNG_PANIC));
        assert_eq!(effects.steps(), RESPONSE);
        assert_eq!(effects.exits(), vec![FALCON_FAULT_EXIT_CODE]);
    }

    /// A report step that never finishes holds the exit up for its limit
    /// only; one that finishes is waited for.
    #[test]
    fn a_stalled_report_step_holds_up_the_exit_only_until_its_limit() {
        let started = Instant::now();
        let finished = within(Duration::from_millis(200), || loop {
            std::thread::park();
        });
        assert!(!finished, "the step never finishes");
        let took = started.elapsed();
        assert!(took >= Duration::from_millis(200), "{took:?}");
        assert!(took < Duration::from_secs(20), "{took:?}");

        let done = Arc::new(AtomicBool::new(false));
        let flag = Arc::clone(&done);
        assert!(within(Duration::from_secs(20), move || {
            std::thread::sleep(Duration::from_millis(50));
            flag.store(true, Ordering::SeqCst);
        }));
        assert!(done.load(Ordering::SeqCst), "the step ran to its end");
        assert_eq!(FAULT_REPORT_LIMIT, Duration::from_secs(2));
    }

    /// The record is written through `within_value`: a write that stalls
    /// holds the exit up for its limit only, and gives no value; one that
    /// finishes gives its value.
    #[test]
    fn a_stalled_record_write_holds_up_the_exit_only_until_its_limit() {
        let started = Instant::now();
        let stalled: Option<RecordOutcome> = within_value(Duration::from_millis(200), || loop {
            std::thread::park();
        });
        assert_eq!(stalled, None);
        let took = started.elapsed();
        assert!(took >= Duration::from_millis(200), "{took:?}");
        assert!(took < Duration::from_secs(20), "{took:?}");
        assert_eq!(
            within_value(Duration::from_secs(20), || RecordOutcome::NotConfigured),
            Some(RecordOutcome::NotConfigured)
        );
    }

    /// The record is written before the ERROR line, which names it. It holds
    /// every field, one per line, then what happened and what to do, and
    /// nothing else is left in its folder.
    #[test]
    fn a_fault_writes_the_record_first_and_the_error_line_names_it() {
        let s = Scratch::new();
        let effects = Recorder {
            record: Some(s.record()),
            ..Recorder::default()
        };
        let signer = FakeSigner::failing_once(fault());
        guard(
            &effects,
            SignSite::RelayServerTranscript,
            SignAlgorithm::Falcon512,
            || signer.sign(),
        )
        .unwrap_err();
        assert_eq!(effects.steps(), RESPONSE);
        assert_eq!(effects.exits(), vec![FALCON_FAULT_EXIT_CODE]);
        let errors = effects.errors();
        let named = format!(
            "The fault record is {}: PQTG does not start again while it exists, even after a \
             reboot. Copy it off this host, then remove it by hand.",
            s.record().display()
        );
        assert!(errors[0].contains(&named), "{}", errors[0]);

        let text = std::fs::read_to_string(s.record()).unwrap();
        let version = format!("version: PQTG {} (pq-qkd-proxy)", env!("CARGO_PKG_VERSION"));
        let fields = [
            "PQTG signing fault record",
            "time (UTC): 2026-11-05T12:34:56.789Z",
            "process id: 4242",
            version.as_str(),
            "role: relay server",
            "signature: handshake transcript signature",
            "algorithm: Falcon-512",
            "kind: fault_detected",
            "cause: signing failed: FaultDetected",
            "cause (Debug): Sign(\"FaultDetected\")",
            "exit code: 86",
        ];
        assert_eq!(
            text.lines().take(fields.len()).collect::<Vec<_>>(),
            fields,
            "{text}"
        );
        for needle in [
            "What happened: the Falcon-512 signer reported a fault while making the relay \
             server's handshake transcript signature and discarded that signature.",
            "It does not start again while this file exists, even after a reboot, and nothing \
             removes this file for you.",
            "What to do (SPECS.md section 10, \"Signing faults\"):",
            "1. Copy this file off the board",
            "3. Remove this file by hand",
        ] {
            assert!(text.contains(needle), "{needle:?} missing:\n{text}");
        }
        assert!(text.ends_with('\n'));
        assert_eq!(s.names(), ["signing-fault"], "no temporary file is left");
        use std::os::unix::fs::PermissionsExt;
        let mode = std::fs::metadata(s.record()).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
    }

    /// A signer that panics with text over several lines, holding what
    /// looks like a field and a terminal code: the record keeps every field
    /// on its line, and the text escaped.
    #[test]
    fn a_panic_record_keeps_every_field_on_its_own_line() {
        let s = Scratch::new();
        let effects = Recorder {
            record: Some(s.record()),
            ..Recorder::default()
        };
        guard(
            &effects,
            SignSite::GatewayV2Transcript,
            SignAlgorithm::Falcon512,
            || -> std::result::Result<Signature, PqcError> {
                panic!("first line\nkind: forged\u{1b}[2J")
            },
        )
        .unwrap_err();
        let text = std::fs::read_to_string(s.record()).unwrap();
        assert!(text.contains("\nkind: signer_panic\n"), "{text}");
        assert!(
            text.contains("\ncause: the signer panicked: first line\\nkind: forged\\u{1b}[2J\n"),
            "{text}"
        );
        assert!(
            !text.lines().any(|l| l.starts_with("kind: forged")),
            "{text}"
        );
        assert!(!text.contains('\u{1b}'), "{text}");
    }

    /// A fault with a record already at the record's name (left by another
    /// process) keeps that record as it was and writes beside it; the ERROR
    /// line names the new one.
    #[test]
    fn a_fault_with_a_record_already_there_keeps_it_and_writes_beside_it() {
        let s = Scratch::new();
        std::fs::write(s.record(), b"an earlier record\n").unwrap();
        let effects = Recorder {
            record: Some(s.record()),
            ..Recorder::default()
        };
        guard(
            &effects,
            SignSite::RelayClientHello,
            SignAlgorithm::Falcon512,
            || Err(fault()),
        )
        .unwrap_err();
        assert_eq!(std::fs::read(s.record()).unwrap(), b"an earlier record\n");
        let beside = s.0.join("signing-fault.1");
        assert!(std::fs::read_to_string(&beside)
            .unwrap()
            .starts_with("PQTG signing fault record\n"));
        assert!(
            effects.errors()[0].contains(&format!("The fault record is {}:", beside.display())),
            "{}",
            effects.errors()[0]
        );
        assert_eq!(s.names(), ["signing-fault", "signing-fault.1"]);
    }

    /// The ERROR line says what came of the record, for every outcome. A
    /// record not finished in time is "not confirmed", never said to be
    /// missing.
    #[test]
    fn the_error_line_says_what_came_of_the_record() {
        let report = FaultReport::detected(
            SignSite::RelayClientHello,
            SignAlgorithm::Falcon512,
            &fault(),
        );
        let p = || PathBuf::from("/var/lib/pqtg-relay/fault/signing-fault");
        let after = "PQTG does not start again while it exists, even after a reboot.";
        for (outcome, needle) in [
            (
                RecordOutcome::NotConfigured,
                "No fault record was written (PQTG_FAULT_RECORD is not set): nothing on disk \
                 keeps this process from being started again"
                    .to_owned(),
            ),
            (
                RecordOutcome::Unusable("is x, which is not an absolute path".into()),
                "No fault record was written: PQTG_FAULT_RECORD is x, which is not an absolute \
                 path, so nothing on disk"
                    .to_owned(),
            ),
            (
                RecordOutcome::Written {
                    path: p(),
                    problems: vec![],
                },
                format!("The fault record is /var/lib/pqtg-relay/fault/signing-fault: {after}"),
            ),
            (
                RecordOutcome::Written {
                    path: p(),
                    problems: vec!["its folder could not be synced to disk (EIO)".into()],
                },
                format!(
                    "The fault record is /var/lib/pqtg-relay/fault/signing-fault (its folder \
                     could not be synced to disk (EIO)): {after}"
                ),
            ),
            (
                RecordOutcome::NotWritten {
                    path: p(),
                    error: "could not create a temporary file beside it (ENOSPC)".into(),
                },
                "The fault record /var/lib/pqtg-relay/fault/signing-fault could not be written: \
                 could not create a temporary file beside it (ENOSPC). Nothing on disk"
                    .to_owned(),
            ),
            (
                RecordOutcome::NotConfirmed { path: p() },
                "The fault record /var/lib/pqtg-relay/fault/signing-fault was not confirmed \
                 within 2 s: it may be missing or incomplete."
                    .to_owned(),
            ),
        ] {
            let m = report.message(&outcome);
            assert!(m.starts_with("SIGNING FAULT: "), "{m}");
            assert!(m.contains(&needle), "{needle:?} missing: {m}");
            assert!(
                m.contains("exit code 86") && m.contains("Do not just restart it"),
                "{m}"
            );
        }
    }

    /// While a record exists, the start is refused with exit code 86 before
    /// anything else: the latch, one ERROR line that names the record and
    /// shows its first lines, the exit. The record is left as it was.
    #[test]
    fn the_startup_check_refuses_with_86_while_a_record_exists() {
        let s = Scratch::new();
        let writer = Recorder {
            record: Some(s.record()),
            ..Recorder::default()
        };
        guard(
            &writer,
            SignSite::RelayServerTranscript,
            SignAlgorithm::Falcon512,
            || Err(fault()),
        )
        .unwrap_err();
        let before = std::fs::read(s.record()).unwrap();

        let effects = Recorder::default();
        let err = startup_check(&effects, Some(&s.record())).unwrap_err();
        assert!(err.to_string().contains("not starting"), "{err}");
        assert_eq!(effects.steps(), REFUSED_START);
        assert_eq!(effects.exits(), vec![FALCON_FAULT_EXIT_CODE]);
        let errors = effects.errors();
        assert_eq!(errors.len(), 1, "{errors:?}");
        let path = s.record().display().to_string();
        for needle in [
            "SIGNING FAULT RECORD: a signing fault in an earlier run left a record",
            path.as_str(),
            "begins: PQTG signing fault record | time (UTC): 2026-11-05T12:34:56.789Z | \
             process id: 4242",
            "role: relay server | signature: handshake transcript signature",
            "stops now with exit code 86",
            "remove it by hand",
        ] {
            assert!(
                errors[0].contains(needle),
                "{needle:?} missing: {}",
                errors[0]
            );
        }
        assert_eq!(std::fs::read(s.record()).unwrap(), before);
        assert_eq!(s.names(), ["signing-fault"]);
    }

    /// Anything whose name starts with the record's name refuses the start:
    /// a record beside it, a temporary file a crash left (a record cut short
    /// before its first line), a symbolic link (to a file or to nowhere,
    /// never followed), a folder. Only an entry that begins like a record
    /// has its text shown; when none does, the line says the variable may
    /// name the wrong place.
    #[test]
    fn the_startup_check_refuses_on_any_name_that_starts_with_the_record_name() {
        let outside = Scratch::new();
        let canary = outside.0.join("canary");
        std::fs::write(&canary, b"PQTG signing fault record\nsecret canary text").unwrap();
        type Plant = fn(&Scratch, &Path);
        let cases: [(&str, bool, Plant); 6] = [
            (
                "signing-fault.1 begins: PQTG signing fault record | a record beside it",
                true,
                |s, _| {
                    std::fs::write(
                        s.0.join("signing-fault.1"),
                        b"PQTG signing fault record\na record beside it\n",
                    )
                    .unwrap()
                },
            ),
            (
                "signing-fault.tmp-7-abc is a regular file of 4 bytes that does not begin like a \
                 fault record",
                false,
                |s, _| std::fs::write(s.0.join("signing-fault.tmp-7-abc"), b"half").unwrap(),
            ),
            ("signing-fault is a symbolic link to", false, |s, canary| {
                std::os::unix::fs::symlink(canary, s.record()).unwrap()
            }),
            ("signing-fault is a symbolic link to", false, |s, _| {
                std::os::unix::fs::symlink(s.0.join("nowhere"), s.record()).unwrap()
            }),
            ("signing-fault is a folder", false, |s, _| {
                std::fs::create_dir(s.record()).unwrap()
            }),
            (
                "signing-faults is a regular file of 6 bytes that does not begin like a fault \
                 record",
                false,
                |s, _| std::fs::write(s.0.join("signing-faults"), b"notes\n").unwrap(),
            ),
        ];
        for (needle, a_record, plant) in cases {
            let s = Scratch::new();
            std::fs::write(s.0.join("unrelated"), b"").unwrap();
            plant(&s, &canary);
            let effects = Recorder::default();
            startup_check(&effects, Some(&s.record())).unwrap_err();
            assert_eq!(effects.steps(), REFUSED_START, "{needle}");
            assert_eq!(effects.exits(), vec![FALCON_FAULT_EXIT_CODE]);
            let m = &effects.errors()[0];
            assert!(m.starts_with("SIGNING FAULT RECORD: "), "{m}");
            assert!(m.contains(needle), "{needle:?} missing: {m}");
            assert!(!m.contains("secret canary text"), "{m}");
            assert!(!m.contains("unrelated"), "{m}");
            let opening = "a signing fault in an earlier run left a record";
            let hint =
                "No entry shown begins like a fault record (\"PQTG signing fault record\"): \
                        if PQTG_FAULT_RECORD names the wrong path";
            assert_eq!(m.contains(opening), a_record, "{m}");
            assert_eq!(m.contains(hint), !a_record, "{m}");
            assert!(m.contains("stops now with exit code 86"), "{m}");
            assert!(std::fs::symlink_metadata(s.0.join("nowhere")).is_err());
        }
        assert_eq!(
            std::fs::read(&canary).unwrap(),
            b"PQTG signing fault record\nsecret canary text"
        );
    }

    /// A record path that names the wrong place, a prefix of a pad's file
    /// name: the start is refused all the same (the pad's name starts with
    /// the record's), but the pad's text never reaches the log, and the line
    /// says that the variable may be wrong.
    #[test]
    fn the_startup_check_never_shows_the_text_of_a_file_that_is_no_record() {
        let s = Scratch::new();
        std::fs::write(
            s.0.join("link.pad"),
            b"PADHEADER-v1 | SECRET-PAD-KEY-0123456789abcdef\n",
        )
        .unwrap();
        let effects = Recorder::default();
        startup_check(&effects, Some(&s.0.join("link"))).unwrap_err();
        assert_eq!(effects.steps(), REFUSED_START);
        let m = &effects.errors()[0];
        assert!(!m.contains("SECRET"), "{m}");
        assert!(
            m.contains(
                "link.pad is a regular file of 47 bytes that does not begin like a fault record"
            ),
            "{m}"
        );
        assert!(
            m.contains("if PQTG_FAULT_RECORD names the wrong path (it must name a file in a folder of its own), correct it"),
            "{m}"
        );
    }

    /// A record folder this process cannot write: with no record there, the
    /// start stops with an error (exit code 1 from `main`), never with 86,
    /// and no latch is set: a fault in this run could not be recorded.
    #[test]
    fn a_record_folder_that_cannot_be_written_stops_the_start_with_an_error() {
        use std::os::unix::fs::PermissionsExt;
        let s = Scratch::new();
        let locked = s.0.join("locked");
        std::fs::create_dir(&locked).unwrap();
        std::fs::set_permissions(&locked, std::fs::Permissions::from_mode(0o500)).unwrap();
        // Root may write it anyway: then there is nothing to test here.
        if std::fs::write(locked.join("x"), b"").is_err() {
            let effects = Recorder::default();
            let err = startup_check(&effects, Some(&locked.join("signing-fault"))).unwrap_err();
            let err = format!("{err:#}");
            assert!(
                err.contains("cannot write a signing fault record in the folder of"),
                "{err}"
            );
            assert!(err.contains("not starting"), "{err}");
            assert!(effects.steps().is_empty(), "{:?}", effects.steps());
            assert!(effects.exits().is_empty());
            assert!(!effects.latched());
        }
        std::fs::set_permissions(&locked, std::fs::Permissions::from_mode(0o700)).unwrap();
    }

    /// With no record the start goes on and nothing happens; files of other
    /// names in the folder do not matter.
    #[test]
    fn the_startup_check_starts_normally_without_a_record() {
        let s = Scratch::new();
        for other in [".signing-fault", "a-signing-fault", "notes"] {
            std::fs::write(s.0.join(other), b"").unwrap();
        }
        let effects = Recorder::default();
        startup_check(&effects, Some(&s.record())).unwrap();
        assert!(effects.steps().is_empty(), "{:?}", effects.steps());
        assert!(effects.exits().is_empty());
        assert!(effects.errors().is_empty());
        assert!(!effects.latched());
        assert_eq!(
            s.names(),
            [".signing-fault", "a-signing-fault", "notes"],
            "the write probe left nothing behind"
        );
    }

    /// Without `PQTG_FAULT_RECORD` nothing changes: the start goes on
    /// without looking anywhere, and a fault writes no record and says so.
    #[test]
    fn without_a_record_path_nothing_changes() {
        assert_eq!(fault_record::configured(None), Ok(None));
        assert_eq!(
            fault_record::configured(Some(std::ffi::OsStr::new(""))),
            Ok(None)
        );
        let effects = Recorder::default();
        startup_check(&effects, None).unwrap();
        assert!(effects.steps().is_empty());
        let signer = FakeSigner::failing_once(fault());
        guard(
            &effects,
            SignSite::RelayClientHello,
            SignAlgorithm::Falcon512,
            || signer.sign(),
        )
        .unwrap_err();
        assert_eq!(effects.steps(), RESPONSE);
        assert!(
            effects.errors()[0]
                .contains("No fault record was written (PQTG_FAULT_RECORD is not set)"),
            "{}",
            effects.errors()[0]
        );
    }

    /// A record path triggers nothing by itself: the start goes on, an
    /// ordinary signing error and a signature that succeeds leave the latch
    /// unset, and no record is written.
    #[test]
    fn a_record_path_alone_triggers_nothing() {
        let s = Scratch::new();
        let effects = Recorder {
            record: Some(s.record()),
            ..Recorder::default()
        };
        startup_check(&effects, Some(&s.record())).unwrap();
        let signer = FakeSigner::failing_once(PqcError::Sign("FormatError".into()));
        for _ in 0..2 {
            let _ = guard(
                &effects,
                SignSite::RelayServerTranscript,
                SignAlgorithm::Falcon512,
                || signer.sign(),
            );
        }
        assert_eq!(signer.calls(), 2, "an error, then a signature");
        assert!(effects.steps().is_empty(), "{:?}", effects.steps());
        assert!(!effects.latched());
        assert!(s.names().is_empty(), "{:?}", s.names());
    }

    /// A record folder that cannot be read stops the start with an error
    /// (exit code 1 from `main`), not with 86 and not with a start: a record
    /// could neither be found nor written there.
    #[test]
    fn a_record_folder_that_cannot_be_read_stops_the_start_with_an_error() {
        let s = Scratch::new();
        let effects = Recorder::default();
        let missing = s.0.join("missing").join("signing-fault");
        let err = startup_check(&effects, Some(&missing)).unwrap_err();
        assert!(
            err.to_string()
                .contains("cannot check for a signing fault record"),
            "{err}"
        );
        assert!(effects.steps().is_empty());
        assert!(effects.exits().is_empty());
    }

    /// The classification matches the exact text that `paraxiom-pqc` 0.3.5
    /// gives falcon-rs 0.3.1's fault. No public input makes the real signer
    /// fault, so this cannot be checked against them at run time: a version
    /// change must come with a fresh read of both crates.
    ///
    /// Read on 27 November 2026 for `paraxiom-pqc` 0.2.1 to 0.3.0: of the
    /// crate's source files only `src/sign.rs` differs, and in it the module
    /// `falcon_secret` (where a Falcon error becomes `PqcError::Sign` of its
    /// debug form) is the same byte for byte; `src/falcon.rs` and
    /// `src/error.rs` are the same files; falcon-rs did not move.
    ///
    /// Read again on 7 December 2026 for `paraxiom-pqc` 0.3.0 to the
    /// library's main branch (0.3.1 and the LMS verification after it, the
    /// checkout `Cargo.toml` points at): `src/falcon.rs` and `src/error.rs`
    /// are the same files; in `src/sign.rs` the module `falcon_secret`
    /// gained the rebuilding of a public key and moved its check of the
    /// key's degree into a function, and its `sign` turns a Falcon error
    /// into `PqcError::Sign` of its debug form with the same two lines as
    /// before; falcon-rs did not move.
    ///
    /// Read again on 8 December 2026 for `paraxiom-pqc` 0.3.2 as published:
    /// `src/falcon.rs`, `src/error.rs` and `src/sign.rs` are the same files
    /// as in 0.3.1, the whole `src/` folder is the same as the checkout read
    /// on 7 December, and falcon-rs is still asked for as `=0.3.1`.
    ///
    /// Read again on 14 December 2026 for `paraxiom-pqc` 0.3.5 as published:
    /// `src/falcon.rs` and `src/error.rs` are the same files as in 0.3.2; in
    /// `src/sign.rs` only the generator of hedged signing (a failure of the
    /// operating system's source is now an error, no longer a panic) and the
    /// documentation of `verify` changed, and the module `falcon_secret` is the
    /// same byte for byte; falcon-rs is still asked for as `=0.3.1`. The
    /// other files that changed, `src/combiner.rs` and `src/qrng.rs`, are not
    /// used by PQTG.
    #[test]
    fn the_fault_text_was_read_from_these_dependency_versions() {
        let lock = include_str!("../Cargo.lock");
        for (name, version) in [("paraxiom-pqc", "0.3.5"), ("falcon-rs", "0.3.1")] {
            let entry = format!("name = \"{name}\"\nversion = \"{version}\"\n");
            assert!(
                lock.contains(&entry),
                "Cargo.lock no longer has {name} {version}. Check that a Falcon signing fault \
                 still reaches PQTG as PqcError::Sign(\"FaultDetected\") (falcon-rs FalconError, \
                 paraxiom-pqc falcon_secret::sign) and that a corrupted sampler still panics, \
                 and update is_fault and this test"
            );
        }
    }

    // The production effects, end to end, in a child process: this test
    // binary runs itself with only `child_process_signs_with_a_faulting_signer`
    // selected and a mode in CHILD_MODE. The child's process-wide latch dies
    // with it. Every child gets `PQTG_FAULT_RECORD` set or removed on
    // purpose (`ChildRecord`), so the shell that runs the tests cannot leak
    // its own into a child.

    const CHILD_MODE: &str = "PQTG_TEST_SIGNING_FAULT_CHILD";
    const CHILD_AUDIT_LOG: &str = "PQTG_TEST_SIGNING_FAULT_CHILD_AUDIT_LOG";

    /// What `PQTG_FAULT_RECORD` holds in a child.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum ChildRecord {
        /// The path `fault/signing-fault` in the run's folder, whose `fault`
        /// folder exists.
        Set,
        /// Not set at all.
        Unset,
    }

    /// The text of a record that an earlier run left, for the tests that
    /// start a child with one in place.
    const EARLIER_RECORD: &str =
        "PQTG signing fault record\ntime (UTC): 2026-11-04T23:59:59.000Z\n\
                                  process id: 1\nrole: relay server\n";

    /// What a child run left.
    struct ChildRun {
        code: Option<i32>,
        pid: u32,
        stdout: String,
        stderr: String,
        took: Duration,
        audit: PathBuf,
        /// Where `PQTG_FAULT_RECORD` pointed (set or not).
        record: PathBuf,
    }

    impl ChildRun {
        /// The names in the record's folder, sorted.
        fn fault_names(&self) -> Vec<String> {
            let mut n: Vec<String> = std::fs::read_dir(self.record.parent().unwrap())
                .unwrap()
                .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .collect();
            n.sort();
            n
        }
        fn record_text(&self) -> String {
            std::fs::read_to_string(&self.record)
                .unwrap_or_else(|e| panic!("no record at {}: {e}\n{self}", self.record.display()))
        }
    }

    impl std::fmt::Display for ChildRun {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                f,
                "status {:?} after {:?}\nstdout:\n{}\nstderr:\n{}",
                self.code, self.took, self.stdout, self.stderr
            )
        }
    }

    /// Run the child in `mode`, in a folder of its own, removed afterwards.
    fn run_child(mode: &str, record: ChildRecord) -> (Scratch, ChildRun) {
        let dir = Scratch::new();
        let run = run_child_in(&dir, mode, record);
        (dir, run)
    }

    /// Run the child in `mode`, with `dir` for its files (the audit log, its
    /// output, and the record folder `fault`, made if missing), and kill it
    /// if it has not exited after a minute: a child that hangs fails the
    /// test rather than hang it.
    fn run_child_in(dir: &Scratch, mode: &str, record: ChildRecord) -> ChildRun {
        let audit = dir.0.join(format!("audit-{mode}.log"));
        let stdout_path = dir.0.join(format!("stdout-{mode}"));
        let stderr_path = dir.0.join(format!("stderr-{mode}"));
        std::fs::create_dir_all(dir.0.join("fault")).unwrap();
        let record_path = dir.0.join("fault").join("signing-fault");
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        command
            .args([
                "--exact",
                "signing::tests::child_process_signs_with_a_faulting_signer",
                "--include-ignored",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CHILD_MODE, mode)
            .env(CHILD_AUDIT_LOG, &audit)
            .env_remove("RUST_LOG")
            .stdout(std::fs::File::create(&stdout_path).unwrap())
            .stderr(std::fs::File::create(&stderr_path).unwrap());
        match record {
            ChildRecord::Set => command.env(FAULT_RECORD_ENV, &record_path),
            ChildRecord::Unset => command.env_remove(FAULT_RECORD_ENV),
        };
        let started = Instant::now();
        let mut child = command.spawn().unwrap();
        let pid = child.id();
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break Some(status);
            }
            if started.elapsed() > Duration::from_secs(60) {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            std::thread::sleep(Duration::from_millis(50));
        };
        let run = ChildRun {
            code: status.and_then(|s| s.code()),
            pid,
            stdout: std::fs::read_to_string(&stdout_path).unwrap_or_default(),
            stderr: std::fs::read_to_string(&stderr_path).unwrap_or_default(),
            took: started.elapsed(),
            audit,
            record: record_path,
        };
        assert!(
            status.is_some(),
            "the child did not exit within 60 s: {run}"
        );
        run
    }

    fn assert_said(run: &ChildRun, needles: &[&str]) {
        for needle in needles {
            assert!(run.stderr.contains(needle), "{needle:?} missing: {run}");
        }
    }

    /// The record a child wrote: its own process id, the version, the
    /// fields of its fault, nothing else in the folder, and an ERROR line
    /// that names it.
    fn assert_recorded(run: &ChildRun, fields: &[&str]) {
        assert_eq!(run.fault_names(), ["signing-fault"], "{run}");
        let text = run.record_text();
        let pid = format!("\nprocess id: {}\n", run.pid);
        let version = format!(
            "\nversion: PQTG {} (pq-qkd-proxy)\n",
            env!("CARGO_PKG_VERSION")
        );
        assert!(
            text.starts_with("PQTG signing fault record\ntime (UTC): 20"),
            "{text}"
        );
        for needle in [pid.as_str(), version.as_str(), "\nexit code: 86\n"]
            .iter()
            .chain(fields)
        {
            assert!(
                text.contains(needle),
                "{needle:?} missing from the record:\n{text}"
            );
        }
        let named = format!("The fault record is {}:", run.record.display());
        assert_said(run, &[named.as_str()]);
    }

    /// The production latch: after a fault, every signature the process
    /// tries is refused, Falcon-512 and SLH-DSA alike, before the signer;
    /// then the process exits with 86, the audit log holds the fault after
    /// a real checkpoint, and the real record file holds it too.
    #[test]
    fn the_production_latch_refuses_every_signature_then_the_process_exits_86() {
        let (_dir, run) = run_child("latch", ChildRecord::Set);
        assert_eq!(run.code, Some(FALCON_FAULT_EXIT_CODE), "{run}");
        assert_said(
            &run,
            &[
                "ERROR",
                "SIGNING FAULT",
                "Sign(\"FaultDetected\")",
                "the relay server's handshake transcript signature",
                "exit code 86",
                "child: after the fault, every signature was refused",
            ],
        );
        assert_recorded(
            &run,
            &[
                "\nrole: relay server\n",
                "\nsignature: handshake transcript signature\n",
                "\nkind: fault_detected\n",
                "\ncause (Debug): Sign(\"FaultDetected\")\n",
            ],
        );
        let all = lines(&run.audit);
        let first: Value = serde_json::from_str(&all[0]).unwrap();
        let vk_hex = first["details"]["slh_dsa_vk"].as_str().unwrap();
        let vk: Vec<u8> = (0..vk_hex.len() / 2)
            .map(|i| u8::from_str_radix(&vk_hex[2 * i..2 * i + 2], 16).unwrap())
            .collect();
        let last: Value = serde_json::from_str(all.last().unwrap()).unwrap();
        assert_eq!(last["event_type"], "signing_fault");
        assert_eq!(last["details"]["role"], "relay server");
        let report = verify_log(
            BufReader::new(std::fs::File::open(&run.audit).unwrap()),
            &vk,
        )
        .unwrap();
        assert!(report.problems.is_empty(), "{:?}", report.problems);
        assert_eq!(report.segments[0].checkpoints, 1);
        assert_eq!(report.segments[0].unsigned_events, 1, "the fault line");
    }

    /// A signer that panics, under the production effects: the panic is
    /// logged by the panic hook, then the record, the fault line, the audit
    /// event and exit 86 follow.
    #[test]
    fn a_panicking_signer_stops_the_process_with_exit_code_86() {
        let (_dir, run) = run_child("panic", ChildRecord::Set);
        assert_eq!(run.code, Some(FALCON_FAULT_EXIT_CODE), "{run}");
        assert_said(
            &run,
            &[
                "panicked at",
                "SIGNING FAULT",
                "the Falcon-512 signer panicked while making the gateway's handshake \
                 transcript signature (wire 2.1)",
                PRNG_PANIC,
                "exit code 86",
            ],
        );
        assert_recorded(
            &run,
            &["\nrole: gateway\n", "\nkind: signer_panic\n", PRNG_PANIC],
        );
        let last: Value = serde_json::from_str(lines(&run.audit).last().unwrap()).unwrap();
        assert_eq!(last["event_type"], "signing_fault");
        assert_eq!(last["details"]["kind"], "signer_panic");
    }

    /// With no subscriber, as in a program that links the library and logs
    /// nothing, the fault line goes to standard error; the record is
    /// written all the same.
    #[test]
    fn without_a_subscriber_the_fault_line_goes_to_standard_error() {
        let (_dir, run) = run_child("no-subscriber", ChildRecord::Set);
        assert_eq!(run.code, Some(FALCON_FAULT_EXIT_CODE), "{run}");
        assert_said(
            &run,
            &[
                "pq-qkd-proxy: SIGNING FAULT",
                "the relay client's hello signature",
                "exit code 86",
            ],
        );
        assert_recorded(
            &run,
            &["\nrole: relay client\n", "\nsignature: hello signature\n"],
        );
    }

    /// With the disk under the record, the journal and the audit disk
    /// stalled, the process still exits with 86, after about one
    /// FAULT_REPORT_LIMIT per step, without what could not be written.
    #[test]
    fn a_stalled_journal_and_disk_delay_the_exit_only_briefly() {
        let (_dir, run) = run_child("stalled", ChildRecord::Set);
        assert_eq!(run.code, Some(FALCON_FAULT_EXIT_CODE), "{run}");
        assert_said(
            &run,
            &["child: the record's disk, the journal and the audit disk are stalled"],
        );
        assert!(!run.stderr.contains("SIGNING FAULT"), "{run}");
        assert!(run.took >= 3 * FAULT_REPORT_LIMIT, "{run}");
        assert!(run.took < Duration::from_secs(30), "{run}");
        assert!(
            !std::fs::read_to_string(&run.audit)
                .unwrap()
                .contains("signing_fault"),
            "the stalled write never happened"
        );
        assert!(run.fault_names().is_empty(), "{:?}", run.fault_names());
    }

    /// Only the record's disk stalled: the record step holds the exit up for
    /// its own limit, FAULT_REPORT_LIMIT, and no more; the ERROR line says
    /// the record was not confirmed, and the process stops with 86.
    #[test]
    fn a_stalled_record_write_delays_the_exit_by_its_limit_only() {
        let (_dir, run) = run_child("stalled-record", ChildRecord::Set);
        assert_eq!(run.code, Some(FALCON_FAULT_EXIT_CODE), "{run}");
        let not_confirmed = format!(
            "The fault record {} was not confirmed within 2 s: it may be missing or incomplete.",
            run.record.display()
        );
        assert_said(
            &run,
            &[
                "child: the record's disk is stalled",
                "SIGNING FAULT:",
                not_confirmed.as_str(),
                "exit code 86",
            ],
        );
        assert!(run.took >= FAULT_REPORT_LIMIT, "{run}");
        assert!(
            run.took < 6 * FAULT_REPORT_LIMIT,
            "the record step must give up after FAULT_REPORT_LIMIT: {run}"
        );
        assert!(run.fault_names().is_empty(), "{:?}", run.fault_names());
    }

    /// The whole chain in one folder, as the binary runs it: a clean start
    /// (the startup check passes), a fault, the record where the check
    /// looked, exit 86; then the next start is refused with 86 before
    /// anything else, and the record is left as it was.
    #[test]
    fn a_fault_record_keeps_the_next_start_from_happening() {
        let dir = Scratch::new();
        let first = run_child_in(&dir, "start-then-fault", ChildRecord::Set);
        assert_eq!(first.code, Some(FALCON_FAULT_EXIT_CODE), "{first}");
        assert_said(
            &first,
            &["child: the startup check passed", "SIGNING FAULT:"],
        );
        assert_recorded(&first, &["\nrole: relay client\n"]);
        let before = std::fs::read(&first.record).unwrap();

        let second = run_child_in(&dir, "startup", ChildRecord::Set);
        assert_eq!(second.code, Some(FALCON_FAULT_EXIT_CODE), "{second}");
        let path = first.record.display().to_string();
        assert_said(
            &second,
            &[
                "ERROR",
                "SIGNING FAULT RECORD",
                path.as_str(),
                "begins: PQTG signing fault record | time (UTC): 20",
                &format!("process id: {}", first.pid),
                "stops now with exit code 86",
            ],
        );
        assert!(
            !second.stderr.contains("child: the startup check passed"),
            "{second}"
        );
        assert!(second.took < Duration::from_secs(30), "{second}");
        assert_eq!(std::fs::read(&first.record).unwrap(), before);
        assert_eq!(second.fault_names(), ["signing-fault"]);
    }

    /// A record that an earlier run left beside the record's name, or a
    /// temporary file a crash left, refuses the start too.
    #[test]
    fn a_record_beside_the_name_or_a_temporary_file_refuses_the_start() {
        for name in ["signing-fault.1", "signing-fault.tmp-1-0a1b"] {
            let dir = Scratch::new();
            std::fs::create_dir_all(dir.0.join("fault")).unwrap();
            std::fs::write(dir.0.join("fault").join(name), EARLIER_RECORD).unwrap();
            let run = run_child_in(&dir, "startup", ChildRecord::Set);
            assert_eq!(run.code, Some(FALCON_FAULT_EXIT_CODE), "{run}");
            assert_said(
                &run,
                &[
                    "SIGNING FAULT RECORD",
                    name,
                    "begins: PQTG signing fault record",
                ],
            );
            assert_eq!(run.fault_names(), [name]);
        }
    }

    /// `PQTG_FAULT_RECORD` set, with no record: the process starts and
    /// signs, no latch is set and no record is written. The variable only
    /// names where a record would go.
    #[test]
    fn a_record_path_alone_lets_the_process_start_and_sign() {
        let (_dir, run) = run_child("env-only", ChildRecord::Set);
        assert_eq!(run.code, Some(3), "{run}");
        assert_said(&run, &["child: started and signed, with a record path set"]);
        assert!(!run.stderr.contains("SIGNING FAULT"), "{run}");
        assert!(run.fault_names().is_empty(), "{:?}", run.fault_names());
    }

    /// Without `PQTG_FAULT_RECORD`, as before it existed: the start goes on,
    /// a fault stops the process with 86, and no record is written anywhere.
    #[test]
    fn without_a_record_path_a_fault_stops_the_process_and_writes_no_record() {
        let (_dir, run) = run_child("no-record", ChildRecord::Unset);
        assert_eq!(run.code, Some(FALCON_FAULT_EXIT_CODE), "{run}");
        assert_said(
            &run,
            &[
                "child: the startup check passed",
                "SIGNING FAULT:",
                "No fault record was written (PQTG_FAULT_RECORD is not set)",
            ],
        );
        assert!(run.fault_names().is_empty(), "{:?}", run.fault_names());
    }

    /// The production effects but the exit, which is only recorded, so the
    /// child can check the process-wide latch before it exits for real.
    #[derive(Default)]
    struct AllButTheExit {
        exits: Mutex<Vec<i32>>,
    }

    impl FaultEffects for AllButTheExit {
        fn latched(&self) -> bool {
            ProcessEffects.latched()
        }
        fn latch(&self) -> bool {
            ProcessEffects.latch()
        }
        fn persist(&self, report: &FaultReport) -> RecordOutcome {
            ProcessEffects.persist(report)
        }
        fn log(&self, message: &str) {
            ProcessEffects.log(message)
        }
        fn audit(&self, report: &FaultReport) {
            ProcessEffects.audit(report)
        }
        fn exit(&self, code: i32) {
            self.exits.lock().unwrap().push(code);
        }
    }

    /// A log output that never takes a byte: a stalled journal.
    struct Stalled;

    impl std::io::Write for Stalled {
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            loop {
                std::thread::park();
            }
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    fn child_subscriber() {
        tracing_subscriber::fmt()
            .with_ansi(false)
            .with_writer(std::io::stderr)
            .init();
    }

    #[test]
    #[ignore = "runs only as the child process of the tests above"]
    fn child_process_signs_with_a_faulting_signer() {
        let Ok(mode) = std::env::var(CHILD_MODE) else {
            return;
        };
        let audit_path = std::env::var(CHILD_AUDIT_LOG).expect("the audit log path");
        match mode.as_str() {
            "latch" => {
                child_subscriber();
                let key = Arc::new(PqKeyExchange::new().unwrap());
                let log = audit::init_signed(&audit_path, Some(Arc::clone(&key)), 1000).unwrap();
                log.record("connection", json!({ "peer_address": "10.0.0.1:4000" }))
                    .unwrap();
                // A real SLH-DSA checkpoint, through the chokepoint, before
                // the fault.
                assert!(log.checkpoint_now().unwrap());
                assert!(!ProcessEffects.latched());
                let effects = AllButTheExit::default();
                let err = guard(
                    &effects,
                    SignSite::RelayServerTranscript,
                    SignAlgorithm::Falcon512,
                    || Err(fault()),
                )
                .unwrap_err();
                assert!(format!("{err:#}").contains("FaultDetected"), "{err:#}");
                assert_eq!(*effects.exits.lock().unwrap(), [FALCON_FAULT_EXIT_CODE]);
                assert!(ProcessEffects.latched(), "the process-wide latch is set");
                // The production chokepoint refuses before the signer...
                let reached = AtomicBool::new(false);
                let refused = guard(
                    &ProcessEffects,
                    SignSite::GatewayV3Transcript,
                    SignAlgorithm::Falcon512,
                    || {
                        reached.store(true, Ordering::SeqCst);
                        Ok(fake_signature())
                    },
                )
                .unwrap_err();
                assert!(refused.to_string().contains("refused"), "{refused}");
                assert!(!reached.load(Ordering::SeqCst), "the signer was reached");
                // ...and every real signing path is refused.
                for (what, result) in [
                    (
                        "Falcon-512 through signing::sign",
                        sign(
                            key.falcon_signing_key(),
                            b"after the fault",
                            SignSite::RelayServerTranscript,
                        ),
                    ),
                    (
                        "Falcon-512 through sign_transcript",
                        key.sign_transcript(b"after the fault"),
                    ),
                    (
                        "SLH-DSA through sign_hash_based",
                        key.sign_hash_based(b"after the fault"),
                    ),
                ] {
                    let e = result.expect_err(what);
                    assert!(e.to_string().contains("refused"), "{what}: {e:#}");
                }
                eprintln!("child: after the fault, every signature was refused");
                ProcessEffects.exit(FALCON_FAULT_EXIT_CODE);
            }
            "panic" => {
                child_subscriber();
                let _log = audit::init_signed(&audit_path, None, 1000).unwrap();
                let _ = guard(
                    &ProcessEffects,
                    SignSite::GatewayV2Transcript,
                    SignAlgorithm::Falcon512,
                    || -> std::result::Result<Signature, PqcError> { panic!("{PRNG_PANIC}") },
                );
            }
            "no-subscriber" => {
                let _ = guard(
                    &ProcessEffects,
                    SignSite::RelayClientHello,
                    SignAlgorithm::Falcon512,
                    || Err(fault()),
                );
            }
            "stalled" => {
                tracing_subscriber::fmt()
                    .with_ansi(false)
                    .with_writer(|| Stalled)
                    .init();
                let log = audit::init_signed(&audit_path, None, 1000).unwrap();
                log.stall_for_test();
                STALL_RECORD_WRITE.store(true, Ordering::SeqCst);
                eprintln!("child: the record's disk, the journal and the audit disk are stalled");
                let _ = guard(
                    &ProcessEffects,
                    SignSite::RelayServerTranscript,
                    SignAlgorithm::Falcon512,
                    || Err(fault()),
                );
            }
            "stalled-record" => {
                child_subscriber();
                STALL_RECORD_WRITE.store(true, Ordering::SeqCst);
                eprintln!("child: the record's disk is stalled");
                let _ = guard(
                    &ProcessEffects,
                    SignSite::RelayServerTranscript,
                    SignAlgorithm::Falcon512,
                    || Err(fault()),
                );
            }
            "startup" => {
                child_subscriber();
                let _ = check_fault_record_at_startup();
                eprintln!("child: the startup check passed");
            }
            "start-then-fault" | "no-record" => {
                child_subscriber();
                check_fault_record_at_startup().unwrap();
                eprintln!("child: the startup check passed");
                let _ = guard(
                    &ProcessEffects,
                    SignSite::RelayClientHello,
                    SignAlgorithm::Falcon512,
                    || Err(fault()),
                );
            }
            "env-only" => {
                child_subscriber();
                check_fault_record_at_startup().unwrap();
                let key = PqKeyExchange::new().unwrap();
                let signature = sign(
                    key.falcon_signing_key(),
                    b"an ordinary signature",
                    SignSite::RelayServerTranscript,
                )
                .unwrap();
                assert!(!signature.is_empty());
                assert!(!ProcessEffects.latched());
                eprintln!("child: started and signed, with a record path set");
            }
            other => panic!("unknown child mode {other}"),
        }
        // Every mode but env-only ends in exit(86) before this line. The
        // parent of env-only expects 3; for any other mode, 3 fails the
        // parent test.
        std::process::exit(3);
    }
}
