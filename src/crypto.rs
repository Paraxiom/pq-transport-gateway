//! Post-quantum cryptography for PQTG.
//!
//! Built on `paraxiom-pqc` (pure-Rust post-quantum primitives). Uses:
//! - ML-KEM-768 (FIPS 203) for the actual key encapsulation / shared-secret derivation
//! - Falcon-512 (pending FIPS 206) for compact handshake signatures
//! - SLH-DSA-Shake128f (FIPS 205): a second identity key, allow-listed with the
//!   Falcon key; it signs the audit log's checkpoints (`src/audit.rs`)
//! - AES-256-GCM for the symmetric session
//! - SHA3-256 for transcript hashing and key mixing
//!
//! Handshake (KEM-based, no longer signature-only):
//! 1. Client generates ML-KEM-768 keypair (ek, dk). Sends ek in ClientHello.
//! 2. Server encapsulates against ek → (ct, ss). Sends ct in ServerHello, signs
//!    transcript with Falcon-512.
//! 3. Client decapsulates ct with dk → same ss. Verifies server signature.
//! 4. Both sides derive session_key = SHA3("pqtg-session-v2" || ss || transcript).
//! 5. Since wire 2.1 (and 3.2 for the v3 handshake) the session key is not an
//!    AES key: [`PqSession`] expands it into one AES-256-GCM key per direction
//!    and accepts only the next expected frame (see [`PqSession`]).
//!
//! This replaces the v0.1 "compute_shared_secret" path which did NOT actually
//! produce a shared secret (each side hashed its own pk + a probabilistic
//! Falcon signature, so outputs diverged). See git history.

use crate::provider::{self, AeadKey, KemKeyHandle, KeyHandle};
use crate::signing::{self, SignSite};
use crate::suite::{KemAlg, SigAlg};
use anyhow::{anyhow, Result};
use paraxiom_pqc::kem::KemAlgorithm;
use paraxiom_pqc::sign::{SignAlgorithm, SigningKey, VerificationKey};
use std::path::Path;
use zeroize::{Zeroize, ZeroizeOnDrop};

// The specification of the session code and its proofs, for Verus
// (`cargo verus verify --features verus --lib`). The `cfg_attr(verus_only,
// ...)` lines further down attach it to the code. `verus_only` is a flag
// Verus sets while it checks: a normal build, with or without the feature,
// has none of this and compiles the same function bodies.
#[cfg(verus_only)]
#[path = "session_spec.rs"]
mod session_spec;
#[cfg(verus_only)]
use crate::assumed_spec::{falcon_check_said_yes, opened_by, sealed_by};
#[cfg(verus_only)]
use session_spec::{
    be32_of, four_bytes_are_one_length, nonce_of, opened_as_signed, sealed_as_signed,
    signed_payload, site_of,
};
#[cfg(verus_only)]
use vstd::prelude::*;

const SIG_ALG: SignAlgorithm = SignAlgorithm::Falcon512;
const HASH_ALG: SignAlgorithm = SignAlgorithm::SlhDsaShake128f;

const SESSION_KDF_LABEL: &[u8] = b"pqtg-session-v2";
const KEY_MIXING_LABEL: &[u8] = b"pqtg-key-mixing-v2";

// v3 (PROTOCOL-V3-QKD-KEYID.md §4) binds the ETSI 014 `key_ID`, negotiated
// key mode, master SAE-ID and QKD key length under the Falcon-512 transcript
// signature, closing the unbound-key-ID gap analyzed in
// docs/audit-vs-eprint-2025-1671.md. Since wire 3.1 its hashes and its key
// schedule use the domain tree and keyed chain in `crate::kdf` (backlog B2/B3);
// the flat v2 labels above stay as they are for the v2 clients that exist.

// ── Algorithm-specific byte lengths (FIPS 203/205, Falcon submission) ────────
//
// The sizes of the algorithms a handshake uses are read from the registry
// (`src/suite.rs`): it is the one place a number is written for them, and
// the names below are what every length check in this crate uses. The Lean
// parameter-conformance lemmas in `lean/PQTGProofs/` hold the same numbers
// as `def …_size : ℕ := …`; the Lean build does not compare the two, and
// `tests/lean_constants.rs` does, against what the library produces.
//
// Two sizes are not in the registry, which lists what a handshake can
// offer: the length of the SLH-DSA-Shake128f verification key, the second
// identity key, and the length of an encoded Falcon-512 secret key, which
// only the identity file knows.

/// Falcon-512 verification key length. Matches `lean/PQTGProofs/Falcon.lean::pk_size`.
pub const FALCON_512_VK_LEN: usize = SigAlg::Falcon512.vk_len();

/// Falcon-512 encoded secret key length and the first byte of each encoded
/// key (`0x00 + logn`, `0x50 + logn`, logn = 9), as checked by
/// `paraxiom-pqc` 0.2.0 against the `Falcon512` label.
const FALCON_512_SK_LEN: usize = 1281;
const FALCON_512_VK_HEADER: u8 = 0x09;
const FALCON_512_SK_HEADER: u8 = 0x59;

/// SLH-DSA-Shake128f verification key length. Matches `lean/PQTGProofs/Sphincs.lean::pk_size`.
pub const SLH_DSA_SHAKE128F_VK_LEN: usize = 32;

/// ML-KEM-768 encapsulation key length. Matches `lean/PQTGProofs/MLKem.lean::pk_size`.
pub const ML_KEM_768_EK_LEN: usize = KemAlg::MlKem768.ek_len();

/// ML-KEM-768 ciphertext length. Matches `lean/PQTGProofs/MLKem.lean::ct_size`.
/// Used inside `EphemeralKemKey::decapsulate`, which is itself
/// `#[allow(dead_code)]` because the bin doesn't decapsulate.
#[allow(dead_code)]
pub const ML_KEM_768_CT_LEN: usize = KemAlg::MlKem768.ct_len();

/// ML-KEM-768 shared secret length (also = SHA3-256 output).
pub const ML_KEM_768_SS_LEN: usize = KemAlg::MlKem768.ss_len();

/// Minimum size for an encrypted session frame: 12-byte AES-GCM nonce +
/// 4-byte length prefix + 16-byte GCM tag. Anything smaller cannot
/// possibly carry a valid signed-and-encrypted payload.
pub const MIN_SESSION_FRAME_BYTES: usize = 12 + 4 + 16;

/// Long-lived host identity: signing keys plus a fresh KEM keypair for this
/// instance. KEM keypairs are ephemeral per handshake in the wire protocol;
/// the one held here is used for handshakes initiated by this side.
pub struct PqKeyExchange {
    /// The two signing keys, as handles: the provider holds the keys
    /// (`src/provider.rs`), and this code can only ask it to sign.
    sig_sk: KeyHandle,
    pub sig_vk: VerificationKey,
    hash_sk: KeyHandle,
    pub hash_vk: VerificationKey,
}

// Manual Debug that intentionally omits secret-key material — only emits
// VK fingerprints (first 8 bytes hex) suitable for log lines.
impl std::fmt::Debug for PqKeyExchange {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let falcon_fp: String = self
            .sig_vk
            .bytes
            .iter()
            .take(8)
            .map(|b| format!("{b:02x}"))
            .collect();
        let slh_fp: String = self
            .hash_vk
            .bytes
            .iter()
            .take(8)
            .map(|b| format!("{b:02x}"))
            .collect();
        f.debug_struct("PqKeyExchange")
            .field("falcon_vk_fp", &falcon_fp)
            .field("slh_dsa_vk_fp", &slh_fp)
            .field("sig_sk", &"<redacted>")
            .field("hash_sk", &"<redacted>")
            .finish()
    }
}

impl PqKeyExchange {
    pub fn new() -> Result<Self> {
        let provider = provider::current();
        let (sig_sk, sig_vk) = provider
            .generate_signing_key(SIG_ALG)
            .map_err(|e| anyhow!("Falcon keygen: {e:#}"))?;
        let (hash_sk, hash_vk) = provider
            .generate_signing_key(HASH_ALG)
            .map_err(|e| anyhow!("SLH-DSA keygen: {e:#}"))?;
        Ok(Self {
            sig_sk,
            sig_vk: VerificationKey {
                algorithm: SIG_ALG,
                bytes: sig_vk,
            },
            hash_sk,
            hash_vk: VerificationKey {
                algorithm: HASH_ALG,
                bytes: hash_vk,
            },
        })
    }

    pub fn falcon_pk_bytes(&self) -> &[u8] {
        &self.sig_vk.bytes
    }

    pub fn slh_dsa_pk_bytes(&self) -> &[u8] {
        &self.hash_vk.bytes
    }

    /// Sign with the Falcon-512 identity key. Library API: it goes through
    /// the same chokepoint as the binary's signatures, which name their site
    /// through [`Self::sign_falcon`] instead, hence the bin-side allow.
    #[allow(dead_code)]
    pub fn sign_transcript(&self, transcript: &[u8]) -> Result<Vec<u8>> {
        self.sign_falcon(SignSite::LibraryCaller, transcript)
    }

    /// Sign with the Falcon-512 identity key, as `site`
    /// (`crate::signing::sign`, which stops the process on a signing fault).
    pub(crate) fn sign_falcon(&self, site: SignSite, msg: &[u8]) -> Result<Vec<u8>> {
        signing::sign(&self.sig_sk, msg, site)
    }

    /// Sign with the long-lived SLH-DSA key: the audit log's checkpoints
    /// (`src/audit.rs`; issue #9, THREAT-MODEL S4/T9). Through the same
    /// chokepoint, so a process that saw a signing fault makes none.
    pub fn sign_hash_based(&self, msg: &[u8]) -> Result<Vec<u8>> {
        signing::sign(&self.hash_sk, msg, SignSite::AuditCheckpoint)
    }

    pub fn verify_falcon(msg: &[u8], sig_bytes: &[u8], vk_bytes: &[u8]) -> Result<bool> {
        provider::current()
            .verify(SIG_ALG, vk_bytes, msg, sig_bytes)
            .map_err(|e| anyhow!("Falcon verify: {e:#}"))
    }

    /// Verify an SLH-DSA signature: audit-log checkpoints
    /// (`audit::verify_log`, `--verify-audit-log`).
    pub fn verify_slh_dsa(msg: &[u8], sig_bytes: &[u8], vk_bytes: &[u8]) -> Result<bool> {
        provider::current()
            .verify(HASH_ALG, vk_bytes, msg, sig_bytes)
            .map_err(|e| anyhow!("SLH-DSA verify: {e:#}"))
    }
}

/// A fresh ML-KEM-768 ephemeral keypair, used by the client side of the
/// handshake. Drop this immediately after the session is established.
///
/// Intentionally part of the public lib API for client implementations
/// even though the bin (server-side proxy) does not construct one;
/// `#[allow(dead_code)]` suppresses the otherwise-noisy bin-side warning.
#[allow(dead_code)]
pub struct EphemeralKemKey {
    pub algorithm: KemAlgorithm,
    /// The same, as the suites name it ([`Self::kem`]).
    kem: KemAlg,
    pub ek_bytes: Vec<u8>,
    /// The decapsulation key, as a handle: the provider holds the key
    /// (`src/provider.rs`), and wipes it when this is dropped.
    dk: KemKeyHandle,
    /// Tests only: this key's serial number, so a test can tell whether this
    /// key has been dropped, and so wiped ([`kem_keys`]).
    #[cfg(test)]
    serial: u64,
}

#[allow(dead_code)]
impl EphemeralKemKey {
    pub fn new() -> Result<Self> {
        Self::new_of(KemAlg::MlKem768)
    }

    /// A fresh key pair of `kem`: [`Self::new`] makes an ML-KEM-768 one. A
    /// tunnel that takes switches of suite renews its keys with the key
    /// encapsulation of the suite it is on (`src/relay.rs`).
    pub fn new_of(kem: KemAlg) -> Result<Self> {
        let (dk, ek_bytes) = provider::current()
            .generate_kem_key(kem.backend())
            .map_err(|e| anyhow!("{} keygen: {e:#}", kem.name()))?;
        if ek_bytes.len() != kem.ek_len() {
            return Err(anyhow!(
                "{} keygen returned a {}-byte key, expected {}",
                kem.name(),
                ek_bytes.len(),
                kem.ek_len()
            ));
        }
        #[cfg(test)]
        ml_kem_calls::key_generation();
        Ok(Self {
            algorithm: kem.backend(),
            kem,
            ek_bytes,
            dk,
            #[cfg(test)]
            serial: kem_keys::created(),
        })
    }

    /// The key encapsulation this key pair is of.
    pub fn kem(&self) -> KemAlg {
        self.kem
    }

    /// Tests only: this key's serial number ([`kem_keys`]).
    #[cfg(test)]
    pub(crate) fn serial(&self) -> u64 {
        self.serial
    }

    /// Decapsulate the peer's ciphertext to recover the shared secret.
    ///
    /// Takes `self` **by value**: an ephemeral KEM key is single-use by
    /// construction. After decapsulation the key is consumed and its
    /// decapsulation secret dropped, so a second use is a *compile error* —
    /// forward secrecy enforced at the type level, not by convention.
    ///
    /// Reusing an ephemeral key does not compile:
    ///
    /// ```compile_fail,E0382
    /// use pq_qkd_proxy::EphemeralKemKey;
    /// let key = EphemeralKemKey::new().unwrap();
    /// let ct = [0u8; 1088];
    /// let _ = key.decapsulate(&ct); // consumes the single-use key
    /// let _ = key.decapsulate(&ct); // error[E0382]: use of moved value
    /// ```
    pub fn decapsulate(self, ciphertext: &[u8]) -> Result<[u8; 32]> {
        decapsulate_under(&self.dk, self.kem, ciphertext)
    }
}

/// Decapsulate `ciphertext` under `dk`. The one decapsulation path: an
/// [`EphemeralKemKey`] uses it once, and a [`ThrowawayKem`] for the work it
/// does in place of a real decapsulation, so the two cost the same.
fn decapsulate_under(
    dk: &KemKeyHandle,
    kem: KemAlg,
    ciphertext: &[u8],
) -> Result<[u8; ML_KEM_768_SS_LEN]> {
    if ciphertext.len() != kem.ct_len() {
        return Err(anyhow!(
            "{} ciphertext wrong size: expected {} bytes, got {}",
            kem.name(),
            kem.ct_len(),
            ciphertext.len()
        ));
    }
    // The provider gives the 32 bytes of an ML-KEM shared secret or an
    // error, and wipes its own copy when `ss` is dropped below.
    let ss = provider::current()
        .decapsulate(dk, ciphertext)
        .map_err(|e| anyhow!("ML-KEM decapsulate: {e:#}"))?;
    #[cfg(test)]
    ml_kem_calls::decapsulation();
    Ok(*ss)
}

/// For tests: the ML-KEM operations this thread has run, counted where this
/// module calls the provider's ML-KEM operations, once each has returned:
/// key generations ([`EphemeralKemKey::new`] and [`ThrowawayKem::new`]),
/// encapsulations ([`encapsulate_to`]) and decapsulations
/// (`decapsulate_under`, under both [`EphemeralKemKey`] and [`ThrowawayKem`]).
/// A count kept by a caller can be bumped without the work being done; these
/// cannot.
#[cfg(test)]
pub(crate) mod ml_kem_calls {
    use std::cell::Cell;

    thread_local! {
        static CALLS: Cell<(u32, u32, u32)> = const { Cell::new((0, 0, 0)) };
    }

    /// (key generations, encapsulations, decapsulations) on this thread so
    /// far.
    pub(crate) fn so_far() -> (u32, u32, u32) {
        CALLS.with(Cell::get)
    }

    fn bump(f: impl FnOnce(&mut (u32, u32, u32))) {
        CALLS.with(|calls| {
            let mut now = calls.get();
            f(&mut now);
            calls.set(now);
        });
    }

    pub(super) fn key_generation() {
        bump(|c| c.0 += 1);
    }

    pub(super) fn encapsulation() {
        bump(|c| c.1 += 1);
    }

    pub(super) fn decapsulation() {
        bump(|c| c.2 += 1);
    }
}

/// Tests only: [`EphemeralKemKey`] creations and drops, process-wide, in
/// atomics rather than per thread, since a relay session makes and drops
/// its offer keys on several threads (each direction's task, and tokio's
/// blocking pool at a COMMIT). Each key takes a serial number when it is
/// made, and is marked dropped, its decapsulation key wiped by
/// `paraxiom_pqc` (`DecapsulationKey` is `ZeroizeOnDrop`), when it drops.
/// The tests of this crate run in parallel threads of one process, so a test
/// asks about the serials of its own keys ([`is_live`]), not about the
/// process-wide totals, which the other tests move at the same time.
#[cfg(test)]
pub(crate) mod kem_keys {
    use std::collections::BTreeSet;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::Mutex;

    static CREATED: AtomicU64 = AtomicU64::new(0);
    static DROPPED: AtomicU64 = AtomicU64::new(0);
    /// Serials of the keys made and not yet dropped.
    static LIVE: Mutex<BTreeSet<u64>> = Mutex::new(BTreeSet::new());

    fn live() -> std::sync::MutexGuard<'static, BTreeSet<u64>> {
        LIVE.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// A key was made: its serial, counted from 1.
    pub(super) fn created() -> u64 {
        let serial = CREATED.fetch_add(1, Ordering::SeqCst) + 1;
        live().insert(serial);
        serial
    }

    /// The key with this serial was dropped.
    pub(super) fn dropped(serial: u64) {
        DROPPED.fetch_add(1, Ordering::SeqCst);
        live().remove(&serial);
    }

    /// Whether the key with this serial was made and has not been dropped.
    pub(crate) fn is_live(serial: u64) -> bool {
        live().contains(&serial)
    }

    /// Keys made and keys dropped so far, in the whole process.
    pub(crate) fn totals() -> (u64, u64) {
        (
            CREATED.load(Ordering::SeqCst),
            DROPPED.load(Ordering::SeqCst),
        )
    }
}

/// Tests only: count the drop of every [`EphemeralKemKey`] ([`kem_keys`]).
/// The wipe itself is `paraxiom_pqc`'s: the `dk` field drops right after
/// this.
#[cfg(test)]
impl Drop for EphemeralKemKey {
    fn drop(&mut self) {
        kem_keys::dropped(self.serial);
    }
}

/// A throwaway ML-KEM-768 key pair and one ciphertext to it, made once per
/// relay session, so that the relay spends the same ML-KEM work at every
/// COMMIT whether or not the step uses fresh ML-KEM material
/// (`docs/KEY-SCHEDULE.md` §6, "Constant ML-KEM work"): a COMMIT sealed
/// without an offer of the peer's encapsulates to [`Self::encapsulation_key`],
/// and a COMMIT opened without the KEM flag decapsulates
/// [`Self::decapsulate_and_discard`]. What either produces is wiped and
/// dropped: it never enters a key, and nothing of it goes on the wire.
///
/// Unlike an [`EphemeralKemKey`], this key decapsulates many times: it
/// protects nothing, since nothing is ever encapsulated to it that matters.
pub struct ThrowawayKem {
    kem: KemAlg,
    ek_bytes: Vec<u8>,
    dk: KemKeyHandle,
    ciphertext: Vec<u8>,
}

impl ThrowawayKem {
    /// One key generation and one encapsulation, whose shared secret is
    /// wiped at once.
    pub fn new() -> Result<Self> {
        Self::new_of(KemAlg::MlKem768)
    }

    /// The same, of `kem`: [`Self::new`] makes an ML-KEM-768 one.
    pub fn new_of(kem: KemAlg) -> Result<Self> {
        let (dk, ek_bytes) = provider::current()
            .generate_kem_key(kem.backend())
            .map_err(|e| anyhow!("{} keygen: {e:#}", kem.name()))?;
        #[cfg(test)]
        ml_kem_calls::key_generation();
        let (ciphertext, mut ss) = encapsulate_to_of(kem, &ek_bytes)?;
        ss.zeroize();
        Ok(Self {
            kem,
            ek_bytes,
            dk,
            ciphertext,
        })
    }

    /// The throwaway encapsulation key, for [`encapsulate_to`] when a COMMIT
    /// has no offer of the peer's to encapsulate to.
    pub fn encapsulation_key(&self) -> &[u8] {
        &self.ek_bytes
    }

    /// Decapsulate the throwaway ciphertext under the throwaway key, through
    /// the same code as [`EphemeralKemKey::decapsulate`], and wipe the
    /// result.
    pub fn decapsulate_and_discard(&self) -> Result<()> {
        let mut ss = decapsulate_under(&self.dk, self.kem, &self.ciphertext)?;
        ss.zeroize();
        Ok(())
    }
}

/// Server-side: encapsulate against the client's ML-KEM EK, returning the
/// ciphertext (for the wire) and the shared secret.
///
/// Rejects encapsulation keys of the wrong length (must be exactly
/// [`ML_KEM_768_EK_LEN`]). This is defense-in-depth — the provider will
/// also reject malformed keys, but we want a clear error at the protocol
/// layer before the cost of attempted encapsulation.
pub fn encapsulate_to(client_ek_bytes: &[u8]) -> Result<(Vec<u8>, [u8; 32])> {
    encapsulate_to_of(KemAlg::MlKem768, client_ek_bytes)
}

/// [`encapsulate_to`] for an encapsulation key of `kem`, which must be
/// exactly `kem.ek_len()` bytes: the ciphertext, `kem.ct_len()` bytes, and
/// the shared secret.
pub fn encapsulate_to_of(kem: KemAlg, ek_bytes: &[u8]) -> Result<(Vec<u8>, [u8; 32])> {
    if ek_bytes.len() != kem.ek_len() {
        return Err(anyhow!(
            "{} EK wrong size: expected {} bytes, got {}",
            kem.name(),
            kem.ek_len(),
            ek_bytes.len()
        ));
    }
    // The provider gives the 32 bytes of an ML-KEM shared secret or an
    // error, and wipes its own copy when `ss` is dropped below.
    let (ct, ss) = provider::current()
        .encapsulate(kem.backend(), ek_bytes)
        .map_err(|e| anyhow!("{} encapsulate: {e:#}", kem.name()))?;
    if ct.len() != kem.ct_len() {
        return Err(anyhow!(
            "{} encapsulate returned a {}-byte ciphertext, expected {}",
            kem.name(),
            ct.len(),
            kem.ct_len()
        ));
    }
    #[cfg(test)]
    ml_kem_calls::encapsulation();
    Ok((ct, *ss))
}

/// Hash the handshake transcript. Both sides compute this over the same bytes
/// in the same order; binds the session to identities and randoms.
pub fn transcript_hash(
    client_random: &[u8; 32],
    server_random: &[u8; 32],
    client_kem_ek: &[u8],
    server_falcon_pk: &[u8],
    kem_ciphertext: &[u8],
) -> [u8; 32] {
    provider::current().sha3_256(&[
        b"pqtg-transcript-v2",
        client_random,
        server_random,
        &(client_kem_ek.len() as u32).to_be_bytes(),
        client_kem_ek,
        &(server_falcon_pk.len() as u32).to_be_bytes(),
        server_falcon_pk,
        &(kem_ciphertext.len() as u32).to_be_bytes(),
        kem_ciphertext,
    ])
}

/// Derive the AES-256-GCM session key from the ML-KEM shared secret and the
/// transcript hash. Both sides arrive at the same key iff KEM agreement and
/// transcript agreement both hold.
pub fn derive_session_key(kem_secret: &[u8; 32], transcript: &[u8; 32]) -> [u8; 32] {
    provider::current().sha3_256(&[SESSION_KDF_LABEL, kem_secret, transcript])
}

/// Mix a QKD key with the PQC shared secret. Output is unconditionally 32
/// bytes regardless of QKD key size. If either input is compromised, the
/// other still provides security (hybrid).
pub fn mix_keys(qkd_key: &[u8], pqc_key: &[u8; 32]) -> [u8; 32] {
    provider::current().sha3_256(&[
        KEY_MIXING_LABEL,
        &(qkd_key.len() as u32).to_be_bytes(),
        qkd_key,
        pqc_key,
    ])
}

/// v3 transcript hash (PROTOCOL-V3-QKD-KEYID.md §4).
///
/// Extends the v2 transcript with the negotiated QKD parameters so they sit
/// under the server's Falcon-512 signature: a MITM can neither substitute a
/// `key_ID` it can fetch, nor strip QKD mixing to force a silent downgrade,
/// without breaking the signature. In PqcOnly mode pass `key_mode_byte = 0x00`,
/// empty `qkd_key_id`/`master_sae_id` and `qkd_key_len = 0` — the fields are
/// still hashed (length-prefixed), so mode is always transcript-committed.
#[allow(clippy::too_many_arguments)]
pub fn transcript_hash_v3(
    client_random: &[u8; 32],
    server_random: &[u8; 32],
    client_kem_ek: &[u8],
    server_falcon_pk: &[u8],
    kem_ciphertext: &[u8],
    key_mode_byte: u8,
    qkd_key_id: &[u8],
    master_sae_id: &[u8],
    qkd_key_len: u32,
) -> [u8; 32] {
    crate::kdf::hash(
        &crate::kdf::GATEWAY_V3_TRANSCRIPT,
        &[
            client_random,
            server_random,
            client_kem_ek,
            server_falcon_pk,
            kem_ciphertext,
            &[key_mode_byte],
            qkd_key_id,
            master_sae_id,
            &qkd_key_len.to_be_bytes(),
        ],
    )
}

/// v3 ClientHello digest, signed by the client's Falcon-512 identity key as
/// `ClientHelloV3.hello_sig`. Covers every hello field except the signature
/// itself (including the freshness `timestamp`, backlog B8), variable-length
/// fields length-prefixed, under its own label so it can never collide with a
/// transcript.
///
/// Why it exists: the allow-list only proves a hello NAMES an authorized key.
/// Without a signature, an on-path attacker presents an authorized client's
/// public keys with its own ML-KEM key, the server encapsulates to it, and in
/// the pure post-quantum path the server's session key is the attacker's
/// (Verifpal finding F1, `formal/VERIFICATION-RESULTS-2026-09-12.md`). Signing
/// the hello binds `kem_ek` to the key the server trusts; the authenticated
/// model closes F1 in both hybrid directions
/// (`formal/CLIENTAUTH-RESULTS-2026-09-12.md`).
#[allow(clippy::too_many_arguments)]
pub fn client_hello_digest_v3(
    client_random: &[u8; 32],
    timestamp: u64,
    kem_ek: &[u8],
    falcon_vk: &[u8],
    slh_dsa_vk: &[u8],
    requested_key_size: u64,
    client_sae_id: &[u8],
    qkd_capable: bool,
) -> [u8; 32] {
    crate::kdf::hash(
        &crate::kdf::GATEWAY_V3_CLIENT_HELLO,
        &[
            client_random,
            &timestamp.to_be_bytes(),
            kem_ek,
            falcon_vk,
            slh_dsa_vk,
            &requested_key_size.to_be_bytes(),
            client_sae_id,
            &[u8::from(qkd_capable)],
        ],
    )
}

/// v3 session key: a keyed chain (backlog B3), replacing the former
/// `mix_keys_v3` + `derive_session_key_v3` pair (wire 3.0).
///
/// ```text
/// ck  = SHA3-256(D[gateway/v3/chain])
/// ck  = HMAC-SHA3-256(ck, D[gateway/v3/mix/kem]        ‖ len ‖ kem_ss)
/// ck  = HMAC-SHA3-256(ck, D[gateway/v3/mix/qkd]        ‖ len ‖ qkd_bytes)   (Hybrid only)
/// ck  = HMAC-SHA3-256(ck, D[gateway/v3/mix/transcript] ‖ len ‖ transcript)
/// key = HMAC-SHA3-256(ck, D[gateway/v3/session-key])
/// ```
///
/// Every secret enters through a PRF keyed by the running chain, never a bare
/// hash; the order of inputs is bound; PqcOnly and Hybrid differ by a whole
/// step, so no PqcOnly key equals any Hybrid key. The transcript (which commits
/// the ETSI 014 `key_ID`, negotiated mode, master SAE-ID and QKD key length)
/// is the context that binds the key to exactly one session and one QKD key
/// (docs/audit-vs-eprint-2025-1671.md).
///
/// Note: mixing the QKD key through a PRF is computationally secure, which
/// matches PQTG's quantum-safe-transport claim. It does NOT preserve the
/// information-theoretic security of the QKD key; do not claim ITS for the
/// derived key.
pub fn derive_v3_session_key(
    kem_ss: &[u8; 32],
    qkd_bytes: Option<&[u8]>,
    transcript: &[u8; 32],
) -> [u8; 32] {
    use crate::kdf::{self, Chain};
    let mut ck = Chain::start(&kdf::GATEWAY_V3_CHAIN).mix(&kdf::GATEWAY_V3_MIX_KEM, kem_ss);
    if let Some(q) = qkd_bytes {
        ck = ck.mix(&kdf::GATEWAY_V3_MIX_QKD, q);
    }
    ck.mix(&kdf::GATEWAY_V3_MIX_TRANSCRIPT, transcript)
        .finish(&kdf::GATEWAY_V3_SESSION_KEY)
}

/// `N` random bytes from the provider's random source. It stops the thread
/// when the source fails, as it did when it called the operating system's
/// source itself: a handshake does not go on with a random it could not draw.
pub fn random_bytes<const N: usize>() -> [u8; N] {
    let mut bytes = [0u8; N];
    provider::current()
        .fill_random(&mut bytes)
        .expect("the provider's random source");
    bytes
}

/// Which end of a gateway session this is. Each direction has its own key, so
/// the end decides which key seals and which opens: the client seals with the
/// client-to-server key and opens with the server-to-client key, the server
/// the reverse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
// Verus reads the types of a session's fields, this one among them.
#[cfg_attr(verus_only, verus_verify)]
pub enum Role {
    /// Constructed by clients through the library; the gateway binary is
    /// always the server end, hence the bin-side allow.
    #[allow(dead_code)]
    Client,
    Server,
}

/// The handshake whose session key a [`PqSession`] expands: the v2 schedule
/// (`derive_session_key`, wire `2.1`) or the v3 keyed chain
/// (`derive_v3_session_key`, wire `3.2`). Each has its own pair of direction
/// domains, so the two schedules never yield the same record key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandshakeVersion {
    V2,
    V3,
}

/// The two record keys of a gateway session, one per direction. Zeroized on
/// drop.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct DirectionKeys {
    /// Seals what the client sends; the server opens with it.
    pub c2s: [u8; 32],
    /// Seals what the server sends; the client opens with it.
    pub s2c: [u8; 32],
}

/// Expand a handshake's session key into the two record keys
/// (docs/KEY-SCHEDULE.md §5):
///
/// ```text
/// k_c2s = HMAC-SHA3-256(session_key, D[gateway/vN/key/c2s])
/// k_s2c = HMAC-SHA3-256(session_key, D[gateway/vN/key/s2c])
/// ```
///
/// with N = 3 for wire `3.2` and N = 2 for wire `2.1`. The session key already
/// binds the KEM secret, the transcript and (v3 Hybrid) the QKD key, so no
/// further input is needed; the two outputs are independent PRF values under
/// distinct domains. [`PqSession::new`] calls this; it is public so the
/// published vectors (`tests/vectors/gateway-session.json`) can pin it.
pub fn derive_direction_keys(session_key: &[u8; 32], version: HandshakeVersion) -> DirectionKeys {
    use crate::kdf;
    let (c2s, s2c) = match version {
        HandshakeVersion::V2 => (&kdf::GATEWAY_V2_KEY_C2S, &kdf::GATEWAY_V2_KEY_S2C),
        HandshakeVersion::V3 => (&kdf::GATEWAY_V3_KEY_C2S, &kdf::GATEWAY_V3_KEY_S2C),
    };
    DirectionKeys {
        c2s: kdf::prf(session_key, c2s, &[]),
        s2c: kdf::prf(session_key, s2c, &[]),
    }
}

/// The nonce of the frame at position `counter` in one direction: four zero
/// bytes, then the counter as a big-endian u64. Each direction counts from 0
/// under its own key.
///
/// The eight bytes are written out one by one, and not with
/// `u64::to_be_bytes`, because Verus checks this body and cannot be given a
/// specification of that function of the standard library. A unit test
/// compares the two, and the Kani harness `a_session_nonce_is_injective`
/// reads the eight bytes back as the counter, for every counter.
///
/// Checked by Verus: the bytes are `nonce_of(counter)` (`src/session_spec.rs`),
/// where two different counters are proved to give two different nonces.
#[cfg_attr(verus_only, verus_spec(nonce => ensures nonce@ == nonce_of(counter)))]
pub fn session_nonce(counter: u64) -> [u8; 12] {
    [
        0,
        0,
        0,
        0,
        (counter >> 56) as u8,
        (counter >> 48) as u8,
        (counter >> 40) as u8,
        (counter >> 32) as u8,
        (counter >> 24) as u8,
        (counter >> 16) as u8,
        (counter >> 8) as u8,
        counter as u8,
    ]
}

/// The length field of a signed frame: a length on four bytes, most
/// significant first.
///
/// Written out byte by byte, and not with `u32::to_be_bytes`, for the same
/// reason as [`session_nonce`]. A unit test compares the two.
///
/// Checked by Verus: the bytes are `be32_of(len)` (`src/session_spec.rs`),
/// where two different lengths are proved to give two different fields.
#[cfg_attr(verus_only, verus_spec(field => ensures field@ == be32_of(len)))]
fn length_field(len: u32) -> [u8; 4] {
    [
        (len >> 24) as u8,
        (len >> 16) as u8,
        (len >> 8) as u8,
        len as u8,
    ]
}

/// The length a length field holds: the reverse of [`length_field`], written
/// out and not with `u32::from_be_bytes`, for the same reason. A unit test
/// compares the two.
///
/// Checked by Verus: the four bytes are the field of the length that comes
/// back.
#[cfg_attr(verus_only, verus_spec(len => ensures be32_of(len) == field@))]
fn length_from_field(field: [u8; 4]) -> u32 {
    #[cfg(verus_only)]
    proof! {
        four_bytes_are_one_length(field[0], field[1], field[2], field[3]);
        assert(field@ =~= seq![field[0], field[1], field[2], field[3]]);
    }
    ((field[0] as u32) << 24)
        | ((field[1] as u32) << 16)
        | ((field[2] as u32) << 8)
        | (field[3] as u32)
}

/// In a payload laid out as `len(4) || data || signature`: the length of the
/// data, if the length field claims no more than what follows it. `None` when
/// the payload has no room for the field, or the field claims more than the
/// payload holds.
///
/// The comparison is made on what is left after the field (`payload_len - 4`).
/// It was first written as `payload_len < 4 + declared`, and that sum
/// overflows where a `usize` has 32 bits, for the four largest values of the
/// field: the function then panicked on a frame from the authenticated peer.
/// It could not where a `usize` has 64 bits, which is all the gateway is
/// built for.
///
/// Checked by Verus, for every payload length and every value of the field,
/// and for a `usize` of 32 bits as of 64: no step overflows; a length comes
/// back only when the field and the data fit in the payload, and it is the
/// field's value; `None` comes back only when they do not fit.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures
        match r {
            Some(data_len) => data_len == declared && 4 + data_len <= payload_len,
            None => payload_len < 4 + declared,
        },
))]
fn framed_data_len(payload_len: usize, declared: u32) -> Option<usize> {
    if payload_len < 4 {
        return None;
    }
    let after_the_field = payload_len - 4;
    let declared = declared as usize;
    if after_the_field < declared {
        None
    } else {
        Some(declared)
    }
}

/// An established gateway session (wire `2.1` and `3.2`): AES-256-GCM with
/// one key and one counter per direction, and strict receive sequencing.
///
/// - Each end seals with its own sending key and opens with the peer's
///   ([`Role`], [`derive_direction_keys`]). The two directions therefore never
///   share a (key, nonce) pair, and a frame reflected back to its sender does
///   not authenticate. Until wire 2.1 / 3.2 a single key served both
///   directions with both counters starting at 0, so a client's first request
///   and the server's first response were sealed under the same key and
///   nonce (AES-GCM nonce reuse).
/// - The nonce of the n-th frame in a direction is [`session_nonce`]`(n)`.
///   Neither counter wraps: exhaustion is an error on both sides.
/// - A frame is accepted only if its nonce is exactly the next one expected.
///   TCP delivers in order, so a replayed, reordered or dropped frame is
///   refused before decryption, and the receive counter moves only when a
///   frame authenticates, so a refused frame leaves the session where it was.
#[cfg_attr(verus_only, verus_verify)]
pub struct PqSession {
    /// Seals what this end sends. The provider holds the cipher
    /// (`src/provider.rs`).
    send: AeadKey,
    /// Opens what this end receives.
    recv: AeadKey,
    role: Role,
    pub session_id: [u8; 32],
    /// Counter of the next frame this end seals.
    send_counter: u64,
    /// Counter the next frame this end accepts must carry.
    recv_counter: u64,
    /// Falcon verification key of the remote party, for verifying signed
    /// payloads inside the encrypted channel.
    pub remote_falcon_pk: Vec<u8>,
}

impl std::fmt::Debug for PqSession {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PqSession")
            .field(
                "session_id_fp",
                &format!(
                    "{:02x}{:02x}{:02x}{:02x}",
                    self.session_id[0], self.session_id[1], self.session_id[2], self.session_id[3]
                ),
            )
            .field("role", &self.role)
            .field("send_counter", &self.send_counter)
            .field("recv_counter", &self.recv_counter)
            .field("remote_falcon_pk_len", &self.remote_falcon_pk.len())
            .finish()
    }
}

impl PqSession {
    /// Construct one end of a session from the handshake's session key.
    /// Validates `remote_falcon_pk` length up-front so a malformed vk fails
    /// here rather than at first verify call.
    pub fn new(
        session_key: &[u8; 32],
        version: HandshakeVersion,
        role: Role,
        session_id: [u8; 32],
        remote_falcon_pk: Vec<u8>,
    ) -> Result<Self> {
        if remote_falcon_pk.len() != FALCON_512_VK_LEN {
            return Err(anyhow!(
                "Falcon-512 vk wrong size: expected {} bytes, got {}",
                FALCON_512_VK_LEN,
                remote_falcon_pk.len()
            ));
        }
        let keys = derive_direction_keys(session_key, version);
        Ok(Self::with_keys(&keys, role, session_id, remote_falcon_pk))
    }

    /// One end of a wire `4.0` session, from the two record keys its key
    /// schedule gives (`src/wire4.rs`). It holds no key of the peer: no
    /// message of a `4.0` session carries a signature, so
    /// [`Self::decrypt_and_verify`] refuses every frame of such a session.
    /// `src/session4.rs` wraps it and offers neither signing function.
    // The binary speaks no wire 4.0 yet, hence the allow.
    #[allow(dead_code)]
    pub fn without_peer_key(keys: &DirectionKeys, role: Role, session_id: [u8; 32]) -> Self {
        Self::with_keys(keys, role, session_id, Vec::new())
    }

    /// The one place a session is built: the end decides which key seals
    /// and which opens, and both counters start at 0.
    fn with_keys(
        keys: &DirectionKeys,
        role: Role,
        session_id: [u8; 32],
        remote_falcon_pk: Vec<u8>,
    ) -> Self {
        let (send_key, recv_key) = match role {
            Role::Client => (&keys.c2s, &keys.s2c),
            Role::Server => (&keys.s2c, &keys.c2s),
        };
        let provider = provider::current();
        Self {
            send: provider.aead_key(send_key),
            recv: provider.aead_key(recv_key),
            role,
            session_id,
            send_counter: 0,
            recv_counter: 0,
            remote_falcon_pk,
        }
    }

    /// Which end of the session this is. Library API for clients and tests;
    /// the binary does not read it, hence the bin-side allow.
    #[allow(dead_code)]
    pub fn role(&self) -> Role {
        self.role
    }

    /// Seal one frame in this end's sending direction; returns the ciphertext
    /// and the nonce it used. The counter advances only when a frame is
    /// produced, so the peer sees no gap, and the last counter value is never
    /// used: exhaustion is an error, not a wrap.
    ///
    /// Checked by Verus, for every state and every plaintext, whatever the
    /// cipher answers: the receiving side, both keys, the role and the
    /// peer's key are untouched; a frame comes back only below the last
    /// counter value, with the nonce of the counter, as the cipher's answer
    /// for this plaintext under the sending key and that nonce, and the
    /// counter is then one more; on an error the counter has not moved.
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            final(self).accepted() == old(self).accepted(),
            final(self).send_key() == old(self).send_key(),
            final(self).recv_key() == old(self).recv_key(),
            final(self).spec_role() == old(self).spec_role(),
            final(self).peer_key() == old(self).peer_key(),
            match r {
                Ok((frame, nonce)) => old(self).sealed() < u64::MAX
                    && nonce@ == nonce_of(old(self).sealed())
                    && sealed_by(old(self).send_key(), nonce@, plaintext@, frame@)
                    && final(self).sealed() == old(self).sealed() + 1,
                Err(_) => final(self).sealed() == old(self).sealed(),
            },
    ))]
    pub fn encrypt(&mut self, plaintext: &[u8]) -> Result<(Vec<u8>, [u8; 12])> {
        let nonce_bytes = session_nonce(self.send_counter);
        let next = self
            .send_counter
            .checked_add(1)
            .ok_or_else(|| anyhow!("Send counter exhausted; re-establish the session"))?;
        let ciphertext = self
            .send
            .seal(&nonce_bytes, plaintext)
            .map_err(|_| anyhow!("Encryption failed"))?;
        self.send_counter = next;
        Ok((ciphertext, nonce_bytes))
    }

    /// Open one frame from the peer. Refuses, before decrypting, any nonce
    /// other than the next expected one (replay, reordering, a dropped frame).
    /// A frame this end sealed itself fails authentication here, being under
    /// the other direction's key. The receive counter advances only when the
    /// frame authenticates, and never wraps.
    ///
    /// Checked by Verus, for every state, frame and nonce, whatever the
    /// cipher answers: the sending side, both keys, the role and the peer's
    /// key are untouched; a plaintext comes back only below the last counter
    /// value, only for the nonce of the counter, as the cipher's answer for
    /// this frame under the receiving key and that nonce, and the counter is
    /// then one more; on an error the counter has not moved.
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            final(self).sealed() == old(self).sealed(),
            final(self).send_key() == old(self).send_key(),
            final(self).recv_key() == old(self).recv_key(),
            final(self).spec_role() == old(self).spec_role(),
            final(self).peer_key() == old(self).peer_key(),
            match r {
                Ok(plaintext) => old(self).accepted() < u64::MAX
                    && nonce@ == nonce_of(old(self).accepted())
                    && opened_by(old(self).recv_key(), nonce@, ciphertext@, plaintext@)
                    && final(self).accepted() == old(self).accepted() + 1,
                Err(_) => final(self).accepted() == old(self).accepted(),
            },
    ))]
    pub fn decrypt(&mut self, ciphertext: &[u8], nonce: &[u8; 12]) -> Result<Vec<u8>> {
        if *nonce != session_nonce(self.recv_counter) {
            return Err(anyhow!(
                "Session frame out of sequence: replay or reordering rejected"
            ));
        }
        let next = self
            .recv_counter
            .checked_add(1)
            .ok_or_else(|| anyhow!("Receive counter exhausted; re-establish the session"))?;
        let plaintext = self
            .recv
            .open(nonce, ciphertext)
            .map_err(|_| anyhow!("Decryption failed"))?;
        self.recv_counter = next;
        Ok(plaintext)
    }

    /// Sign with Falcon, then encrypt. Wire format: nonce(12) || E(len(4) || data || sig)
    /// The signature goes through `crate::signing::sign` like every other.
    ///
    /// Data longer than the four-byte length field can say (4 GiB) is
    /// refused before anything is signed. Until 2026-11-14 its length was cut
    /// to four bytes without a word; no caller sends anything near that size.
    ///
    /// Checked by Verus, for every state, data and key, whatever the signing
    /// layer and the cipher answer: the receiving side, both keys, the role
    /// and the peer's key are untouched; a frame comes back only for data
    /// that fits the length field, and it is the nonce of the sending
    /// counter, then the cipher's answer for the length, the data and a
    /// signature the signing layer made for this data with this key, as a
    /// key response at the server end and as a request at the client end;
    /// the counter is then one more; on an error it has not moved. The lines
    /// marked `verus_only` in the body are steps of the proof: a normal build
    /// does not have them.
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            final(self).accepted() == old(self).accepted(),
            final(self).send_key() == old(self).send_key(),
            final(self).recv_key() == old(self).recv_key(),
            final(self).spec_role() == old(self).spec_role(),
            final(self).peer_key() == old(self).peer_key(),
            match r {
                Ok(out) => {
                    &&& data@.len() <= u32::MAX
                    &&& old(self).sealed() < u64::MAX
                    &&& final(self).sealed() == old(self).sealed() + 1
                    &&& sealed_as_signed(
                        old(self).send_key(),
                        old(self).sealed(),
                        *signing_key,
                        site_of(old(self).spec_role()),
                        data@,
                        out@,
                    )
                },
                Err(_) => final(self).sealed() == old(self).sealed(),
            },
    ))]
    pub fn sign_and_encrypt(&mut self, data: &[u8], signing_key: &KeyHandle) -> Result<Vec<u8>> {
        let Ok(data_len) = u32::try_from(data.len()) else {
            return Err(anyhow!("Data too long for a signed frame"));
        };
        let site = match self.role {
            Role::Server => SignSite::GatewayKeyResponse,
            Role::Client => SignSite::GatewayClientRequest,
        };
        let sig = signing::sign(signing_key, data, site)?;
        // The two capacities are hints. They saturate, so that no sum of
        // lengths can overflow, however long the signature claims to be.
        let mut payload =
            Vec::with_capacity(4usize.saturating_add(data.len()).saturating_add(sig.len()));
        payload.extend_from_slice(&length_field(data_len));
        payload.extend_from_slice(data);
        payload.extend_from_slice(&sig);
        let (ciphertext, nonce) = self.encrypt(&payload)?;
        let mut out = Vec::with_capacity(12usize.saturating_add(ciphertext.len()));
        out.extend_from_slice(&nonce);
        out.extend_from_slice(&ciphertext);
        #[cfg(verus_only)]
        proof! {
            assert(payload@ =~= signed_payload(data@, sig@));
            assert(out@ =~= nonce@ + ciphertext@);
        }
        Ok(out)
    }

    /// Open a frame from [`Self::sign_and_encrypt`] and verify the peer's
    /// Falcon signature inside it. Sequencing and direction are enforced by
    /// [`Self::decrypt`]; a bad inner signature is an error the caller must
    /// treat as fatal for the session.
    ///
    /// Checked by Verus, for every state and every frame, whatever the
    /// cipher and the signature check answer: the sending side, both keys,
    /// the role and the peer's key are untouched; data comes back only from
    /// a frame whose first twelve bytes are the nonce of the receiving
    /// counter, which the cipher opened to exactly a length, that data and a
    /// signature, and whose signature the check accepted for that data under
    /// the peer's key; the counter is then one more. A frame that is refused
    /// has moved nothing, or it is a frame the cipher opened at the expected
    /// position (the counter is then one more: the position is used up, and
    /// the caller ends the session).
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            final(self).sealed() == old(self).sealed(),
            final(self).send_key() == old(self).send_key(),
            final(self).recv_key() == old(self).recv_key(),
            final(self).spec_role() == old(self).spec_role(),
            final(self).peer_key() == old(self).peer_key(),
            r is Err ==> final(self).accepted() == old(self).accepted() || {
                &&& final(self).accepted() == old(self).accepted() + 1
                &&& encrypted@.len() >= 12
                &&& encrypted@.subrange(0, 12) == nonce_of(old(self).accepted())
                &&& exists|payload: Seq<u8>| opened_by(
                    old(self).recv_key(),
                    nonce_of(old(self).accepted()),
                    encrypted@.subrange(12, encrypted@.len() as int),
                    payload,
                )
            },
            r is Ok ==> {
                &&& encrypted@.len() >= 12
                &&& encrypted@.subrange(0, 12) == nonce_of(old(self).accepted())
                &&& old(self).accepted() < u64::MAX
                &&& final(self).accepted() == old(self).accepted() + 1
            },
            r matches Ok(data) ==> {
                &&& data@.len() <= u32::MAX
                &&& opened_as_signed(
                    old(self).recv_key(),
                    old(self).accepted(),
                    encrypted@.subrange(12, encrypted@.len() as int),
                    old(self).peer_key(),
                    data@,
                )
            },
    ))]
    pub fn decrypt_and_verify(&mut self, encrypted: &[u8]) -> Result<Vec<u8>> {
        if encrypted.len() < 12 {
            return Err(anyhow!("Invalid encrypted data: too short"));
        }
        let (nonce, ciphertext) = encrypted.split_at(12);
        let mut nonce_arr = [0u8; 12];
        nonce_arr.copy_from_slice(nonce);
        let payload = self.decrypt(ciphertext, &nonce_arr)?;
        #[cfg(verus_only)]
        proof! {
            assert(encrypted@.subrange(0, 12) =~= nonce_arr@);
            assert(encrypted@.subrange(12, encrypted@.len() as int) =~= ciphertext@);
        }
        if payload.len() < 4 {
            return Err(anyhow!("Invalid payload: missing length prefix"));
        }
        let declared = length_from_field([payload[0], payload[1], payload[2], payload[3]]);
        let Some(data_len) = framed_data_len(payload.len(), declared) else {
            return Err(anyhow!("Invalid payload length"));
        };
        // `data_len` is at most what follows the length field, so the split
        // is inside the payload, and no sum of lengths is made here.
        let (data, sig_bytes) = payload[4..].split_at(data_len);
        let ok = PqKeyExchange::verify_falcon(data, sig_bytes, &self.remote_falcon_pk)?;
        if !ok {
            return Err(anyhow!("Signature verification failed"));
        }
        let out = data.to_vec();
        #[cfg(verus_only)]
        proof! {
            assert(out@ =~= data@);
            assert(payload@ =~= signed_payload(data@, sig_bytes@));
            assert(falcon_check_said_yes(old(self).peer_key(), out@, sig_bytes@));
            assert(opened_by(
                old(self).recv_key(),
                nonce_of(old(self).accepted()),
                encrypted@.subrange(12, encrypted@.len() as int),
                signed_payload(out@, sig_bytes@),
            ));
        }
        Ok(out)
    }
}

/// Borrow the handle on the long-lived Falcon signing key. Used by the proxy
/// server to sign the handshake transcript and per-message session payloads.
/// A handle, not the key: the holder can ask for signatures with it, through
/// `signing::sign`, and cannot read it.
impl PqKeyExchange {
    pub fn falcon_signing_key(&self) -> &KeyHandle {
        &self.sig_sk
    }

    /// The handle on the long-lived SLH-DSA signing key. For the key
    /// commands (`src/keycli.rs`), which copy the identity's two keys into
    /// the key store as its legacy pair; what signs with this key goes
    /// through [`Self::sign_hash_based`].
    pub(crate) fn hash_signing_key(&self) -> &KeyHandle {
        &self.hash_sk
    }
}

// ── Persistence (issue #3) ───────────────────────────────────────────────────
//
// Identity file format (v1):
//
//   [MAGIC: 4 bytes "PQTG"]
//   [FORMAT_VERSION: u8 = 1]
//   For each of (Falcon-512, SLH-DSA-Shake128f):
//     [ALGO_TAG: u8]
//     [SK_LEN: u32 big-endian]
//     [SK_BYTES]
//     [VK_LEN: u32 big-endian]
//     [VK_BYTES]
//
// Algo tags are stable identifiers; do NOT renumber. New algorithms append.

const IDENTITY_MAGIC: &[u8; 4] = b"PQTG";
const IDENTITY_FORMAT_VERSION: u8 = 1;
const ALGO_TAG_FALCON_512: u8 = 0x05;
const ALGO_TAG_SLH_DSA_SHAKE128F: u8 = 0x03;

fn algo_tag(alg: SignAlgorithm) -> Result<u8> {
    match alg {
        SignAlgorithm::Falcon512 => Ok(ALGO_TAG_FALCON_512),
        SignAlgorithm::SlhDsaShake128f => Ok(ALGO_TAG_SLH_DSA_SHAKE128F),
        other => Err(anyhow!("Unsupported algorithm in identity file: {other:?}")),
    }
}

fn algo_from_tag(tag: u8) -> Result<SignAlgorithm> {
    match tag {
        ALGO_TAG_FALCON_512 => Ok(SignAlgorithm::Falcon512),
        ALGO_TAG_SLH_DSA_SHAKE128F => Ok(SignAlgorithm::SlhDsaShake128f),
        other => Err(anyhow!(
            "Unknown algorithm tag in identity file: 0x{other:02X}"
        )),
    }
}

fn write_keypair(buf: &mut Vec<u8>, sk: &KeyHandle, vk: &VerificationKey) -> Result<()> {
    if sk.algorithm() != vk.algorithm {
        return Err(anyhow!(
            "Identity persistence: SK and VK algorithms disagree ({:?} vs {:?})",
            sk.algorithm(),
            vk.algorithm
        ));
    }
    buf.push(algo_tag(sk.algorithm())?);
    // The one place the key's bytes come back out of the provider: to be
    // written to the identity file. A provider whose keys live in a module
    // refuses here, and such an identity has no file to write.
    let secret = provider::current().export_signing_key(sk)?;
    let sk_len =
        u32::try_from(secret.len()).map_err(|_| anyhow!("SK too large for u32 length prefix"))?;
    buf.extend_from_slice(&sk_len.to_be_bytes());
    buf.extend_from_slice(&secret);
    let vk_len =
        u32::try_from(vk.bytes.len()).map_err(|_| anyhow!("VK too large for u32 length prefix"))?;
    buf.extend_from_slice(&vk_len.to_be_bytes());
    buf.extend_from_slice(&vk.bytes);
    Ok(())
}

fn read_keypair(
    buf: &[u8],
    cursor: &mut usize,
    expected_alg: SignAlgorithm,
) -> Result<(SigningKey, VerificationKey)> {
    if *cursor >= buf.len() {
        return Err(anyhow!("Identity truncated reading algo tag"));
    }
    let tag = buf[*cursor];
    *cursor += 1;
    let alg = algo_from_tag(tag)?;
    if alg != expected_alg {
        return Err(anyhow!(
            "Identity algorithm mismatch: expected {expected_alg:?}, got {alg:?}"
        ));
    }
    let sk_bytes = read_length_prefixed(buf, cursor)?;
    let vk_bytes = read_length_prefixed(buf, cursor)?;
    Ok((
        SigningKey {
            algorithm: alg,
            bytes: sk_bytes,
        },
        VerificationKey {
            algorithm: alg,
            bytes: vk_bytes,
        },
    ))
}

fn read_length_prefixed(buf: &[u8], cursor: &mut usize) -> Result<Vec<u8>> {
    if *cursor + 4 > buf.len() {
        return Err(anyhow!("Identity truncated reading length prefix"));
    }
    let len = u32::from_be_bytes([
        buf[*cursor],
        buf[*cursor + 1],
        buf[*cursor + 2],
        buf[*cursor + 3],
    ]) as usize;
    *cursor += 4;
    if *cursor + len > buf.len() {
        return Err(anyhow!(
            "Identity truncated reading {} bytes at cursor {}",
            len,
            *cursor
        ));
    }
    let bytes = buf[*cursor..*cursor + len].to_vec();
    *cursor += len;
    Ok(bytes)
}

/// SSH-style identity fingerprint for vk pinning (issue #2).
///
/// Computed as `SHA3-256(falcon_vk ‖ slh_dsa_vk)` — 32 bytes.
/// Stable across restarts iff the persisted identity is stable (issue #3).
/// Clients pin this fingerprint out-of-band (deployment manifest,
/// HSM provisioning, signed announcement, etc.) and reject any handshake
/// where `SHA3-256(server_hello.falcon_vk ‖ server_hello.slh_dsa_vk)`
/// does not match.
pub fn compute_identity_fingerprint(falcon_vk: &[u8], slh_dsa_vk: &[u8]) -> [u8; 32] {
    provider::current().sha3_256(&[
        b"pqtg-identity-fingerprint-v1",
        &(falcon_vk.len() as u32).to_be_bytes(),
        falcon_vk,
        &(slh_dsa_vk.len() as u32).to_be_bytes(),
        slh_dsa_vk,
    ])
}

/// Render a fingerprint as `SHA3-256:<base64-no-pad>` for human display
/// and for `authorized_keys`-style configuration files. Matches the
/// shape SSH uses (`ssh-keygen -lf`).
pub fn format_fingerprint(fp: &[u8; 32]) -> String {
    use base64::engine::general_purpose;
    use base64::Engine as _;
    format!("SHA3-256:{}", general_purpose::STANDARD_NO_PAD.encode(fp))
}

impl PqKeyExchange {
    /// Identity fingerprint for this server. Distribute the result of
    /// `format_fingerprint(&this)` to clients out-of-band; clients that
    /// pin it can detect MITM substitution of the server's vk.
    pub fn identity_fingerprint(&self) -> [u8; 32] {
        compute_identity_fingerprint(self.falcon_pk_bytes(), self.slh_dsa_pk_bytes())
    }

    /// Construct from already-loaded signing keypairs. Used by `load`.
    pub fn from_signing_keys(
        sig_sk: SigningKey,
        sig_vk: VerificationKey,
        hash_sk: SigningKey,
        hash_vk: VerificationKey,
    ) -> Result<Self> {
        if sig_sk.algorithm != SIG_ALG {
            return Err(anyhow!(
                "Falcon SK algorithm {:?} does not match expected {:?}",
                sig_sk.algorithm,
                SIG_ALG
            ));
        }
        if hash_sk.algorithm != HASH_ALG {
            return Err(anyhow!(
                "SLH-DSA SK algorithm {:?} does not match expected {:?}",
                hash_sk.algorithm,
                HASH_ALG
            ));
        }
        if sig_vk.algorithm != SIG_ALG || hash_vk.algorithm != HASH_ALG {
            return Err(anyhow!(
                "Identity verification key algorithms ({:?}, {:?}) do not match expected ({:?}, {:?})",
                sig_vk.algorithm,
                hash_vk.algorithm,
                SIG_ALG,
                HASH_ALG
            ));
        }
        // `paraxiom-pqc` 0.2.0 refuses to sign with a Falcon key whose header
        // or length does not match its label. Check here so that a corrupt or
        // mislabelled identity fails when it is loaded, not at the first
        // handshake.
        if sig_sk.bytes.len() != FALCON_512_SK_LEN || sig_sk.bytes[0] != FALCON_512_SK_HEADER {
            return Err(anyhow!(
                "Identity Falcon-512 secret key is malformed (expected {FALCON_512_SK_LEN} bytes with header 0x{FALCON_512_SK_HEADER:02X})"
            ));
        }
        if sig_vk.bytes.len() != FALCON_512_VK_LEN || sig_vk.bytes[0] != FALCON_512_VK_HEADER {
            return Err(anyhow!(
                "Identity Falcon-512 public key is malformed (expected {FALCON_512_VK_LEN} bytes with header 0x{FALCON_512_VK_HEADER:02X})"
            ));
        }
        // Checked: hand the two keys to the provider. From here on this
        // identity holds handles.
        let provider = provider::current();
        Ok(Self {
            sig_sk: provider.import_signing_key(SIG_ALG, &sig_sk.bytes)?,
            sig_vk,
            hash_sk: provider.import_signing_key(HASH_ALG, &hash_sk.bytes)?,
            hash_vk,
        })
    }

    /// Encode this identity to the v1 binary format.
    pub fn encode(&self) -> Result<Vec<u8>> {
        let mut buf = Vec::new();
        buf.extend_from_slice(IDENTITY_MAGIC);
        buf.push(IDENTITY_FORMAT_VERSION);
        write_keypair(&mut buf, &self.sig_sk, &self.sig_vk)?;
        write_keypair(&mut buf, &self.hash_sk, &self.hash_vk)?;
        Ok(buf)
    }

    /// Decode an identity from the v1 binary format.
    pub fn decode(buf: &[u8]) -> Result<Self> {
        if buf.len() < 5 {
            return Err(anyhow!("Identity too short for header"));
        }
        if &buf[0..4] != IDENTITY_MAGIC {
            return Err(anyhow!(
                "Identity magic mismatch (not a PQTG identity file)"
            ));
        }
        let version = buf[4];
        if version != IDENTITY_FORMAT_VERSION {
            return Err(anyhow!(
                "Unsupported identity format version: {version} (expected {IDENTITY_FORMAT_VERSION})"
            ));
        }
        let mut cursor = 5;
        let (sig_sk, sig_vk) = read_keypair(buf, &mut cursor, SIG_ALG)?;
        let (hash_sk, hash_vk) = read_keypair(buf, &mut cursor, HASH_ALG)?;
        if cursor != buf.len() {
            return Err(anyhow!(
                "Identity has {} trailing bytes",
                buf.len() - cursor
            ));
        }
        Self::from_signing_keys(sig_sk, sig_vk, hash_sk, hash_vk)
    }

    /// Save to disk with 0o600 permissions (POSIX). The whole file is
    /// rewritten atomically (`tmp + rename`) so a crash mid-write cannot
    /// leave a torn identity.
    ///
    /// The temporary file is created by this call, with its final mode, and
    /// is never an existing file. Up to 3.1.0 it was written with
    /// `std::fs::write` and its mode was set afterwards: under the usual
    /// umask it could be opened by any account between the two steps, and
    /// what was opened then stays readable; and a file or a link already at
    /// the temporary name was written through.
    pub fn save<P: AsRef<Path>>(&self, path: P) -> Result<()> {
        use std::io::Write;
        let path = path.as_ref();
        let bytes = zeroize::Zeroizing::new(self.encode()?);
        let tmp_path = match path.file_name() {
            Some(name) => {
                let mut tmp = name.to_os_string();
                tmp.push(".tmp");
                path.with_file_name(tmp)
            }
            None => return Err(anyhow!("Identity path has no file name: {path:?}")),
        };
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        // What is at the temporary name is the rest of an interrupted save,
        // or was put there. Either way it goes, and is not followed:
        // `remove_file` removes a link, not what it points to.
        match std::fs::remove_file(&tmp_path) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(anyhow!(
                    "cannot remove the old temporary file {}: {e}",
                    tmp_path.display()
                ))
            }
        }
        let mut options = std::fs::OpenOptions::new();
        // `create_new`: the open fails if the name exists again by now, and
        // never follows a link.
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let written = options
            .open(&tmp_path)
            .and_then(|mut file| {
                file.write_all(&bytes)?;
                file.sync_all()
            })
            .and_then(|()| std::fs::rename(&tmp_path, path));
        if let Err(e) = written {
            let _ = std::fs::remove_file(&tmp_path);
            return Err(anyhow!(
                "cannot write the identity file {}: {e}",
                path.display()
            ));
        }
        Ok(())
    }

    /// Load from disk if the file exists; otherwise return None so the
    /// caller can decide whether to generate a new identity (first-run
    /// behaviour) or refuse to start (production behaviour).
    pub fn load_if_present<P: AsRef<Path>>(path: P) -> Result<Option<Self>> {
        let path = path.as_ref();
        if !path.exists() {
            return Ok(None);
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(path)?.permissions().mode() & 0o777;
            if mode & 0o077 != 0 {
                return Err(anyhow!(
                    "Identity file {} has insecure permissions {:#o}; expected 0o600",
                    path.display(),
                    mode
                ));
            }
        }
        let bytes = std::fs::read(path)?;
        Ok(Some(Self::decode(&bytes)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The whole point: client and server arrive at the same shared secret.
    #[test]
    fn ml_kem_handshake_produces_matching_shared_secret() {
        let client_kem = EphemeralKemKey::new().unwrap();
        let (ct, server_ss) = encapsulate_to(&client_kem.ek_bytes).unwrap();
        let client_ss = client_kem.decapsulate(&ct).unwrap();
        assert_eq!(client_ss, server_ss, "ML-KEM key agreement must converge");
    }

    /// Different ephemeral keys → different shared secrets, even with same EK on the wire.
    #[test]
    fn distinct_handshakes_yield_distinct_secrets() {
        let client_kem = EphemeralKemKey::new().unwrap();
        let (_ct1, ss1) = encapsulate_to(&client_kem.ek_bytes).unwrap();
        let (_ct2, ss2) = encapsulate_to(&client_kem.ek_bytes).unwrap();
        // Server's randomness in encapsulation differs each call.
        assert_ne!(ss1, ss2);
    }

    /// Full handshake including transcript binding and session key derivation.
    #[test]
    fn full_handshake_session_keys_match() {
        let server = PqKeyExchange::new().unwrap();
        let client_kem = EphemeralKemKey::new().unwrap();

        let client_random = random_bytes::<32>();
        let server_random = random_bytes::<32>();

        // Server side: encapsulate, build transcript, sign it.
        let (ct, server_ss) = encapsulate_to(&client_kem.ek_bytes).unwrap();
        let server_transcript = transcript_hash(
            &client_random,
            &server_random,
            &client_kem.ek_bytes,
            server.falcon_pk_bytes(),
            &ct,
        );
        let server_sig = server.sign_transcript(&server_transcript).unwrap();
        let server_session_key = derive_session_key(&server_ss, &server_transcript);

        // Client side: capture the public EK for the transcript, then
        // decapsulate — which consumes the single-use ephemeral key.
        let client_ek = client_kem.ek_bytes.clone();
        let client_ss = client_kem.decapsulate(&ct).unwrap();
        let client_transcript = transcript_hash(
            &client_random,
            &server_random,
            &client_ek,
            server.falcon_pk_bytes(),
            &ct,
        );
        let sig_ok =
            PqKeyExchange::verify_falcon(&client_transcript, &server_sig, server.falcon_pk_bytes())
                .unwrap();
        let client_session_key = derive_session_key(&client_ss, &client_transcript);

        assert!(sig_ok, "server's transcript signature must verify");
        assert_eq!(
            client_transcript, server_transcript,
            "transcripts must agree"
        );
        assert_eq!(
            client_session_key, server_session_key,
            "session keys must agree"
        );
    }

    /// A tampered transcript breaks the signature check (handshake integrity).
    #[test]
    fn tampered_transcript_fails_verification() {
        let server = PqKeyExchange::new().unwrap();
        let transcript = [0xAAu8; 32];
        let sig = server.sign_transcript(&transcript).unwrap();
        let tampered = [0xBBu8; 32];
        let ok = PqKeyExchange::verify_falcon(&tampered, &sig, server.falcon_pk_bytes()).unwrap();
        assert!(!ok, "Falcon verify must reject mismatched message");
    }

    #[test]
    fn slh_dsa_audit_signature_roundtrip() {
        let server = PqKeyExchange::new().unwrap();
        let log_line = b"2026-05-05T18:00:00Z key_request peer=1.2.3.4 size=32";
        let sig = server.sign_hash_based(log_line).unwrap();
        let ok = PqKeyExchange::verify_slh_dsa(log_line, &sig, server.slh_dsa_pk_bytes()).unwrap();
        assert!(ok);
        let bad = PqKeyExchange::verify_slh_dsa(b"different line", &sig, server.slh_dsa_pk_bytes())
            .unwrap();
        assert!(!bad);
    }

    /// Both ends of one session from the same session key, as a completed
    /// handshake leaves them. The Falcon vks are only length-checked here.
    fn session_pair(version: HandshakeVersion) -> (PqSession, PqSession) {
        let key = random_bytes::<32>();
        let id = random_bytes::<32>();
        let vk = vec![0u8; FALCON_512_VK_LEN];
        let client = PqSession::new(&key, version, Role::Client, id, vk.clone()).unwrap();
        let server = PqSession::new(&key, version, Role::Server, id, vk).unwrap();
        (client, server)
    }

    #[test]
    fn pq_session_encryption_roundtrip() {
        for version in [HandshakeVersion::V2, HandshakeVersion::V3] {
            let (mut client, mut server) = session_pair(version);
            let (ct, nonce) = client.encrypt(b"request").unwrap();
            assert_eq!(server.decrypt(&ct, &nonce).unwrap(), b"request");
            let (ct, nonce) = server.encrypt(b"response").unwrap();
            assert_eq!(client.decrypt(&ct, &nonce).unwrap(), b"response");
        }
    }

    /// The nonce is four zero bytes, then the counter with its most
    /// significant byte first, as `u64::to_be_bytes` gives it: at the edges
    /// of every byte and for every single bit.
    #[test]
    fn the_nonce_is_four_zero_bytes_then_the_counter_big_endian() {
        let mut counters = vec![
            0u64,
            1,
            0xff,
            0x100,
            0xffff_ffff,
            0x1_0000_0000,
            0x0102_0304_0506_0708,
            u64::MAX - 1,
            u64::MAX,
        ];
        for bit in 0..64 {
            counters.push(1u64 << bit);
            counters.push((1u64 << bit) - 1);
            counters.push(!(1u64 << bit));
        }
        for counter in counters {
            let nonce = session_nonce(counter);
            assert_eq!(nonce[..4], [0u8; 4], "counter {counter:#x}");
            assert_eq!(nonce[4..], counter.to_be_bytes(), "counter {counter:#x}");
        }
        assert_eq!(
            session_nonce(0x0102_0304_0506_0708),
            [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8]
        );
    }

    /// The length field of a signed frame is held to what the payload has
    /// after it, at every edge, and its largest values are refused: those are
    /// the ones the first comparison added 4 to.
    #[test]
    fn the_length_field_is_held_to_the_payload() {
        // No room for the field itself.
        for payload_len in 0..4 {
            assert_eq!(framed_data_len(payload_len, 0), None);
        }
        // Room for the field and nothing else: only empty data fits.
        assert_eq!(framed_data_len(4, 0), Some(0));
        assert_eq!(framed_data_len(4, 1), None);
        // An exact fit, one byte short, one byte spare.
        assert_eq!(framed_data_len(104, 100), Some(100));
        assert_eq!(framed_data_len(103, 100), None);
        assert_eq!(framed_data_len(105, 100), Some(100));
        // The largest values of the field.
        for declared in [
            u32::MAX - 4,
            u32::MAX - 3,
            u32::MAX - 2,
            u32::MAX - 1,
            u32::MAX,
        ] {
            assert_eq!(framed_data_len(4, declared), None, "{declared}");
            assert_eq!(framed_data_len(1 << 20, declared), None, "{declared}");
        }
    }

    /// A signed frame whose length field claims more than the frame holds is
    /// refused, up to the largest value of the field, and so is a frame with
    /// no room for the field. The receiver's session goes on: the frame was
    /// authentic, so its counter moved.
    #[test]
    fn a_frame_with_an_inflated_length_field_is_refused() {
        for declared in [5u32, 1 << 16, u32::MAX - 4, u32::MAX - 3, u32::MAX] {
            let (mut client, mut server) = session_pair(HandshakeVersion::V3);
            let mut payload = declared.to_be_bytes().to_vec();
            payload.extend_from_slice(b"data");
            let (ct, nonce) = client.encrypt(&payload).unwrap();
            let frame = [nonce.as_slice(), ct.as_slice()].concat();
            let err = server.decrypt_and_verify(&frame).unwrap_err().to_string();
            assert_eq!(err, "Invalid payload length", "declared {declared}");
        }

        let (mut client, mut server) = session_pair(HandshakeVersion::V3);
        let (ct, nonce) = client.encrypt(b"abc").unwrap();
        let frame = [nonce.as_slice(), ct.as_slice()].concat();
        let err = server.decrypt_and_verify(&frame).unwrap_err().to_string();
        assert_eq!(err, "Invalid payload: missing length prefix");
    }

    /// The length field is the length with its most significant byte first,
    /// as `u32::to_be_bytes` gives it, and it reads back as
    /// `u32::from_be_bytes` reads it: at the edges of every byte and for
    /// every single bit.
    #[test]
    fn the_length_field_is_the_length_big_endian_and_reads_back() {
        let mut lengths = vec![
            0u32,
            1,
            0xff,
            0x100,
            0xffff,
            0x1_0000,
            0x0102_0304,
            u32::MAX - 1,
            u32::MAX,
        ];
        for bit in 0..32 {
            lengths.push(1u32 << bit);
            lengths.push((1u32 << bit) - 1);
            lengths.push(!(1u32 << bit));
        }
        for len in lengths {
            let field = length_field(len);
            assert_eq!(field, len.to_be_bytes(), "length {len:#x}");
            assert_eq!(length_from_field(field), len, "length {len:#x}");
            assert_eq!(
                length_from_field(field),
                u32::from_be_bytes(field),
                "length {len:#x}"
            );
        }
        assert_eq!(length_field(0x0102_0304), [1, 2, 3, 4]);
        assert_eq!(length_from_field([1, 2, 3, 4]), 0x0102_0304);
    }

    /// What `sign_and_encrypt` puts under the cipher: the length of the data
    /// on four bytes as `u32::to_be_bytes` writes it, the data, then a
    /// signature that verifies for the data. Read here with the plain
    /// `decrypt`, so that the layout is held by something other than the
    /// function that reads it back.
    #[test]
    fn a_signed_frame_holds_the_length_the_data_and_the_signature() {
        let id = PqKeyExchange::new().unwrap();
        let (mut client, mut server) = session_pair(HandshakeVersion::V3);
        for data in [&b""[..], &b"k"[..], &[0x5a_u8; 300][..]] {
            let frame = client
                .sign_and_encrypt(data, id.falcon_signing_key())
                .unwrap();
            let (nonce, ct) = frame.split_at(12);
            let payload = server.decrypt(ct, nonce.try_into().unwrap()).unwrap();
            assert_eq!(payload[..4], (data.len() as u32).to_be_bytes());
            assert_eq!(&payload[4..4 + data.len()], data);
            let sig = &payload[4 + data.len()..];
            assert!(PqKeyExchange::verify_falcon(data, sig, id.falcon_pk_bytes()).unwrap());
        }
    }

    /// Data longer than the length field can say is refused before anything
    /// is signed or sealed, and the session has not moved: its next frame
    /// still carries the first nonce. The buffer is asked for zeroed and is
    /// never read or written, so the system does not back it with memory.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn data_too_long_for_the_length_field_is_refused() {
        let id = PqKeyExchange::new().unwrap();
        let (mut client, _server) = session_pair(HandshakeVersion::V3);
        let too_long = vec![0u8; u32::MAX as usize + 1];
        let err = client
            .sign_and_encrypt(&too_long, id.falcon_signing_key())
            .unwrap_err()
            .to_string();
        assert_eq!(err, "Data too long for a signed frame");
        drop(too_long);
        let (_, nonce) = client.encrypt(b"next").unwrap();
        assert_eq!(nonce, session_nonce(0));
    }

    /// Counter-based nonce: encrypting the same plaintext twice must produce
    /// distinct nonces, `session_nonce(0)` then `session_nonce(1)`.
    #[test]
    fn nonce_counter_advances_per_message() {
        let (mut client, _server) = session_pair(HandshakeVersion::V3);
        let plaintext = b"same message";
        let (ct_a, nonce_a) = client.encrypt(plaintext).unwrap();
        let (ct_b, nonce_b) = client.encrypt(plaintext).unwrap();
        assert_eq!(nonce_a, session_nonce(0));
        assert_eq!(nonce_b, session_nonce(1));
        assert_ne!(nonce_a, nonce_b, "nonces must not repeat under same key");
        assert_ne!(ct_a, ct_b);
    }

    /// The defect fixed in wire 2.1 / 3.2. Both ends start at counter 0, so
    /// their first frames carry the same nonce; with one key for both
    /// directions an identical plaintext gave an identical ciphertext (AES-GCM
    /// nonce reuse). Now each end seals under its own direction key, so the
    /// (key, nonce) pairs differ and so do the ciphertexts.
    #[test]
    fn client_and_server_first_frames_never_share_a_key_and_nonce() {
        for version in [HandshakeVersion::V2, HandshakeVersion::V3] {
            let (mut client, mut server) = session_pair(version);
            let same = b"identical first frame from each end";
            let (client_ct, client_nonce) = client.encrypt(same).unwrap();
            let (server_ct, server_nonce) = server.encrypt(same).unwrap();
            assert_eq!(client_nonce, server_nonce, "both directions start at 0");
            assert_ne!(
                client_ct, server_ct,
                "same nonce and plaintext: the ciphertexts differ only because the keys do"
            );
            // And each still opens at the other end.
            assert_eq!(server.decrypt(&client_ct, &client_nonce).unwrap(), same);
            assert_eq!(client.decrypt(&server_ct, &server_nonce).unwrap(), same);
        }
    }

    #[test]
    fn direction_keys_are_distinct_per_direction_and_per_version() {
        let secret = [0x42u8; 32];
        let v2 = derive_direction_keys(&secret, HandshakeVersion::V2);
        let v3 = derive_direction_keys(&secret, HandshakeVersion::V3);
        assert_ne!(v3.c2s, v3.s2c);
        assert_ne!(v2.c2s, v2.s2c);
        assert_ne!(v2.c2s, v3.c2s, "a v2 and a v3 session never share a key");
        assert_ne!(v2.s2c, v3.s2c);
        assert_ne!(v3.c2s, secret, "the session key itself is never an AES key");
        assert_eq!(
            v3.c2s,
            derive_direction_keys(&secret, HandshakeVersion::V3).c2s,
            "deterministic"
        );
    }

    /// Reflection: a frame sent back to the end that sealed it, at the very
    /// counter that end expects next, so only the key separation can refuse
    /// it. And the refusal must not move the receive counter.
    #[test]
    fn a_frame_reflected_to_its_sender_is_rejected() {
        let (mut client, mut server) = session_pair(HandshakeVersion::V3);

        // Server's first frame, fed back to the server (it expects counter 0).
        let (ct, nonce) = server.encrypt(b"response").unwrap();
        let err = server.decrypt(&ct, &nonce).unwrap_err();
        assert!(err.to_string().contains("Decryption failed"), "got: {err}");

        // Client's first frame, fed back to the client.
        let (req, req_nonce) = client.encrypt(b"request").unwrap();
        assert!(client.decrypt(&req, &req_nonce).is_err());

        // Neither refusal moved anything: the genuine frames still open.
        assert_eq!(server.decrypt(&req, &req_nonce).unwrap(), b"request");
        assert_eq!(client.decrypt(&ct, &nonce).unwrap(), b"response");
    }

    #[test]
    fn a_replayed_frame_is_rejected_and_the_stream_survives() {
        let (mut client, mut server) = session_pair(HandshakeVersion::V2);
        let (first, n0) = client.encrypt(b"one").unwrap();
        let (second, n1) = client.encrypt(b"two").unwrap();

        assert_eq!(server.decrypt(&first, &n0).unwrap(), b"one");
        let err = server.decrypt(&first, &n0).unwrap_err();
        assert!(err.to_string().contains("out of sequence"), "got: {err}");
        assert_eq!(
            server.decrypt(&second, &n1).unwrap(),
            b"two",
            "a refused replay must not break the legitimate stream"
        );
    }

    #[test]
    fn an_out_of_order_frame_is_rejected_and_the_stream_survives() {
        let (mut client, mut server) = session_pair(HandshakeVersion::V3);
        let (first, n0) = client.encrypt(b"one").unwrap();
        let (second, n1) = client.encrypt(b"two").unwrap();

        let err = server.decrypt(&second, &n1).unwrap_err();
        assert!(err.to_string().contains("out of sequence"), "got: {err}");
        assert_eq!(server.decrypt(&first, &n0).unwrap(), b"one");
        assert_eq!(server.decrypt(&second, &n1).unwrap(), b"two");
    }

    /// A frame whose nonce names the right counter but under a forged
    /// prefix, or a tampered ciphertext, is refused and moves nothing.
    #[test]
    fn a_forged_nonce_or_tampered_frame_is_rejected() {
        let (mut client, mut server) = session_pair(HandshakeVersion::V3);
        let (ct, nonce) = client.encrypt(b"one").unwrap();

        let mut forged = nonce;
        forged[0] = 0x01;
        assert!(server.decrypt(&ct, &forged).is_err());

        let mut tampered = ct.clone();
        tampered[0] ^= 0x01;
        assert!(server.decrypt(&tampered, &nonce).is_err());

        assert_eq!(server.decrypt(&ct, &nonce).unwrap(), b"one");
    }

    /// Neither direction wraps: the last counter value is never used to seal,
    /// and a receiver at that value refuses rather than wrapping to 0.
    #[test]
    fn both_counters_refuse_to_wrap() {
        let (mut client, mut server) = session_pair(HandshakeVersion::V3);

        client.send_counter = u64::MAX;
        let err = client.encrypt(b"one too many").unwrap_err();
        assert!(err.to_string().contains("exhausted"), "got: {err}");
        assert_eq!(client.send_counter, u64::MAX, "nothing was sealed");

        client.send_counter = u64::MAX - 1;
        let (ct, nonce) = client.encrypt(b"last").unwrap();
        server.recv_counter = u64::MAX - 1;
        assert_eq!(server.decrypt(&ct, &nonce).unwrap(), b"last");
        assert_eq!(server.recv_counter, u64::MAX);
        let err = server
            .decrypt(b"anything", &session_nonce(u64::MAX))
            .unwrap_err();
        assert!(err.to_string().contains("exhausted"), "got: {err}");
    }

    #[test]
    fn sign_and_encrypt_roundtrip_with_real_kex() {
        // Bind two parties through a real KEM-derived session key, then send a
        // signed-encrypted payload from server to client.
        let server = PqKeyExchange::new().unwrap();
        let client_kem = EphemeralKemKey::new().unwrap();
        let client_ek = client_kem.ek_bytes.clone();
        let (ct, server_ss) = encapsulate_to(&client_ek).unwrap();
        let client_ss = client_kem.decapsulate(&ct).unwrap();
        let client_random = random_bytes::<32>();
        let server_random = random_bytes::<32>();
        let transcript = transcript_hash(
            &client_random,
            &server_random,
            &client_ek,
            server.falcon_pk_bytes(),
            &ct,
        );
        let session_key = derive_session_key(&client_ss, &transcript);
        assert_eq!(session_key, derive_session_key(&server_ss, &transcript));

        // Server end: holds the client's Falcon vk to verify requests.
        let client_identity = PqKeyExchange::new().unwrap();
        let session_id = random_bytes::<32>();
        let mut server_session = PqSession::new(
            &session_key,
            HandshakeVersion::V2,
            Role::Server,
            session_id,
            client_identity.falcon_pk_bytes().to_vec(),
        )
        .unwrap();
        // Client end: holds the server's Falcon vk to verify responses.
        let mut client_session = PqSession::new(
            &session_key,
            HandshakeVersion::V2,
            Role::Client,
            session_id,
            server.falcon_pk_bytes().to_vec(),
        )
        .unwrap();

        let request = b"key request";
        let wire = client_session
            .sign_and_encrypt(request, client_identity.falcon_signing_key())
            .unwrap();
        assert_eq!(server_session.decrypt_and_verify(&wire).unwrap(), request);

        let payload = b"key request response";
        let wire = server_session
            .sign_and_encrypt(payload, server.falcon_signing_key())
            .unwrap();
        let recovered = client_session.decrypt_and_verify(&wire).unwrap();
        assert_eq!(recovered, payload);

        // A response signed by anyone but the server is refused even though it
        // is sealed under the right key at the right counter.
        let forged = server_session
            .sign_and_encrypt(b"forged", client_identity.falcon_signing_key())
            .unwrap();
        assert!(client_session.decrypt_and_verify(&forged).is_err());
    }

    /// Each signature made here goes through `crate::signing::sign` under
    /// the site that names it on a fault.
    #[test]
    fn each_signature_here_names_its_site_at_the_chokepoint() {
        use crate::signing::sites;
        let id = PqKeyExchange::new().unwrap();
        let peer = PqKeyExchange::new().unwrap();
        let key = [7u8; 32];
        let mut server = PqSession::new(
            &key,
            HandshakeVersion::V3,
            Role::Server,
            [1u8; 32],
            peer.falcon_pk_bytes().to_vec(),
        )
        .unwrap();
        let mut client = PqSession::new(
            &key,
            HandshakeVersion::V3,
            Role::Client,
            [1u8; 32],
            peer.falcon_pk_bytes().to_vec(),
        )
        .unwrap();
        let (_, s) = sites::during(|| server.sign_and_encrypt(b"r", id.falcon_signing_key()));
        assert_eq!(s, vec![SignSite::GatewayKeyResponse]);
        let (_, s) = sites::during(|| client.sign_and_encrypt(b"q", id.falcon_signing_key()));
        assert_eq!(s, vec![SignSite::GatewayClientRequest]);
        let (_, s) = sites::during(|| id.sign_hash_based(b"checkpoint"));
        assert_eq!(s, vec![SignSite::AuditCheckpoint]);
        let (_, s) = sites::during(|| id.sign_transcript(b"library"));
        assert_eq!(s, vec![SignSite::LibraryCaller]);
    }

    #[test]
    fn key_mixing_is_deterministic_and_changes_inputs() {
        let qkd_key = vec![0x11u8; 32];
        let pqc_key = [0x22u8; 32];
        let mixed = mix_keys(&qkd_key, &pqc_key);
        assert_ne!(&mixed[..], &qkd_key[..]);
        assert_ne!(mixed, pqc_key);
        assert_eq!(mixed, mix_keys(&qkd_key, &pqc_key));
    }

    /// Hybrid security: changing only the QKD half changes the mixed key.
    #[test]
    fn key_mixing_is_sensitive_to_qkd_key() {
        let pqc_key = [0xAAu8; 32];
        let m1 = mix_keys(&[0x01; 32], &pqc_key);
        let m2 = mix_keys(&[0x02; 32], &pqc_key);
        assert_ne!(m1, m2);
    }

    /// And to the PQC half.
    #[test]
    fn key_mixing_is_sensitive_to_pqc_key() {
        let qkd_key = vec![0x33u8; 32];
        let m1 = mix_keys(&qkd_key, &[0xAA; 32]);
        let m2 = mix_keys(&qkd_key, &[0xBB; 32]);
        assert_ne!(m1, m2);
    }

    // ── v3: transcript-bound QKD parameters (PROTOCOL-V3-QKD-KEYID.md §4) ───

    fn v3_transcript_with(key_mode: u8, kid: &str, sae: &str, len: u32) -> [u8; 32] {
        transcript_hash_v3(
            &[0x01; 32],
            &[0x02; 32],
            &[0x03; 8],
            &[0x04; 8],
            &[0x05; 8],
            key_mode,
            kid.as_bytes(),
            sae.as_bytes(),
            len,
        )
    }

    /// The whole point of v3: changing the key_ID changes the transcript —
    /// a substituted key_ID can never verify under the server's signature.
    #[test]
    fn v3_transcript_binds_key_id() {
        let t1 = v3_transcript_with(0x01, "uuid-aaaa", "101", 32);
        let t2 = v3_transcript_with(0x01, "uuid-bbbb", "101", 32);
        assert_ne!(t1, t2, "key_ID must be transcript-bound");
    }

    /// Flipping Hybrid→PqcOnly (downgrade) changes the transcript.
    #[test]
    fn v3_transcript_binds_key_mode() {
        let t1 = v3_transcript_with(0x01, "uuid-aaaa", "101", 32);
        let t2 = v3_transcript_with(0x00, "uuid-aaaa", "101", 32);
        assert_ne!(
            t1, t2,
            "key_mode must be transcript-bound (no silent downgrade)"
        );
    }

    /// Master SAE-ID and key length are likewise bound.
    #[test]
    fn v3_transcript_binds_sae_and_len() {
        let base = v3_transcript_with(0x01, "uuid-aaaa", "101", 32);
        assert_ne!(base, v3_transcript_with(0x01, "uuid-aaaa", "102", 32));
        assert_ne!(base, v3_transcript_with(0x01, "uuid-aaaa", "101", 64));
    }

    /// v2 and v3 transcripts can never collide on equivalent inputs
    /// (label separation).
    #[test]
    fn v3_transcript_domain_separated_from_v2() {
        let v2 = transcript_hash(&[0x01; 32], &[0x02; 32], &[0x03; 8], &[0x04; 8], &[0x05; 8]);
        let v3 = v3_transcript_with(0x00, "", "", 0);
        assert_ne!(v2, v3);
    }

    /// The v3 chain binds every input and the mode: PqcOnly vs Hybrid, the
    /// QKD bytes, the KEM secret and the transcript each change the key.
    #[test]
    fn v3_session_key_binds_each_input_and_the_mode() {
        let ss = [0x22u8; 32];
        let t = [0x33u8; 32];
        let q = vec![0x11u8; 32];
        let pqc_only = derive_v3_session_key(&ss, None, &t);
        let hybrid = derive_v3_session_key(&ss, Some(&q), &t);
        assert_ne!(pqc_only, hybrid, "mode is a whole chain step");
        assert_ne!(hybrid, derive_v3_session_key(&ss, Some(&[0x12u8; 32]), &t));
        assert_ne!(pqc_only, derive_v3_session_key(&[0x23u8; 32], None, &t));
        assert_ne!(pqc_only, derive_v3_session_key(&ss, None, &[0x34u8; 32]));
        assert_eq!(
            hybrid,
            derive_v3_session_key(&ss, Some(&q), &t),
            "deterministic"
        );
    }

    /// v3 (keyed chain) and v2 (flat SHA3 labels) never coincide on equal
    /// inputs, in either mode.
    #[test]
    fn v3_session_key_domain_separated_from_v2() {
        let ss = [0x77u8; 32];
        let t = [0x88u8; 32];
        let q = vec![0x11u8; 32];
        assert_ne!(
            derive_v3_session_key(&ss, None, &t),
            derive_session_key(&ss, &t)
        );
        assert_ne!(
            derive_v3_session_key(&ss, Some(&q), &t),
            derive_session_key(&mix_keys(&q, &ss), &t)
        );
    }

    // ── Identity persistence (issue #3) ─────────────────────────────────────

    /// Encode → decode round-trip preserves all key material and signing/verify
    /// behavior. If signing across the boundary still works, the SK survived.
    #[test]
    fn identity_encode_decode_round_trip() {
        let original = PqKeyExchange::new().unwrap();
        let encoded = original.encode().unwrap();
        let restored = PqKeyExchange::decode(&encoded).unwrap();

        // Public keys match byte-for-byte.
        assert_eq!(original.falcon_pk_bytes(), restored.falcon_pk_bytes());
        assert_eq!(original.slh_dsa_pk_bytes(), restored.slh_dsa_pk_bytes());

        // Signing with the restored SK still verifies under the original VK.
        let msg = b"identity round-trip test";
        let sig = restored.sign_transcript(msg).unwrap();
        let ok = PqKeyExchange::verify_falcon(msg, &sig, original.falcon_pk_bytes()).unwrap();
        assert!(
            ok,
            "restored Falcon SK must still produce signatures verifying under original VK"
        );

        let audit_line = b"audit roundtrip line";
        let audit_sig = restored.sign_hash_based(audit_line).unwrap();
        let audit_ok =
            PqKeyExchange::verify_slh_dsa(audit_line, &audit_sig, original.slh_dsa_pk_bytes())
                .unwrap();
        assert!(
            audit_ok,
            "restored SLH-DSA SK must still produce signatures verifying under original VK"
        );
    }

    #[test]
    fn identity_decode_rejects_bad_magic() {
        let mut bytes = PqKeyExchange::new().unwrap().encode().unwrap();
        bytes[0] = b'X'; // corrupt magic
        let err = PqKeyExchange::decode(&bytes).unwrap_err();
        assert!(err.to_string().contains("magic"));
    }

    #[test]
    fn identity_decode_rejects_unsupported_version() {
        let mut bytes = PqKeyExchange::new().unwrap().encode().unwrap();
        bytes[4] = 99; // unsupported version
        let err = PqKeyExchange::decode(&bytes).unwrap_err();
        assert!(err.to_string().contains("version"));
    }

    #[test]
    fn identity_decode_rejects_truncation() {
        let bytes = PqKeyExchange::new().unwrap().encode().unwrap();
        let err = PqKeyExchange::decode(&bytes[..bytes.len() - 5]).unwrap_err();
        assert!(err.to_string().contains("truncated") || err.to_string().contains("trailing"));
    }

    #[test]
    fn identity_save_load_round_trip() {
        let dir = std::env::temp_dir().join(format!("pqtg-identity-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("proxy.key");

        let original = PqKeyExchange::new().unwrap();
        original.save(&path).unwrap();

        // Permissions enforced (POSIX).
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&path).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600, "identity file must be 0o600, got {mode:#o}");
        }

        let restored = PqKeyExchange::load_if_present(&path).unwrap().unwrap();
        assert_eq!(original.falcon_pk_bytes(), restored.falcon_pk_bytes());
        assert_eq!(original.slh_dsa_pk_bytes(), restored.slh_dsa_pk_bytes());

        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn identity_load_returns_none_for_missing_file() {
        let path = std::env::temp_dir().join("pqtg-does-not-exist-xyz.key");
        let result = PqKeyExchange::load_if_present(&path).unwrap();
        assert!(result.is_none());
    }

    // ── Identity fingerprints (issue #2) ────────────────────────────────────

    /// Same identity → same fingerprint (deterministic).
    #[test]
    fn fingerprint_is_deterministic() {
        let kex = PqKeyExchange::new().unwrap();
        let fp1 = kex.identity_fingerprint();
        let fp2 = kex.identity_fingerprint();
        assert_eq!(fp1, fp2);
    }

    /// Independent identities → different fingerprints (with overwhelming
    /// probability — 2^-256 collision rate).
    #[test]
    fn fingerprint_distinguishes_independent_identities() {
        let alice = PqKeyExchange::new().unwrap();
        let bob = PqKeyExchange::new().unwrap();
        assert_ne!(alice.identity_fingerprint(), bob.identity_fingerprint());
    }

    /// Persistence preserves the fingerprint — that's the whole point of
    /// vk pinning across restarts (issue #2 + #3).
    #[test]
    fn fingerprint_survives_save_load() {
        let dir = std::env::temp_dir().join(format!("pqtg-fp-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("proxy.key");

        let original = PqKeyExchange::new().unwrap();
        let fp_before = original.identity_fingerprint();
        original.save(&path).unwrap();

        let restored = PqKeyExchange::load_if_present(&path).unwrap().unwrap();
        let fp_after = restored.identity_fingerprint();

        assert_eq!(
            fp_before, fp_after,
            "fingerprint MUST survive save/load — this is the pinning anchor"
        );

        std::fs::remove_dir_all(&dir).ok();
    }

    /// Format produces `SHA3-256:<base64>` shape (SSH-style, no padding).
    #[test]
    fn fingerprint_format_shape() {
        let kex = PqKeyExchange::new().unwrap();
        let s = format_fingerprint(&kex.identity_fingerprint());
        assert!(
            s.starts_with("SHA3-256:"),
            "expected SHA3-256: prefix, got {s}"
        );
        assert!(!s.contains('='), "no padding expected, got {s}");
        // 32 bytes → 43 base64 chars (no pad). Plus "SHA3-256:" = 9.
        assert_eq!(s.len(), 9 + 43);
    }

    /// Permuting the (falcon_vk, slh_dsa_vk) order changes the fingerprint
    /// — verifies domain separation between halves.
    #[test]
    fn fingerprint_is_position_sensitive() {
        let a = vec![0xAAu8; 897];
        let b = vec![0xBBu8; 32];
        let fp1 = compute_identity_fingerprint(&a, &b);
        // Same bytes in opposite-length slots should not match (lengths
        // are length-prefixed in the hash input).
        let fp2 = compute_identity_fingerprint(&b, &a);
        assert_ne!(fp1, fp2);
    }

    // ── Input validation (issue #5) ─────────────────────────────────────────

    #[test]
    fn encapsulate_to_rejects_short_ek() {
        let err = encapsulate_to(&[0u8; 100]).unwrap_err();
        assert!(err.to_string().contains("EK wrong size"));
    }

    #[test]
    fn encapsulate_to_rejects_long_ek() {
        let err = encapsulate_to(&[0u8; ML_KEM_768_EK_LEN + 1]).unwrap_err();
        assert!(err.to_string().contains("EK wrong size"));
    }

    #[test]
    fn ephemeral_decapsulate_rejects_wrong_size_ct() {
        let kem = EphemeralKemKey::new().unwrap();
        let err = kem.decapsulate(&[0u8; 100]).unwrap_err();
        assert!(err.to_string().contains("ciphertext wrong size"));
    }

    #[test]
    fn pq_session_rejects_short_falcon_vk() {
        let err = PqSession::new(
            &[0u8; 32],
            HandshakeVersion::V3,
            Role::Server,
            [0u8; 32],
            vec![0u8; 100],
        )
        .unwrap_err();
        assert!(err.to_string().contains("Falcon-512 vk wrong size"));
    }

    #[test]
    fn pq_session_accepts_correct_falcon_vk() {
        let ok = PqSession::new(
            &[0u8; 32],
            HandshakeVersion::V3,
            Role::Client,
            [0u8; 32],
            vec![0u8; FALCON_512_VK_LEN],
        );
        assert!(ok.is_ok());
        assert_eq!(ok.unwrap().role(), Role::Client);
    }

    /// `paraxiom-pqc` 0.2.0 checks that a Falcon key's header and length match
    /// the degree its label names, and refuses to sign or verify otherwise.
    /// The gateway labels every Falcon key `Falcon512`, so the keys it
    /// generates must carry the Falcon-512 headers (public 0x09, secret 0x59).
    #[test]
    fn generated_falcon_keys_carry_the_falcon_512_header() {
        let id = PqKeyExchange::new().unwrap();
        let vk = id.falcon_pk_bytes();
        assert_eq!(vk.len(), FALCON_512_VK_LEN);
        assert_eq!(vk[0], 0x09, "Falcon-512 public key header");
        let secret = provider::current().export_signing_key(&id.sig_sk).unwrap();
        assert_eq!(secret.len(), 1281);
        assert_eq!(secret[0], 0x59, "Falcon-512 secret key header");

        let restored = PqKeyExchange::decode(&id.encode().unwrap()).unwrap();
        assert_eq!(restored.sig_sk.algorithm(), SignAlgorithm::Falcon512);
        let secret = provider::current()
            .export_signing_key(&restored.sig_sk)
            .unwrap();
        assert_eq!(secret[0], 0x59);
    }

    /// A key of another degree, given where the gateway expects Falcon-512,
    /// never verifies. Before `paraxiom-pqc` 0.2.0, a Falcon-1024 key and
    /// signature passed under the Falcon-512 label were accepted.
    #[test]
    fn verify_falcon_refuses_keys_of_another_degree() {
        let msg = b"degree check";
        let id = PqKeyExchange::new().unwrap();
        let sig = id.sign_transcript(msg).unwrap();
        assert!(PqKeyExchange::verify_falcon(msg, &sig, id.falcon_pk_bytes()).unwrap());

        // Right length, Falcon-1024 header byte.
        let mut relabelled = id.falcon_pk_bytes().to_vec();
        relabelled[0] = 0x0A;
        assert!(!matches!(
            PqKeyExchange::verify_falcon(msg, &sig, &relabelled),
            Ok(true)
        ));

        // A real Falcon-1024 key and signature (through the chokepoint, like
        // every signature in this crate).
        let (key_1024, vk_1024) = provider::fake::key_for_any_algorithm(SignAlgorithm::Falcon1024);
        let sig_1024 = signing::sign(&key_1024, msg, SignSite::LibraryCaller).unwrap();
        assert!(!matches!(
            PqKeyExchange::verify_falcon(msg, &sig_1024, &vk_1024),
            Ok(true)
        ));
    }

    /// A stored identity whose Falcon key carries the wrong header is refused
    /// when it is loaded. Layout: magic (4) + version (1) + algo tag (1) +
    /// length (4), then the secret key; its public key follows after another
    /// 4-byte length.
    #[test]
    fn decode_refuses_a_falcon_key_with_the_wrong_header() {
        let encoded = PqKeyExchange::new().unwrap().encode().unwrap();
        let sk_at = 4 + 1 + 1 + 4;
        assert_eq!(encoded[sk_at], 0x59);
        let vk_at = sk_at + 1281 + 4;
        assert_eq!(encoded[vk_at], 0x09);

        let mut bad_sk = encoded.clone();
        bad_sk[sk_at] = 0x5A;
        let err = PqKeyExchange::decode(&bad_sk).unwrap_err();
        assert!(err.to_string().contains("secret key is malformed"), "{err}");

        let mut bad_vk = encoded;
        bad_vk[vk_at] = 0x0A;
        let err = PqKeyExchange::decode(&bad_vk).unwrap_err();
        assert!(err.to_string().contains("public key is malformed"), "{err}");
    }

    /// Keys of the right algorithm but the wrong length are refused too.
    #[test]
    fn from_signing_keys_refuses_a_short_falcon_secret_key() {
        let falcon = paraxiom_pqc::sign::keypair(SIG_ALG).unwrap();
        let slh = paraxiom_pqc::sign::keypair(HASH_ALG).unwrap();
        let short = SigningKey {
            algorithm: SIG_ALG,
            bytes: falcon.sk.bytes[..1280].to_vec(),
        };
        let err =
            PqKeyExchange::from_signing_keys(short, falcon.vk.clone(), slh.sk, slh.vk).unwrap_err();
        assert!(err.to_string().contains("secret key is malformed"), "{err}");
    }
}
