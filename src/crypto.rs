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

use aes_gcm::aead::{Aead, OsRng};
use aes_gcm::{Aes256Gcm, Key, KeyInit, Nonce};
use anyhow::{anyhow, Result};
use paraxiom_pqc::kem::{self, EncapsulationKey, KemAlgorithm, SharedSecret};
use paraxiom_pqc::sign::{self, SignAlgorithm, Signature, SigningKey, VerificationKey};
use rand::RngCore;
use sha3::{Digest, Sha3_256};
use std::path::Path;
use zeroize::{Zeroize, ZeroizeOnDrop};

const KEM_ALG: KemAlgorithm = KemAlgorithm::MlKem768;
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
// Single source of truth used by both runtime length checks and the Lean
// parameter-conformance lemmas in `lean/PQTGProofs/`. If these constants
// disagree between Rust and Lean, the Lean build will not catch it
// automatically — but every length-validating code path here pulls from
// these constants, so changes only need to happen in one Rust spot plus
// the corresponding `def …_size : ℕ := …` in the Lean module.

/// Falcon-512 verification key length. Matches `lean/PQTGProofs/Falcon.lean::pk_size`.
pub const FALCON_512_VK_LEN: usize = 897;

/// Falcon-512 encoded secret key length and the first byte of each encoded
/// key (`0x00 + logn`, `0x50 + logn`, logn = 9), as checked by
/// `paraxiom-pqc` 0.2.0 against the `Falcon512` label.
const FALCON_512_SK_LEN: usize = 1281;
const FALCON_512_VK_HEADER: u8 = 0x09;
const FALCON_512_SK_HEADER: u8 = 0x59;

/// SLH-DSA-Shake128f verification key length. Matches `lean/PQTGProofs/Sphincs.lean::pk_size`.
pub const SLH_DSA_SHAKE128F_VK_LEN: usize = 32;

/// ML-KEM-768 encapsulation key length. Matches `lean/PQTGProofs/MLKem.lean::pk_size`.
pub const ML_KEM_768_EK_LEN: usize = 1184;

/// ML-KEM-768 ciphertext length. Matches `lean/PQTGProofs/MLKem.lean::ct_size`.
/// Used inside `EphemeralKemKey::decapsulate`, which is itself
/// `#[allow(dead_code)]` because the bin doesn't decapsulate.
#[allow(dead_code)]
pub const ML_KEM_768_CT_LEN: usize = 1088;

/// ML-KEM-768 shared secret length (also = SHA3-256 output).
pub const ML_KEM_768_SS_LEN: usize = 32;

/// Minimum size for an encrypted session frame: 12-byte AES-GCM nonce +
/// 4-byte length prefix + 16-byte GCM tag. Anything smaller cannot
/// possibly carry a valid signed-and-encrypted payload.
pub const MIN_SESSION_FRAME_BYTES: usize = 12 + 4 + 16;

/// Long-lived host identity: signing keys plus a fresh KEM keypair for this
/// instance. KEM keypairs are ephemeral per handshake in the wire protocol;
/// the one held here is used for handshakes initiated by this side.
pub struct PqKeyExchange {
    sig_sk: SigningKey,
    pub sig_vk: VerificationKey,
    hash_sk: SigningKey,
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
        let sig = sign::keypair(SIG_ALG).map_err(|e| anyhow!("Falcon keygen: {e:?}"))?;
        let hash = sign::keypair(HASH_ALG).map_err(|e| anyhow!("SLH-DSA keygen: {e:?}"))?;
        Ok(Self {
            sig_sk: sig.sk,
            sig_vk: sig.vk,
            hash_sk: hash.sk,
            hash_vk: hash.vk,
        })
    }

    pub fn falcon_pk_bytes(&self) -> &[u8] {
        &self.sig_vk.bytes
    }

    pub fn slh_dsa_pk_bytes(&self) -> &[u8] {
        &self.hash_vk.bytes
    }

    pub fn sign_transcript(&self, transcript: &[u8]) -> Result<Vec<u8>> {
        let sig =
            sign::sign(&self.sig_sk, transcript).map_err(|e| anyhow!("Falcon sign: {e:?}"))?;
        Ok(sig.bytes)
    }

    /// Sign with the long-lived SLH-DSA key: the audit log's checkpoints
    /// (`src/audit.rs`; issue #9, THREAT-MODEL S4/T9).
    pub fn sign_hash_based(&self, msg: &[u8]) -> Result<Vec<u8>> {
        let sig = sign::sign(&self.hash_sk, msg).map_err(|e| anyhow!("SLH-DSA sign: {e:?}"))?;
        Ok(sig.bytes)
    }

    pub fn verify_falcon(msg: &[u8], sig_bytes: &[u8], vk_bytes: &[u8]) -> Result<bool> {
        let vk = VerificationKey {
            algorithm: SIG_ALG,
            bytes: vk_bytes.to_vec(),
        };
        let sig = Signature {
            algorithm: SIG_ALG,
            bytes: sig_bytes.to_vec(),
        };
        sign::verify(&vk, msg, &sig).map_err(|e| anyhow!("Falcon verify: {e:?}"))
    }

    /// Verify an SLH-DSA signature: audit-log checkpoints
    /// (`audit::verify_log`, `--verify-audit-log`).
    pub fn verify_slh_dsa(msg: &[u8], sig_bytes: &[u8], vk_bytes: &[u8]) -> Result<bool> {
        let vk = VerificationKey {
            algorithm: HASH_ALG,
            bytes: vk_bytes.to_vec(),
        };
        let sig = Signature {
            algorithm: HASH_ALG,
            bytes: sig_bytes.to_vec(),
        };
        sign::verify(&vk, msg, &sig).map_err(|e| anyhow!("SLH-DSA verify: {e:?}"))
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
    pub ek_bytes: Vec<u8>,
    dk: paraxiom_pqc::kem::DecapsulationKey,
}

#[allow(dead_code)]
impl EphemeralKemKey {
    pub fn new() -> Result<Self> {
        let kp = kem::keypair(KEM_ALG).map_err(|e| anyhow!("ML-KEM keygen: {e:?}"))?;
        Ok(Self {
            algorithm: KEM_ALG,
            ek_bytes: kp.ek.bytes,
            dk: kp.dk,
        })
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
        if ciphertext.len() != ML_KEM_768_CT_LEN {
            return Err(anyhow!(
                "ML-KEM-768 ciphertext wrong size: expected {} bytes, got {}",
                ML_KEM_768_CT_LEN,
                ciphertext.len()
            ));
        }
        let ct = paraxiom_pqc::kem::Ciphertext {
            algorithm: KEM_ALG,
            bytes: ciphertext.to_vec(),
        };
        let ss: SharedSecret =
            kem::decapsulate(&self.dk, &ct).map_err(|e| anyhow!("ML-KEM decapsulate: {e:?}"))?;
        if ss.bytes.len() != ML_KEM_768_SS_LEN {
            return Err(anyhow!(
                "ML-KEM shared secret wrong size: {}",
                ss.bytes.len()
            ));
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&ss.bytes);
        Ok(out)
    }
}

/// Server-side: encapsulate against the client's ML-KEM EK, returning the
/// ciphertext (for the wire) and the shared secret.
///
/// Rejects encapsulation keys of the wrong length (must be exactly
/// [`ML_KEM_768_EK_LEN`]). This is defense-in-depth — `paraxiom-pqc`'s
/// `ml_kem` will also reject malformed keys, but we want a clear error
/// at the protocol layer before the cost of attempted encapsulation.
pub fn encapsulate_to(client_ek_bytes: &[u8]) -> Result<(Vec<u8>, [u8; 32])> {
    if client_ek_bytes.len() != ML_KEM_768_EK_LEN {
        return Err(anyhow!(
            "ML-KEM-768 EK wrong size: expected {} bytes, got {}",
            ML_KEM_768_EK_LEN,
            client_ek_bytes.len()
        ));
    }
    let ek = EncapsulationKey {
        algorithm: KEM_ALG,
        bytes: client_ek_bytes.to_vec(),
    };
    let (ct, ss) = kem::encapsulate(&ek).map_err(|e| anyhow!("ML-KEM encapsulate: {e:?}"))?;
    if ss.bytes.len() != ML_KEM_768_SS_LEN {
        return Err(anyhow!(
            "ML-KEM shared secret wrong size: {}",
            ss.bytes.len()
        ));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&ss.bytes);
    Ok((ct.bytes, out))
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
    let mut h = Sha3_256::new();
    h.update(b"pqtg-transcript-v2");
    h.update(client_random);
    h.update(server_random);
    h.update((client_kem_ek.len() as u32).to_be_bytes());
    h.update(client_kem_ek);
    h.update((server_falcon_pk.len() as u32).to_be_bytes());
    h.update(server_falcon_pk);
    h.update((kem_ciphertext.len() as u32).to_be_bytes());
    h.update(kem_ciphertext);
    let digest = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&digest);
    out
}

/// Derive the AES-256-GCM session key from the ML-KEM shared secret and the
/// transcript hash. Both sides arrive at the same key iff KEM agreement and
/// transcript agreement both hold.
pub fn derive_session_key(kem_secret: &[u8; 32], transcript: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(SESSION_KDF_LABEL);
    h.update(kem_secret);
    h.update(transcript);
    let digest = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&digest);
    out
}

/// Mix a QKD key with the PQC shared secret. Output is unconditionally 32
/// bytes regardless of QKD key size. If either input is compromised, the
/// other still provides security (hybrid).
pub fn mix_keys(qkd_key: &[u8], pqc_key: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(KEY_MIXING_LABEL);
    h.update((qkd_key.len() as u32).to_be_bytes());
    h.update(qkd_key);
    h.update(pqc_key);
    let digest = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&digest);
    out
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

pub fn random_bytes<const N: usize>() -> [u8; N] {
    let mut bytes = [0u8; N];
    OsRng.fill_bytes(&mut bytes);
    bytes
}

/// Which end of a gateway session this is. Each direction has its own key, so
/// the end decides which key seals and which opens: the client seals with the
/// client-to-server key and opens with the server-to-client key, the server
/// the reverse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
pub fn session_nonce(counter: u64) -> [u8; 12] {
    let mut nonce = [0u8; 12];
    nonce[4..].copy_from_slice(&counter.to_be_bytes());
    nonce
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
pub struct PqSession {
    /// Seals what this end sends.
    send: Aes256Gcm,
    /// Opens what this end receives.
    recv: Aes256Gcm,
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
        let (send_key, recv_key) = match role {
            Role::Client => (&keys.c2s, &keys.s2c),
            Role::Server => (&keys.s2c, &keys.c2s),
        };
        Ok(Self {
            send: Aes256Gcm::new(Key::<Aes256Gcm>::from_slice(send_key)),
            recv: Aes256Gcm::new(Key::<Aes256Gcm>::from_slice(recv_key)),
            role,
            session_id,
            send_counter: 0,
            recv_counter: 0,
            remote_falcon_pk,
        })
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
    pub fn encrypt(&mut self, plaintext: &[u8]) -> Result<(Vec<u8>, [u8; 12])> {
        let nonce_bytes = session_nonce(self.send_counter);
        let next = self
            .send_counter
            .checked_add(1)
            .ok_or_else(|| anyhow!("Send counter exhausted; re-establish the session"))?;
        let ciphertext = self
            .send
            .encrypt(Nonce::from_slice(&nonce_bytes), plaintext)
            .map_err(|_| anyhow!("Encryption failed"))?;
        self.send_counter = next;
        Ok((ciphertext, nonce_bytes))
    }

    /// Open one frame from the peer. Refuses, before decrypting, any nonce
    /// other than the next expected one (replay, reordering, a dropped frame).
    /// A frame this end sealed itself fails authentication here, being under
    /// the other direction's key. The receive counter advances only when the
    /// frame authenticates, and never wraps.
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
            .decrypt(Nonce::from_slice(nonce), ciphertext)
            .map_err(|_| anyhow!("Decryption failed"))?;
        self.recv_counter = next;
        Ok(plaintext)
    }

    /// Sign with Falcon, then encrypt. Wire format: nonce(12) || E(len(4) || data || sig)
    pub fn sign_and_encrypt(&mut self, data: &[u8], signing_key: &SigningKey) -> Result<Vec<u8>> {
        let sig = sign::sign(signing_key, data).map_err(|e| anyhow!("Sign: {e:?}"))?;
        let mut payload = Vec::with_capacity(4 + data.len() + sig.bytes.len());
        payload.extend_from_slice(&(data.len() as u32).to_be_bytes());
        payload.extend_from_slice(data);
        payload.extend_from_slice(&sig.bytes);
        let (ciphertext, nonce) = self.encrypt(&payload)?;
        let mut out = Vec::with_capacity(12 + ciphertext.len());
        out.extend_from_slice(&nonce);
        out.extend_from_slice(&ciphertext);
        Ok(out)
    }

    /// Open a frame from [`Self::sign_and_encrypt`] and verify the peer's
    /// Falcon signature inside it. Sequencing and direction are enforced by
    /// [`Self::decrypt`]; a bad inner signature is an error the caller must
    /// treat as fatal for the session.
    pub fn decrypt_and_verify(&mut self, encrypted: &[u8]) -> Result<Vec<u8>> {
        if encrypted.len() < 12 {
            return Err(anyhow!("Invalid encrypted data: too short"));
        }
        let (nonce, ciphertext) = encrypted.split_at(12);
        let mut nonce_arr = [0u8; 12];
        nonce_arr.copy_from_slice(nonce);
        let payload = self.decrypt(ciphertext, &nonce_arr)?;
        if payload.len() < 4 {
            return Err(anyhow!("Invalid payload: missing length prefix"));
        }
        let data_len =
            u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]) as usize;
        if payload.len() < 4 + data_len {
            return Err(anyhow!("Invalid payload length"));
        }
        let data = &payload[4..4 + data_len];
        let sig_bytes = &payload[4 + data_len..];
        let ok = PqKeyExchange::verify_falcon(data, sig_bytes, &self.remote_falcon_pk)?;
        if !ok {
            return Err(anyhow!("Signature verification failed"));
        }
        Ok(data.to_vec())
    }
}

/// Borrow the long-lived Falcon signing key. Used by the proxy server to
/// sign the handshake transcript and per-message session payloads.
impl PqKeyExchange {
    pub fn falcon_signing_key(&self) -> &SigningKey {
        &self.sig_sk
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

fn write_keypair(buf: &mut Vec<u8>, sk: &SigningKey, vk: &VerificationKey) -> Result<()> {
    if sk.algorithm != vk.algorithm {
        return Err(anyhow!(
            "Identity persistence: SK and VK algorithms disagree ({:?} vs {:?})",
            sk.algorithm,
            vk.algorithm
        ));
    }
    buf.push(algo_tag(sk.algorithm)?);
    let sk_len =
        u32::try_from(sk.bytes.len()).map_err(|_| anyhow!("SK too large for u32 length prefix"))?;
    buf.extend_from_slice(&sk_len.to_be_bytes());
    buf.extend_from_slice(&sk.bytes);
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
    let mut h = Sha3_256::new();
    h.update(b"pqtg-identity-fingerprint-v1");
    h.update((falcon_vk.len() as u32).to_be_bytes());
    h.update(falcon_vk);
    h.update((slh_dsa_vk.len() as u32).to_be_bytes());
    h.update(slh_dsa_vk);
    let digest = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&digest);
    out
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
        Ok(Self {
            sig_sk,
            sig_vk,
            hash_sk,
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
        assert_eq!(id.sig_sk.bytes.len(), 1281);
        assert_eq!(id.sig_sk.bytes[0], 0x59, "Falcon-512 secret key header");

        let restored = PqKeyExchange::decode(&id.encode().unwrap()).unwrap();
        assert_eq!(restored.sig_sk.algorithm, SignAlgorithm::Falcon512);
        assert_eq!(restored.sig_sk.bytes[0], 0x59);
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

        // A real Falcon-1024 key and signature.
        let kp = sign::keypair(SignAlgorithm::Falcon1024).unwrap();
        let sig_1024 = sign::sign(&kp.sk, msg).unwrap();
        assert!(!matches!(
            PqKeyExchange::verify_falcon(msg, &sig_1024.bytes, &kp.vk.bytes),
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
        let falcon = sign::keypair(SIG_ALG).unwrap();
        let slh = sign::keypair(HASH_ALG).unwrap();
        let short = SigningKey {
            algorithm: SIG_ALG,
            bytes: falcon.sk.bytes[..1280].to_vec(),
        };
        let err =
            PqKeyExchange::from_signing_keys(short, falcon.vk.clone(), slh.sk, slh.vk).unwrap_err();
        assert!(err.to_string().contains("secret key is malformed"), "{err}");
    }
}
