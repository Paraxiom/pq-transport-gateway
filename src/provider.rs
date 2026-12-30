//! The cryptographic provider: the code that holds PQTG's signing keys and
//! makes and checks its signatures, that does its key encapsulation, its
//! hashing, its keyed hashing and its record encryption, and that draws its
//! random bytes.
//!
//! There is one per process. It is chosen before anything is signed and is
//! never swapped ([`install`], [`current`]). Today there is one to choose:
//! [`ParaxiomPqc`], which wraps the `paraxiom-pqc` crate and keeps its keys
//! in memory, read from files. A provider backed by a hardware module comes
//! later, and the point of this layer is that nothing above it changes then.
//!
//! What goes through it now:
//!
//! - signatures: generating a signing key, taking one from the identity file
//!   and giving it back for that file, signing, and verifying;
//! - key encapsulation (ML-KEM): generating a key pair, encapsulating to an
//!   encapsulation key, and decapsulating;
//! - hashing (SHA3-256) and keyed hashing (HMAC-SHA3-256). Every transcript,
//!   fingerprint, domain constant and key derivation of PQTG is built from
//!   these two (`src/kdf.rs`, `src/crypto.rs`): the layouts stay above, the
//!   two functions are here;
//! - record encryption (AES-256-GCM): the provider takes a record key and
//!   gives an [`AeadKey`], which seals and opens. The gateway's sessions and
//!   the relay's directions each hold theirs; nonces, counters and the
//!   order of frames stay above;
//! - random bytes: the handshake randoms, the audit log's identifier and
//!   the keys of a physical pad. (What a signer or a key encapsulation
//!   draws for itself was inside the provider already.)
//!
//! That is all the cryptography PQTG does. In `src/`, this file alone names
//! the crates that do it, and `tests/provider_sources.rs` reads the sources
//! for that.
//!
//! Two rules.
//!
//! - **No raw signing key and no raw decapsulation key above this module.**
//!   Code outside holds a [`KeyHandle`] or a [`KemKeyHandle`]. It can ask the
//!   handle which algorithm it is for and pass it back to the provider, and
//!   nothing else. With [`ParaxiomPqc`] the handle carries the key. With a
//!   module it will carry a name, and the key will never leave the module.
//!   A record key is different: the code above derives it and hands it in,
//!   so it has seen it. What it gets back, an [`AeadKey`], does not give the
//!   key out again.
//! - **Nobody calls a signer but `signing::sign`.**
//!   [`CryptoProvider::raw_sign`] is the one place in `src/` that names a
//!   signer of `paraxiom-pqc`, and `crate::signing` is its one caller. So a
//!   signature made by any provider goes through the stop on a signing fault
//!   (`src/signing.rs`). `tests/fault_stop_sources.rs` reads the sources for
//!   both halves of this rule.

use aes_gcm::aead::Aead;
use aes_gcm::{Aes256Gcm, Key, KeyInit, Nonce};
use anyhow::{anyhow, Result};
use hmac::{Hmac, Mac};
use paraxiom_pqc::kem::{self, Ciphertext, DecapsulationKey, EncapsulationKey, KemAlgorithm};
use paraxiom_pqc::sign::{self, SignAlgorithm, Signature, SigningKey, VerificationKey};
use paraxiom_pqc::PqcError;
use rand::rngs::OsRng;
use rand::RngCore;
use sha3::{Digest, Sha3_256};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::OnceLock;
use zeroize::Zeroizing;

/// What a provider says about itself, for the log and for an operator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderInfo {
    /// The implementation behind it.
    pub name: &'static str,
    /// Its version.
    pub version: &'static str,
    /// A validation reference, such as a certificate number, when it has
    /// one. `None` says that it has none: it is not a statement that the
    /// implementation is wrong, and not one that it is right.
    pub validation: Option<&'static str>,
}

/// A signing key, as the code above the provider sees it: which algorithm it
/// is for, and nothing of the key.
pub struct KeyHandle {
    algorithm: SignAlgorithm,
    held: Held,
    /// Whether this key has made a trial signature that verified under its
    /// public key (`keystore::load`). Only read for the algorithms the
    /// startup check leaves out
    /// ([`CryptoProvider::signature_algorithms_tried_with_the_key`]).
    tried: AtomicBool,
}

/// Where the key behind a handle is.
enum Held {
    /// In this process's memory, wiped when the handle is dropped
    /// (`paraxiom-pqc` wipes its secret types on drop).
    InMemory(SigningKey),
}

impl KeyHandle {
    /// The signature algorithm this key is for.
    pub fn algorithm(&self) -> SignAlgorithm {
        self.algorithm
    }

    /// This key has signed a trial message, and the signature verified under
    /// its public key. `keystore::load` says so, and nothing else does.
    pub(crate) fn mark_tried(&self) {
        self.tried.store(true, Ordering::SeqCst);
    }

    /// Whether [`Self::mark_tried`] was called for this key.
    pub(crate) fn is_tried(&self) -> bool {
        self.tried.load(Ordering::SeqCst)
    }
}

impl std::fmt::Debug for KeyHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KeyHandle")
            .field("algorithm", &self.algorithm)
            .field("key", &"<held by the provider>")
            .finish()
    }
}

/// A decapsulation key, as the code above the provider sees it: which
/// algorithm it is for, and nothing of the key.
pub struct KemKeyHandle {
    algorithm: KemAlgorithm,
    held: HeldKem,
}

/// Where the decapsulation key behind a handle is.
enum HeldKem {
    /// In this process's memory, wiped when the handle is dropped
    /// (`paraxiom-pqc` wipes its secret types on drop).
    InMemory(DecapsulationKey),
}

impl KemKeyHandle {
    /// The key encapsulation algorithm this key is for.
    pub fn algorithm(&self) -> KemAlgorithm {
        self.algorithm
    }
}

impl std::fmt::Debug for KemKeyHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KemKeyHandle")
            .field("algorithm", &self.algorithm)
            .field("key", &"<held by the provider>")
            .finish()
    }
}

/// Dropping a [`KemKeyHandle`] wipes the key it holds in memory. The wipe is
/// the library's: the line below does not compile unless the key type the
/// handle holds wipes itself on drop, and that is what lets the handle say so
/// of itself.
const _: fn() = || {
    fn wiped_on_drop<T: zeroize::ZeroizeOnDrop>() {}
    wiped_on_drop::<DecapsulationKey>();
};
impl zeroize::ZeroizeOnDrop for KemKeyHandle {}

/// The shared secret of one key encapsulation: 32 bytes for every ML-KEM
/// parameter set (FIPS 203), wiped when dropped.
pub type SharedSecret = Zeroizing<[u8; 32]>;

/// A record key, as the code above the provider sees it once the provider
/// has taken it: it seals and opens, and does not give the key out.
pub struct AeadKey {
    held: HeldAead,
}

/// Where the cipher behind an [`AeadKey`] is.
enum HeldAead {
    /// AES-256-GCM with its expanded key, in this process's memory.
    InMemory(Aes256Gcm),
}

/// The record cipher refused. From [`AeadKey::open`] it has one meaning:
/// the frame does not authenticate under this key and this nonce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AeadError;

impl AeadKey {
    /// Seal `plaintext` under `nonce`. Returns the ciphertext with its
    /// 16-byte tag after it. The caller never uses a nonce twice with one
    /// key: the provider does not count them.
    pub fn seal(
        &self,
        nonce: &[u8; 12],
        plaintext: &[u8],
    ) -> std::result::Result<Vec<u8>, AeadError> {
        match &self.held {
            HeldAead::InMemory(cipher) => cipher
                .encrypt(Nonce::from_slice(nonce), plaintext)
                .map_err(|_| AeadError),
        }
    }

    /// Open `ciphertext`, a ciphertext with its tag after it, under `nonce`.
    /// Returns the plaintext, or an error and nothing of the plaintext when
    /// the frame does not authenticate.
    pub fn open(
        &self,
        nonce: &[u8; 12],
        ciphertext: &[u8],
    ) -> std::result::Result<Vec<u8>, AeadError> {
        match &self.held {
            HeldAead::InMemory(cipher) => cipher
                .decrypt(Nonce::from_slice(nonce), ciphertext)
                .map_err(|_| AeadError),
        }
    }
}

impl std::fmt::Debug for AeadKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AeadKey")
            .field("key", &"<held by the provider>")
            .finish()
    }
}

/// Everything PQTG asks of the code that holds its keys and does its
/// cryptography.
pub trait CryptoProvider: Send + Sync {
    /// Name, version and validation reference.
    fn info(&self) -> ProviderInfo;

    /// The signature algorithms it generates keys for, signs with and
    /// verifies.
    fn signature_algorithms(&self) -> &'static [SignAlgorithm];

    /// Of [`Self::signature_algorithms`], those the check at startup does
    /// not sign with, because one signature takes seconds. A key of one of
    /// them signs nothing until its own trial signature has verified
    /// (`keystore::load`, `signing::sign`). None unless a provider says so.
    fn signature_algorithms_tried_with_the_key(&self) -> &'static [SignAlgorithm] {
        &[]
    }

    /// Make a new signing key. Returns the handle and the verification key.
    fn generate_signing_key(&self, algorithm: SignAlgorithm) -> Result<(KeyHandle, Vec<u8>)>;

    /// Take a signing key read from the identity file. A provider whose keys
    /// live in a module refuses: its keys are made inside it.
    fn import_signing_key(&self, algorithm: SignAlgorithm, secret: &[u8]) -> Result<KeyHandle>;

    /// The bytes of a signing key, to write the identity file. A provider
    /// whose keys live in a module refuses.
    fn export_signing_key(&self, key: &KeyHandle) -> Result<Zeroizing<Vec<u8>>>;

    /// Make one signature. `crate::signing` calls this, under its stop on a
    /// signing fault, and nothing else may. A fault the signer detects is
    /// reported as `PqcError::Sign("FaultDetected")`, which is how
    /// `signing::is_fault` knows one.
    fn raw_sign(&self, key: &KeyHandle, msg: &[u8]) -> std::result::Result<Signature, PqcError>;

    /// Does `signature` verify for `msg` under `verification_key`? For an
    /// algorithm that is not among [`Self::signature_algorithms`] the answer
    /// is an error, not `false`: a provider verifies what it offers and
    /// nothing else.
    fn verify(
        &self,
        algorithm: SignAlgorithm,
        verification_key: &[u8],
        msg: &[u8],
        signature: &[u8],
    ) -> Result<bool>;

    /// Verify an HSS signature (LMS: RFC 8554, RFC 9858, NIST SP 800-208)
    /// under an HSS public key. `false` for anything that is not a valid
    /// signature of `msg` under that key, malformed input included.
    ///
    /// Verification only, and on purpose: such a signature uses up a
    /// one-time key, and the key that makes it, with its count, belongs in a
    /// module that never exports it. No provider of this gateway makes one.
    /// What is verified this way is an order signed by the root key
    /// (`src/suite_order.rs`).
    fn verify_hss(&self, public_key: &[u8], msg: &[u8], signature: &[u8]) -> bool;

    /// The key encapsulation algorithms it generates keys for, encapsulates
    /// to and decapsulates with.
    fn kem_algorithms(&self) -> &'static [KemAlgorithm];

    /// Make a new key pair for key encapsulation. Returns the handle on the
    /// decapsulation key, and the encapsulation key.
    fn generate_kem_key(&self, algorithm: KemAlgorithm) -> Result<(KemKeyHandle, Vec<u8>)>;

    /// Take a decapsulation key from its 64-byte seed (`d || z`, FIPS 203).
    /// PQTG keeps no decapsulation key, so nothing in it calls this. It is
    /// here for the conformance test, which hands the provider the key pairs
    /// of NIST's test files (`tests/provider_acvp.rs`); hence the allow, for
    /// the binary. A provider whose keys live in a module refuses.
    #[allow(dead_code)]
    fn import_kem_key(&self, algorithm: KemAlgorithm, seed: &[u8]) -> Result<KemKeyHandle>;

    /// Encapsulate to `encapsulation_key`. Returns the ciphertext and the
    /// shared secret.
    fn encapsulate(
        &self,
        algorithm: KemAlgorithm,
        encapsulation_key: &[u8],
    ) -> Result<(Vec<u8>, SharedSecret)>;

    /// Decapsulate `ciphertext` under `key`. Returns the shared secret.
    fn decapsulate(&self, key: &KemKeyHandle, ciphertext: &[u8]) -> Result<SharedSecret>;

    /// SHA3-256 of `parts`, taken in order as one message: the digest of
    /// their concatenation, wherever the cuts between them fall.
    ///
    /// It returns a digest and not a `Result`: nothing above could go on
    /// without one. A provider that cannot hash has to stop the process.
    fn sha3_256(&self, parts: &[&[u8]]) -> [u8; 32];

    /// HMAC-SHA3-256 under `key`, of `parts` taken in order as one message.
    /// Like [`Self::sha3_256`], it returns its value or stops the process.
    fn hmac_sha3_256(&self, key: &[u8], parts: &[&[u8]]) -> [u8; 32];

    /// Take a record key for AES-256-GCM. What comes back seals and opens
    /// ([`AeadKey::seal`], [`AeadKey::open`]). Like the two functions above,
    /// it returns its value or stops the process.
    fn aead_key(&self, key: &[u8; 32]) -> AeadKey;

    /// Fill `out` with random bytes from the provider's random source. On
    /// an error nothing of `out` may be used.
    fn fill_random(&self, out: &mut [u8]) -> Result<()>;
}

/// The provider PQTG runs on today: the `paraxiom-pqc` crate, with keys in
/// memory. It has no validation reference.
pub struct ParaxiomPqc;

/// The version of `paraxiom-pqc` this is built against. A test compares it
/// with `Cargo.lock`, so it cannot fall behind unseen.
pub const PARAXIOM_PQC_VERSION: &str = "0.3.5";

/// The signature algorithms PQTG uses or is about to: Falcon-512 for today's
/// handshakes, SLH-DSA-SHAKE-128f for the audit log of today, ML-DSA-87 and
/// ML-DSA-65 for the next wire version (`src/suite.rs`: 87 is its default
/// since 15 November 2026, 65 its lighter option), and SLH-DSA-SHAKE-256s
/// for the audit key and the organization's key of the key store
/// (`src/keystore.rs`). The three SLH-DSA sizes are also the signatures of
/// the hash profile of wire 4.0; SLH-DSA-SHAKE-256f is there for that
/// profile alone (`paraxiom-pqc` has it since 0.3.0).
const OFFERED: &[SignAlgorithm] = &[
    SignAlgorithm::Falcon512,
    SignAlgorithm::SlhDsaShake128f,
    SignAlgorithm::MlDsa65,
    SignAlgorithm::MlDsa87,
    SignAlgorithm::SlhDsaShake256s,
    SignAlgorithm::SlhDsaShake256f,
];

/// Offered, and left out of the check at startup: one SLH-DSA-SHAKE-256s
/// signature takes seconds (about 1.2 s on an Apple M1 with optimized code,
/// and more on the boards, whose processor already takes 1.3 s for the faster
/// SLH-DSA-SHAKE-256f). SLH-DSA-SHAKE-256f is left out for that second on a
/// board: a gateway with no key of it should not pay for it at every start.
/// A key of either is tried when the key store loads it, and signs nothing
/// before that (`signing::sign`).
const TRIED_WITH_THE_KEY: &[SignAlgorithm] = &[
    SignAlgorithm::SlhDsaShake256s,
    SignAlgorithm::SlhDsaShake256f,
];

/// The key encapsulation algorithms PQTG uses or is about to: ML-KEM-768, in
/// the gateway's handshakes and in the relay's handshake and ratchet of
/// today, and ML-KEM-1024, which goes with ML-DSA-87 in the default suite of
/// wire 4.0 (`src/suite.rs`, `src/wire4.rs`).
const KEM_OFFERED: &[KemAlgorithm] = &[KemAlgorithm::MlKem768, KemAlgorithm::MlKem1024];

impl ParaxiomPqc {
    fn offered(&self, algorithm: SignAlgorithm) -> Result<()> {
        if OFFERED.contains(&algorithm) {
            Ok(())
        } else {
            Err(anyhow!(
                "the paraxiom-pqc provider does not offer {algorithm:?} (it offers {OFFERED:?})"
            ))
        }
    }

    fn kem_offered(&self, algorithm: KemAlgorithm) -> Result<()> {
        if KEM_OFFERED.contains(&algorithm) {
            Ok(())
        } else {
            Err(anyhow!(
                "the paraxiom-pqc provider does not offer {algorithm:?} for key encapsulation \
                 (it offers {KEM_OFFERED:?})"
            ))
        }
    }
}

/// The library's shared secret, as the 32 bytes every ML-KEM parameter set
/// gives. Any other length is an error, not a shorter or a padded secret.
fn shared_secret(algorithm: KemAlgorithm, bytes: &[u8]) -> Result<SharedSecret> {
    let mut out = Zeroizing::new([0u8; 32]);
    if bytes.len() != out.len() {
        return Err(anyhow!(
            "{algorithm:?} shared secret wrong size: {}",
            bytes.len()
        ));
    }
    out.copy_from_slice(bytes);
    Ok(out)
}

impl CryptoProvider for ParaxiomPqc {
    fn info(&self) -> ProviderInfo {
        ProviderInfo {
            name: "paraxiom-pqc",
            version: PARAXIOM_PQC_VERSION,
            validation: None,
        }
    }

    fn signature_algorithms(&self) -> &'static [SignAlgorithm] {
        OFFERED
    }

    fn signature_algorithms_tried_with_the_key(&self) -> &'static [SignAlgorithm] {
        TRIED_WITH_THE_KEY
    }

    fn generate_signing_key(&self, algorithm: SignAlgorithm) -> Result<(KeyHandle, Vec<u8>)> {
        self.offered(algorithm)?;
        let pair = sign::keypair(algorithm).map_err(|e| anyhow!("{algorithm:?} keygen: {e:?}"))?;
        Ok((
            KeyHandle {
                algorithm,
                held: Held::InMemory(pair.sk),
                tried: AtomicBool::new(false),
            },
            pair.vk.bytes,
        ))
    }

    fn import_signing_key(&self, algorithm: SignAlgorithm, secret: &[u8]) -> Result<KeyHandle> {
        self.offered(algorithm)?;
        Ok(KeyHandle {
            algorithm,
            held: Held::InMemory(SigningKey {
                algorithm,
                bytes: secret.to_vec(),
            }),
            tried: AtomicBool::new(false),
        })
    }

    fn export_signing_key(&self, key: &KeyHandle) -> Result<Zeroizing<Vec<u8>>> {
        match &key.held {
            Held::InMemory(secret) => Ok(Zeroizing::new(secret.bytes.clone())),
        }
    }

    fn raw_sign(&self, key: &KeyHandle, msg: &[u8]) -> std::result::Result<Signature, PqcError> {
        match &key.held {
            Held::InMemory(secret) => paraxiom_pqc::sign::sign(secret, msg),
        }
    }

    fn verify(
        &self,
        algorithm: SignAlgorithm,
        verification_key: &[u8],
        msg: &[u8],
        signature: &[u8],
    ) -> Result<bool> {
        self.offered(algorithm)?;
        let vk = VerificationKey {
            algorithm,
            bytes: verification_key.to_vec(),
        };
        let sig = Signature {
            algorithm,
            bytes: signature.to_vec(),
        };
        sign::verify(&vk, msg, &sig).map_err(|e| anyhow!("{algorithm:?} verify: {e:?}"))
    }

    fn verify_hss(&self, public_key: &[u8], msg: &[u8], signature: &[u8]) -> bool {
        paraxiom_pqc::lms::verify(public_key, msg, signature)
    }

    fn kem_algorithms(&self) -> &'static [KemAlgorithm] {
        KEM_OFFERED
    }

    fn generate_kem_key(&self, algorithm: KemAlgorithm) -> Result<(KemKeyHandle, Vec<u8>)> {
        self.kem_offered(algorithm)?;
        let pair = kem::keypair(algorithm).map_err(|e| anyhow!("{algorithm:?} keygen: {e:?}"))?;
        Ok((
            KemKeyHandle {
                algorithm,
                held: HeldKem::InMemory(pair.dk),
            },
            pair.ek.bytes,
        ))
    }

    fn import_kem_key(&self, algorithm: KemAlgorithm, seed: &[u8]) -> Result<KemKeyHandle> {
        self.kem_offered(algorithm)?;
        if seed.len() != 64 {
            return Err(anyhow!(
                "{algorithm:?} decapsulation key: a 64-byte seed is expected, got {} bytes",
                seed.len()
            ));
        }
        Ok(KemKeyHandle {
            algorithm,
            held: HeldKem::InMemory(DecapsulationKey {
                algorithm,
                bytes: seed.to_vec(),
            }),
        })
    }

    fn encapsulate(
        &self,
        algorithm: KemAlgorithm,
        encapsulation_key: &[u8],
    ) -> Result<(Vec<u8>, SharedSecret)> {
        self.kem_offered(algorithm)?;
        let ek = EncapsulationKey {
            algorithm,
            bytes: encapsulation_key.to_vec(),
        };
        let (ct, ss) =
            kem::encapsulate(&ek).map_err(|e| anyhow!("{algorithm:?} encapsulate: {e:?}"))?;
        Ok((ct.bytes, shared_secret(algorithm, &ss.bytes)?))
    }

    fn decapsulate(&self, key: &KemKeyHandle, ciphertext: &[u8]) -> Result<SharedSecret> {
        let algorithm = key.algorithm;
        match &key.held {
            HeldKem::InMemory(dk) => {
                let ct = Ciphertext {
                    algorithm,
                    bytes: ciphertext.to_vec(),
                };
                let ss = kem::decapsulate(dk, &ct)
                    .map_err(|e| anyhow!("{algorithm:?} decapsulate: {e:?}"))?;
                shared_secret(algorithm, &ss.bytes)
            }
        }
    }

    fn sha3_256(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut hasher = Sha3_256::new();
        for part in parts {
            hasher.update(part);
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&hasher.finalize());
        out
    }

    fn hmac_sha3_256(&self, key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
        // `Mac` is named because the record cipher's `KeyInit`, in scope
        // above, has a `new_from_slice` too.
        let mut mac =
            <Hmac<Sha3_256> as Mac>::new_from_slice(key).expect("HMAC accepts any key length");
        for part in parts {
            mac.update(part);
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&mac.finalize().into_bytes());
        out
    }

    fn aead_key(&self, key: &[u8; 32]) -> AeadKey {
        AeadKey {
            held: HeldAead::InMemory(Aes256Gcm::new(Key::<Aes256Gcm>::from_slice(key))),
        }
    }

    fn fill_random(&self, out: &mut [u8]) -> Result<()> {
        OsRng
            .try_fill_bytes(out)
            .map_err(|e| anyhow!("the operating system's random source: {e}"))
    }
}

/// SHA3-256 of the three bytes "abc", from FIPS 202's examples.
const SHA3_256_OF_ABC: [u8; 32] = [
    0x3a, 0x98, 0x5d, 0xa7, 0x4f, 0xe2, 0x25, 0xb2, 0x04, 0x5c, 0x17, 0x2d, 0x6b, 0xd3, 0x90, 0xbd,
    0x85, 0x5f, 0x08, 0x6e, 0x3e, 0x9d, 0x52, 0x5b, 0x46, 0xbf, 0xe2, 0x45, 0x11, 0x43, 0x15, 0x32,
];

/// The text of the HMAC example NIST publishes for SHA3-256 with a key
/// shorter than a block. Its key is the bytes 0x00 to 0x1f.
const HMAC_EXAMPLE_TEXT: &[u8] = b"Sample message for keylen<blocklen";

/// The HMAC-SHA3-256 of [`HMAC_EXAMPLE_TEXT`] under that key.
const HMAC_SHA3_256_EXAMPLE: [u8; 32] = [
    0x4f, 0xe8, 0xe2, 0x02, 0xc4, 0xf0, 0x58, 0xe8, 0xdd, 0xdc, 0x23, 0xd8, 0xc3, 0x4e, 0x46, 0x73,
    0x43, 0xe2, 0x35, 0x55, 0xe2, 0x4f, 0xc2, 0xf0, 0x25, 0xd5, 0x98, 0xf5, 0x58, 0xf6, 0x72, 0x05,
];

/// Test case 15 of the GCM specification (McGrew and Viega), an AES-256-GCM
/// case with no associated data: its key, its nonce, its plaintext, and its
/// ciphertext with the tag after it.
const AES_256_GCM_KEY: [u8; 32] = [
    0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c, 0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30, 0x83, 0x08,
    0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c, 0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30, 0x83, 0x08,
];
const AES_256_GCM_NONCE: [u8; 12] = [
    0xca, 0xfe, 0xba, 0xbe, 0xfa, 0xce, 0xdb, 0xad, 0xde, 0xca, 0xf8, 0x88,
];
const AES_256_GCM_PLAINTEXT: [u8; 64] = [
    0xd9, 0x31, 0x32, 0x25, 0xf8, 0x84, 0x06, 0xe5, 0xa5, 0x59, 0x09, 0xc5, 0xaf, 0xf5, 0x26, 0x9a,
    0x86, 0xa7, 0xa9, 0x53, 0x15, 0x34, 0xf7, 0xda, 0x2e, 0x4c, 0x30, 0x3d, 0x8a, 0x31, 0x8a, 0x72,
    0x1c, 0x3c, 0x0c, 0x95, 0x95, 0x68, 0x09, 0x53, 0x2f, 0xcf, 0x0e, 0x24, 0x49, 0xa6, 0xb5, 0x25,
    0xb1, 0x6a, 0xed, 0xf5, 0xaa, 0x0d, 0xe6, 0x57, 0xba, 0x63, 0x7b, 0x39, 0x1a, 0xaf, 0xd2, 0x55,
];
const AES_256_GCM_SEALED: [u8; 80] = [
    0x52, 0x2d, 0xc1, 0xf0, 0x99, 0x56, 0x7d, 0x07, 0xf4, 0x7f, 0x37, 0xa3, 0x2a, 0x84, 0x42, 0x7d,
    0x64, 0x3a, 0x8c, 0xdc, 0xbf, 0xe5, 0xc0, 0xc9, 0x75, 0x98, 0xa2, 0xbd, 0x25, 0x55, 0xd1, 0xaa,
    0x8c, 0xb0, 0x8e, 0x48, 0x59, 0x0d, 0xbb, 0x3d, 0xa7, 0xb0, 0x8b, 0x10, 0x56, 0x82, 0x88, 0x38,
    0xc5, 0xf6, 0x1e, 0x63, 0x93, 0xba, 0x7a, 0x0a, 0xbc, 0xc9, 0xf6, 0x62, 0x89, 0x80, 0x15, 0xad,
    0xb0, 0x94, 0xda, 0xc5, 0xd9, 0x34, 0x71, 0xbd, 0xec, 0x1a, 0x50, 0x22, 0x70, 0xe3, 0xcc, 0x6c,
];

/// The name of a key encapsulation algorithm, as its standard writes it.
fn kem_name(algorithm: KemAlgorithm) -> &'static str {
    match algorithm {
        KemAlgorithm::MlKem512 => "ML-KEM-512",
        KemAlgorithm::MlKem768 => "ML-KEM-768",
        KemAlgorithm::MlKem1024 => "ML-KEM-1024",
    }
}

/// Before this process serves, what a provider must show besides its
/// signatures (those are tried in `signing::provider_startup_check`, under
/// the stop on a signing fault): with every key encapsulation algorithm it
/// offers, it makes a key pair for that algorithm, encapsulates to it and
/// decapsulates, and the two shared secrets are the same. The keys and the
/// secrets are made for the occasion and dropped. Its SHA3-256 and its
/// HMAC-SHA3-256 give the published answer for a published input, each asked
/// in two pieces, as the code above asks. Its record cipher seals a published
/// plaintext to the published ciphertext and tag, opens it again, and refuses
/// it with one bit changed. Its random source fills two buffers, which are
/// not empty and not the same; that catches a source that gives nothing or
/// repeats itself, and says nothing more about how random it is. A provider
/// that cannot do that stops the start with the reason.
pub fn startup_check(provider: &dyn CryptoProvider) -> Result<()> {
    for &algorithm in provider.kem_algorithms() {
        let name = kem_name(algorithm);
        let (key, encapsulation_key) = provider
            .generate_kem_key(algorithm)
            .map_err(|e| anyhow!("provider startup check, {name}: no key pair: {e:#}"))?;
        if key.algorithm() != algorithm {
            return Err(anyhow!(
                "provider startup check, {name}: the provider made a key for {}",
                kem_name(key.algorithm())
            ));
        }
        let (ciphertext, sent) = provider
            .encapsulate(algorithm, &encapsulation_key)
            .map_err(|e| anyhow!("provider startup check, {name}: no encapsulation: {e:#}"))?;
        let received = provider
            .decapsulate(&key, &ciphertext)
            .map_err(|e| anyhow!("provider startup check, {name}: no decapsulation: {e:#}"))?;
        if *sent != *received {
            return Err(anyhow!(
                "provider startup check, {name}: the provider does not decapsulate what it \
                 encapsulates"
            ));
        }
    }

    if provider.sha3_256(&[b"a", b"bc"]) != SHA3_256_OF_ABC {
        return Err(anyhow!(
            "provider startup check, SHA3-256: the digest of a known message is not the \
             published one"
        ));
    }
    let key: [u8; 32] = std::array::from_fn(|i| i as u8);
    let (head, tail) = HMAC_EXAMPLE_TEXT.split_at(7);
    if provider.hmac_sha3_256(&key, &[head, tail]) != HMAC_SHA3_256_EXAMPLE {
        return Err(anyhow!(
            "provider startup check, HMAC-SHA3-256: the value for a known key and message is \
             not the published one"
        ));
    }

    let cipher = provider.aead_key(&AES_256_GCM_KEY);
    let sealed = cipher.seal(&AES_256_GCM_NONCE, &AES_256_GCM_PLAINTEXT);
    if sealed.as_deref() != Ok(&AES_256_GCM_SEALED[..]) {
        return Err(anyhow!(
            "provider startup check, AES-256-GCM: a known plaintext does not seal to the \
             published ciphertext and tag"
        ));
    }
    let opened = cipher.open(&AES_256_GCM_NONCE, &AES_256_GCM_SEALED);
    if opened.as_deref() != Ok(&AES_256_GCM_PLAINTEXT[..]) {
        return Err(anyhow!(
            "provider startup check, AES-256-GCM: the published ciphertext does not open to \
             its plaintext"
        ));
    }
    let mut changed = AES_256_GCM_SEALED;
    changed[0] ^= 1;
    if cipher.open(&AES_256_GCM_NONCE, &changed).is_ok() {
        return Err(anyhow!(
            "provider startup check, AES-256-GCM: a ciphertext with one bit changed was opened"
        ));
    }

    let mut first = [0u8; 32];
    let mut second = [0u8; 32];
    provider
        .fill_random(&mut first)
        .and_then(|()| provider.fill_random(&mut second))
        .map_err(|e| anyhow!("provider startup check, random source: no bytes: {e:#}"))?;
    if first == [0u8; 32] || second == [0u8; 32] || first == second {
        return Err(anyhow!(
            "provider startup check, random source: two draws of 32 bytes are empty or the same"
        ));
    }
    Ok(())
}

static PROVIDER: OnceLock<Box<dyn CryptoProvider>> = OnceLock::new();

/// Choose the provider for this process. It can be done once, and only
/// before anything has asked for the provider: a process never changes
/// provider, and never signs with two.
#[allow(dead_code)] // for a program that brings its own provider; the binary uses the default
pub fn install(provider: Box<dyn CryptoProvider>) -> Result<()> {
    PROVIDER.set(provider).map_err(|_| {
        anyhow!(
            "the cryptographic provider of this process is already chosen ({}); it cannot be \
             replaced",
            current().info().name
        )
    })
}

/// The provider of this process: the one [`install`] chose, or
/// [`ParaxiomPqc`] when nothing was chosen before the first use.
pub fn current() -> &'static dyn CryptoProvider {
    PROVIDER.get_or_init(|| Box::new(ParaxiomPqc)).as_ref()
}

#[cfg(test)]
pub(crate) mod fake {
    //! A provider for tests: it makes real keys, real signatures and real
    //! key encapsulations, and can be told to report a signing fault, to
    //! panic, to take its time, to decapsulate to the wrong secret, to hash
    //! wrongly, to encrypt records under another key than the one given, or
    //! to give the same bytes at every draw.

    use super::*;
    use std::time::Duration;

    /// What the fake does differently from [`ParaxiomPqc`].
    #[derive(Clone, Copy, Debug)]
    pub(crate) enum Behaviour {
        /// Do everything as [`ParaxiomPqc`] does.
        Honest,
        /// Report the fault a signer reports when it catches one.
        Fault,
        /// Panic, as a signer whose state is corrupted does.
        Panic,
        /// Sign as usual, after this long.
        Slow(Duration),
        /// Decapsulate to a secret that is not the one that was encapsulated.
        KemDisagrees,
        /// Give a SHA3-256 digest that is not the message's.
        WrongDigest,
        /// Give an HMAC-SHA3-256 value that is not the message's.
        WrongMac,
        /// Take a record key that is not the one given.
        WrongRecordKey,
        /// Give the same bytes, none of them zero, at every random draw.
        StuckRandom,
    }

    pub(crate) struct FakeProvider(pub(crate) Behaviour);

    /// A key for any algorithm the library knows, offered or not, for tests
    /// that need a signature PQTG itself never makes (a Falcon-1024 one, to
    /// show that it is refused where Falcon-512 is expected).
    pub(crate) fn key_for_any_algorithm(algorithm: SignAlgorithm) -> (KeyHandle, Vec<u8>) {
        let pair = sign::keypair(algorithm).expect("keygen");
        (
            KeyHandle {
                algorithm,
                held: Held::InMemory(pair.sk),
                tried: AtomicBool::new(false),
            },
            pair.vk.bytes,
        )
    }

    impl CryptoProvider for FakeProvider {
        fn info(&self) -> ProviderInfo {
            ProviderInfo {
                name: "fake",
                version: "0",
                validation: None,
            }
        }
        fn signature_algorithms(&self) -> &'static [SignAlgorithm] {
            OFFERED
        }
        fn signature_algorithms_tried_with_the_key(&self) -> &'static [SignAlgorithm] {
            TRIED_WITH_THE_KEY
        }
        fn generate_signing_key(&self, algorithm: SignAlgorithm) -> Result<(KeyHandle, Vec<u8>)> {
            ParaxiomPqc.generate_signing_key(algorithm)
        }
        fn import_signing_key(&self, algorithm: SignAlgorithm, secret: &[u8]) -> Result<KeyHandle> {
            ParaxiomPqc.import_signing_key(algorithm, secret)
        }
        fn export_signing_key(&self, key: &KeyHandle) -> Result<Zeroizing<Vec<u8>>> {
            ParaxiomPqc.export_signing_key(key)
        }
        fn raw_sign(
            &self,
            key: &KeyHandle,
            msg: &[u8],
        ) -> std::result::Result<Signature, PqcError> {
            match self.0 {
                Behaviour::Fault => Err(PqcError::Sign("FaultDetected".to_string())),
                Behaviour::Panic => panic!("the fake provider's signer panicked, as told"),
                Behaviour::Slow(delay) => {
                    std::thread::sleep(delay);
                    ParaxiomPqc.raw_sign(key, msg)
                }
                _ => ParaxiomPqc.raw_sign(key, msg),
            }
        }
        fn verify(
            &self,
            algorithm: SignAlgorithm,
            verification_key: &[u8],
            msg: &[u8],
            signature: &[u8],
        ) -> Result<bool> {
            ParaxiomPqc.verify(algorithm, verification_key, msg, signature)
        }
        fn verify_hss(&self, public_key: &[u8], msg: &[u8], signature: &[u8]) -> bool {
            ParaxiomPqc.verify_hss(public_key, msg, signature)
        }
        fn kem_algorithms(&self) -> &'static [KemAlgorithm] {
            KEM_OFFERED
        }
        fn generate_kem_key(&self, algorithm: KemAlgorithm) -> Result<(KemKeyHandle, Vec<u8>)> {
            ParaxiomPqc.generate_kem_key(algorithm)
        }
        fn import_kem_key(&self, algorithm: KemAlgorithm, seed: &[u8]) -> Result<KemKeyHandle> {
            ParaxiomPqc.import_kem_key(algorithm, seed)
        }
        fn encapsulate(
            &self,
            algorithm: KemAlgorithm,
            encapsulation_key: &[u8],
        ) -> Result<(Vec<u8>, SharedSecret)> {
            ParaxiomPqc.encapsulate(algorithm, encapsulation_key)
        }
        fn decapsulate(&self, key: &KemKeyHandle, ciphertext: &[u8]) -> Result<SharedSecret> {
            let mut secret = ParaxiomPqc.decapsulate(key, ciphertext)?;
            if matches!(self.0, Behaviour::KemDisagrees) {
                secret[0] ^= 1;
            }
            Ok(secret)
        }
        fn sha3_256(&self, parts: &[&[u8]]) -> [u8; 32] {
            let mut digest = ParaxiomPqc.sha3_256(parts);
            if matches!(self.0, Behaviour::WrongDigest) {
                digest[0] ^= 1;
            }
            digest
        }
        fn hmac_sha3_256(&self, key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
            let mut value = ParaxiomPqc.hmac_sha3_256(key, parts);
            if matches!(self.0, Behaviour::WrongMac) {
                value[0] ^= 1;
            }
            value
        }
        fn aead_key(&self, key: &[u8; 32]) -> AeadKey {
            let mut key = *key;
            if matches!(self.0, Behaviour::WrongRecordKey) {
                key[0] ^= 1;
            }
            ParaxiomPqc.aead_key(&key)
        }
        fn fill_random(&self, out: &mut [u8]) -> Result<()> {
            if matches!(self.0, Behaviour::StuckRandom) {
                out.fill(0x5a);
                return Ok(());
            }
            ParaxiomPqc.fill_random(out)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The version this module states is the one the lock file pins.
    #[test]
    fn the_stated_library_version_is_the_locked_one() {
        let lock = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.lock"))
            .expect("read Cargo.lock");
        let entry = lock
            .split("[[package]]")
            .find(|p| p.contains("name = \"paraxiom-pqc\""))
            .expect("paraxiom-pqc is in Cargo.lock");
        assert!(
            entry.contains(&format!("version = \"{PARAXIOM_PQC_VERSION}\"")),
            "PARAXIOM_PQC_VERSION is {PARAXIOM_PQC_VERSION}, Cargo.lock has: {}",
            entry.trim()
        );
        assert_eq!(ParaxiomPqc.info().version, PARAXIOM_PQC_VERSION);
        assert_eq!(ParaxiomPqc.info().name, "paraxiom-pqc");
        assert_eq!(ParaxiomPqc.info().validation, None);
    }

    /// For every algorithm on offer: a key is made, a signature made with it
    /// verifies, and it does not verify for another message, under another
    /// key, or as another algorithm.
    #[test]
    fn every_offered_algorithm_signs_and_verifies_through_the_trait() {
        let provider: &dyn CryptoProvider = &ParaxiomPqc;
        for &algorithm in provider.signature_algorithms() {
            let (key, vk) = provider.generate_signing_key(algorithm).unwrap();
            assert_eq!(key.algorithm(), algorithm);
            let signature = provider.raw_sign(&key, b"a message").unwrap();
            assert_eq!(signature.algorithm, algorithm);
            assert!(provider
                .verify(algorithm, &vk, b"a message", &signature.bytes)
                .unwrap());
            assert!(
                !provider
                    .verify(algorithm, &vk, b"another message", &signature.bytes)
                    .unwrap_or(false),
                "{algorithm:?}: another message"
            );
            let (_, other_vk) = provider.generate_signing_key(algorithm).unwrap();
            assert!(
                !provider
                    .verify(algorithm, &other_vk, b"a message", &signature.bytes)
                    .unwrap_or(false),
                "{algorithm:?}: another key"
            );
            for &other in provider.signature_algorithms() {
                if other != algorithm {
                    assert!(
                        !provider
                            .verify(other, &vk, b"a message", &signature.bytes)
                            .unwrap_or(false),
                        "{algorithm:?} read as {other:?}"
                    );
                }
            }
        }
    }

    /// A key that goes out to the identity file and comes back signs for the
    /// same verification key.
    #[test]
    fn a_key_written_out_and_read_back_is_the_same_key() {
        let provider: &dyn CryptoProvider = &ParaxiomPqc;
        for &algorithm in provider.signature_algorithms() {
            let (key, vk) = provider.generate_signing_key(algorithm).unwrap();
            let bytes = provider.export_signing_key(&key).unwrap();
            let back = provider.import_signing_key(algorithm, &bytes).unwrap();
            assert_eq!(back.algorithm(), algorithm);
            let signature = provider.raw_sign(&back, b"after the round trip").unwrap();
            assert!(provider
                .verify(algorithm, &vk, b"after the round trip", &signature.bytes)
                .unwrap());
        }
    }

    /// An algorithm that is not on offer is refused by name, for a new key,
    /// for a key from a file and for a verification. In particular nothing
    /// makes an ML-DSA-44 or a Falcon-1024 key, and a real signature of one
    /// of them is not verified: the answer is an error, not yes and not no.
    /// These two are all the library has besides what is offered.
    #[test]
    fn an_algorithm_that_is_not_offered_is_refused() {
        for algorithm in [SignAlgorithm::MlDsa44, SignAlgorithm::Falcon1024] {
            assert!(!ParaxiomPqc.signature_algorithms().contains(&algorithm));
            let err = ParaxiomPqc.generate_signing_key(algorithm).unwrap_err();
            assert!(err.to_string().contains("does not offer"), "{err}");
            let err = ParaxiomPqc
                .import_signing_key(algorithm, &[0u8; 32])
                .unwrap_err();
            assert!(err.to_string().contains("does not offer"), "{err}");
            // A key pair and a signature the library itself makes for it.
            let (key, public) = fake::key_for_any_algorithm(algorithm);
            let signature = ParaxiomPqc.raw_sign(&key, b"a message").unwrap();
            let err = ParaxiomPqc
                .verify(algorithm, &public, b"a message", &signature.bytes)
                .unwrap_err();
            assert!(err.to_string().contains("does not offer"), "{err}");
        }
        // What is offered is verified, and the same call says yes.
        for &algorithm in ParaxiomPqc.signature_algorithms() {
            if ParaxiomPqc
                .signature_algorithms_tried_with_the_key()
                .contains(&algorithm)
            {
                continue; // one signature of it takes seconds
            }
            let (key, public) = ParaxiomPqc.generate_signing_key(algorithm).unwrap();
            let signature = ParaxiomPqc.raw_sign(&key, b"a message").unwrap();
            assert!(ParaxiomPqc
                .verify(algorithm, &public, b"a message", &signature.bytes)
                .unwrap());
        }
    }

    /// The algorithms left out of the check at startup are offered, and are
    /// the two SLH-DSA sizes of category 5: the audit key's, whose signature
    /// takes seconds, and the fast form, which still takes more than a
    /// second on a board and which only a gateway of the hash profile holds
    /// a key of. A provider that defers an algorithm it does not offer, or
    /// one of the algorithms every gateway signs with (ML-DSA, Falcon-512),
    /// would be a mistake here.
    #[test]
    fn the_algorithm_tried_with_its_key_is_the_audit_key_s_and_is_offered() {
        let deferred = ParaxiomPqc.signature_algorithms_tried_with_the_key();
        assert_eq!(
            deferred,
            [
                SignAlgorithm::SlhDsaShake256s,
                SignAlgorithm::SlhDsaShake256f
            ]
        );
        for algorithm in deferred {
            assert!(ParaxiomPqc.signature_algorithms().contains(algorithm));
        }
        // A new key of it is made, and is not tried yet.
        let (key, public) = ParaxiomPqc
            .generate_signing_key(SignAlgorithm::SlhDsaShake256s)
            .unwrap();
        assert_eq!(public.len(), 64);
        assert!(!key.is_tried());
        key.mark_tried();
        assert!(key.is_tried());
    }

    /// What a handle shows of itself is its algorithm and nothing of the key.
    #[test]
    fn a_handle_does_not_print_its_key() {
        let (key, _) = ParaxiomPqc
            .generate_signing_key(SignAlgorithm::Falcon512)
            .unwrap();
        let shown = format!("{key:?}");
        assert!(shown.contains("Falcon512"), "{shown}");
        assert!(shown.contains("held by the provider"), "{shown}");
        assert!(
            shown.len() < 120,
            "a handle must not print key bytes: {shown}"
        );
    }

    /// For every key encapsulation algorithm on offer: a key pair is made,
    /// what is encapsulated to its encapsulation key is what its handle
    /// decapsulates, and two encapsulations to the same key give two
    /// ciphertexts and two secrets.
    #[test]
    fn every_offered_kem_agrees_on_the_secret_through_the_trait() {
        let provider: &dyn CryptoProvider = &ParaxiomPqc;
        assert_eq!(
            provider.kem_algorithms(),
            [KemAlgorithm::MlKem768, KemAlgorithm::MlKem1024]
        );
        for &algorithm in provider.kem_algorithms() {
            let (key, ek) = provider.generate_kem_key(algorithm).unwrap();
            assert_eq!(key.algorithm(), algorithm);
            let (ct, sent) = provider.encapsulate(algorithm, &ek).unwrap();
            let received = provider.decapsulate(&key, &ct).unwrap();
            assert_eq!(*sent, *received, "{algorithm:?}: the two ends agree");
            assert_ne!(*sent, [0u8; 32], "{algorithm:?}: not the empty secret");

            let (ct2, sent2) = provider.encapsulate(algorithm, &ek).unwrap();
            assert_ne!(ct, ct2, "{algorithm:?}: a fresh ciphertext each time");
            assert_ne!(*sent, *sent2, "{algorithm:?}: a fresh secret each time");
            assert_eq!(*provider.decapsulate(&key, &ct2).unwrap(), *sent2);
        }
    }

    /// A ciphertext made for one key does not give its secret under another:
    /// ML-KEM decapsulation of a ciphertext that is not the key's own returns
    /// a secret all the same (implicit rejection, FIPS 203), and it is not
    /// the one that was encapsulated.
    #[test]
    fn a_ciphertext_for_another_key_gives_another_secret() {
        let provider: &dyn CryptoProvider = &ParaxiomPqc;
        let algorithm = KemAlgorithm::MlKem768;
        let (_, ek) = provider.generate_kem_key(algorithm).unwrap();
        let (other, _) = provider.generate_kem_key(algorithm).unwrap();
        let (ct, sent) = provider.encapsulate(algorithm, &ek).unwrap();
        let under_other = provider.decapsulate(&other, &ct).unwrap();
        assert_ne!(*under_other, *sent);
    }

    /// An encapsulation key or a ciphertext of the wrong length is refused,
    /// with the algorithm's name in the reason.
    #[test]
    fn a_malformed_kem_input_is_refused_by_name() {
        let provider: &dyn CryptoProvider = &ParaxiomPqc;
        let algorithm = KemAlgorithm::MlKem768;
        let (key, ek) = provider.generate_kem_key(algorithm).unwrap();
        for bad in [&ek[..ek.len() - 1], &[][..]] {
            let err = provider.encapsulate(algorithm, bad).unwrap_err();
            assert!(err.to_string().contains("MlKem768 encapsulate"), "{err}");
        }
        let (ct, _) = provider.encapsulate(algorithm, &ek).unwrap();
        for bad in [&ct[..ct.len() - 1], &[][..]] {
            let err = provider.decapsulate(&key, bad).unwrap_err();
            assert!(err.to_string().contains("MlKem768 decapsulate"), "{err}");
        }
    }

    /// A key encapsulation algorithm that is not on offer is refused by
    /// name, for a new key and for an encapsulation. In particular nothing
    /// makes an ML-KEM-512 key: it is all the library has besides what is
    /// offered.
    #[test]
    fn a_kem_that_is_not_offered_is_refused() {
        let algorithm = KemAlgorithm::MlKem512;
        assert!(!ParaxiomPqc.kem_algorithms().contains(&algorithm));
        let err = ParaxiomPqc.generate_kem_key(algorithm).unwrap_err();
        assert!(err.to_string().contains("does not offer"), "{err}");
        let err = ParaxiomPqc.encapsulate(algorithm, &[0u8; 800]).unwrap_err();
        assert!(err.to_string().contains("does not offer"), "{err}");
    }

    /// The check a starting process runs passes on the real provider, and
    /// on a fake that does everything as the real one does.
    #[test]
    fn the_startup_check_passes_on_a_provider_whose_kem_agrees() {
        use fake::{Behaviour, FakeProvider};
        startup_check(&ParaxiomPqc).expect("the real provider passes its own startup check");
        startup_check(&FakeProvider(Behaviour::Honest)).expect("and so does an honest fake");
    }

    /// A provider that does not decapsulate what it encapsulates is refused
    /// at the start, with the algorithm's name in the reason.
    #[test]
    fn the_startup_check_refuses_a_provider_whose_kem_does_not_agree() {
        use fake::{Behaviour, FakeProvider};
        let err = startup_check(&FakeProvider(Behaviour::KemDisagrees)).unwrap_err();
        let reason = err.to_string();
        assert!(reason.contains("ML-KEM-768"), "{reason}");
        assert!(
            reason.contains("does not decapsulate what it encapsulates"),
            "{reason}"
        );
    }

    /// SHA3-256 and HMAC-SHA3-256 through the trait give the published
    /// answers, and the same answer wherever the message is cut into parts,
    /// an empty part included.
    #[test]
    fn the_hash_and_the_keyed_hash_give_the_published_answers_whatever_the_cuts() {
        let provider: &dyn CryptoProvider = &ParaxiomPqc;
        assert_eq!(provider.sha3_256(&[b"abc"]), SHA3_256_OF_ABC);
        assert_eq!(provider.sha3_256(&[b"", b"abc", b""]), SHA3_256_OF_ABC);
        assert_eq!(provider.sha3_256(&[b"a", b"b", b"c"]), SHA3_256_OF_ABC);
        assert_ne!(provider.sha3_256(&[b"abd"]), SHA3_256_OF_ABC);
        assert_ne!(provider.sha3_256(&[]), SHA3_256_OF_ABC);

        let key: [u8; 32] = std::array::from_fn(|i| i as u8);
        for cut in 0..=HMAC_EXAMPLE_TEXT.len() {
            let (head, tail) = HMAC_EXAMPLE_TEXT.split_at(cut);
            assert_eq!(
                provider.hmac_sha3_256(&key, &[head, tail]),
                HMAC_SHA3_256_EXAMPLE,
                "cut at {cut}"
            );
        }
        let mut other_key = key;
        other_key[31] ^= 1;
        assert_ne!(
            provider.hmac_sha3_256(&other_key, &[HMAC_EXAMPLE_TEXT]),
            HMAC_SHA3_256_EXAMPLE
        );
        assert_ne!(
            provider.hmac_sha3_256(&key, &[HMAC_EXAMPLE_TEXT]),
            provider.sha3_256(&[&key, HMAC_EXAMPLE_TEXT]),
            "keyed and unkeyed never coincide"
        );
    }

    /// A provider whose digest or whose keyed hash is not the published one
    /// is refused at the start, with the function's name in the reason.
    #[test]
    fn the_startup_check_refuses_a_wrong_digest_and_a_wrong_keyed_hash() {
        use fake::{Behaviour, FakeProvider};
        let reason = startup_check(&FakeProvider(Behaviour::WrongDigest))
            .unwrap_err()
            .to_string();
        assert!(reason.contains("SHA3-256"), "{reason}");
        assert!(!reason.contains("HMAC"), "{reason}");
        let reason = startup_check(&FakeProvider(Behaviour::WrongMac))
            .unwrap_err()
            .to_string();
        assert!(reason.contains("HMAC-SHA3-256"), "{reason}");
    }

    /// The record cipher through the trait gives the published ciphertext
    /// and tag for the published key, nonce and plaintext, and opens them
    /// again. It refuses the same frame with any one byte changed, under
    /// another nonce, under another key, and cut short; and it seals and
    /// opens an empty plaintext.
    #[test]
    fn the_record_cipher_gives_the_published_answer_and_refuses_any_change() {
        let provider: &dyn CryptoProvider = &ParaxiomPqc;
        let cipher = provider.aead_key(&AES_256_GCM_KEY);
        let sealed = cipher
            .seal(&AES_256_GCM_NONCE, &AES_256_GCM_PLAINTEXT)
            .unwrap();
        assert_eq!(sealed, AES_256_GCM_SEALED);
        assert_eq!(
            cipher.open(&AES_256_GCM_NONCE, &sealed).unwrap(),
            AES_256_GCM_PLAINTEXT
        );

        for at in 0..sealed.len() {
            let mut changed = sealed.clone();
            changed[at] ^= 0x80;
            assert_eq!(
                cipher.open(&AES_256_GCM_NONCE, &changed),
                Err(AeadError),
                "byte {at} changed"
            );
        }
        let mut other_nonce = AES_256_GCM_NONCE;
        other_nonce[11] ^= 1;
        assert_eq!(cipher.open(&other_nonce, &sealed), Err(AeadError));
        let mut other_key = AES_256_GCM_KEY;
        other_key[31] ^= 1;
        assert_eq!(
            provider
                .aead_key(&other_key)
                .open(&AES_256_GCM_NONCE, &sealed),
            Err(AeadError)
        );
        for short in [0, 1, 15] {
            assert_eq!(
                cipher.open(&AES_256_GCM_NONCE, &sealed[..short]),
                Err(AeadError),
                "{short} bytes cannot hold a tag"
            );
        }
        assert_eq!(
            cipher.open(&AES_256_GCM_NONCE, &sealed[..sealed.len() - 1]),
            Err(AeadError)
        );

        let empty = cipher.seal(&AES_256_GCM_NONCE, b"").unwrap();
        assert_eq!(empty.len(), 16, "a tag and nothing else");
        assert_eq!(cipher.open(&AES_256_GCM_NONCE, &empty).unwrap(), b"");
    }

    /// A provider whose record cipher does not give the published answer is
    /// refused at the start, with the cipher's name in the reason.
    #[test]
    fn the_startup_check_refuses_a_wrong_record_cipher() {
        use fake::{Behaviour, FakeProvider};
        let reason = startup_check(&FakeProvider(Behaviour::WrongRecordKey))
            .unwrap_err()
            .to_string();
        assert!(reason.contains("AES-256-GCM"), "{reason}");
    }

    /// The random source fills what it is given, whatever its length, and
    /// two draws differ.
    #[test]
    fn the_random_source_fills_what_it_is_given() {
        let provider: &dyn CryptoProvider = &ParaxiomPqc;
        provider.fill_random(&mut []).unwrap();
        let mut one = [0u8; 1];
        provider.fill_random(&mut one).unwrap();
        let mut first = [0u8; 64];
        let mut second = [0u8; 64];
        provider.fill_random(&mut first).unwrap();
        provider.fill_random(&mut second).unwrap();
        assert_ne!(first, [0u8; 64]);
        assert_ne!(second, [0u8; 64]);
        assert_ne!(first, second);
        // Every byte of a long buffer is written: none of 4,096 bytes set to
        // one value stays at it in each of three draws.
        let mut untouched = vec![true; 4096];
        for _ in 0..3 {
            let mut buffer = vec![0xa5u8; 4096];
            provider.fill_random(&mut buffer).unwrap();
            for (i, byte) in buffer.iter().enumerate() {
                untouched[i] &= *byte == 0xa5;
            }
        }
        assert!(!untouched.contains(&true));
    }

    /// A provider whose random source gives the same bytes twice is refused
    /// at the start.
    #[test]
    fn the_startup_check_refuses_a_random_source_that_repeats_itself() {
        use fake::{Behaviour, FakeProvider};
        let reason = startup_check(&FakeProvider(Behaviour::StuckRandom))
            .unwrap_err()
            .to_string();
        assert!(reason.contains("random source"), "{reason}");
    }

    /// What a record key shows of itself is nothing of the key.
    #[test]
    fn a_record_key_does_not_print_itself() {
        let shown = format!("{:?}", ParaxiomPqc.aead_key(&AES_256_GCM_KEY));
        assert!(shown.contains("held by the provider"), "{shown}");
        assert!(
            shown.len() < 60,
            "a handle must not print key bytes: {shown}"
        );
    }

    /// A decapsulation key is taken from a 64-byte seed and from nothing
    /// else, for an algorithm on offer and for no other. The same seed gives
    /// the same key: it decapsulates one ciphertext to one secret. Whether it
    /// is the key the standard says is the conformance test's matter
    /// (`tests/provider_acvp.rs`).
    #[test]
    fn a_decapsulation_key_is_taken_from_a_64_byte_seed_only() {
        let provider: &dyn CryptoProvider = &ParaxiomPqc;
        let algorithm = KemAlgorithm::MlKem768;
        for wrong in [0usize, 32, 63, 65, 2400] {
            let err = provider
                .import_kem_key(algorithm, &vec![7u8; wrong])
                .unwrap_err();
            assert!(err.to_string().contains("64-byte seed"), "{wrong}: {err}");
        }
        let err = provider
            .import_kem_key(KemAlgorithm::MlKem512, &[7u8; 64])
            .unwrap_err();
        assert!(err.to_string().contains("does not offer"), "{err}");
        // Both offered parameter sets take the same 64 bytes.
        provider
            .import_kem_key(KemAlgorithm::MlKem1024, &[7u8; 64])
            .unwrap();

        let seed: [u8; 64] = std::array::from_fn(|i| i as u8);
        let once = provider.import_kem_key(algorithm, &seed).unwrap();
        let again = provider.import_kem_key(algorithm, &seed).unwrap();
        assert_eq!(once.algorithm(), algorithm);
        let (_, ek) = provider.generate_kem_key(algorithm).unwrap();
        let (ct, _) = provider.encapsulate(algorithm, &ek).unwrap();
        assert_eq!(
            *provider.decapsulate(&once, &ct).unwrap(),
            *provider.decapsulate(&again, &ct).unwrap()
        );
    }

    /// What a key encapsulation handle shows of itself is its algorithm and
    /// nothing of the key.
    #[test]
    fn a_kem_handle_does_not_print_its_key() {
        let (key, _) = ParaxiomPqc
            .generate_kem_key(KemAlgorithm::MlKem768)
            .unwrap();
        let shown = format!("{key:?}");
        assert!(shown.contains("MlKem768"), "{shown}");
        assert!(shown.contains("held by the provider"), "{shown}");
        assert!(
            shown.len() < 120,
            "a handle must not print key bytes: {shown}"
        );
    }
}
