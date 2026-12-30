//! Kani harnesses (bounded model checks) for the gateway session layer
//! (wire 2.1 / 3.2): `PqSession`, `session_nonce` and `derive_direction_keys`
//! in `src/crypto.rs`.
//!
//! The code under proof is the gateway's own source, compiled verbatim:
//! `src/kdf.rs` and `src/suite.rs` (the registry the session code reads its
//! sizes from) through `#[path]`, `src/crypto.rs` and `src/provider.rs`
//! through `build.rs`, which wraps each unmodified file in a module and
//! appends a child module to it: the proofs (`session_proofs.rs`) to
//! `crypto`, and to `provider` one function that says which key is behind a
//! record key. What is replaced, and only for these proofs:
//!
//! - AES-256-GCM, by the model in `aead-model/` (the dependency named
//!   `aes_gcm` here). Since 2026-11-13 the cipher is named in
//!   `src/provider.rs`, which the session code calls. The real `aead` trait
//!   code around it still runs.
//! - `provider::current`, in the one harness that builds sessions through
//!   their constructor, by the default provider, which is what it gives when
//!   nothing was installed. The real one reads a `OnceLock`, and Kani cannot
//!   go through std's `Once` on macOS.
//! - HMAC-SHA3-256 (`kdf::prf`), in the harnesses that say so, by a stub that
//!   XORs the key into the domain constant. The domain constants themselves
//!   are the real ones, computed by the real SHA3-256.
//!
//! Run (from this directory):
//!
//! ```text
//! cargo kani -Z stubbing
//! ```
//!
//! Results and what each proof covers: `formal/KANI-SESSION-RESULTS-2026-11-12.md`.
//! The rerun after the record cipher went under the provider:
//! `formal/KANI-SESSION-RESULTS-2026-11-13.md`.
//!
//! Status 2026-11-13 (Kani 0.67.0, macOS arm64): the five harnesses are
//! verified, each in under two minutes, and each fails when the bug it is
//! for is planted in `src/crypto.rs`. A run of several seals in a row gives
//! no verdict and has no harness. The record of 2026-10-15, when one harness
//! of seven reached a verdict, is section 6 of
//! `formal/GATEWAY-SESSION-RESULTS-2026-10-15.md`. Read the results files
//! before citing any of this.

#![allow(dead_code, unused_imports)]

#[path = "../../src/kdf.rs"]
pub mod kdf;

/// The gateway's registry of algorithms, compiled verbatim: `src/crypto.rs`
/// reads the sizes of its keys and ciphertexts from it.
#[path = "../../src/suite.rs"]
pub mod suite;

// The gateway's provider layer, compiled verbatim (`build.rs`):
// `src/crypto.rs` holds its signing keys and its record keys as the
// provider's handles.
include!(concat!(env!("OUT_DIR"), "/provider_under_proof.rs"));

include!(concat!(env!("OUT_DIR"), "/crypto_under_proof.rs"));

/// Stand-in for the gateway's `src/signing.rs`, the signing-fault chokepoint,
/// which needs the audit log and tracing. The session proofs make no
/// signature, so a plain call to the provider's signer is enough here.
pub mod signing {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum SignSite {
        RelayClientHello,
        RelayServerTranscript,
        GatewayV2Transcript,
        GatewayV3Transcript,
        GatewayKeyResponse,
        GatewayClientHello,
        GatewayClientRequest,
        AuditCheckpoint,
        SuiteSignature,
        LibraryCaller,
    }

    pub fn sign(
        key: &crate::provider::KeyHandle,
        msg: &[u8],
        _site: SignSite,
    ) -> anyhow::Result<Vec<u8>> {
        use crate::provider::CryptoProvider as _;
        crate::provider::current()
            .raw_sign(key, msg)
            .map(|s| s.bytes)
            .map_err(|e| anyhow::anyhow!("{e:?}"))
    }
}
