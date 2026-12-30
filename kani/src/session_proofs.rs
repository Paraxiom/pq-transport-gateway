// Kani harnesses for the gateway session layer. This file is included by
// build.rs as `crypto::session_proofs`, a child of the unmodified
// src/crypto.rs, so it reads PqSession's private counters the way the unit
// tests in that file do.
//
// Stubs and models, all of them:
// - AES-256-GCM: the oracle/ideal model of aead-model/ (see its docs). The
//   real `aead` 0.5 blanket `Aead` impl and default in-place methods run,
//   and so does the code of src/provider.rs that calls them: a record key's
//   `seal` and `open`, and the default provider's `aead_key`.
// - `provider::current`: replaced by the default provider in
//   `d_each_end_seals_with_the_key_the_other_opens_with` only (see
//   `the_default_provider`).
// - HMAC-SHA3-256 (`kdf::prf`): replaced by `prf_xor` in the harnesses marked
//   `#[kani::stub(crate::kdf::prf, prf_xor)]`. The domain constants are the
//   real SHA3-256 values.
// - Falcon-512 verification (`PqKeyExchange::verify_falcon`): replaced by an
//   arbitrary outcome in `c_open_and_verify_*` only.
// - `std::backtrace::Backtrace::capture`: replaced by `Backtrace::disabled()`
//   everywhere, because anyhow asks for one on every error and the real one
//   reads the environment and walks the stack.
// - `anyhow::__private::format_err` (what `anyhow!("literal")` calls):
//   replaced by an error with a fixed message, so the formatting machinery
//   is not encoded. No proof reads an error's text; only Ok versus Err.
// - `derive_direction_keys`: replaced by the two keys the harness chose, in
//   `d_each_end_seals_with_the_key_the_other_opens_with` only (see there).
// - `zeroize::optimization_barrier`: replaced by a function that does
//   nothing, in the same harness only (see `no_barrier`).
//
// A returned error is never dropped here: each harness reads Ok versus Err
// and then forgets the value (`core::mem::forget`). Dropping an
// `anyhow::Error` runs the drop glue of `std::backtrace::Backtrace`, with
// one loop over frames and one over symbols inside it. Once the error is in
// its box, CBMC no longer sees that the stubbed backtrace is the empty one,
// and unwinds both loops to the bound at every place an error could be
// dropped. On 2026-10-15 that is what kept four harnesses without a verdict
// for 25 minutes; on 2026-11-12, six minutes into each, 76 to 99 % of the
// loop unwinding was in that glue. The glue is std's and anyhow's, not the
// session's, and the session code itself drops no error: every one it makes
// is returned. So what is left out is "dropping the returned error does not
// panic", nothing about the session.

use super::*;
use crate::provider::proof_access::model_key;
use crate::provider::{CryptoProvider, ParaxiomPqc};
use aes_gcm::oracle;

fn no_backtrace() -> std::backtrace::Backtrace {
    std::backtrace::Backtrace::disabled()
}

fn error_message(_args: core::fmt::Arguments<'_>) -> anyhow::Error {
    anyhow::Error::msg("error (text elided in the proofs)")
}

/// Stand-in for HMAC-SHA3-256 in the role-mapping proofs: the key XORed into
/// the domain constant. Injective in the domain for a fixed key, so two
/// different domains give two different keys under this stub. For the real
/// HMAC that is the PRF assumption, not something proved here.
fn prf_xor(key: &[u8; 32], d: &crate::kdf::Domain, parts: &[&[u8]]) -> [u8; 32] {
    assert!(parts.is_empty(), "the direction keys take no further input");
    let mut out = *d;
    let mut i = 0;
    while i < 32 {
        out[i] ^= key[i];
        i += 1;
    }
    out
}

/// What the stand-in for Falcon-512 verification did in a run: how often it
/// was asked, and whether its last answer was "the signature verifies".
static mut FALCON_ASKED: usize = 0;
static mut FALCON_SAID_YES: bool = false;

/// Arbitrary outcome of Falcon-512 verification, error included. The outcome
/// is recorded, so a harness can tie the session's answer to it.
fn verify_falcon_any(_msg: &[u8], _sig: &[u8], _vk: &[u8]) -> Result<bool> {
    let yes: bool = kani::any();
    let fails: bool = kani::any();
    unsafe {
        FALCON_ASKED += 1;
        FALCON_SAID_YES = yes && !fails;
    }
    if fails {
        Err(anyhow!("stubbed verification error"))
    } else {
        Ok(yes)
    }
}

/// One end of a session in an arbitrary state, built field by field (the
/// constructor is covered by the role-mapping proofs).
fn end_in_state(
    role: Role,
    send_key: [u8; 32],
    recv_key: [u8; 32],
    send_counter: u64,
    recv_counter: u64,
) -> PqSession {
    PqSession {
        send: ParaxiomPqc.aead_key(&send_key),
        recv: ParaxiomPqc.aead_key(&recv_key),
        role,
        session_id: [0u8; 32],
        send_counter,
        recv_counter,
        remote_falcon_pk: Vec::new(),
    }
}

fn any_role() -> Role {
    if kani::any() {
        Role::Client
    } else {
        Role::Server
    }
}

// ── (a) session_nonce is injective ──────────────────────────────────────────

/// For every pair of u64 counters: equal nonces iff equal counters. Also the
/// layout: four zero bytes, then the counter big-endian (a left inverse).
#[kani::proof]
fn a_session_nonce_is_injective() {
    let a: u64 = kani::any();
    let b: u64 = kani::any();
    let na = session_nonce(a);
    let nb = session_nonce(b);
    assert!(na[..4] == [0u8; 4]);
    let mut tail = [0u8; 8];
    tail.copy_from_slice(&na[4..]);
    assert!(u64::from_be_bytes(tail) == a);
    assert!((na == nb) == (a == b));
}

// ── (b) sealing ─────────────────────────────────────────────────────────────

/// One `encrypt` from any state, any role, any key pair, any AEAD outcome and
/// any plaintext up to 3 bytes:
/// - at send_counter = u64::MAX it returns an error and the AEAD is never
///   called (nothing is sealed) and the counter stays;
/// - otherwise the AEAD is called exactly once, with this end's sending key
///   and session_nonce(send_counter); on success the returned nonce is that
///   nonce, the ciphertext is plaintext plus a 16-byte tag, and the counter
///   moves by exactly one; on failure the counter stays;
/// - the receive counter never moves.
/// With (a), this is the inductive step for any run: successful seals use
/// strictly increasing counters, hence distinct nonces.
#[kani::proof]
#[kani::unwind(34)]
#[kani::stub(std::backtrace::Backtrace::capture, no_backtrace)]
#[kani::stub(::anyhow::__private::format_err, error_message)]
fn b_one_seal_from_any_state() {
    oracle::reset();
    let send_key: [u8; 32] = kani::any();
    let recv_key: [u8; 32] = kani::any();
    let c: u64 = kani::any();
    let r: u64 = kani::any();
    let mut s = end_in_state(any_role(), send_key, recv_key, c, r);
    let seal_ok: bool = kani::any();
    unsafe { oracle::SEAL_OK = seal_ok };
    let pt: [u8; 3] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 3);

    let res = s.encrypt(&pt[..len]);

    let calls = unsafe { oracle::SEAL_CALLS };
    assert!(s.recv_counter == r);
    if c == u64::MAX {
        assert!(res.is_err());
        assert!(calls == 0);
        assert!(s.send_counter == u64::MAX);
    } else {
        assert!(calls == 1);
        assert!(unsafe { oracle::SEAL_KEY[0] } == send_key);
        assert!(unsafe { oracle::SEAL_NONCE[0] } == session_nonce(c));
        match &res {
            Ok((ct, nonce)) => {
                assert!(seal_ok);
                assert!(*nonce == session_nonce(c));
                assert!(ct.len() == len + 16);
                assert!(s.send_counter == c + 1);
            }
            Err(_) => {
                assert!(!seal_ok);
                assert!(s.send_counter == c);
            }
        }
    }
    core::mem::forget(res);
}

// There is no harness for a run of seals in a row. The one of 2026-10-15
// ran four (`b_no_nonce_repeats_in_a_run_of_seals`). On 2026-11-12, with the
// errors no longer dropped, four seals gave no verdict in 10 minutes 44
// seconds (stopped at 11.9 GB of memory) and two seals none within a
// six-minute limit, where one seal takes under a minute. That no nonce
// repeats over a run rests on `b_one_seal_from_any_state` (each frame
// produced moves the counter up by one, and it never wraps) and on (a)
// (different counters give different nonces), by an argument no tool
// checked, and on the property tests, which cover runs directly
// (`tests/session_model.rs`).

// ── (c) opening ─────────────────────────────────────────────────────────────

/// One `decrypt` from any state with any nonce, any frame up to 20 bytes and
/// any AEAD outcome (a failed tag included):
/// - a nonce other than session_nonce(recv_counter), or a receive counter at
///   u64::MAX, is refused and the AEAD is never called;
/// - when the AEAD is called, it is called once, with this end's receiving
///   key, the expected nonce and the frame minus its tag;
/// - Ok only if the nonce was the expected one, the counter was below
///   u64::MAX, the frame held a tag, and the AEAD accepted; then the receive
///   counter moved by exactly one;
/// - on any refusal the receive counter is where it was;
/// - the send counter never moves.
#[kani::proof]
#[kani::unwind(34)]
#[kani::stub(std::backtrace::Backtrace::capture, no_backtrace)]
#[kani::stub(::anyhow::__private::format_err, error_message)]
fn c_open_accepts_only_the_expected_nonce_and_moves_only_on_success() {
    oracle::reset();
    let send_key: [u8; 32] = kani::any();
    let recv_key: [u8; 32] = kani::any();
    let c: u64 = kani::any();
    let r: u64 = kani::any();
    let mut s = end_in_state(any_role(), send_key, recv_key, c, r);
    let open_ok: bool = kani::any();
    unsafe { oracle::OPEN_OK = open_ok };
    let nonce: [u8; 12] = kani::any();
    let frame: [u8; 20] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 20);

    let res = s.decrypt(&frame[..len], &nonce);

    let calls = unsafe { oracle::OPEN_CALLS };
    let expected = session_nonce(r);
    assert!(s.send_counter == c);
    match &res {
        Ok(pt) => {
            assert!(nonce == expected);
            assert!(r < u64::MAX);
            assert!(len >= 16);
            assert!(open_ok);
            assert!(pt.len() + 16 == len);
            assert!(s.recv_counter == r + 1);
        }
        Err(_) => assert!(s.recv_counter == r),
    }
    if nonce != expected || r == u64::MAX {
        assert!(res.is_err());
        assert!(calls == 0);
    }
    if calls > 0 {
        assert!(calls == 1);
        assert!(unsafe { oracle::OPEN_KEY } == recv_key);
        assert!(unsafe { oracle::OPEN_NONCE } == expected);
        assert!(unsafe { oracle::OPEN_LEN } + 16 == len);
    }
    if nonce == expected && r < u64::MAX && len >= 16 {
        assert!(calls == 1);
        assert!(res.is_ok() == open_ok);
    }
    core::mem::forget(res);
}

/// `decrypt_and_verify` (what the gateway runs on every request) on any
/// frame up to 40 bytes, from any state, with any AEAD outcome and any
/// Falcon outcome: it never panics; a frame refused by the record layer
/// leaves the receive counter where it was and never reaches the signature
/// check; Ok only when the record layer accepted at the expected nonce and
/// the signature check, asked exactly once, said that the signature
/// verifies; and then the counter moved by exactly one. The one way to get
/// Err with the counter moved is a frame the AEAD accepted, i.e. one sealed
/// under this end's receiving key, which only the peer holds; the gateway
/// ends the connection on any Err.
///
/// Until 2026-11-12 this harness did not record what the stand-in for
/// Falcon answered, so "and the inner signature verified" was in this
/// comment and not in an assertion: a version of `decrypt_and_verify` that
/// ignored the answer passed it.
#[kani::proof]
#[kani::unwind(42)]
#[kani::stub(std::backtrace::Backtrace::capture, no_backtrace)]
#[kani::stub(::anyhow::__private::format_err, error_message)]
#[kani::stub(PqKeyExchange::verify_falcon, verify_falcon_any)]
fn c_open_and_verify_never_panics_and_moves_only_on_an_authenticated_frame() {
    oracle::reset();
    unsafe {
        FALCON_ASKED = 0;
        FALCON_SAID_YES = false;
    }
    let c: u64 = kani::any();
    let r: u64 = kani::any();
    let mut s = end_in_state(any_role(), [1; 32], [2; 32], c, r);
    let open_ok: bool = kani::any();
    unsafe { oracle::OPEN_OK = open_ok };
    let frame: [u8; 40] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 40);

    let res = s.decrypt_and_verify(&frame[..len]);

    let calls = unsafe { oracle::OPEN_CALLS };
    assert!(s.send_counter == c);
    let mut nonce = [0u8; 12];
    if len >= 12 {
        nonce.copy_from_slice(&frame[..12]);
    }
    let authenticated =
        len >= 12 + 16 && nonce == session_nonce(r) && r < u64::MAX && open_ok && calls == 1;
    if authenticated {
        assert!(s.recv_counter == r + 1);
    } else {
        assert!(res.is_err());
        assert!(s.recv_counter == r);
    }
    if res.is_ok() {
        assert!(authenticated);
        assert!(unsafe { FALCON_ASKED } == 1);
        assert!(unsafe { FALCON_SAID_YES });
    }
    if !authenticated {
        assert!(unsafe { FALCON_ASKED } == 0);
    }
    core::mem::forget(res);
}

// ── (d) role mapping and direction labels ───────────────────────────────────

/// What `derive_direction_keys` returns in the role-mapping proof: the two
/// keys the harness chose, whatever the session key and the version.
static mut CHOSEN_C2S: [u8; 32] = [0; 32];
static mut CHOSEN_S2C: [u8; 32] = [0; 32];

/// Stand-in for `zeroize::optimization_barrier`, which `DirectionKeys` runs
/// when it is dropped. The real one is an inline assembly comment: it
/// executes nothing, and is there so that the compiler cannot remove the
/// zeroing writes before it. Kani does not support inline assembly. The
/// zeroing writes themselves still run in the proof.
fn no_barrier<T: ?Sized>(_val: &T) {}

fn direction_keys_as_chosen(_session_key: &[u8; 32], _version: HandshakeVersion) -> DirectionKeys {
    unsafe {
        DirectionKeys {
            c2s: CHOSEN_C2S,
            s2c: CHOSEN_S2C,
        }
    }
}

/// Stand-in for `provider::current`, which `PqSession::new` asks for the
/// provider that takes its two record keys. The real one reads the process's
/// provider from a `OnceLock`, and std's `Once` uses `ptr_mask` on macOS,
/// which Kani does not support. This gives what the real one gives when
/// nothing was installed, which is how the gateway binary runs: the default
/// provider. Its `aead_key` is the code of src/provider.rs, unchanged.
fn the_default_provider() -> &'static dyn CryptoProvider {
    &ParaxiomPqc
}

/// For any session key, either handshake version and ANY pair of direction
/// keys, the two ends built by the real constructor `PqSession::new`:
/// - the client seals with the client-to-server key and the server opens
///   with it;
/// - the server seals with the server-to-client key and the client opens
///   with it;
/// - the roles are recorded as given and all four counters start at 0;
/// - when the two keys differ, no end opens with the key it seals with.
///
/// Which key is behind each record key is read from the model that stands in
/// for the cipher (`provider::proof_access::model_key`).
///
/// `derive_direction_keys` is replaced by the pair the harness chose, so this
/// is the role mapping alone. Which domain constant goes with which key, and
/// what HMAC-SHA3-256 makes of them, is not checked here: the known-answer
/// vectors pin it by running the real function
/// (`tests/vectors/gateway-session.json`). The harness of 2026-10-15
/// (`d_roles_map_the_direction_keys`) ran the real `derive_direction_keys`
/// under an XOR stand-in for the PRF and could not run on macOS: the domain
/// constants are `LazyLock` statics, and std's `Once` there uses `ptr_mask`,
/// which Kani does not support.
#[kani::proof]
#[kani::unwind(34)]
#[kani::stub(derive_direction_keys, direction_keys_as_chosen)]
#[kani::stub(crate::provider::current, the_default_provider)]
#[kani::stub(zeroize::optimization_barrier, no_barrier)]
#[kani::stub(std::backtrace::Backtrace::capture, no_backtrace)]
#[kani::stub(::anyhow::__private::format_err, error_message)]
fn d_each_end_seals_with_the_key_the_other_opens_with() {
    oracle::reset();
    let c2s: [u8; 32] = kani::any();
    let s2c: [u8; 32] = kani::any();
    unsafe {
        CHOSEN_C2S = c2s;
        CHOSEN_S2C = s2c;
    }
    let k: [u8; 32] = kani::any();
    let version = if kani::any() {
        HandshakeVersion::V2
    } else {
        HandshakeVersion::V3
    };
    let vk = vec![0u8; FALCON_512_VK_LEN];
    let client = match PqSession::new(&k, version, Role::Client, [0u8; 32], vk.clone()) {
        Ok(s) => s,
        Err(e) => {
            core::mem::forget(e);
            panic!("a verification key of the right length was refused");
        }
    };
    let server = match PqSession::new(&k, version, Role::Server, [0u8; 32], vk) {
        Ok(s) => s,
        Err(e) => {
            core::mem::forget(e);
            panic!("a verification key of the right length was refused");
        }
    };

    assert!(client.role() == Role::Client);
    assert!(server.role() == Role::Server);
    assert!(model_key(&client.send) == c2s);
    assert!(model_key(&server.recv) == c2s);
    assert!(model_key(&server.send) == s2c);
    assert!(model_key(&client.recv) == s2c);
    if c2s != s2c {
        assert!(model_key(&client.send) != model_key(&client.recv));
        assert!(model_key(&server.send) != model_key(&server.recv));
    }
    assert!(client.send_counter == 0 && client.recv_counter == 0);
    assert!(server.send_counter == 0 && server.recv_counter == 0);
}

// There is no harness for the direction domains any more. The one of
// 2026-10-15 (`d_direction_domains_are_distinct`) read four `LazyLock`
// statics, which Kani cannot open on macOS. Rewritten on 2026-11-12 to call
// `kdf::domain` on the four paths, it computes four fixed SHA3-256 constants
// and gave no verdict in 10 minutes 43 seconds. A fixed computation is what
// a unit test is for: `kdf::tests::every_listed_domain_is_distinct_and_stable`
// runs the code and compares all twenty registry domains.
