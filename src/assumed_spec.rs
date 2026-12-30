//! What Verus is told and does not check, in one place.
//!
//! The specifications Verus checks (`src/session_spec.rs` for the gateway
//! session, `src/relay_position_spec.rs` for the relay's record position,
//! `src/replay_spec.rs` for the hello replay guard) call code that Verus does
//! not read: the cipher, the functions that make an error value, the clock,
//! and two things of the standard library that Verus's own library leaves
//! out. This file says what is assumed of them, which is as little as
//! possible.
//!
//! Compiled only while Verus checks the crate
//! (`cargo verus verify --features verus --lib`); a normal build never sees
//! this file.
//!
//! Since 2026-11-14 it also says what is assumed of the signing layer, of the
//! Falcon check and of one more function of the standard library, for the
//! session's signed frames (`src/session_spec.rs`).

use crate::provider::{AeadError, AeadKey};
use std::collections::VecDeque;
use std::time::{Duration, Instant};
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialOrdSpec;
use vstd::std_specs::hash::obeys_key_model;

verus! {

/// The provider's record key: Verus knows the type exists and nothing of
/// what is inside.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExAeadKey(AeadKey);

/// The cipher's refusal, and the error type the session code returns: types
/// Verus knows exist, and nothing of what is inside.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExAeadError(AeadError);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExAnyhowError(anyhow::Error);

/// What the `anyhow!` macro calls to make an error out of a message. Nothing
/// is assumed about the error it makes. The two names are private to
/// `anyhow`: if a later version of it calls something else, Verus stops here
/// and says so.
pub assume_specification[ anyhow::__private::format_err ](args: core::fmt::Arguments<'_>) -> anyhow::Error;

pub assume_specification[ anyhow::__private::must_use ](error: anyhow::Error) -> anyhow::Error;

// ── For the session's signed frames ─────────────────────────────────────────

/// A handle on a signing key, held by the provider: a type Verus knows
/// exists, and nothing of what is inside.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExKeyHandle(crate::provider::KeyHandle);

/// Which signature is being made (`src/signing.rs`). Verus reads the list of
/// its values, to say which one a session end uses.
#[verifier::external_type_specification]
pub struct ExSignSite(crate::signing::SignSite);

/// "`sig` is what the signing layer answered when asked to sign `msg` with
/// `key`, as the signature of `site`." Nothing is said about this relation:
/// it has no definition and no property. It gives the answer a name.
pub uninterp spec fn signed_by(
    key: crate::provider::KeyHandle,
    msg: Seq<u8>,
    site: crate::signing::SignSite,
    sig: Seq<u8>,
) -> bool;

/// The signing layer. Nothing is assumed about what it answers: it may
/// succeed or fail, with any bytes. When it succeeds, its answer is named.
pub assume_specification[ crate::signing::sign ](
    key: &crate::provider::KeyHandle,
    msg: &[u8],
    site: crate::signing::SignSite,
) -> (r: anyhow::Result<Vec<u8>>)
    ensures
        r matches Ok(sig) ==> signed_by(*key, msg@, site, sig@),
;

/// "The Falcon check answered yes for `msg` and `sig` under the key `vk`."
/// No definition and no property either: in particular nothing says that a
/// signature accepted was made by the holder of the key. That is what the
/// signature scheme is for, and Verus is not asked about it.
pub uninterp spec fn falcon_check_said_yes(vk: Seq<u8>, msg: Seq<u8>, sig: Seq<u8>) -> bool;

/// The Falcon check. Nothing is assumed about what it answers. When it
/// answers yes, that answer is named.
pub assume_specification[ crate::crypto::PqKeyExchange::verify_falcon ](
    msg: &[u8],
    sig_bytes: &[u8],
    vk_bytes: &[u8],
) -> (r: anyhow::Result<bool>)
    ensures
        r matches Ok(true) ==> falcon_check_said_yes(vk_bytes@, msg@, sig_bytes@),
;

/// A copy of a slice as a vector has the same length, and each element is a
/// clone of the one at its place (for bytes: the same byte). Verus's library
/// states the other slice functions used here and leaves this one out.
pub assume_specification<T: Clone>[ <[T]>::to_vec ](s: &[T]) -> (v: Vec<T>)
    ensures
        v@.len() == s@.len(),
        forall|i: int| 0 <= i < s@.len() ==> cloned(#[trigger] s@[i], v@[i]),
;

// ── The cipher ──────────────────────────────────────────────────────────────

/// "`frame` is what the cipher answered when asked to seal `plaintext` under
/// `key` and `nonce`." Nothing is said about this relation: it has no
/// definition and no property. It only gives the cipher's answer a name, so
/// that a specification can say which call a frame came out of.
pub uninterp spec fn sealed_by(key: AeadKey, nonce: Seq<u8>, plaintext: Seq<u8>, frame: Seq<u8>) -> bool;

/// The same for opening: "`plaintext` is what the cipher answered when asked
/// to open `frame` under `key` and `nonce`."
pub uninterp spec fn opened_by(key: AeadKey, nonce: Seq<u8>, frame: Seq<u8>, plaintext: Seq<u8>) -> bool;

/// The cipher, sealing. Nothing is assumed about what it answers: it may
/// succeed or fail, with any bytes. When it succeeds, its answer is named.
pub assume_specification[ AeadKey::seal ](key: &AeadKey, nonce: &[u8; 12], plaintext: &[u8]) -> (r: Result<Vec<u8>, AeadError>)
    ensures
        r matches Ok(frame) ==> sealed_by(*key, nonce@, plaintext@, frame@),
;

/// The cipher, opening. Nothing is assumed about what it answers either.
pub assume_specification[ AeadKey::open ](key: &AeadKey, nonce: &[u8; 12], ciphertext: &[u8]) -> (r: Result<Vec<u8>, AeadError>)
    ensures
        r matches Ok(plaintext) ==> opened_by(*key, nonce@, ciphertext@, plaintext@),
;

// ── For the hello replay guard ──────────────────────────────────────────────

/// A reading of the monotonic clock: a type Verus knows exists, and nothing
/// of what is inside. (A length of time, `Duration`, is declared the same way
/// by Verus's own library.)
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInstant(Instant);

/// "The time from `earlier` to `now`, as the clock's own subtraction gives
/// it." Nothing is said about this function: it has no definition and no
/// property. In particular nothing says that a later reading gives a longer
/// time. It only gives the clock's answer a name, so that a specification can
/// say which two readings an age was taken from.
pub uninterp spec fn elapsed(now: Instant, earlier: Instant) -> Duration;

/// The clock's subtraction. All that is assumed: it answers the same for the
/// same two readings.
pub assume_specification[ Instant::duration_since ](now: &Instant, earlier: Instant) -> (d: Duration)
    ensures
        d == elapsed(*now, earlier),
;

/// Comparing two lengths of time. All that is assumed: the comparison
/// answers the same for the same two lengths. (In Verus's words, a
/// `Duration` "obeys" the specification of its order; that specification has
/// no definition here, so the sentence says no more than that.)
pub proof fn two_durations_compare_by_value()
    ensures
        <Duration as PartialOrdSpec>::obeys_partial_cmp_spec(),
{
    admit();
}

/// A hello identifier, 32 bytes, as a key of the standard hash map: two
/// identifiers are the same key exactly when their bytes are the same, and
/// one identifier always hashes to the same value. Verus's library states
/// this for the number types and asks for this assumption for any other
/// key.
pub proof fn a_hello_identifier_is_a_plain_key()
    ensures
        obeys_key_model::<[u8; 32]>(),
{
    admit();
}

/// The standard queue's `front`: its first element, or nothing when the
/// queue is empty. Verus's library states the queue's other functions and
/// leaves this one out.
pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::front ](v: &VecDeque<T, A>) -> (r: Option<&T>)
    ensures
        match r {
            Some(first) => v@.len() > 0 && *first == v@[0],
            None => v@.len() == 0,
        },
;

} // verus!
