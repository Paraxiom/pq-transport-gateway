//! What the gateway session code is specified to do, in the language of
//! Verus, and the proofs Verus checks about it.
//!
//! Compiled only while Verus checks the crate
//! (`cargo verus verify --features verus --lib`); a normal build never sees
//! this file. See `formal/VERUS-SESSION-RESULTS-2026-11-13.md` for what was
//! run and what it shows, and `formal/VERUS-FRAMING-RESULTS-2026-11-14.md`
//! for the two functions that sign and frame. What Verus is told without
//! checking it (the cipher, the signing layer, the signature check, the error
//! values) is in `src/assumed_spec.rs`.

use super::{PqSession, Role};
use crate::assumed_spec::{falcon_check_said_yes, opened_by, sealed_by, signed_by};
use crate::provider::{AeadKey, KeyHandle};
use crate::signing::SignSite;
use vstd::prelude::*;

verus! {

// ── The nonce ───────────────────────────────────────────────────────────────

/// The nonce of the frame at position `c` in one direction: four zero bytes,
/// then `c` with its most significant byte first.
pub open spec fn nonce_of(c: u64) -> Seq<u8> {
    seq![
        0u8, 0u8, 0u8, 0u8,
        (c >> 56) as u8, (c >> 48) as u8, (c >> 40) as u8, (c >> 32) as u8,
        (c >> 24) as u8, (c >> 16) as u8, (c >> 8) as u8, c as u8,
    ]
}

/// Two positions with the same nonce are the same position.
pub proof fn nonce_of_is_injective(a: u64, b: u64)
    requires
        nonce_of(a) == nonce_of(b),
    ensures
        a == b,
{
    let na = nonce_of(a);
    let nb = nonce_of(b);
    assert(na[4] == nb[4] && na[5] == nb[5] && na[6] == nb[6] && na[7] == nb[7]
        && na[8] == nb[8] && na[9] == nb[9] && na[10] == nb[10] && na[11] == nb[11]);
    assert(a == b) by (bit_vector)
        requires
            (a >> 56) as u8 == (b >> 56) as u8,
            (a >> 48) as u8 == (b >> 48) as u8,
            (a >> 40) as u8 == (b >> 40) as u8,
            (a >> 32) as u8 == (b >> 32) as u8,
            (a >> 24) as u8 == (b >> 24) as u8,
            (a >> 16) as u8 == (b >> 16) as u8,
            (a >> 8) as u8 == (b >> 8) as u8,
            a as u8 == b as u8,
    ;
}

// ── The length field of a signed frame ─────────────────────────────────────

/// The four bytes of a length, most significant first.
pub open spec fn be32_of(n: u32) -> Seq<u8> {
    seq![(n >> 24) as u8, (n >> 16) as u8, (n >> 8) as u8, n as u8]
}

/// Four bytes read as a length and written again are the same four bytes.
pub proof fn four_bytes_are_one_length(b0: u8, b1: u8, b2: u8, b3: u8)
    ensures
        be32_of(((b0 as u32) << 24) | ((b1 as u32) << 16) | ((b2 as u32) << 8) | (b3 as u32))
            == seq![b0, b1, b2, b3],
{
    let n = ((b0 as u32) << 24) | ((b1 as u32) << 16) | ((b2 as u32) << 8) | (b3 as u32);
    assert((n >> 24) as u8 == b0 && (n >> 16) as u8 == b1 && (n >> 8) as u8 == b2 && n as u8 == b3)
        by (bit_vector)
        requires
            n == ((b0 as u32) << 24) | ((b1 as u32) << 16) | ((b2 as u32) << 8) | (b3 as u32),
    ;
    assert(be32_of(n) =~= seq![b0, b1, b2, b3]);
}

/// Two lengths with the same four bytes are the same length.
pub proof fn be32_of_is_injective(a: u32, b: u32)
    requires
        be32_of(a) == be32_of(b),
    ensures
        a == b,
{
    let fa = be32_of(a);
    let fb = be32_of(b);
    assert(fa[0] == fb[0] && fa[1] == fb[1] && fa[2] == fb[2] && fa[3] == fb[3]);
    assert(a == b) by (bit_vector)
        requires
            (a >> 24) as u8 == (b >> 24) as u8,
            (a >> 16) as u8 == (b >> 16) as u8,
            (a >> 8) as u8 == (b >> 8) as u8,
            a as u8 == b as u8,
    ;
}

// ── A signed frame ──────────────────────────────────────────────────────────

/// What goes under the cipher for a signed frame: the length of the data on
/// four bytes, the data, the signature. Meant for data whose length fits the
/// four bytes; `sign_and_encrypt` refuses any other.
pub open spec fn signed_payload(data: Seq<u8>, sig: Seq<u8>) -> Seq<u8> {
    be32_of(data.len() as u32) + data + sig
}

/// A signed payload is taken apart one way only: two that are equal carry
/// the same data and the same signature.
pub proof fn a_signed_payload_reads_one_way(d1: Seq<u8>, s1: Seq<u8>, d2: Seq<u8>, s2: Seq<u8>)
    requires
        d1.len() <= u32::MAX,
        d2.len() <= u32::MAX,
        signed_payload(d1, s1) == signed_payload(d2, s2),
    ensures
        d1 == d2,
        s1 == s2,
{
    let p1 = signed_payload(d1, s1);
    let p2 = signed_payload(d2, s2);
    assert(p1.subrange(0, 4) =~= be32_of(d1.len() as u32));
    assert(p2.subrange(0, 4) =~= be32_of(d2.len() as u32));
    be32_of_is_injective(d1.len() as u32, d2.len() as u32);
    assert(d1 =~= p1.subrange(4, 4 + d1.len() as int));
    assert(d2 =~= p2.subrange(4, 4 + d2.len() as int));
    assert(s1 =~= p1.subrange(4 + d1.len() as int, p1.len() as int));
    assert(s2 =~= p2.subrange(4 + d2.len() as int, p2.len() as int));
}

/// Which signature a session end makes: a key response at the server end, a
/// request at the client end.
pub open spec fn site_of(role: Role) -> SignSite {
    match role {
        Role::Server => SignSite::GatewayKeyResponse,
        Role::Client => SignSite::GatewayClientRequest,
    }
}

/// "`out` is the nonce of this position, then what the cipher answered when
/// asked to seal, under `send_key` and that nonce, the signed payload of
/// `data` with a signature the signing layer made for `data` with `key` at
/// `site`."
pub open spec fn sealed_as_signed(
    send_key: AeadKey,
    position: u64,
    key: KeyHandle,
    site: SignSite,
    data: Seq<u8>,
    out: Seq<u8>,
) -> bool {
    exists|sig: Seq<u8>, frame: Seq<u8>|
        {
            &&& signed_by(key, data, site, sig)
            &&& #[trigger] sealed_by(send_key, nonce_of(position), signed_payload(data, sig), frame)
            &&& out == nonce_of(position) + frame
        }
}

/// "The cipher opened `body`, under `recv_key` and the nonce of this
/// position, to the signed payload of `data` with some signature, and the
/// Falcon check answered yes for `data` and that signature under
/// `peer_key`."
pub open spec fn opened_as_signed(
    recv_key: AeadKey,
    position: u64,
    body: Seq<u8>,
    peer_key: Seq<u8>,
    data: Seq<u8>,
) -> bool {
    exists|sig: Seq<u8>|
        {
            &&& opened_by(recv_key, nonce_of(position), body, signed_payload(data, sig))
            &&& #[trigger] falcon_check_said_yes(peer_key, data, sig)
        }
}

// ── What a session shows of itself to a specification ──────────────────────
//
// Six views of a session's fields. `open(super)`: their bodies are read by
// `src/crypto.rs`, where the fields live, and by nothing outside it.

impl PqSession {
    /// How many frames this end has sealed.
    pub open(super) spec fn sealed(&self) -> u64 {
        self.send_counter
    }

    /// How many frames this end has accepted.
    pub open(super) spec fn accepted(&self) -> u64 {
        self.recv_counter
    }

    /// The key this end seals with.
    pub open(super) spec fn send_key(&self) -> AeadKey {
        self.send
    }

    /// The key this end opens with.
    pub open(super) spec fn recv_key(&self) -> AeadKey {
        self.recv
    }

    /// Which end of the session this is.
    pub open(super) spec fn spec_role(&self) -> Role {
        self.role
    }

    /// The peer's Falcon verification key, as the session holds it.
    pub open(super) spec fn peer_key(&self) -> Seq<u8> {
        self.remote_falcon_pk@
    }
}

// ── A run of any length ─────────────────────────────────────────────────────

/// One call the holder of a session can make on its record layer.
pub enum Call {
    /// Seal this plaintext.
    Seal(Vec<u8>),
    /// Open this frame, which came with this nonce.
    Open(Vec<u8>, [u8; 12]),
    /// Sign this data and seal it (`sign_and_encrypt`).
    SealSigned(Vec<u8>),
    /// Open this signed frame, nonce in front (`decrypt_and_verify`).
    OpenSigned(Vec<u8>),
}

/// What a run did: the nonces of the frames this end produced, in order, and
/// the nonces of the frames the cipher opened for it, in order. A signed
/// frame the cipher opened counts here even when what was inside was then
/// refused (a length that does not fit, a signature the check did not
/// accept): its position is used up all the same.
pub ghost struct RunRecord {
    pub produced: Seq<Seq<u8>>,
    pub accepted: Seq<Seq<u8>>,
}

/// Any run on one end of a session: any number of calls, in any order, of
/// the four functions (the two that seal and open, the two that sign and
/// frame around them), with any plaintexts, data, frames and nonces, from any
/// state, the cipher, the signing layer and the signature check answering
/// what they like each time.
///
/// Verus checks the `ensures` below for every such run, whatever its length:
///
/// - the two keys are the ones the run started with;
/// - the n-th frame this end produced carries the nonce of position
///   (start + n), so no two frames it produced carry the same nonce;
/// - the n-th frame the cipher opened for it carried the nonce of position
///   (start + n), so no nonce was accepted twice and none out of order.
///
/// (start + n) never passes the last counter value: the line that gives the
/// counter at the end of the run says so, the counter being a u64.
///
/// This function is the statement of that property. Nothing calls it.
#[allow(dead_code)]
pub fn any_run(s: &mut PqSession, signing_key: &KeyHandle, script: Vec<Call>) -> (run: Ghost<
    RunRecord,
>)
    ensures
        final(s).send_key() == old(s).send_key(),
        final(s).recv_key() == old(s).recv_key(),
        final(s).sealed() == old(s).sealed() + run@.produced.len(),
        forall|n: int| 0 <= n < run@.produced.len() ==>
            #[trigger] run@.produced[n] == nonce_of((old(s).sealed() + n) as u64),
        forall|m: int, n: int| 0 <= m < n < run@.produced.len() ==>
            run@.produced[m] != run@.produced[n],
        final(s).accepted() == old(s).accepted() + run@.accepted.len(),
        forall|n: int| 0 <= n < run@.accepted.len() ==>
            #[trigger] run@.accepted[n] == nonce_of((old(s).accepted() + n) as u64),
        forall|m: int, n: int| 0 <= m < n < run@.accepted.len() ==>
            run@.accepted[m] != run@.accepted[n],
{
    let ghost sealed_at_start = s.sealed();
    let ghost accepted_at_start = s.accepted();
    let ghost mut produced: Seq<Seq<u8>> = Seq::empty();
    let ghost mut accepted: Seq<Seq<u8>> = Seq::empty();
    let mut i: usize = 0;
    while i < script.len()
        invariant
            i <= script.len(),
            s.send_key() == old(s).send_key(),
            s.recv_key() == old(s).recv_key(),
            s.sealed() == sealed_at_start + produced.len(),
            forall|n: int| 0 <= n < produced.len() ==>
                #[trigger] produced[n] == nonce_of((sealed_at_start + n) as u64),
            forall|m: int, n: int| 0 <= m < n < produced.len() ==> produced[m] != produced[n],
            s.accepted() == accepted_at_start + accepted.len(),
            forall|n: int| 0 <= n < accepted.len() ==>
                #[trigger] accepted[n] == nonce_of((accepted_at_start + n) as u64),
            forall|m: int, n: int| 0 <= m < n < accepted.len() ==> accepted[m] != accepted[n],
        decreases script.len() - i,
    {
        match &script[i] {
            Call::Seal(plaintext) => {
                let r = s.encrypt(plaintext.as_slice());
                if let Ok((_, nonce)) = r {
                    proof {
                        // The new nonce is the one of a position no earlier
                        // frame had, so it differs from each of theirs.
                        assert forall|m: int| 0 <= m < produced.len() implies produced[m] != nonce@ by {
                            if produced[m] == nonce@ {
                                nonce_of_is_injective(
                                    (sealed_at_start + m) as u64,
                                    (sealed_at_start + produced.len()) as u64,
                                );
                            }
                        }
                        produced = produced.push(nonce@);
                    }
                }
            },
            Call::Open(frame, nonce) => {
                let r = s.decrypt(frame.as_slice(), nonce);
                if r.is_ok() {
                    proof {
                        assert forall|m: int| 0 <= m < accepted.len() implies accepted[m] != nonce@ by {
                            if accepted[m] == nonce@ {
                                nonce_of_is_injective(
                                    (accepted_at_start + m) as u64,
                                    (accepted_at_start + accepted.len()) as u64,
                                );
                            }
                        }
                        accepted = accepted.push(nonce@);
                    }
                }
            },
            Call::SealSigned(data) => {
                let r = s.sign_and_encrypt(data.as_slice(), signing_key);
                if r.is_ok() {
                    proof {
                        // The frame carries the nonce of the position the
                        // session stood at, as for a plain seal.
                        let nonce = nonce_of((sealed_at_start + produced.len()) as u64);
                        assert forall|m: int| 0 <= m < produced.len() implies produced[m] != nonce by {
                            if produced[m] == nonce {
                                nonce_of_is_injective(
                                    (sealed_at_start + m) as u64,
                                    (sealed_at_start + produced.len()) as u64,
                                );
                            }
                        }
                        produced = produced.push(nonce);
                    }
                }
            },
            Call::OpenSigned(frame) => {
                let ghost before = s.accepted();
                let _r = s.decrypt_and_verify(frame.as_slice());
                proof {
                    // The position moved exactly when the cipher opened the
                    // frame, whatever was then made of what was inside.
                    if s.accepted() != before {
                        let nonce = nonce_of(before);
                        assert forall|m: int| 0 <= m < accepted.len() implies accepted[m] != nonce by {
                            if accepted[m] == nonce {
                                nonce_of_is_injective(
                                    (accepted_at_start + m) as u64,
                                    (accepted_at_start + accepted.len()) as u64,
                                );
                            }
                        }
                        accepted = accepted.push(nonce);
                    }
                }
            },
        }
        i += 1;
    }
    Ghost(RunRecord { produced, accepted })
}

} // verus!
