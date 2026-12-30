//! What the relay's record position is specified to do, in the language of
//! Verus, and the proofs Verus checks about it.
//!
//! Compiled only while Verus checks the crate
//! (`cargo verus verify --features verus --lib`); a normal build never sees
//! this file. See `formal/VERUS-RELAY-RESULTS-2026-11-13.md` for what was run
//! and what it shows. What Verus is told without checking it (the cipher) is
//! in `src/assumed_spec.rs`.

use super::Position;
use crate::provider::AeadKey;
use vstd::prelude::*;

verus! {

// ── The nonce ───────────────────────────────────────────────────────────────

/// The nonce of the record at position (`epoch`, `counter`): the epoch on
/// four bytes, then the counter on eight, each with its most significant
/// byte first.
pub open spec fn relay_nonce_of(epoch: u32, counter: u64) -> Seq<u8> {
    seq![
        (epoch >> 24) as u8, (epoch >> 16) as u8, (epoch >> 8) as u8, epoch as u8,
        (counter >> 56) as u8, (counter >> 48) as u8, (counter >> 40) as u8, (counter >> 32) as u8,
        (counter >> 24) as u8, (counter >> 16) as u8, (counter >> 8) as u8, counter as u8,
    ]
}

/// Two positions with the same nonce are the same position.
pub proof fn relay_nonce_of_is_injective(e1: u32, c1: u64, e2: u32, c2: u64)
    requires
        relay_nonce_of(e1, c1) == relay_nonce_of(e2, c2),
    ensures
        e1 == e2,
        c1 == c2,
{
    let a = relay_nonce_of(e1, c1);
    let b = relay_nonce_of(e2, c2);
    assert(a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]);
    assert(a[4] == b[4] && a[5] == b[5] && a[6] == b[6] && a[7] == b[7]
        && a[8] == b[8] && a[9] == b[9] && a[10] == b[10] && a[11] == b[11]);
    assert(e1 == e2) by (bit_vector)
        requires
            (e1 >> 24) as u8 == (e2 >> 24) as u8,
            (e1 >> 16) as u8 == (e2 >> 16) as u8,
            (e1 >> 8) as u8 == (e2 >> 8) as u8,
            e1 as u8 == e2 as u8,
    ;
    assert(c1 == c2) by (bit_vector)
        requires
            (c1 >> 56) as u8 == (c2 >> 56) as u8,
            (c1 >> 48) as u8 == (c2 >> 48) as u8,
            (c1 >> 40) as u8 == (c2 >> 40) as u8,
            (c1 >> 32) as u8 == (c2 >> 32) as u8,
            (c1 >> 24) as u8 == (c2 >> 24) as u8,
            (c1 >> 16) as u8 == (c2 >> 16) as u8,
            (c1 >> 8) as u8 == (c2 >> 8) as u8,
            c1 as u8 == c2 as u8,
    ;
}

// ── What a position shows of itself to a specification ─────────────────────
//
// Two views of the private fields. `open(super)`: their bodies are read by
// `src/relay_position.rs`, where the fields live, and by nothing outside it.

impl Position {
    /// The ratchet generation.
    pub open(super) spec fn spec_epoch(&self) -> u32 {
        self.epoch
    }

    /// Records sealed or opened in this epoch.
    pub open(super) spec fn spec_counter(&self) -> u64 {
        self.counter
    }

    /// How far along a position is, as one number: a later position has a
    /// larger one. An epoch weighs more than any counter.
    pub open spec fn rank(&self) -> int {
        rank_of(self.spec_epoch(), self.spec_counter())
    }
}

/// The rank of position (`epoch`, `counter`).
pub open spec fn rank_of(epoch: u32, counter: u64) -> int {
    epoch as int * 0x1_0000_0000_0000_0000 + counter as int
}

// ── Any calls, in any order ─────────────────────────────────────────────────

/// One call the relay can make on a position.
pub enum Call {
    /// Seal this body under the key with this number in the list.
    Seal(usize, Vec<u8>),
    /// Open this record, which came with this nonce, under the key with
    /// this number.
    Open(usize, [u8; 12], Vec<u8>),
    /// Say that a record was opened and acted on.
    Opened,
    /// Ratchet.
    NextEpoch,
}

/// Any calls on one position: any number of them, in any order, with any
/// bodies, records, nonces and keys, from any position, the cipher answering
/// what it likes each time.
///
/// Verus checks the `ensures` below for every such run, whatever its length:
///
/// - the position never moves back;
/// - the n-th record sealed carries the nonce of a position, those
///   positions come in strictly increasing order, and so no two records
///   sealed carry the same nonce. That holds across epochs and whatever
///   key each record was sealed under.
///
/// This function is the statement of that property. Nothing calls it.
#[allow(dead_code)]
pub fn any_calls(p: &mut Position, keys: &Vec<AeadKey>, script: Vec<Call>) -> (sealed: Ghost<Seq<Seq<u8>>>)
    ensures
        old(p).rank() <= final(p).rank(),
        forall|m: int, n: int| 0 <= m < n < sealed@.len() ==> sealed@[m] != sealed@[n],
{
    // Where each sealed record stood, beside its nonce.
    let ghost mut at: Seq<(u32, u64)> = Seq::empty();
    let ghost mut nonces: Seq<Seq<u8>> = Seq::empty();
    let mut i: usize = 0;
    while i < script.len()
        invariant
            i <= script.len(),
            old(p).rank() <= p.rank(),
            at.len() == nonces.len(),
            // each record sealed so far carries the nonce of where it stood
            forall|n: int| 0 <= n < nonces.len() ==>
                #[trigger] nonces[n] == relay_nonce_of(at[n].0, at[n].1),
            // and it stood strictly before where the position is now
            forall|n: int| 0 <= n < at.len() ==> rank_of(#[trigger] at[n].0, at[n].1) < p.rank(),
            // so no two of them are equal
            forall|m: int, n: int| 0 <= m < n < nonces.len() ==> nonces[m] != nonces[n],
        decreases script.len() - i,
    {
        let ghost epoch_before = p.spec_epoch();
        let ghost counter_before = p.spec_counter();
        match &script[i] {
            Call::Seal(key, body) => {
                if *key < keys.len() {
                    let r = p.seal_next(&keys[*key], body.as_slice());
                    if let Ok((nonce, _)) = r {
                        proof {
                            // Every earlier record stood strictly before
                            // this position, so its nonce is another one.
                            assert forall|m: int| 0 <= m < nonces.len() implies nonces[m] != nonce@ by {
                                if nonces[m] == nonce@ {
                                    relay_nonce_of_is_injective(
                                        at[m].0,
                                        at[m].1,
                                        epoch_before,
                                        counter_before,
                                    );
                                }
                            }
                            at = at.push((epoch_before, counter_before));
                            nonces = nonces.push(nonce@);
                        }
                    }
                }
            },
            Call::Open(key, nonce, record) => {
                if *key < keys.len() {
                    let _ = p.open_expected(&keys[*key], nonce, record.as_slice());
                }
            },
            Call::Opened => {
                let _ = p.record_opened();
            },
            Call::NextEpoch => {
                let _ = p.enter_next_epoch();
            },
        }
        i += 1;
    }
    Ghost(nonces)
}

// ── A receiver that keeps the rule ──────────────────────────────────────────

/// What a receiver does with what arrives.
pub enum Arrival {
    /// A record, with the nonce it came with, to open under the key with
    /// this number.
    Record(usize, [u8; 12], Vec<u8>),
    /// A ratchet, between two records.
    NextEpoch,
}

/// A receiver that keeps the relay's rule: after each record it accepted it
/// says so once (`record_opened`), and it stops for good if that step is
/// refused. Any arrivals, in any order, with any nonces, records and keys,
/// from any position.
///
/// Verus checks that the records it accepted came with nonces that are
/// pairwise different: no nonce is accepted twice, so a record replayed is
/// refused, across epochs too.
///
/// The rule itself (one `record_opened` for each record accepted) is the
/// relay's to keep, in code Verus does not read; this says what follows
/// from it. Nothing calls this function.
#[allow(dead_code)]
pub fn any_arrivals(p: &mut Position, keys: &Vec<AeadKey>, arrivals: Vec<Arrival>) -> (accepted: Ghost<Seq<Seq<u8>>>)
    ensures
        old(p).rank() <= final(p).rank(),
        forall|m: int, n: int| 0 <= m < n < accepted@.len() ==> accepted@[m] != accepted@[n],
{
    let ghost mut at: Seq<(u32, u64)> = Seq::empty();
    let ghost mut nonces: Seq<Seq<u8>> = Seq::empty();
    let mut i: usize = 0;
    while i < arrivals.len()
        invariant
            i <= arrivals.len(),
            old(p).rank() <= p.rank(),
            at.len() == nonces.len(),
            forall|n: int| 0 <= n < nonces.len() ==>
                #[trigger] nonces[n] == relay_nonce_of(at[n].0, at[n].1),
            forall|n: int| 0 <= n < at.len() ==> rank_of(#[trigger] at[n].0, at[n].1) < p.rank(),
            forall|m: int, n: int| 0 <= m < n < nonces.len() ==> nonces[m] != nonces[n],
        decreases arrivals.len() - i,
    {
        let ghost epoch_before = p.spec_epoch();
        let ghost counter_before = p.spec_counter();
        match &arrivals[i] {
            Arrival::Record(key, nonce, record) => {
                if *key < keys.len() {
                    let r = p.open_expected(&keys[*key], nonce, record.as_slice());
                    if r.is_ok() {
                        // The rule: say so once, and stop if that is refused.
                        let moved = p.record_opened();
                        proof {
                            assert forall|m: int| 0 <= m < nonces.len() implies nonces[m] != nonce@ by {
                                if nonces[m] == nonce@ {
                                    relay_nonce_of_is_injective(
                                        at[m].0,
                                        at[m].1,
                                        epoch_before,
                                        counter_before,
                                    );
                                }
                            }
                        }
                        if moved.is_err() {
                            // Accepted, and the last record this receiver
                            // takes: it stops here.
                            proof {
                                nonces = nonces.push(nonce@);
                            }
                            return Ghost(nonces);
                        }
                        proof {
                            at = at.push((epoch_before, counter_before));
                            nonces = nonces.push(nonce@);
                        }
                    }
                }
            },
            Arrival::NextEpoch => {
                let _ = p.enter_next_epoch();
            },
        }
        i += 1;
    }
    Ghost(nonces)
}

} // verus!
