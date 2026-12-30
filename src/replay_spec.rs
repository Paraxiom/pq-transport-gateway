//! What the hello replay guard is specified to do, in the language of Verus,
//! and the proofs Verus checks about it.
//!
//! Compiled only while Verus checks the crate
//! (`cargo verus verify --features verus --lib`); a normal build never sees
//! this file. See `formal/VERUS-REPLAY-RESULTS-2026-11-13.md` for what was
//! run and what it shows. What Verus is told without checking it (the clock,
//! the queue's `front`, the identifier as a key of the map) is in
//! `src/assumed_spec.rs`.
//!
//! The specification is the step of the model in
//! `lean/PQTGProofs/ReplayGuard.lean`, written again here: `swept` is its
//! `sweep`, `step` is its `step` once the timestamp check has passed (that
//! check is the caller's, `proxy::admit_hello_v3`, and is not in this file).
//! The two texts are short and are meant to be read side by side.

use super::{ReplayGuard, Verdict};
use crate::assumed_spec::elapsed;
use std::time::{Duration, Instant};
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialOrdSpec;
use vstd::std_specs::hash::obeys_key_model;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

// ── The model ───────────────────────────────────────────────────────────────

/// One thing the guard remembers: a hello identifier and the clock reading
/// of its first sight.
pub type Entry = ([u8; 32], Instant);

/// Whether an entry first seen at `seen_at` is still inside the window at
/// the reading `now`: what the guard's own test,
/// `now.duration_since(seen_at) < window`, answers.
pub open spec fn inside(now: Instant, seen_at: Instant, window: Duration) -> bool {
    elapsed(now, seen_at).partial_cmp_spec(&window) == Some(core::cmp::Ordering::Less)
}

/// The model's sweep: entries leave from the front for as long as the front
/// one is no longer inside the window. It stops at the first entry that is
/// still inside, whatever comes behind it.
pub open spec fn swept(entries: Seq<Entry>, now: Instant, window: Duration) -> Seq<Entry>
    decreases entries.len(),
{
    if entries.len() > 0 && !inside(now, entries[0].1, window) {
        swept(entries.subrange(1, entries.len() as int), now, window)
    } else {
        entries
    }
}

/// Whether an identifier is among the entries.
pub open spec fn holds(entries: Seq<Entry>, id: [u8; 32]) -> bool {
    exists|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).0 == id
}

/// The model's step, for an identifier presented at the reading `now`:
/// sweep; then a replay if the identifier is among what is left, a refusal
/// if what is left has reached the cap, and otherwise a first sight, which
/// is remembered at the back with this reading.
pub open spec fn step(
    entries: Seq<Entry>,
    cap: usize,
    window: Duration,
    id: [u8; 32],
    now: Instant,
) -> (Seq<Entry>, Verdict) {
    let left = swept(entries, now, window);
    if holds(left, id) {
        (left, Verdict::Replay)
    } else if cap <= left.len() {
        (left, Verdict::Full)
    } else {
        (left.push((id, now)), Verdict::Fresh)
    }
}

/// The model over a run of presentations, each an identifier and a reading:
/// the entries at the end, and the verdicts in order.
pub open spec fn run(
    entries: Seq<Entry>,
    cap: usize,
    window: Duration,
    presentations: Seq<Entry>,
) -> (Seq<Entry>, Seq<Verdict>)
    decreases presentations.len(),
{
    if presentations.len() == 0 {
        (entries, Seq::empty())
    } else {
        let so_far = run(entries, cap, window, presentations.drop_last());
        let last = step(so_far.0, cap, window, presentations.last().0, presentations.last().1);
        (last.0, so_far.1.push(last.1))
    }
}

// ── The guard, as Verus sees it ─────────────────────────────────────────────

impl ReplayGuard {
    /// The map and the queue say the same thing: every entry of the queue is
    /// in the map with its reading, no identifier is in the queue twice, the
    /// map holds nothing the queue does not, and so the two have the same
    /// number of entries. The first two lines carry the two assumptions about
    /// the map's key and the comparison of two lengths of time
    /// (`src/assumed_spec.rs`).
    pub open(super) spec fn wf(&self) -> bool {
        &&& obeys_key_model::<[u8; 32]>()
        &&& <Duration as PartialOrdSpec>::obeys_partial_cmp_spec()
        &&& forall|i: int|
            0 <= i < self.order@.len() ==> self.seen@.contains_key((#[trigger] self.order@[i]).0)
                && self.seen@[self.order@[i].0] == self.order@[i].1
        &&& forall|i: int, j: int|
            0 <= i < j < self.order@.len() ==> (#[trigger] self.order@[i]).0 != (
            #[trigger] self.order@[j]).0
        &&& forall|k: [u8; 32]| #[trigger] self.seen@.contains_key(k) ==> holds(self.order@, k)
        &&& self.seen@.len() == self.order@.len()
    }

    /// What the guard remembers, oldest first: the queue.
    pub open(super) spec fn entries(&self) -> Seq<Entry> {
        self.order@
    }

    /// The most entries the guard keeps.
    pub open(super) spec fn cap(&self) -> usize {
        self.max_entries
    }

    /// How long the guard remembers.
    pub open(super) spec fn spec_window(&self) -> Duration {
        self.window
    }
}

// ── The two steps that change the map and the queue ─────────────────────────

/// The oldest entry has left the queue and the map: the two still say the
/// same thing.
pub(super) proof fn forgot_the_oldest(before: ReplayGuard, after: ReplayGuard)
    requires
        before.wf(),
        before.order@.len() > 0,
        after.order@ == before.order@.subrange(1, before.order@.len() as int),
        after.seen@ == before.seen@.remove(before.order@[0].0),
    ensures
        after.wf(),
{
    let id = before.order@[0].0;
    assert forall|i: int| 0 <= i < after.order@.len() implies after.seen@.contains_key(
        (#[trigger] after.order@[i]).0,
    ) && after.seen@[after.order@[i].0] == after.order@[i].1 by {
        assert(after.order@[i] == before.order@[i + 1]);
    }
    assert forall|i: int, j: int| 0 <= i < j < after.order@.len() implies (
    #[trigger] after.order@[i]).0 != (#[trigger] after.order@[j]).0 by {
        assert(after.order@[i] == before.order@[i + 1]);
        assert(after.order@[j] == before.order@[j + 1]);
    }
    assert forall|k: [u8; 32]| #[trigger] after.seen@.contains_key(k) implies holds(
        after.order@,
        k,
    ) by {
        assert(before.seen@.contains_key(k));
        let j = choose|j: int| 0 <= j < before.order@.len() && (#[trigger] before.order@[j]).0 == k;
        assert(j >= 1);
        assert(after.order@[j - 1].0 == k);
    }
    assert(before.seen@.contains_key(id));
    assert(after.seen@.len() == before.seen@.len() - 1);
}

/// An identifier the map did not hold has gone into the map and to the back
/// of the queue: the two still say the same thing.
pub(super) proof fn remembered(before: ReplayGuard, after: ReplayGuard, id: [u8; 32], now: Instant)
    requires
        before.wf(),
        !before.seen@.contains_key(id),
        after.order@ == before.order@.push((id, now)),
        after.seen@ == before.seen@.insert(id, now),
    ensures
        after.wf(),
{
    let last = before.order@.len() as int;
    assert forall|i: int| 0 <= i < after.order@.len() implies after.seen@.contains_key(
        (#[trigger] after.order@[i]).0,
    ) && after.seen@[after.order@[i].0] == after.order@[i].1 by {
        if i < last {
            assert(after.order@[i] == before.order@[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < after.order@.len() implies (
    #[trigger] after.order@[i]).0 != (#[trigger] after.order@[j]).0 by {
        assert(after.order@[i] == before.order@[i]);
        if j < last {
            assert(after.order@[j] == before.order@[j]);
        }
    }
    assert forall|k: [u8; 32]| #[trigger] after.seen@.contains_key(k) implies holds(
        after.order@,
        k,
    ) by {
        if k == id {
            assert(after.order@[last].0 == k);
        } else {
            let j = choose|j: int|
                0 <= j < before.order@.len() && (#[trigger] before.order@[j]).0 == k;
            assert(after.order@[j].0 == k);
        }
    }
    assert(after.seen@.len() == before.seen@.len() + 1);
}

// ── What follows from the model's step ──────────────────────────────────────

/// What is still inside the window is not swept.
pub proof fn what_is_inside_the_window_stays(
    entries: Seq<Entry>,
    now: Instant,
    window: Duration,
    i: int,
)
    requires
        0 <= i < entries.len(),
        inside(now, entries[i].1, window),
    ensures
        exists|j: int|
            0 <= j < swept(entries, now, window).len() && #[trigger] swept(entries, now, window)[j]
                == entries[i],
    decreases entries.len(),
{
    if !inside(now, entries[0].1, window) {
        let rest = entries.subrange(1, entries.len() as int);
        assert(i >= 1);
        assert(rest[i - 1] == entries[i]);
        what_is_inside_the_window_stays(rest, now, window, i - 1);
    } else {
        assert(swept(entries, now, window)[i] == entries[i]);
    }
}

/// An identifier that is held, and is still inside the window at the reading
/// presented, is answered as a replay: whatever the cap, and whatever else
/// is held.
pub proof fn a_second_sight_inside_the_window_is_a_replay(
    entries: Seq<Entry>,
    cap: usize,
    window: Duration,
    id: [u8; 32],
    now: Instant,
    i: int,
)
    requires
        0 <= i < entries.len(),
        entries[i].0 == id,
        inside(now, entries[i].1, window),
    ensures
        step(entries, cap, window, id, now).1 == Verdict::Replay,
{
    what_is_inside_the_window_stays(entries, now, window, i);
    let left = swept(entries, now, window);
    let j = choose|j: int| 0 <= j < left.len() && #[trigger] left[j] == entries[i];
    assert(left[j].0 == id);
}

// ── Over a run ──────────────────────────────────────────────────────────────

/// Any run, of any length, of identifiers and clock readings presented to a
/// new guard, in any order and with any readings: the guard gives the
/// verdicts of the model, one for one.
pub fn any_presentations(window: Duration, max_entries: usize, presentations: Vec<Entry>) -> (verdicts:
    Vec<Verdict>)
    ensures
        verdicts@ == run(Seq::empty(), max_entries, window, presentations@).1,
{
    let mut guard = ReplayGuard::new(window, max_entries);
    let mut verdicts: Vec<Verdict> = Vec::new();
    let mut i: usize = 0;
    while i < presentations.len()
        invariant
            i <= presentations.len(),
            guard.wf(),
            guard.cap() == max_entries,
            guard.spec_window() == window,
            guard.entries() == run(
                Seq::empty(),
                max_entries,
                window,
                presentations@.subrange(0, i as int),
            ).0,
            verdicts@ == run(
                Seq::empty(),
                max_entries,
                window,
                presentations@.subrange(0, i as int),
            ).1,
        decreases presentations.len() - i,
    {
        let (id, now) = presentations[i];
        let verdict = guard.check_and_insert(id, now);
        verdicts.push(verdict);
        proof {
            assert(presentations@.subrange(0, i + 1).drop_last() =~= presentations@.subrange(
                0,
                i as int,
            ));
        }
        i += 1;
    }
    proof {
        assert(presentations@.subrange(0, i as int) =~= presentations@);
    }
    verdicts
}

} // verus!
