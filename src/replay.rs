//! Replay guard for the v3 ClientHello (backlog B8).
//!
//! A signed hello proves who sent it and binds its KEM key (B6), but a
//! recorded honest hello verifies just as well the second time: the server
//! contributes nothing before accepting it. Verifpal reports exactly that
//! (`formal/CLIENTAUTH-RESULTS-2026-09-12.md`). No secret is at stake, since
//! only the honest client can decapsulate, but every replay costs the server
//! one QKD key allocation and one encapsulation.
//!
//! Two checks close it without a third message:
//!
//! 1. the hello carries a signed `timestamp`; the server rejects anything
//!    outside `±max_skew` of its own clock, so a recording is worthless once
//!    the skew window has passed;
//! 2. inside the window, this guard remembers every `client_random` it has
//!    admitted and refuses a second sight.
//!
//! How long the guard must remember is not `2 * max_skew`. The two clocks
//! are compared in whole seconds, so a hello stamped `t` passes the first
//! check while the server clock reads `t - max_skew ..= t + max_skew`: that
//! is `2 * max_skew + 1` seconds of real time. With a window of
//! `2 * max_skew`, a hello first seen at the start of that interval was
//! forgotten during its last second and could be admitted again (found on
//! 2026-11-11). [`ReplayGuard::window_for_skew`] gives the right window;
//! `lean/PQTGProofs/ReplayGuard.lean` proves, for a model of this guard,
//! that it admits a hello at most once and that no shorter window does.
//!
//! Verus checks the guard below against that model's step, for every state
//! of the guard, every identifier and every clock reading
//! (`src/replay_spec.rs` holds the specification and the proofs;
//! `formal/VERUS-REPLAY-RESULTS-2026-11-13.md` says what was run):
//! `check_and_insert` drops from the front the entries whose age has reached
//! the window, then answers `Replay` if it still holds the identifier, `Full`
//! if the cap is reached, and otherwise remembers the identifier with this
//! reading and answers `Fresh`; and the map and the queue always say the same
//! thing. What Verus is told without checking it, about the clock, the queue
//! and the map, is in `src/assumed_spec.rs`. The length of the window is not
//! Verus's to check: a length of time is opaque to it.
//!
//! Memory is therefore bounded by handshake rate × window, and capped. Only
//! signature-valid, in-window hellos are ever inserted, so an attacker without
//! an authorized client's private key cannot fill the cache; hitting the cap
//! means legitimate load exceeds the sizing, and the guard fails closed rather
//! than quietly reopening the replay window.

use std::collections::{HashMap, VecDeque};
use std::time::{Duration, Instant};

// The specification, for Verus. `verus_only` is a flag Verus sets while it
// checks; a normal build has none of this and compiles the same bodies.
#[cfg(verus_only)]
#[path = "replay_spec.rs"]
mod spec;
#[cfg(verus_only)]
use crate::assumed_spec::{a_hello_identifier_is_a_plain_key, two_durations_compare_by_value};
#[cfg(verus_only)]
use spec::{forgot_the_oldest, remembered, step, swept, Entry};
#[cfg(verus_only)]
use vstd::prelude::*;

/// Outcome of presenting a hello identifier to the guard.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_only, verus_verify)]
pub enum Verdict {
    /// Never seen inside the window; now remembered.
    Fresh,
    /// Already admitted inside the window.
    Replay,
    /// Not seen, but the cache is at capacity. Fail closed.
    Full,
}

/// Bounded, time-windowed set of admitted hello identifiers.
#[cfg_attr(verus_only, verus_verify)]
pub struct ReplayGuard {
    window: Duration,
    max_entries: usize,
    seen: HashMap<[u8; 32], Instant>,
    /// Insertion order, which is also time order, so expiry sweeps the front.
    order: VecDeque<([u8; 32], Instant)>,
}

/// One second on top of twice the skew, because the timestamp check works in
/// whole seconds: the interval in which a timestamp is acceptable is
/// `2 * skew + 1` seconds long.
const WHOLE_SECOND_SECS: u64 = 1;

/// One more second for the time between reading the clocks and reaching the
/// guard (the signature check, the wait for the lock). The guard measures
/// age from clock readings taken before that delay, so the delay has to be
/// covered by the window. One second is far more than either takes; the
/// model states the bound as an assumption.
const PROCESSING_SLACK_SECS: u64 = 1;

// The length of the window. Verus does not read this block: a length of time
// is opaque to it, so it has nothing to say here. The unit tests below hold
// the arithmetic, and the Lean model holds that this length is enough.
impl ReplayGuard {
    /// The window for a timestamp check that accepts `±max_skew_secs`:
    /// `2 * max_skew_secs + 2` seconds. See the module documentation for why
    /// it is not `2 * max_skew_secs`. Saturates instead of wrapping on an
    /// absurd skew, which then keeps every entry: the guard fills and fails
    /// closed. A `const fn`, so that the relay can make it a constant.
    pub const fn window_for_skew(max_skew_secs: u64) -> Duration {
        Duration::from_secs(
            max_skew_secs
                .saturating_mul(2)
                .saturating_add(WHOLE_SECOND_SECS + PROCESSING_SLACK_SECS),
        )
    }

    /// A guard for a timestamp check that accepts `±max_skew_secs`. Use this
    /// one: it cannot be given a window that is too short.
    pub fn for_skew(max_skew_secs: u64, max_entries: usize) -> Self {
        Self::new(Self::window_for_skew(max_skew_secs), max_entries)
    }
}

// Verus checks every function of this block: the attribute on the block
// tells it so, and each function carries its contract. `wf` says that the
// map and the queue say the same thing; a guard is made in one place, `new`,
// which gives it, and every function here that changes a guard keeps it. The
// lines marked `verus_only` inside the bodies are steps of the proof: a
// normal build does not have them.
#[cfg_attr(verus_only, verus_verify)]
impl ReplayGuard {
    /// A guard with an explicit window. `window` must cover the whole
    /// interval in which a hello's timestamp is acceptable, plus the
    /// processing delay: use [`ReplayGuard::window_for_skew`], or
    /// [`ReplayGuard::for_skew`] directly.
    #[cfg_attr(verus_only, verus_spec(guard =>
        ensures
            guard.wf(),
            guard.entries() == Seq::<Entry>::empty(),
            guard.cap() == max_entries,
            guard.spec_window() == window,
    ))]
    pub fn new(window: Duration, max_entries: usize) -> Self {
        #[cfg(verus_only)]
        proof! {
            a_hello_identifier_is_a_plain_key();
            two_durations_compare_by_value();
        }
        Self {
            window,
            max_entries,
            seen: HashMap::new(),
            order: VecDeque::new(),
        }
    }

    /// Present an identifier at time `now`. Expired entries are swept first,
    /// so a full cache made of stale entries does not refuse anyone.
    #[cfg_attr(verus_only, verus_spec(verdict =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self).spec_window() == old(self).spec_window(),
            final(self).entries()
                == step(old(self).entries(), old(self).cap(), old(self).spec_window(), id, now).0,
            verdict == step(old(self).entries(), old(self).cap(), old(self).spec_window(), id, now).1,
    ))]
    pub fn check_and_insert(&mut self, id: [u8; 32], now: Instant) -> Verdict {
        self.sweep(now);
        if self.seen.contains_key(&id) {
            return Verdict::Replay;
        }
        if self.seen.len() >= self.max_entries {
            return Verdict::Full;
        }
        #[cfg(verus_only)]
        proof_decl! { let ghost before = *self; }
        self.seen.insert(id, now);
        self.order.push_back((id, now));
        #[cfg(verus_only)]
        proof! { remembered(before, *self, id, now); }
        Verdict::Fresh
    }

    #[cfg_attr(verus_only, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self).spec_window() == old(self).spec_window(),
            final(self).entries() == swept(old(self).entries(), now, old(self).spec_window()),
    ))]
    fn sweep(&mut self, now: Instant) {
        // For Verus: what holds each time round the loop (the map and the
        // queue agree, and sweeping what is left gives what sweeping the
        // whole gave), and what holds when it stops (nothing more to sweep).
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                self.cap() == old(self).cap(),
                self.spec_window() == old(self).spec_window(),
                swept(self.entries(), now, self.spec_window())
                    == swept(old(self).entries(), now, old(self).spec_window()),
            ensures
                swept(self.entries(), now, self.spec_window()) == self.entries(),
            decreases self.entries().len(),
        ))]
        while let Some((id, seen_at)) = self.order.front() {
            if now.duration_since(*seen_at) < self.window {
                break;
            }
            let id = *id;
            #[cfg(verus_only)]
            proof_decl! { let ghost before = *self; }
            self.order.pop_front();
            self.seen.remove(&id);
            #[cfg(verus_only)]
            proof! { forgot_the_oldest(before, *self); }
        }
    }

    #[cfg_attr(verus_only, verus_spec(n =>
        requires
            self.wf(),
        ensures
            n == self.entries().len(),
    ))]
    pub fn len(&self) -> usize {
        self.seen.len()
    }

    // Used by tests and by the library API; the binary never asks, hence the
    // bin-side allow (same reason as `EphemeralKemKey` in crypto.rs).
    #[allow(dead_code)]
    #[cfg_attr(verus_only, verus_spec(empty =>
        requires
            self.wf(),
        ensures
            empty == (self.entries().len() == 0),
    ))]
    pub fn is_empty(&self) -> bool {
        self.seen.is_empty()
    }
}

// NOT covered by the Verus proof. Verus does not read this block: it is not
// marked for it, like the first block, and nothing here was checked by
// Verus. It is built from the checked functions above and reads the map in
// one place; the only change it makes to a guard is the call to
// `check_and_insert`, so the map and the queue still change nowhere but in
// the checked block (`tests/replay_sources.rs` holds that).
impl ReplayGuard {
    /// [`ReplayGuard::check_and_insert`], for a caller that has one more
    /// condition to put on a fresh identifier and wants it remembered only
    /// if that condition holds: `admit` is called when `id` is neither a
    /// replay nor refused for lack of room, and an error from it comes back
    /// as it is, with nothing remembered.
    ///
    /// This is what lets a limit on what one sender is admitted bound what
    /// that sender can put in the guard as well. A caller that inserted
    /// first and applied its limit afterwards would let one sender fill the
    /// guard with hellos that were then refused, and a full guard refuses
    /// every sender.
    ///
    /// NOT covered by the Verus proof. It calls `sweep`, `len` and
    /// `check_and_insert`, which are, and reads the map once to find a
    /// replay before `admit` is asked. Once `admit` has said yes, the
    /// answer and the change to the guard are those of `check_and_insert`
    /// at the same `now`: the sweep just done leaves nothing more to sweep,
    /// the identifier is not held and there is room, so that answer is
    /// `Fresh`.
    pub fn check_and_insert_if<E>(
        &mut self,
        id: [u8; 32],
        now: Instant,
        admit: impl FnOnce() -> Result<(), E>,
    ) -> Result<Verdict, E> {
        self.sweep(now);
        if self.seen.contains_key(&id) {
            return Ok(Verdict::Replay);
        }
        if self.len() >= self.max_entries {
            return Ok(Verdict::Full);
        }
        admit()?;
        Ok(self.check_and_insert(id, now))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_identifier_the_caller_does_not_admit_is_not_remembered() {
        let mut guard = ReplayGuard::for_skew(120, 2);
        let t0 = Instant::now();
        // Not admitted: nothing is remembered, and it can be presented again.
        assert_eq!(
            guard.check_and_insert_if([1; 32], t0, || Err("no")),
            Err("no")
        );
        assert!(guard.is_empty());
        assert_eq!(
            guard.check_and_insert_if([1; 32], t0, || Ok::<(), &str>(())),
            Ok(Verdict::Fresh)
        );
        assert_eq!(guard.len(), 1);
        // A replay and a full guard are found before the caller is asked.
        let asked = std::cell::Cell::new(false);
        let ask = || {
            asked.set(true);
            Ok::<(), &str>(())
        };
        assert_eq!(
            guard.check_and_insert_if([1; 32], t0, ask),
            Ok(Verdict::Replay)
        );
        assert_eq!(guard.check_and_insert([2; 32], t0), Verdict::Fresh);
        assert_eq!(
            guard.check_and_insert_if([3; 32], t0, ask),
            Ok(Verdict::Full)
        );
        assert!(!asked.get());
        // Once the window has passed, the entries are swept before the
        // caller is asked, and an admitted identifier is remembered.
        let later = t0 + ReplayGuard::window_for_skew(120);
        assert_eq!(
            guard.check_and_insert_if([3; 32], later, ask),
            Ok(Verdict::Fresh)
        );
        assert!(asked.get());
        assert_eq!(guard.len(), 1);
    }

    fn id(b: u8) -> [u8; 32] {
        [b; 32]
    }

    #[test]
    fn a_fresh_id_is_admitted_once_and_then_seen_as_a_replay() {
        let mut g = ReplayGuard::new(Duration::from_secs(240), 8);
        let t0 = Instant::now();
        assert_eq!(g.check_and_insert(id(1), t0), Verdict::Fresh);
        assert_eq!(g.check_and_insert(id(1), t0), Verdict::Replay);
        assert_eq!(
            g.check_and_insert(id(1), t0 + Duration::from_secs(239)),
            Verdict::Replay,
            "still remembered just inside the window"
        );
        assert_eq!(g.len(), 1);
    }

    #[test]
    fn an_id_is_forgotten_once_the_window_has_passed() {
        // Forgetting is safe ONLY because the timestamp check makes the same
        // hello unacceptable by then; the guard alone is not the whole story.
        let mut g = ReplayGuard::new(Duration::from_secs(240), 8);
        let t0 = Instant::now();
        assert_eq!(g.check_and_insert(id(1), t0), Verdict::Fresh);
        assert_eq!(
            g.check_and_insert(id(1), t0 + Duration::from_secs(240)),
            Verdict::Fresh
        );
    }

    #[test]
    fn the_window_for_a_skew_covers_the_whole_acceptance_interval() {
        // 2 * skew + 1 seconds in which the timestamp is acceptable, plus
        // one second of processing slack.
        assert_eq!(ReplayGuard::window_for_skew(120), Duration::from_secs(242));
        assert_eq!(ReplayGuard::window_for_skew(0), Duration::from_secs(2));
        // An absurd skew saturates; it does not wrap round to a short window.
        assert_eq!(
            ReplayGuard::window_for_skew(u64::MAX),
            Duration::from_secs(u64::MAX)
        );
        assert_eq!(
            ReplayGuard::window_for_skew(u64::MAX / 2 + 1),
            Duration::from_secs(u64::MAX)
        );
    }

    #[test]
    fn a_guard_for_a_skew_remembers_through_the_last_acceptable_second() {
        let skew = 120;
        let mut g = ReplayGuard::for_skew(skew, 8);
        let t0 = Instant::now();
        assert_eq!(g.check_and_insert(id(1), t0), Verdict::Fresh);
        // The timestamp can still be acceptable anywhere in the next
        // 2 * skew + 1 seconds.
        for ms in [240_000, 240_999, 241_000, 241_999] {
            assert_eq!(
                g.check_and_insert(id(1), t0 + Duration::from_millis(ms)),
                Verdict::Replay,
                "forgotten {ms} ms after first sight"
            );
        }
        // Past the window it is forgotten; by then the timestamp check
        // refuses the hello.
        assert_eq!(
            g.check_and_insert(id(1), t0 + Duration::from_secs(242)),
            Verdict::Fresh
        );
    }

    #[test]
    fn distinct_ids_do_not_interfere() {
        let mut g = ReplayGuard::new(Duration::from_secs(240), 8);
        let t0 = Instant::now();
        assert_eq!(g.check_and_insert(id(1), t0), Verdict::Fresh);
        assert_eq!(g.check_and_insert(id(2), t0), Verdict::Fresh);
        assert_eq!(g.check_and_insert(id(2), t0), Verdict::Replay);
        assert_eq!(g.len(), 2);
    }

    #[test]
    fn the_cap_fails_closed_but_expired_entries_free_their_slots() {
        let mut g = ReplayGuard::new(Duration::from_secs(240), 2);
        let t0 = Instant::now();
        assert_eq!(g.check_and_insert(id(1), t0), Verdict::Fresh);
        assert_eq!(g.check_and_insert(id(2), t0), Verdict::Fresh);
        assert_eq!(
            g.check_and_insert(id(3), t0),
            Verdict::Full,
            "a third distinct id inside the window must be refused, not admitted"
        );
        // A replay is still reported as a replay, never as Full.
        assert_eq!(g.check_and_insert(id(1), t0), Verdict::Replay);
        // Once the first two expire, the slot is free again.
        assert_eq!(
            g.check_and_insert(id(3), t0 + Duration::from_secs(240)),
            Verdict::Fresh
        );
        assert_eq!(g.len(), 1);
    }
}
