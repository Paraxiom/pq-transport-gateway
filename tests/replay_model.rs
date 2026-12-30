//! The hello replay guard against its Lean model
//! (`lean/PQTGProofs/ReplayGuard.lean`).
//!
//! The Lean file proves, for a model, that a hello is admitted at most once
//! when the guard's window is at least `2 * skew + 1` seconds plus the
//! processing delay, and that every shorter window admits some hello twice.
//! A proof about a model says nothing about the code until the two are tied
//! together. These tests do that by running, not by proof:
//!
//! - `fresh`, `sweep` and `step` below are a transcription of the Lean
//!   definitions of the same names. The real `ReplayGuard` and the real
//!   `admit_hello_v3` are compared with them on random runs, verdict by
//!   verdict;
//! - the conclusion of the Lean theorem is checked on the real admission
//!   function for random runs that meet the theorem's clock assumptions;
//! - the run the Lean file uses to defeat a short window (`edgeRun`) is
//!   played on the real admission function: admitted twice with a window of
//!   `2 * skew`, once with `2 * skew + 1` seconds.
//!
//! Since 2026-11-13 the guard's own step is also checked on the code, by
//! Verus, for every input (`formal/VERUS-REPLAY-RESULTS-2026-11-13.md`). The
//! admission function, with its timestamp check and its clock readings, is
//! tied to the model by these tests only.
//!
//! Clock values are handed to the code under test as arguments, so nothing
//! here waits or depends on the machine's clock. Ticks are milliseconds.
//! PROPTEST_CASES overrides the number of cases.

use pq_qkd_proxy::crypto::{random_bytes, EphemeralKemKey, PqKeyExchange};
use pq_qkd_proxy::proxy::{admit_hello_v3, ClientHelloV3};
use pq_qkd_proxy::replay::{ReplayGuard, Verdict};
use proptest::prelude::*;
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

/// Ticks of the monotonic clock in one second (`K` in the Lean file).
const K: u64 = 1000;

// ── The model, as in lean/PQTGProofs/ReplayGuard.lean ───────────────────────

/// `State`: what the guard remembers, `(id, tick of first sight)`, oldest
/// first.
type State = Vec<([u8; 32], u64)>;

/// `fresh`: the timestamp is within `s` seconds of the wall clock.
fn fresh(s: u64, ts: u64, wall: u64) -> bool {
    ts <= wall + s && wall <= ts + s
}

/// `sweep`: forget from the front the entries whose age has reached the
/// window. The subtraction stops at zero.
fn sweep(w: u64, now: u64, st: &mut State) {
    let kept_from = st
        .iter()
        .position(|e| w > now.saturating_sub(e.1))
        .unwrap_or(st.len());
    st.drain(..kept_from);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    Admitted,
    Replay,
    Full,
    NotFresh,
}

/// The guard's part of `step`: sweep, then seen, full or first sight.
fn guard_step(w: u64, cap: usize, st: &mut State, id: [u8; 32], mono: u64) -> Outcome {
    sweep(w, mono, st);
    if st.iter().any(|e| e.0 == id) {
        Outcome::Replay
    } else if cap <= st.len() {
        Outcome::Full
    } else {
        st.push((id, mono));
        Outcome::Admitted
    }
}

/// `step`: a presentation that fails the timestamp check never reaches the
/// guard.
#[allow(clippy::too_many_arguments)]
fn step(
    s: u64,
    w: u64,
    cap: usize,
    st: &mut State,
    id: [u8; 32],
    ts: u64,
    wall: u64,
    mono: u64,
) -> Outcome {
    if fresh(s, ts, wall) {
        guard_step(w, cap, st, id, mono)
    } else {
        Outcome::NotFresh
    }
}

// ── The code under test ─────────────────────────────────────────────────────

fn cases(default: u32) -> ProptestConfig {
    let cases = std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default);
    ProptestConfig {
        cases,
        failure_persistence: None,
        ..ProptestConfig::default()
    }
}

/// A timestamp far from zero, so that subtracting a skew never underflows.
const BASE_TS: u64 = 1_000_000;

/// Timestamps of the hellos in the pool, as offsets from `BASE_TS`. Some are
/// equal, some one second apart, some far apart.
const TS_OFFSETS: [u64; 6] = [10, 10, 11, 13, 20, 21];

/// Signed hellos, made once: the same client, a fresh `client_random` and KEM
/// key each.
fn pool() -> &'static Vec<ClientHelloV3> {
    static POOL: OnceLock<Vec<ClientHelloV3>> = OnceLock::new();
    POOL.get_or_init(|| {
        let client = PqKeyExchange::new().expect("client identity");
        TS_OFFSETS
            .iter()
            .map(|off| {
                let kem = EphemeralKemKey::new().expect("KEM key");
                let mut hello = ClientHelloV3 {
                    version: "3.2".to_string(),
                    client_random: random_bytes::<32>(),
                    kem_ek: kem.ek_bytes.clone(),
                    falcon_vk: client.falcon_pk_bytes().to_vec(),
                    slh_dsa_vk: client.slh_dsa_pk_bytes().to_vec(),
                    requested_key_size: 32,
                    client_sae_id: "sae-102".to_string(),
                    qkd_capable: true,
                    timestamp: BASE_TS + off,
                    hello_sig: Vec::new(),
                };
                hello.sign(&client).expect("sign the hello");
                assert!(hello.verify_hello_sig().expect("verify the hello"));
                hello
            })
            .collect()
    })
}

/// What the real admission function said, in the model's terms.
fn outcome_of(result: anyhow::Result<()>) -> Outcome {
    match result {
        Ok(()) => Outcome::Admitted,
        Err(e) => {
            let msg = e.to_string();
            if msg.contains("replayed") {
                Outcome::Replay
            } else if msg.contains("cache full") {
                Outcome::Full
            } else if msg.contains("timestamp") {
                Outcome::NotFresh
            } else {
                panic!("unexpected refusal: {msg}");
            }
        }
    }
}

/// One presentation of a pool hello, with the clock readings of `Pres` in
/// the Lean file. `mono` is in ticks from the start of the run.
#[derive(Clone, Debug)]
struct Pres {
    hello: usize,
    wall: u64,
    mono: u64,
}

/// A run that meets `Clocks K d` of the Lean file: the guard handles the
/// presentations in order (`proc` grows), and for each one the wall clock is
/// read first, then the monotonic clock, then the guard runs, at most `d`
/// ticks after the wall clock was read.
fn run_meeting_the_clock_assumptions(d: u64, max_len: usize) -> impl Strategy<Value = Vec<Pres>> {
    // (hello, ticks since the previous `proc`, how long before `proc` the
    // wall clock was read, how far into that gap the monotonic read falls)
    prop::collection::vec(
        (0..TS_OFFSETS.len(), 0u64..=2500, 0u64..=d, 0u64..=1000),
        1..=max_len,
    )
    .prop_map(move |raw| {
        // Start a little before the first acceptable instant of any hello.
        let mut proc = (BASE_TS - 2) * K;
        raw.into_iter()
            .map(|(hello, gap, before, split)| {
                proc += gap;
                let wall_read = proc - before;
                let mono_read = wall_read + before * split / 1000;
                Pres {
                    hello,
                    wall: wall_read / K,
                    mono: mono_read,
                }
            })
            .collect()
    })
}

/// A delay bound `d`, and a run that meets `Clocks K d`.
fn delay_and_run() -> impl Strategy<Value = (u64, Vec<Pres>)> {
    prop::sample::select(vec![0u64, 1, 400, 1000, 2500])
        .prop_flat_map(|d| (Just(d), run_meeting_the_clock_assumptions(d, 40)))
}

/// Tick 0 of a run on the code's monotonic clock.
fn mono_origin() -> u64 {
    (BASE_TS - 2) * K - 10 * K
}

/// Play a run on the real admission function and on the model, compare every
/// verdict, and return how many times each pool hello was admitted.
fn play(s: u64, w: u64, cap: usize, run: &[Pres]) -> Result<Vec<u32>, TestCaseError> {
    play_on(
        ReplayGuard::new(Duration::from_millis(w), cap),
        s,
        w,
        cap,
        run,
    )
}

/// The same on a given guard; `w` is the window the model is told.
fn play_on(
    guard: ReplayGuard,
    s: u64,
    w: u64,
    cap: usize,
    run: &[Pres],
) -> Result<Vec<u32>, TestCaseError> {
    let guard = Mutex::new(guard);
    let t0 = Instant::now();
    let mut model: State = Vec::new();
    let mut admitted = vec![0u32; TS_OFFSETS.len()];
    for (i, p) in run.iter().enumerate() {
        let hello = &pool()[p.hello];
        let real = outcome_of(admit_hello_v3(
            hello,
            p.wall,
            s,
            &guard,
            t0 + Duration::from_millis(p.mono - mono_origin()),
        ));
        let expected = step(
            s,
            w,
            cap,
            &mut model,
            hello.client_random,
            hello.timestamp,
            p.wall,
            p.mono,
        );
        prop_assert_eq!(real, expected, "presentation {} of the run: {:?}", i, p);
        prop_assert_eq!(guard.lock().unwrap().len(), model.len());
        if real == Outcome::Admitted {
            admitted[p.hello] += 1;
        }
    }
    Ok(admitted)
}

proptest! {
    #![proptest_config(cases(512))]

    /// The real guard and the model give the same verdict on every
    /// presentation: any window, any capacity, times in any order.
    #[test]
    fn the_guard_matches_the_model(
        w in 0u64..=600,
        cap in 0usize..=5,
        run in prop::collection::vec((0u8..6, 0u64..=1500), 0..=64),
    ) {
        let mut real = ReplayGuard::new(Duration::from_millis(w), cap);
        let t0 = Instant::now();
        let mut model: State = Vec::new();
        for (i, (id, now)) in run.iter().enumerate() {
            let id = [*id; 32];
            let verdict = real.check_and_insert(id, t0 + Duration::from_millis(*now));
            let expected = guard_step(w, cap, &mut model, id, *now);
            let verdict = match verdict {
                Verdict::Fresh => Outcome::Admitted,
                Verdict::Replay => Outcome::Replay,
                Verdict::Full => Outcome::Full,
            };
            prop_assert_eq!(verdict, expected, "step {} of {:?}", i, &run);
            prop_assert_eq!(real.len(), model.len());
        }
    }
}

proptest! {
    #![proptest_config(cases(96))]

    /// The real admission function and the model give the same verdict on
    /// every presentation, for any window, including windows that are too
    /// short.
    #[test]
    fn admission_matches_the_model(
        s in 0u64..=6,
        w in 0u64..=16_000,
        cap in 1usize..=8,
        run in run_meeting_the_clock_assumptions(2500, 40),
    ) {
        play(s, w, cap, &run)?;
    }

    /// The conclusion of `a_hello_is_admitted_at_most_once`, on the real
    /// admission function: with a window of at least `2 * s + 1` seconds
    /// plus the delay, no hello is admitted twice.
    #[test]
    fn a_hello_is_admitted_at_most_once(
        s in 0u64..=6,
        (d, run) in delay_and_run(),
        extra in prop::sample::select(vec![0u64, 1, 900]),
        cap in 1usize..=8,
    ) {
        let w = (2 * s + 1) * K + d + extra;
        let admitted = play(s, w, cap, &run)?;
        for (hello, n) in admitted.iter().enumerate() {
            prop_assert!(*n <= 1, "hello {} admitted {} times with window {} ms", hello, n, w);
        }
    }
}

proptest! {
    #![proptest_config(cases(96))]

    /// The guard as the gateway builds it (`ReplayGuard::for_skew`), on runs
    /// whose processing delay is at most one second: no hello is admitted
    /// twice, and the guard behaves as the model with a window of
    /// `2 * s + 2` seconds (`two_skews_plus_two_seconds_is_enough`).
    #[test]
    fn the_guard_the_gateway_builds_admits_a_hello_at_most_once(
        s in 0u64..=6,
        (_d, run) in prop::sample::select(vec![0u64, 1, 400, 1000])
            .prop_flat_map(|d| (Just(d), run_meeting_the_clock_assumptions(d, 40))),
        cap in 1usize..=8,
    ) {
        let w = (2 * s + 2) * K;
        prop_assert_eq!(ReplayGuard::window_for_skew(s), Duration::from_millis(w));
        let admitted = play_on(ReplayGuard::for_skew(s, cap), s, w, cap, &run)?;
        for (hello, n) in admitted.iter().enumerate() {
            prop_assert!(*n <= 1, "hello {} admitted {} times", hello, n);
        }
    }
}

/// The edge run on the guard as the gateway builds it: the second sight is
/// refused, and still refused when the guard runs up to a second after the
/// last acceptable instant.
#[test]
fn the_guard_the_gateway_builds_refuses_the_edge_run() {
    for s in [0u64, 1, 5, 120] {
        let hello = &pool()[0];
        let guard = Mutex::new(ReplayGuard::for_skew(s, 16));
        let t0 = Instant::now();
        assert_eq!(
            outcome_of(admit_hello_v3(hello, hello.timestamp - s, s, &guard, t0)),
            Outcome::Admitted
        );
        for late_by in [0u64, 500, 999] {
            let at = Duration::from_millis((2 * s + 1) * K - 1 + late_by);
            assert_eq!(
                outcome_of(admit_hello_v3(
                    hello,
                    hello.timestamp + s,
                    s,
                    &guard,
                    t0 + at
                )),
                Outcome::Replay,
                "skew {s} s, guard reached {late_by} ms after the last acceptable instant"
            );
        }
    }
}

/// `edgeRun` of the Lean file, on the real admission function: a hello dated
/// `s` seconds ahead of the server, presented at once and again at the last
/// instant its timestamp is acceptable.
fn edge_run_admissions(s: u64, w: u64) -> (Outcome, Outcome) {
    let hello = &pool()[0];
    let guard = Mutex::new(ReplayGuard::new(Duration::from_millis(w), 16));
    let t0 = Instant::now();
    let first = outcome_of(admit_hello_v3(hello, hello.timestamp - s, s, &guard, t0));
    let last_instant = Duration::from_millis((2 * s + 1) * K - 1);
    let second = outcome_of(admit_hello_v3(
        hello,
        hello.timestamp + s,
        s,
        &guard,
        t0 + last_instant,
    ));
    (first, second)
}

/// The two theorems about the window, on the code: a window of twice the
/// skew admits the edge run twice
/// (`a_window_of_two_skews_admits_a_hello_twice`); one second more refuses
/// the second sight (`a_hello_is_admitted_at_most_once` with no delay).
#[test]
fn the_edge_run_separates_the_two_windows() {
    for s in [0u64, 1, 5, 120] {
        assert_eq!(
            edge_run_admissions(s, 2 * s * K),
            (Outcome::Admitted, Outcome::Admitted),
            "a window of 2 x {s} s forgets the hello while its timestamp is still acceptable"
        );
        assert_eq!(
            edge_run_admissions(s, (2 * s + 1) * K),
            (Outcome::Admitted, Outcome::Replay),
            "a window of 2 x {s} + 1 s remembers it to the end"
        );
        // Every window in between is too short as well: the bound is exact.
        if s > 0 {
            assert_eq!(
                edge_run_admissions(s, (2 * s + 1) * K - 1),
                (Outcome::Admitted, Outcome::Admitted),
            );
        }
    }
}
