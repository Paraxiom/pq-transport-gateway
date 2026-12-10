//! The two ends of a WireGuard key round against their Lean model
//! (`lean/PQTGProofs/WireGuardKey.lean`).
//!
//! The Lean file proves, for a model of the rounds, that site A never holds a
//! newer key than site B, that right after A applies both hold the same key,
//! and that one round with nothing lost puts the two in step from any state.
//! A proof about a model says nothing about the code until the two are tied
//! together. These tests do that by running, not by proof:
//!
//! - `St`, `step` and `inv` below are a transcription of the Lean
//!   definitions `St`, `Step` and `Inv`;
//! - the real `Initiator` and the real `Responder` are driven through random
//!   runs: messages delivered, connections cut with what they carried,
//!   timeouts, a WireGuard that refuses the key at either end, a command
//!   that reports a failure after WireGuard took the key, restarts of either
//!   helper, connections that reach B out of order. After every event, what the code
//!   did is read off as a state of the model, and the move from the state
//!   before must be one of the model's five steps, or no move;
//! - at every state the model's invariant must hold, and each WireGuard must
//!   hold exactly the key of the round the model says;
//! - at the end of every run, one round with nothing lost is played on the
//!   real code and must leave both WireGuards with the same key
//!   (`clean_round_repairs`).
//!
//! One difference, stated: the model counts rounds 1, 2, 3; the code takes
//! any rising number (it uses a clock). A jump of several is read as that
//! many `start` steps of the model.
//!
//! What this does not tie to the model: the sockets, the timeouts and the
//! command that gives the key to WireGuard (`tests/wgkey_loopback.rs` runs
//! those), and WireGuard's timers, which the fourth theorem takes from
//! WireGuard's paper.
//!
//! PROPTEST_CASES overrides the number of cases.

use pq_qkd_proxy::wgkey::{Initiator, Key, Msg, RDo, Responder};
use proptest::prelude::*;
use std::collections::{HashMap, VecDeque};

// ── The model, as in lean/PQTGProofs/WireGuardKey.lean ──────────────────────

/// `St`: the rounds each end has reached.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct St {
    /// The round A is in.
    n: u64,
    /// The last round for which A has sent "commit".
    commit_a: u64,
    /// The round whose key B's WireGuard holds.
    b: u64,
    /// The last round for which A has received B's "applied".
    told_a: u64,
    /// The round whose key A's WireGuard holds.
    a: u64,
}

const INIT: St = St {
    n: 0,
    commit_a: 0,
    b: 0,
    told_a: 0,
    a: 0,
};

/// `Step s t`, with the name of the step. `start` may repeat (see above).
fn step(s: St, t: St) -> Option<&'static str> {
    if t.n > s.n && t == (St { n: t.n, ..s }) {
        return Some("start");
    }
    if t == (St { commit_a: s.n, ..s }) {
        return Some("commit");
    }
    if s.b < t.b && t.b <= s.commit_a && t == (St { b: t.b, ..s }) {
        return Some("applyB");
    }
    if s.b == s.n && t == (St { told_a: s.n, ..s }) {
        return Some("told");
    }
    if s.told_a == s.n && t == (St { a: s.n, ..s }) {
        return Some("applyA");
    }
    None
}

/// `Inv`.
fn inv(s: St) -> bool {
    s.a <= s.told_a && s.told_a <= s.b && s.b <= s.commit_a && s.commit_a <= s.n
}

/// The transcription is not so loose that everything is a step: what the
/// Lean model's guards forbid is refused here too.
#[test]
fn the_transcription_refuses_what_the_model_refuses() {
    let s = St {
        n: 3,
        commit_a: 2,
        b: 2,
        told_a: 2,
        a: 2,
    };
    // B applies a round A has not sent "commit" for
    assert_eq!(step(s, St { b: 3, ..s }), None);
    // B goes back to an older round
    assert_eq!(step(s, St { b: 1, ..s }), None);
    // A is told while B does not hold the key of A's round
    assert_eq!(step(s, St { told_a: 3, ..s }), None);
    // A applies the key of a round it was not told of
    assert_eq!(step(s, St { a: 3, ..s }), None);
    // two things at once
    assert_eq!(
        step(
            s,
            St {
                commit_a: 3,
                b: 3,
                ..s
            }
        ),
        None
    );
    // and what the guards allow
    assert_eq!(step(s, St { n: 4, ..s }), Some("start"));
    assert_eq!(step(s, St { commit_a: 3, ..s }), Some("commit"));
    let s = St { commit_a: 3, ..s };
    assert_eq!(step(s, St { b: 3, ..s }), Some("applyB"));
    let s = St { b: 3, ..s };
    assert_eq!(step(s, St { told_a: 3, ..s }), Some("told"));
    let s = St { told_a: 3, ..s };
    assert_eq!(step(s, St { a: 3, ..s }), Some("applyA"));
    assert!(inv(St { a: 3, ..s }) && !inv(St { a: 4, ..s }));
}

// ── The world around the two real ends ──────────────────────────────────────

/// One relayed connection: what is in flight each way, and who has left.
#[derive(Default)]
struct Conn {
    a2b: VecDeque<Msg>,
    b2a: VecDeque<Msg>,
    a_gone: bool,
    b_gone: bool,
}

/// What a WireGuard does with a key, and what the command that gave it says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum How {
    /// WireGuard holds the key, and the command says so.
    Took,
    /// WireGuard does not hold the key, and the command says so.
    Refused,
    /// WireGuard holds the key, and the command reports a failure all the
    /// same (it was killed for taking too long after it had done its work).
    TookButSaidNo,
}

#[derive(Clone, Copy, Debug)]
enum Ev {
    /// A starts a round, `jump` above the last.
    AStart { jump: u64 },
    /// A reads what B sent, or sees that B has left.
    ARecv,
    /// A stops waiting.
    ATimeout,
    /// A gives the key B holds to its own WireGuard, which takes it or not.
    AApply { how: How },
    /// B reads what A sent, or sees that A has left. If that is a "commit",
    /// B's WireGuard takes the key or not.
    BRecv { how: How },
    /// B stops waiting.
    BTimeout,
    /// The path drops A's connection with everything it carried.
    Cut,
    /// A's helper restarts. Its WireGuard keeps its key.
    ARestart,
    /// B's helper restarts, and every connection to it dies.
    BRestart,
    /// Two connections reach B in the other order.
    BSwap,
}

#[derive(Default)]
struct Seen {
    steps: HashMap<&'static str, u64>,
    b_ahead: u64,
    in_step_after_a_round: u64,
    refused_by_b: u64,
    refused_by_a: u64,
}

struct World {
    a: Initiator,
    b: Responder,
    conns: Vec<Conn>,
    a_conn: Option<usize>,
    b_conn: Option<usize>,
    b_queue: VecDeque<usize>,
    /// The key each WireGuard holds, in base64; none before the first.
    wg_a: Option<String>,
    wg_b: Option<String>,
    /// The key of each round, as A drew it.
    keys: HashMap<u64, String>,
    /// What the code has done so far, read as a state of the model.
    st: St,
    seen: Seen,
}

fn key_of(r: u64) -> Key {
    let mut k = [0u8; 32];
    for (i, c) in k.chunks_mut(8).enumerate() {
        c.copy_from_slice(
            &r.wrapping_mul(0x9E37_79B9_7F4A_7C15)
                .wrapping_add(i as u64)
                .to_le_bytes(),
        );
    }
    Key::from_bytes(k)
}

impl World {
    fn new() -> Self {
        World {
            a: Initiator::new(),
            b: Responder::new(),
            conns: Vec::new(),
            a_conn: None,
            b_conn: None,
            b_queue: VecDeque::new(),
            wg_a: None,
            wg_b: None,
            keys: HashMap::new(),
            st: INIT,
            seen: Seen::default(),
        }
    }

    /// The move from the state before to `t` must be a step of the model, or
    /// no move; then the invariant and the keys.
    fn moved(&mut self, t: St, what: &str) -> Result<(), TestCaseError> {
        let s = self.st;
        if s != t {
            let name = step(s, t);
            prop_assert!(
                name.is_some(),
                "{what}: {s:?} to {t:?} is no step of the model"
            );
            *self.seen.steps.entry(name.unwrap()).or_default() += 1;
        }
        self.st = t;
        prop_assert!(inv(t), "{what}: the invariant fails at {t:?}");
        prop_assert_eq!(
            self.wg_a.as_ref(),
            self.keys.get(&t.a),
            "{}: A's WireGuard does not hold the key of round {}",
            what,
            t.a
        );
        prop_assert_eq!(
            self.wg_b.as_ref(),
            self.keys.get(&t.b),
            "{}: B's WireGuard does not hold the key of round {}",
            what,
            t.b
        );
        if t.a != t.b {
            self.seen.b_ahead += 1;
        }
        Ok(())
    }

    fn a_leaves(&mut self) {
        if let Some(c) = self.a_conn.take() {
            self.conns[c].a_gone = true;
        }
    }

    fn b_leaves(&mut self) {
        self.b.reset();
        if let Some(c) = self.b_conn.take() {
            self.conns[c].b_gone = true;
        }
    }

    fn play(&mut self, ev: Ev) -> Result<(), TestCaseError> {
        let mut t = self.st;
        match ev {
            Ev::AStart { jump } => {
                self.a_leaves();
                let r = self.st.n + jump;
                let key = key_of(r);
                self.keys.insert(r, key.to_base64().to_string());
                let first = self.a.start(r, key);
                prop_assert!(first.is_ok(), "A refused to start round {r}");
                t.n = r;
                let mut conn = Conn::default();
                conn.a2b.push_back(first.unwrap());
                self.conns.push(conn);
                let c = self.conns.len() - 1;
                self.a_conn = Some(c);
                self.b_queue.push_back(c);
            }
            Ev::ARecv => {
                let Some(c) = self.a_conn else {
                    return Ok(());
                };
                match self.conns[c].b2a.pop_front() {
                    Some(m) => match self.a.receive(&m) {
                        Ok(Some(commit)) => {
                            let is_commit = matches!(commit, Msg::Commit { .. });
                            prop_assert!(is_commit, "A answered a tag with something else");
                            t.commit_a = commit.round();
                            self.conns[c].a2b.push_back(commit);
                        }
                        Ok(None) => {
                            prop_assert!(self.a.must_apply().is_some());
                            t.told_a = self.a.round();
                        }
                        Err(_) => {
                            self.seen.refused_by_a += 1;
                            self.a_leaves();
                        }
                    },
                    None if self.conns[c].b_gone => {
                        self.a.abandon();
                        self.a_leaves();
                    }
                    None => {}
                }
            }
            Ev::ATimeout => {
                self.a.abandon();
                self.a_leaves();
            }
            Ev::AApply { how } => {
                let Some(key) = self.a.must_apply() else {
                    return Ok(());
                };
                if how != How::Refused {
                    self.wg_a = Some(key.to_base64().to_string());
                    t.a = self.a.round();
                }
                if how == How::Took {
                    self.a.applied();
                } else {
                    self.a.abandon();
                }
            }
            Ev::BRecv { how } => {
                if self.b_conn.is_none() {
                    self.b_conn = self.b_queue.pop_front();
                }
                let Some(c) = self.b_conn else {
                    return Ok(());
                };
                match self.conns[c].a2b.pop_front() {
                    Some(m) => match self.b.receive(m) {
                        Ok(RDo::Send(ack)) => self.conns[c].b2a.push_back(ack),
                        Ok(RDo::Apply) => {
                            let key = self.b.must_apply().expect("a key to apply");
                            if how != How::Refused {
                                self.wg_b = Some(key.to_base64().to_string());
                            }
                            let answer = if how == How::Took {
                                let m = self.b.applied().expect("an applied to send");
                                prop_assert_eq!(self.b.last_applied(), m.round());
                                m
                            } else {
                                self.b.apply_failed().expect("a failed to send")
                            };
                            if how != How::Refused {
                                t.b = answer.round();
                            }
                            self.conns[c].b2a.push_back(answer);
                            // the round is over for B, as in `serve`
                            self.b_leaves();
                        }
                        Err(_) => {
                            self.seen.refused_by_b += 1;
                            self.b_leaves();
                        }
                    },
                    None if self.conns[c].a_gone => self.b_leaves(),
                    None => {}
                }
            }
            Ev::BTimeout => self.b_leaves(),
            Ev::Cut => {
                if let Some(c) = self.a_conn {
                    let conn = &mut self.conns[c];
                    conn.a2b.clear();
                    conn.b2a.clear();
                    conn.a_gone = true;
                    conn.b_gone = true;
                }
            }
            Ev::ARestart => {
                self.a_leaves();
                self.a = Initiator::new();
            }
            Ev::BRestart => {
                self.b_leaves();
                for c in self.b_queue.drain(..) {
                    let conn = &mut self.conns[c];
                    conn.a2b.clear();
                    conn.b_gone = true;
                }
                self.b = Responder::new();
            }
            Ev::BSwap => self
                .b_queue
                .rotate_left(usize::from(self.b_queue.len() > 1)),
        }
        self.moved(t, &format!("{ev:?}"))
    }

    /// One round with nothing lost, from wherever the run ended. What A still
    /// owes its WireGuard comes first, as `renew` does it.
    fn clean_round(&mut self) -> Result<(), TestCaseError> {
        self.play(Ev::AApply { how: How::Took })?;
        // every older connection is dead, and B has seen it
        self.a_leaves();
        self.b_leaves();
        while let Some(c) = self.b_queue.pop_front() {
            self.conns[c].b_gone = true;
        }
        for ev in [
            Ev::AStart { jump: 1 },
            Ev::BRecv { how: How::Took },
            Ev::ARecv,
            Ev::BRecv { how: How::Took },
            Ev::ARecv,
            Ev::AApply { how: How::Took },
        ] {
            self.play(ev)?;
        }
        let s = self.st;
        prop_assert!(
            s.a == s.n && s.b == s.n,
            "a clean round left {s:?}, not in step"
        );
        prop_assert!(self.wg_a.is_some() && self.wg_a == self.wg_b);
        self.seen.in_step_after_a_round += 1;
        Ok(())
    }
}

fn an_event() -> impl Strategy<Value = Ev> {
    prop_oneof![
        28 => Just(Ev::BRecv { how: How::Took }),
        3 => Just(Ev::BRecv { how: How::Refused }),
        1 => Just(Ev::BRecv { how: How::TookButSaidNo }),
        30 => Just(Ev::ARecv),
        10 => (1u64..=3).prop_map(|jump| Ev::AStart { jump }),
        12 => Just(Ev::AApply { how: How::Took }),
        3 => Just(Ev::AApply { how: How::Refused }),
        1 => Just(Ev::AApply { how: How::TookButSaidNo }),
        3 => Just(Ev::ATimeout),
        3 => Just(Ev::BTimeout),
        3 => Just(Ev::Cut),
        1 => Just(Ev::ARestart),
        1 => Just(Ev::BRestart),
        2 => Just(Ev::BSwap),
    ]
}

proptest! {
    /// Every random run of the real code is a run of the model, keeps the
    /// model's invariant, and is repaired by one clean round.
    #[test]
    fn every_run_of_the_code_is_a_run_of_the_model(
        events in proptest::collection::vec(an_event(), 0..300)
    ) {
        let mut w = World::new();
        for ev in events {
            w.play(ev)?;
        }
        w.clean_round()?;
    }
}

/// The random runs above are not empty of interest: over a fixed long run,
/// each of the model's five steps happens, B is found ahead of A, stale
/// messages are refused at both ends, and a clean round repairs each time it
/// is asked. A test that never left the first state would pass the property
/// above and prove nothing.
#[test]
fn the_runs_reach_what_they_are_meant_to_reach() {
    let mut x = 0x2026_1209_u64;
    let mut next = move |n: u64| {
        // xorshift, fixed: the same run every time
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x % n
    };
    let mut w = World::new();
    for i in 0..60_000u32 {
        let ev = match next(100) {
            0..=27 => Ev::BRecv { how: How::Took },
            28..=30 => Ev::BRecv { how: How::Refused },
            31 => Ev::BRecv {
                how: How::TookButSaidNo,
            },
            32..=61 => Ev::ARecv,
            62..=71 => Ev::AStart { jump: 1 + next(3) },
            72..=83 => Ev::AApply { how: How::Took },
            84..=86 => Ev::AApply { how: How::Refused },
            87 => Ev::AApply {
                how: How::TookButSaidNo,
            },
            88..=90 => Ev::ATimeout,
            91..=93 => Ev::BTimeout,
            94..=96 => Ev::Cut,
            97 => Ev::ARestart,
            98 => Ev::BRestart,
            _ => Ev::BSwap,
        };
        w.play(ev).unwrap_or_else(|e| panic!("event {i}: {e}"));
        if i % 500 == 499 {
            w.clean_round()
                .unwrap_or_else(|e| panic!("clean round after event {i}: {e}"));
        }
    }
    for name in ["start", "commit", "applyB", "told", "applyA"] {
        let n = w.seen.steps.get(name).copied().unwrap_or(0);
        assert!(n > 100, "the step {name} happened {n} times");
    }
    assert!(w.seen.b_ahead > 100, "B ahead of A: {}", w.seen.b_ahead);
    assert!(w.seen.refused_by_a > 0, "A refused nothing");
    assert!(w.seen.refused_by_b > 0, "B refused nothing");
    assert_eq!(w.seen.in_step_after_a_round, 120);
}

/// What the first try against OPNsense did on 9 December 2026, with the
/// prototype: nine rounds in which B applied and A's own step failed. The
/// prototype drew a new key each time and stayed behind. Here A finishes
/// alone with the key B holds: no new round, and the two are in step.
#[test]
fn a_failed_step_at_a_is_finished_without_a_new_round() {
    let mut w = World::new();
    for ev in [
        Ev::AStart { jump: 1 },
        Ev::BRecv { how: How::Took },
        Ev::ARecv,
        Ev::BRecv { how: How::Took },
        Ev::ARecv,
    ] {
        w.play(ev).unwrap();
    }
    for _ in 0..9 {
        w.play(Ev::AApply { how: How::Refused }).unwrap();
        w.play(Ev::ATimeout).unwrap();
        assert_eq!((w.st.a, w.st.b, w.st.n), (0, 1, 1), "B ahead, A behind");
        assert!(w.a.must_apply().is_some(), "A still holds the key B holds");
    }
    w.play(Ev::AApply { how: How::Took }).unwrap();
    assert_eq!((w.st.a, w.st.b, w.st.n), (1, 1, 1));
    assert_eq!(w.wg_a, w.wg_b);
    assert_eq!(w.conns.len(), 1, "one round in all");
}

/// B's WireGuard took the key and the command said it had not: B answers
/// "failed", A applies nothing, B is ahead, and the next round repairs it.
#[test]
fn a_command_that_says_no_after_wireguard_took_the_key_leaves_b_ahead() {
    let mut w = World::new();
    for ev in [
        Ev::AStart { jump: 1 },
        Ev::BRecv { how: How::Took },
        Ev::ARecv,
        Ev::BRecv {
            how: How::TookButSaidNo,
        },
        Ev::ARecv,
    ] {
        w.play(ev).unwrap();
    }
    assert_eq!(
        (w.st.a, w.st.b, w.st.told_a),
        (0, 1, 0),
        "B ahead, A not told"
    );
    assert!(w.a.must_apply().is_none(), "A has nothing to apply");
    assert_eq!(w.seen.refused_by_a, 1, "A was told it failed");
    w.clean_round().unwrap();
    assert_eq!((w.st.a, w.st.b), (2, 2));
}

/// A round whose connection reaches B after a later round was applied is
/// refused: B applies in rising order only.
#[test]
fn a_round_that_arrives_late_is_refused() {
    let mut w = World::new();
    w.play(Ev::AStart { jump: 1 }).unwrap(); // round 1, on its way
    w.play(Ev::AStart { jump: 1 }).unwrap(); // round 2
    w.play(Ev::BSwap).unwrap(); // round 2 reaches B first
    for ev in [
        Ev::BRecv { how: How::Took },
        Ev::ARecv,
        Ev::BRecv { how: How::Took },
        Ev::ARecv,
        Ev::AApply { how: How::Took },
    ] {
        w.play(ev).unwrap();
    }
    assert_eq!((w.st.a, w.st.b), (2, 2));
    let before = w.seen.refused_by_b;
    w.play(Ev::BRecv { how: How::Took }).unwrap(); // round 1 arrives now
    assert_eq!(w.seen.refused_by_b, before + 1);
    assert_eq!((w.st.a, w.st.b), (2, 2));
}
