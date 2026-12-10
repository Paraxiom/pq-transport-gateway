/-
  PQTGProofs.WireGuardKey

  The order of a round when the gateway gives WireGuard its preshared key:
  which end may hold a newer key than the other, and what puts the two back
  in step.

  The mechanism. A helper beside the gateway renews WireGuard's preshared
  key in rounds. In a round, site A draws the key and sends it to site B
  through the relay; B answers with a tag of it; A sends "commit"; B gives
  the key to its WireGuard and answers "applied"; A gives the key to its
  WireGuard, last. WireGuard holds ONE preshared key per peer: if the two
  ends hold different keys, the next handshake fails.

  What is proved, for the model below:
    * Whatever was lost, timed out or failed, A's WireGuard never holds a
      newer key than B's (`a_never_ahead`). When the two differ, it is B
      that holds the newer one, and A, which drew that key, still has it.
    * Right after A gives its WireGuard the key of a round, both ends hold
      that same key (`in_step_after_apply`).
    * From ANY state, reached or not, in which B holds no key of a round A
      has not started, one round with nothing lost puts the two ends in
      step (`clean_round_repairs`). No step of it needs the tunnel.
    * If the two ends differ for 54 seconds or less, WireGuard has a
      handshake attempt after the repair and before it refuses data
      (`short_difference_unseen`).

  What the model takes from elsewhere, as the guards of its steps:
    * B acts on a "commit" only if A sent it, and A acts on an "applied"
      only if B sent it: the symbolic model `formal/pqwg-handoff.vp`
      (authentication of `c_commit` and `c_applied`).
    * B serves one round at a time, in the order they arrive, and round
      numbers rise.
    * An end reports "applied" only if giving the key to its WireGuard
      reported success.
    * WireGuard's three timers, from its paper: a new handshake from 120 s
      after the last good one, again every 5 s, data refused from 180 s. A
      trial of 9 December 2026 saw the same three figures.

  This file proves nothing about a program: the model is the claim "the
  helper behaves like this". It was written on 9 December 2026 from a
  prototype kept outside this repository. The program written since is
  `src/wgkey.rs`; `tests/wgkey_model.rs` runs its two ends against the
  definitions below (`St`, `Step`, `Inv`), by tests and not by proof. Found the same day, on a real OPNsense: a
  failed step at A left B ahead for nine rounds, which is the state the first
  statement describes. `formal/WIREGUARD-KEY-RESULTS-2026-12-09.md`.
-/

namespace PQTGProofs.WireGuardKey

/-- What the two ends hold, in round numbers. Round 0 is the key in place at the start. -/
structure St where
  /-- the round A is in (A's rounds rise by one) -/
  n : Nat
  /-- the last round for which A has sent "commit" -/
  commitA : Nat
  /-- the round whose key B's WireGuard holds -/
  b : Nat
  /-- the last round for which A has received B's "applied" -/
  toldA : Nat
  /-- the round whose key A's WireGuard holds -/
  a : Nat

/-- One thing that can happen. A lost message, a timeout, a crash, a step that fails: each is
a step that does NOT happen, so every such run is a run of this relation. -/
inductive Step : St → St → Prop
  /-- A starts a new round, whatever became of the one before. -/
  | start (s : St) : Step s { s with n := s.n + 1 }
  /-- A holds B's ack with the right tag for its round, and sends "commit". -/
  | commit (s : St) : Step s { s with commitA := s.n }
  /-- B gives the key of round `k` to its WireGuard: a round A committed, in rising order. -/
  | applyB (s : St) (k : Nat) (h1 : s.b < k) (h2 : k ≤ s.commitA) : Step s { s with b := k }
  /-- A receives B's "applied" for its round: B sends it only once it holds that key. -/
  | told (s : St) (h : s.b = s.n) : Step s { s with toldA := s.n }
  /-- A gives the key of its round to its WireGuard, only after B's "applied" for it. -/
  | applyA (s : St) (h : s.toldA = s.n) : Step s { s with a := s.n }

/-- Any number of steps. -/
inductive Steps : St → St → Prop
  | refl (s : St) : Steps s s
  | tail {s t u : St} : Steps s t → Step t u → Steps s u

/-- The start: both ends hold the key in place, no round yet. -/
def init : St := ⟨0, 0, 0, 0, 0⟩

/-- What holds in every state reached from the start. -/
def Inv (s : St) : Prop :=
  s.a ≤ s.toldA ∧ s.toldA ≤ s.b ∧ s.b ≤ s.commitA ∧ s.commitA ≤ s.n

theorem inv_step {s t : St} (hs : Inv s) (h : Step s t) : Inv t := by
  cases h with
  | start => simp only [Inv] at *; omega
  | commit => simp only [Inv] at *; omega
  | applyB k h1 h2 => simp only [Inv] at *; omega
  | told h => simp only [Inv] at *; omega
  | applyA h => simp only [Inv] at *; omega

theorem inv_reach {s : St} (h : Steps init s) : Inv s := by
  induction h with
  | refl => simp [Inv, init]
  | tail _ hst ih => exact inv_step ih hst

/-- **1. A is never ahead.** Whatever was lost, timed out or failed, A's WireGuard never holds
a newer key than B's. When the two differ, it is B that holds the newer one, and A, which drew
that key, still has it in hand. -/
theorem a_never_ahead {s : St} (h : Steps init s) : s.a ≤ s.b ∧ s.b ≤ s.n := by
  have hi := inv_reach h
  simp only [Inv] at hi
  omega

/-- **2. A round that completes leaves the two ends in step.** Right after A gives its
WireGuard the key of a round, both ends hold that same round's key. -/
theorem in_step_after_apply {s : St} (h : Steps init s) (ht : s.toldA = s.n) :
    ({ s with a := s.n } : St).a = ({ s with a := s.n } : St).b := by
  have hi := inv_reach h
  simp only [Inv] at hi
  show s.n = s.b
  omega

/-- One round with nothing lost: start, commit, B applies, B tells A, A applies. -/
def cleanRound (s : St) : St :=
  { n := s.n + 1, commitA := s.n + 1, b := s.n + 1, toldA := s.n + 1, a := s.n + 1 }

/-- **3. One clean round repairs anything.** From ANY state, reached or not (an end restarted
with an older key, a key typed by hand), provided only that B holds no key of a round that A
has not started, a single round with nothing lost puts the two ends in step. No step of the
repair needs the tunnel: the round travels through the gateway. -/
theorem clean_round_repairs (s : St) (hb : s.b ≤ s.n) :
    Steps s (cleanRound s) ∧ (cleanRound s).a = (cleanRound s).b := by
  refine ⟨?_, rfl⟩
  have s1 : Step s { s with n := s.n + 1 } := Step.start s
  have s2 := Step.commit { s with n := s.n + 1 }
  have s3 := Step.applyB { s with n := s.n + 1, commitA := s.n + 1 } (s.n + 1)
    (by show s.b < s.n + 1; omega) (by show s.n + 1 ≤ s.n + 1; omega)
  have s4 := Step.told { s with n := s.n + 1, commitA := s.n + 1, b := s.n + 1 } rfl
  have s5 := Step.applyA
    { s with n := s.n + 1, commitA := s.n + 1, b := s.n + 1, toldA := s.n + 1 } rfl
  exact Steps.tail (Steps.tail (Steps.tail (Steps.tail (Steps.tail (Steps.refl s) s1) s2) s3) s4) s5

/-!
## How long the two ends may differ before the tunnel notices

WireGuard's timers, in seconds, counted from the last good handshake of the session: a new
handshake is tried from `rekeyAfter` on, again every `rekeyTimeout`, and data is refused from
`rejectAfter` on. Values from WireGuard's paper (not on its protocol page); the trial of
9 December saw the same three: a new handshake every 120 s, failed first messages 5 s apart,
a tunnel that stopped 180 s after its last good handshake. The random delay of up to a third
of a second that WireGuard adds to a retry is counted in `rekeyTimeout + 1`.
-/

def rekeyAfter : Nat := 120
def rekeyTimeout : Nat := 5
def rejectAfter : Nat := 180

/-- **4. A difference of 54 seconds or less is never seen by the traffic.** The two ends start
to differ `d` seconds into a session (`d ≤ 120`, as a session in step is renewed at 120) and
are back in step `len` seconds later. If `len ≤ 54`, there is a handshake attempt `r` on
WireGuard's schedule at or after the repair and before data is refused. -/
theorem short_difference_unseen (d len : Nat) (hd : d ≤ rekeyAfter) (hl : len ≤ 54) :
    ∃ r k : Nat, r = rekeyAfter + (rekeyTimeout + 1) * k ∧ d + len ≤ r ∧ r < rejectAfter := by
  simp only [rekeyAfter, rekeyTimeout, rejectAfter] at *
  refine ⟨120 + 6 * ((d + len - 120 + 5) / 6), (d + len - 120 + 5) / 6, rfl, ?_, ?_⟩ <;> omega

end PQTGProofs.WireGuardKey
