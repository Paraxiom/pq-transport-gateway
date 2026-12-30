/-
  PQTGProofs.ReplayGuard

  The hello replay guard: how long it must remember a hello for the same
  hello never to be admitted twice.

  The mechanism (src/replay.rs, `proxy::admit_hello_v3`, and the same in the
  relay). A hello carries a signed timestamp in whole seconds. The server
  admits it when
    1. the timestamp is within `S` seconds of the server's wall clock, read
       in whole seconds, and
    2. the guard does not remember its `client_random`.
  The guard remembers an admitted hello for a window `W`, measured on the
  monotonic clock from the first sight, and forgets it after that.

  What is proved, for the model below:
    * If `W` is at least `2 * S + 1` seconds plus the processing delay `D`,
      no hello is admitted twice (`a_hello_is_admitted_at_most_once`). This
      holds for every sequence of presentations, in any order of hellos,
      with the cache full or not.
    * The bound is exact. For every shorter window there is a run that
      meets the same clock assumptions and admits one hello twice
      (`a_shorter_window_admits_a_hello_twice`).
    * In particular a window of `2 * S` seconds, with `S` = 120 s, admits a
      hello twice (`a_window_of_two_skews_admits_a_hello_twice`). That is
      the window the code had when this was found, on 2026-11-11: the
      timestamp check works in whole seconds, so a timestamp is acceptable
      during `2 * S + 1` seconds of real time, not `2 * S`.
    * A window of `2 * S + 2` seconds is enough when the delay is at most
      one second (`two_skews_plus_two_seconds_is_enough`).

  The clock assumptions, stated in `Clocks`. `K` is the number of ticks of
  the monotonic clock in one second.
    * One time base: the wall clock and the monotonic clock advance
      together. A wall clock that is set back during the window breaks
      this, and then a hello can be admitted again.
    * For each presentation the wall clock is read first, then the
      monotonic clock, then the guard runs.
    * `D` bounds the delay: the guard runs less than `D` ticks after the
      end of the wall-clock second that was read.
    * The guard handles one presentation at a time (it sits behind a lock),
      in the order of the list.

  Not modelled: the signature check that comes first (only hellos whose
  signature verifies reach the guard, so the list holds those); a restart
  of the process, which empties the guard, after which a hello admitted in
  the last window can be admitted once more.

  What is not proved here: that the Rust code implements this model. Two
  things tie the two together.
    * `tests/replay_model.rs` runs the real guard and the real admission
      function against a transcription of `fresh`, `sweep` and `step`
      below, on random runs, and plays `edgeRun` on the real code.
    * Since 2026-11-13 Verus checks the guard's own code (`src/replay.rs`)
      against `sweep` and against `step` once `fresh` holds, written again
      in `src/replay_spec.rs`, for every state, identifier and clock
      reading (`formal/VERUS-REPLAY-RESULTS-2026-11-13.md`). There the age
      test `W ≤ now - e.2` is the code's own comparison of two clock
      readings, taken as given. `fresh` and the clock readings are in the
      admission function, which the test alone ties to this model.
-/

import Mathlib.Tactic

namespace PQTGProofs.ReplayGuard

/-- One presentation of a hello to the server. -/
structure Pres (Id : Type) where
  /-- The hello's `client_random`, the key the guard remembers. -/
  id : Id
  /-- The hello's signed timestamp, in seconds. -/
  ts : Nat
  /-- The server's wall clock when it checked the timestamp, in whole
      seconds. -/
  wall : Nat
  /-- The server's monotonic clock reading handed to the guard, in ticks. -/
  mono : Nat
  /-- The instant the guard handles this presentation, in ticks. The guard
      does not see it; it appears only in the clock assumptions. -/
  proc : Nat

/-- What the guard remembers: `(client_random, tick of first sight)`, oldest
    first. -/
abbrev State (Id : Type) := List (Id × Nat)

variable {Id : Type} [DecidableEq Id]

/-- The timestamp check: within `S` seconds of the wall clock, either way.
    The code computes `timestamp.abs_diff(now_unix) <= max_skew_secs`. -/
def fresh (S : Nat) (p : Pres Id) : Prop := p.ts ≤ p.wall + S ∧ p.wall ≤ p.ts + S

instance (S : Nat) (p : Pres Id) : Decidable (fresh S p) := by
  unfold fresh; infer_instance

/-- Forget expired entries from the front: those whose age has reached the
    window. The subtraction stops at zero, as `Instant::duration_since`
    does. -/
def sweep (W now : Nat) (st : State Id) : State Id :=
  st.dropWhile (fun e => decide (W ≤ now - e.2))

/-- Present one hello. Returns the new state and whether it was admitted.
    A hello that fails the timestamp check never reaches the guard. -/
def step (S W cap : Nat) (st : State Id) (p : Pres Id) : State Id × Bool :=
  if fresh S p then
    if (sweep W p.mono st).any (fun e => decide (e.1 = p.id)) then
      (sweep W p.mono st, false)                     -- seen: a replay
    else if cap ≤ (sweep W p.mono st).length then
      (sweep W p.mono st, false)                     -- cache full: refused
    else
      (sweep W p.mono st ++ [(p.id, p.mono)], true)  -- first sight: admitted
  else (st, false)

/-- Present a whole sequence, in order; return the presentations admitted. -/
def admitted (S W cap : Nat) : State Id → List (Pres Id) → List (Pres Id)
  | _, [] => []
  | st, p :: ps =>
    if (step S W cap st p).2 then p :: admitted S W cap (step S W cap st p).1 ps
    else admitted S W cap (step S W cap st p).1 ps

/-- The clock assumptions for a run. `K` ticks of the monotonic clock make a
    second; `D` bounds the processing delay, in ticks. -/
structure Clocks (K D : Nat) (ps : List (Pres Id)) : Prop where
  /-- The guard handles the presentations in the order of the list. -/
  order : ps.Pairwise (fun a b => a.proc ≤ b.proc)
  /-- The wall clock is read first, then the monotonic clock, then the
      guard runs, less than `D` ticks after the end of the wall-clock second
      that was read. -/
  readings : ∀ p ∈ ps, p.wall * K ≤ p.mono ∧ p.mono ≤ p.proc ∧
    p.proc < (p.wall + 1) * K + D

/-! ## Steps -/

/-- `dropWhile` removes an element only if the test holds for that element. -/
theorem mem_dropWhile_or {α : Type} (q : α → Bool) :
    ∀ (l : List α) (e : α), e ∈ l → e ∈ l.dropWhile q ∨ q e = true
  | [], _, h => by simp at h
  | a :: l, e, h => by
    by_cases hq : q a = true
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr hq
      · have := mem_dropWhile_or q l e h'
        simpa [List.dropWhile_cons, hq] using this
    · left
      simpa [List.dropWhile_cons, hq] using h

omit [DecidableEq Id] in
/-- The sweep removes an entry only if its own age has reached the window. -/
theorem mem_sweep_or_expired {W now : Nat} {st : State Id} {e : Id × Nat} (h : e ∈ st) :
    e ∈ sweep W now st ∨ W ≤ now - e.2 := by
  rcases mem_dropWhile_or (fun e : Id × Nat => decide (W ≤ now - e.2)) st e h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (by simpa using h2)

/-- An admitted hello passed the timestamp check and is now remembered. -/
theorem step_admitted {S W cap : Nat} {st : State Id} {p : Pres Id}
    (h : (step S W cap st p).2 = true) :
    fresh S p ∧ (p.id, p.mono) ∈ (step S W cap st p).1 := by
  by_cases hf : fresh S p
  · by_cases hany : (sweep W p.mono st).any (fun e => decide (e.1 = p.id)) = true
    · rw [step, if_pos hf, if_pos hany] at h
      exact absurd h (by simp)
    · by_cases hcap : cap ≤ (sweep W p.mono st).length
      · rw [step, if_pos hf, if_neg hany, if_pos hcap] at h
        exact absurd h (by simp)
      · refine ⟨hf, ?_⟩
        rw [step, if_pos hf, if_neg hany, if_neg hcap]
        simp
  · rw [step, if_neg hf] at h
    exact absurd h (by simp)

/-- A hello that the guard still remembers after the sweep is refused, and
    stays remembered. -/
theorem step_remembered {S W cap : Nat} {st : State Id} {p : Pres Id} {m : Nat}
    (hf : fresh S p) (hin : (p.id, m) ∈ sweep W p.mono st) :
    (step S W cap st p).2 = false ∧ (p.id, m) ∈ (step S W cap st p).1 := by
  have hany : (sweep W p.mono st).any (fun e => decide (e.1 = p.id)) = true := by
    rw [List.any_eq_true]
    exact ⟨(p.id, m), hin, by simp⟩
  unfold step
  rw [if_pos hf, if_pos hany]
  exact ⟨rfl, hin⟩

/-- Whatever a step does with a fresh presentation, an entry that survived
    its sweep is still there afterwards. -/
theorem step_keeps_swept {S W cap : Nat} {st : State Id} {p : Pres Id} {e : Id × Nat}
    (hf : fresh S p) (hin : e ∈ sweep W p.mono st) : e ∈ (step S W cap st p).1 := by
  unfold step
  rw [if_pos hf]
  split_ifs
  · exact hin
  · exact hin
  · exact List.mem_append_left _ hin

/-- A presentation that fails the timestamp check changes nothing. -/
theorem step_not_fresh {S W cap : Nat} {st : State Id} {p : Pres Id} (hf : ¬ fresh S p) :
    step S W cap st p = (st, false) := by
  unfold step
  rw [if_neg hf]

/-- Only presentations of the run that pass the timestamp check are
    admitted. -/
theorem admitted_subset {S W cap : Nat} :
    ∀ (ps : List (Pres Id)) (st : State Id) (j : Pres Id),
      j ∈ admitted S W cap st ps → j ∈ ps ∧ fresh S j
  | [], _, j, h => by simp [admitted] at h
  | p :: ps, st, j, h => by
    unfold admitted at h
    split_ifs at h with hadm
    · rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨List.mem_cons_self, (step_admitted hadm).1⟩
      · have := admitted_subset ps _ j h'
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · have := admitted_subset ps _ j h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-! ## The window is long enough -/

/-- Once a hello with timestamp `ts` is remembered since tick `m0`, no later
    presentation of that hello is admitted. `hm0` says the first sight was
    not earlier than the first instant the timestamp was acceptable. -/
theorem not_admitted_again {S W cap K D : Nat} (hK : 0 < K)
    (hW : (2 * S + 1) * K + D ≤ W) {id : Id} {ts m0 : Nat}
    (hm0 : ts * K ≤ m0 + S * K) :
    ∀ (ps : List (Pres Id)) (st : State Id),
      (id, m0) ∈ st →
      ps.Pairwise (fun a b => a.proc ≤ b.proc) →
      (∀ p ∈ ps, p.mono ≤ p.proc ∧ p.proc < (p.wall + 1) * K + D) →
      ∀ j ∈ admitted S W cap st ps, ¬(j.id = id ∧ j.ts = ts)
  | [], _, _, _, _, j, hj => by simp [admitted] at hj
  | p :: ps, st, hmem, hord, hclk, j, hj => by
    rintro ⟨hid, hts⟩
    obtain ⟨hple, hord'⟩ := List.pairwise_cons.mp hord
    have hclk' : ∀ q ∈ ps, q.mono ≤ q.proc ∧ q.proc < (q.wall + 1) * K + D :=
      fun q hq => hclk q (List.mem_cons_of_mem _ hq)
    by_cases hf : fresh S p
    · rcases mem_sweep_or_expired (W := W) (now := p.mono) hmem with hin | hexp
      · -- The entry survives this sweep.
        have hkeep : (id, m0) ∈ (step S W cap st p).1 := step_keeps_swept hf hin
        unfold admitted at hj
        split_ifs at hj with hadm
        · rcases List.mem_cons.mp hj with rfl | hj'
          · -- `p` itself would be the second admission: the guard refuses it.
            rw [← hid] at hin
            have := (step_remembered (S := S) (cap := cap) hf hin).1
            rw [this] at hadm
            exact absurd hadm (by simp)
          · exact not_admitted_again hK hW hm0 ps _ hkeep hord' hclk' j hj' ⟨hid, hts⟩
        · exact not_admitted_again hK hW hm0 ps _ hkeep hord' hclk' j hj ⟨hid, hts⟩
      · -- The entry expires at `p`. Then the clocks have passed the last
        -- instant at which the timestamp is acceptable.
        obtain ⟨hjmem, hjfresh⟩ := admitted_subset (p :: ps) st j hj
        have hpj : p.proc ≤ j.proc := by
          rcases List.mem_cons.mp hjmem with rfl | hjps
          · exact le_refl _
          · exact hple j hjps
        obtain ⟨hpm, _⟩ := hclk p List.mem_cons_self
        obtain ⟨_, hjc⟩ := hclk j hjmem
        have hjw : j.wall ≤ ts + S := by rw [← hts]; exact hjfresh.2
        have h1 : (j.wall + 1) * K ≤ (ts + S + 1) * K :=
          Nat.mul_le_mul_right K (by omega)
        have h2 : (ts + S + 1) * K = ts * K + S * K + K := by ring
        have h3 : (2 * S + 1) * K = 2 * (S * K) + K := by ring
        have hWpos : 0 < W := by
          have : 0 < (2 * S + 1) * K := Nat.mul_pos (by omega) hK
          omega
        omega
    · rw [show admitted S W cap st (p :: ps)
          = admitted S W cap st ps by simp [admitted, step_not_fresh hf]] at hj
      exact not_admitted_again hK hW hm0 ps st hmem hord' hclk' j hj ⟨hid, hts⟩

/-- No two admitted presentations carry the same hello. -/
theorem admitted_pairwise_distinct {S W cap K D : Nat} (hK : 0 < K)
    (hW : (2 * S + 1) * K + D ≤ W) :
    ∀ (ps : List (Pres Id)) (st : State Id), Clocks K D ps →
      (admitted S W cap st ps).Pairwise (fun i j => ¬(j.id = i.id ∧ j.ts = i.ts))
  | [], _, _ => by simp [admitted]
  | p :: ps, st, hc => by
    obtain ⟨hple, hord'⟩ := List.pairwise_cons.mp hc.order
    have hc' : Clocks K D ps :=
      ⟨hord', fun q hq => hc.readings q (List.mem_cons_of_mem _ hq)⟩
    unfold admitted
    split_ifs with hadm
    · refine List.pairwise_cons.mpr ⟨?_, admitted_pairwise_distinct hK hW ps _ hc'⟩
      obtain ⟨hf, hin⟩ := step_admitted hadm
      obtain ⟨hwm, _, _⟩ := hc.readings p List.mem_cons_self
      have hm0 : p.ts * K ≤ p.mono + S * K := by
        have h1 : p.ts * K ≤ (p.wall + S) * K := Nat.mul_le_mul_right K hf.1
        have h2 : (p.wall + S) * K = p.wall * K + S * K := by ring
        omega
      exact not_admitted_again hK hW hm0 ps _ hin hord'
        (fun q hq => (hc'.readings q hq).2)
    · exact admitted_pairwise_distinct hK hW ps _ hc'

/-- A list in which no two elements carry the same hello holds a given hello
    at most once. -/
theorem count_le_one_of_pairwise (id : Id) (ts : Nat) :
    ∀ l : List (Pres Id), l.Pairwise (fun i j => ¬(j.id = i.id ∧ j.ts = i.ts)) →
      (l.filter (fun p => decide (p.id = id ∧ p.ts = ts))).length ≤ 1
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    by_cases ha : a.id = id ∧ a.ts = ts
    · have hnone : l.filter (fun p => decide (p.id = id ∧ p.ts = ts)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have := hhead b hb
        simp only [decide_eq_true_eq]
        rintro ⟨hbid, hbts⟩
        exact this ⟨hbid.trans ha.1.symm, hbts.trans ha.2.symm⟩
      rw [List.filter_cons, if_pos (show (fun p : Pres Id =>
        decide (p.id = id ∧ p.ts = ts)) a = true from decide_eq_true ha), hnone]
      simp
    · rw [List.filter_cons, if_neg (show ¬ (fun p : Pres Id =>
        decide (p.id = id ∧ p.ts = ts)) a = true from fun h => ha (of_decide_eq_true h))]
      exact count_le_one_of_pairwise id ts l htail

/-- **At most once.** With a window of at least `2 * S + 1` seconds plus the
    processing delay, and under the clock assumptions, every hello is
    admitted at most once: whatever is presented, in whatever order, however
    often, starting from any state of the guard. -/
theorem a_hello_is_admitted_at_most_once {S W cap K D : Nat} (hK : 0 < K)
    (hW : (2 * S + 1) * K + D ≤ W) (ps : List (Pres Id)) (st : State Id)
    (hc : Clocks K D ps) (id : Id) (ts : Nat) :
    ((admitted S W cap st ps).filter
      (fun p => decide (p.id = id ∧ p.ts = ts))).length ≤ 1 :=
  count_le_one_of_pairwise id ts _ (admitted_pairwise_distinct hK hW ps st hc)

/-- The window `2 * S + 2` seconds is enough when the guard runs within one
    second of the end of the wall-clock second it read (`D = K`). -/
theorem two_skews_plus_two_seconds_is_enough {S cap K : Nat} (hK : 0 < K)
    (ps : List (Pres Id)) (st : State Id) (hc : Clocks K K ps) (id : Id) (ts : Nat) :
    ((admitted S ((2 * S + 2) * K) cap st ps).filter
      (fun p => decide (p.id = id ∧ p.ts = ts))).length ≤ 1 :=
  a_hello_is_admitted_at_most_once hK (by ring_nf; omega) ps st hc id ts

/-! ## A shorter window is not enough -/

/-- The run that defeats a shorter window: a hello dated `S` seconds ahead
    of the server, presented at once and again at the last instant its
    timestamp is acceptable. -/
def edgeRun (S K D : Nat) (id : Id) : List (Pres Id) :=
  [ { id := id, ts := S, wall := 0, mono := 0, proc := 0 },
    { id := id, ts := S, wall := 2 * S,
      mono := (2 * S + 1) * K + D - 1, proc := (2 * S + 1) * K + D - 1 } ]

omit [DecidableEq Id] in
/-- The run meets the clock assumptions. -/
theorem edgeRun_clocks {S K D : Nat} (hK : 0 < K) (id : Id) :
    Clocks K D (edgeRun S K D id) := by
  have h3 : (2 * S + 1) * K = 2 * S * K + K := by ring
  constructor
  · simp [edgeRun]
  · intro p hp
    simp only [edgeRun, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp; omega
    · refine ⟨?_, le_refl _, ?_⟩ <;> simp only <;> omega

/-- **The bound is exact.** For every window shorter than `2 * S + 1`
    seconds plus the delay, the run above is admitted in full: the same
    hello, twice. -/
theorem a_shorter_window_admits_a_hello_twice {S W cap K D : Nat} (hK : 0 < K)
    (hcap : 0 < cap) (hW : W < (2 * S + 1) * K + D) (id : Id) :
    Clocks K D (edgeRun S K D id) ∧
      admitted S W cap [] (edgeRun S K D id) = edgeRun S K D id := by
  refine ⟨edgeRun_clocks hK id, ?_⟩
  have hexp : W ≤ (2 * S + 1) * K + D - 1 := by omega
  have hcap' : ¬ cap ≤ 0 := by omega
  have h2S : 2 * S ≤ S + S := by omega
  simp [edgeRun, admitted, step, fresh, sweep, hexp, hcap', h2S]

/-- The window the code had on 2026-11-11, twice the skew, with the default
    skew of 120 s and a clock in nanoseconds: the same hello is admitted
    twice, with no processing delay at all. -/
theorem a_window_of_two_skews_admits_a_hello_twice :
    Clocks (10 ^ 9) 0 (edgeRun 120 (10 ^ 9) 0 (0 : Nat)) ∧
      admitted 120 (2 * 120 * 10 ^ 9) 65536 [] (edgeRun 120 (10 ^ 9) 0 (0 : Nat))
        = edgeRun 120 (10 ^ 9) 0 (0 : Nat) :=
  a_shorter_window_admits_a_hello_twice (by norm_num) (by norm_num) (by norm_num) 0

end PQTGProofs.ReplayGuard
