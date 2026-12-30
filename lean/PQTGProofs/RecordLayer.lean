/-
  PQTGProofs.RecordLayer

  Safety properties of the session record layer as a state machine
  (wire 2.1 and 3.2: one AES-256-GCM key per direction, each direction
  counts its nonces from 0, each end accepts only the next expected frame).

  These are not size lemmas. They quantify over every sequence of frames an
  attacker can present.

  What is proved, for the model below:
    * Whatever sequence of counters is presented to a receiver, the frames it
      accepts carry exactly the counters `next, next+1, …` in that order
      (`accepted_is_consecutive`). So no frame is accepted twice
      (`no_replay`), none out of order (`accepted_in_order`), and the
      accepted frames are a subsequence of those presented
      (`accepted_sublist`).
    * A sender never uses a counter twice (`sender_counters_nodup`).
    * With one key per direction, no two different frames of a session share
      a (key, nonce) pair (`no_nonce_reuse`).
    * With a single key for both directions (the design before wire 2.1), the
      first frame of each direction shares its (key, nonce) pair
      (`single_key_reuses_a_nonce`). This is the defect of the 2026-10-14
      advisory, stated as a theorem.

  What is not proved: that the Rust code implements this model (checked by
  tests, see docs/THREAT-MODEL.md §5), and any property of AES-GCM itself.

  Mirrors: src/crypto.rs (`PqSession`: send and receive counters, the
  per-direction keys of docs/KEY-SCHEDULE.md §5).
-/

import Mathlib.Tactic

namespace PQTGProofs.RecordLayer

/-- Receiver state: the next counter it will accept. -/
structure Recv where
  next : Nat

/-- Present a frame with counter `c`. It is accepted only if it is the next
    expected one. -/
def Recv.accept (st : Recv) (c : Nat) : Option Recv :=
  if c = st.next then some ⟨st.next + 1⟩ else none

/-- Present a whole sequence of counters, in any order and with any
    repetitions; return the counters of the frames accepted, in order. A
    refused frame leaves the state unchanged. -/
def accepted : Recv → List Nat → List Nat
  | _, [] => []
  | st, c :: cs =>
    if c = st.next then c :: accepted ⟨st.next + 1⟩ cs else accepted st cs

/-- The accepted frames carry exactly the consecutive counters starting at
    the receiver's next expected value. -/
theorem accepted_is_consecutive (cs : List Nat) :
    ∀ st : Recv, ∃ k, accepted st cs = List.range' st.next k := by
  induction cs with
  | nil => intro st; exact ⟨0, by simp [accepted]⟩
  | cons c cs ih =>
    intro st
    by_cases h : c = st.next
    · obtain ⟨k, hk⟩ := ih ⟨st.next + 1⟩
      refine ⟨k + 1, ?_⟩
      simp only [accepted, h, if_true, hk]
      simp [List.range'_succ]
    · obtain ⟨k, hk⟩ := ih st
      exact ⟨k, by simp [accepted, h, hk]⟩

/-- No replay: no counter is accepted twice, whatever is presented. -/
theorem no_replay (st : Recv) (cs : List Nat) : (accepted st cs).Nodup := by
  obtain ⟨k, hk⟩ := accepted_is_consecutive cs st
  rw [hk]
  exact List.nodup_range'

/-- No reordering: accepted counters are strictly increasing. -/
theorem accepted_in_order (st : Recv) (cs : List Nat) :
    (accepted st cs).Pairwise (· < ·) := by
  obtain ⟨k, hk⟩ := accepted_is_consecutive cs st
  rw [hk]
  exact List.pairwise_lt_range'

/-- Nothing is accepted that was not presented, and order is kept. -/
theorem accepted_sublist (cs : List Nat) :
    ∀ st : Recv, (accepted st cs).Sublist cs := by
  induction cs with
  | nil => intro st; simp [accepted]
  | cons c cs ih =>
    intro st
    by_cases h : c = st.next
    · simp only [accepted, h, if_true]
      exact (ih ⟨st.next + 1⟩).cons₂ _
    · simp only [accepted, h, if_false]
      exact (ih st).cons _

/-- Every accepted counter is at least the starting value: a frame older
    than the receiver's position is never accepted. -/
theorem accepted_ge_next (st : Recv) (cs : List Nat) :
    ∀ c ∈ accepted st cs, st.next ≤ c := by
  obtain ⟨k, hk⟩ := accepted_is_consecutive cs st
  rw [hk]
  intro c hc
  exact (List.mem_range'_1.mp hc).1

/-- The counters a sender uses for its first `n` frames, starting at
    `start`: one each, incremented after every send. -/
def sent (start n : Nat) : List Nat := List.range' start n

theorem sender_counters_nodup (start n : Nat) : (sent start n).Nodup :=
  List.nodup_range'

/-- Direction of a frame. -/
inductive Dir where
  | c2s
  | s2c
  deriving DecidableEq, Repr

/-- A frame is identified by its direction and its counter. Its (key, nonce)
    pair under a key assignment `key`. -/
def keyNonce {K : Type} (key : Dir → K) (f : Dir × Nat) : K × Nat :=
  (key f.1, f.2)

/-- With a different key for each direction, two different frames never
    share a (key, nonce) pair. -/
theorem no_nonce_reuse {K : Type} (key : Dir → K)
    (hkeys : key .c2s ≠ key .s2c) :
    Function.Injective (keyNonce key) := by
  rintro ⟨d₁, n₁⟩ ⟨d₂, n₂⟩ h
  simp only [keyNonce, Prod.mk.injEq] at h
  obtain ⟨hk, hn⟩ := h
  have hd : d₁ = d₂ := by
    cases d₁ <;> cases d₂
    · rfl
    · exact absurd hk hkeys
    · exact absurd hk.symm hkeys
    · rfl
  simp [hd, hn]

/-- With one key for both directions and both counters starting at 0, the
    first request and the first response are two different frames with the
    same (key, nonce) pair. This is the nonce reuse fixed in wire 2.1. -/
theorem single_key_reuses_a_nonce {K : Type} (k : K) :
    ∃ f g : Dir × Nat, f ≠ g ∧ keyNonce (fun _ => k) f = keyNonce (fun _ => k) g :=
  ⟨(.c2s, 0), (.s2c, 0), by decide, rfl⟩

/-- And conversely: reuse can only come from equal keys. If two different
    frames share a (key, nonce) pair, then either the directions' keys are
    equal or the frames are the same frame. -/
theorem nonce_reuse_implies_equal_keys {K : Type} (key : Dir → K)
    {f g : Dir × Nat} (hfg : f ≠ g) (h : keyNonce key f = keyNonce key g) :
    key .c2s = key .s2c := by
  by_contra hne
  exact hfg (no_nonce_reuse key hne h)

end PQTGProofs.RecordLayer
