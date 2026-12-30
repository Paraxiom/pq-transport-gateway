/-
  PQTGProofs.Suites

  Properties of the suite rules of `src/suite.rs` (design:
  docs/design/ALGORITHM-PROFILES-2026-11-09.md, sections 4.1 to 4.3).

  These are not size lemmas. They are statements about what the choice rule
  and the signed-bytes encoding allow, for every offer an attacker can send,
  and one agreement theorem that holds under a stated unforgeability
  hypothesis.

  What is proved:
    * Whatever is chosen is a suite of the policy, was offered, and is
      available (`choose_mem_allowed`, `choose_offered`, `choose_available`).
    * With a well-formed policy the chosen suite is in the policy's profile
      (`choose_profile`); so no offer makes a standard policy yield the
      compact suite (`no_downgrade`), nor a compact policy a standard one
      (`no_silent_upgrade`).
    * A suite the policy does not list is never chosen
      (`choose_only_listed`); so a policy that lists the category 5 suite
      alone never yields the category 3 one, whatever is offered
      (`no_downgrade_to_std3`), and one that lists `hash-5` alone never
      yields `hash-1` (`no_downgrade_to_hash1`).
    * The hash profile (ML-KEM with SLH-DSA, added on 2026-11-26) is a third
      profile under the same rule: no offer yields a suite of another
      profile than the policy's (`no_suite_of_another_profile`), and a
      verifier never accepts on the strength of a signature of another
      profile's algorithm
      (`verifier_never_accepts_intent_of_another_profile`).
    * The server's order decides: the first suite of the policy is chosen
      whenever it is offered and available (`prefers_first`), so with the
      category 5 suite listed first an offer cannot move a peer to the
      lighter one while the stronger is on offer.
    * An offer containing a known suite of another profile is refused
      (`foreign_offer_refused`).
    * The choice depends on which suites are offered, not on the order the
      client lists them in (`choose_ignores_offer_order`).
    * The bytes that get signed determine the algorithm, the domain and the
      message (`signedBytes_injective`).
    * Agreement: if a verifier accepts a signature under the suite it chose,
      and signatures under the signer's key are unforgeable, then the signer
      signed for exactly that algorithm, that domain and that message
      (`accepted_implies_signer_agrees`), and a verifier with a standard
      policy never accepts on the strength of a Falcon signature
      (`standard_verifier_never_accepts_falcon_intent`).
    * The same to the suite, not only to the profile: the signer signed for
      the algorithm of a suite the verifier's policy lists
      (`accepted_implies_signer_meant_a_listed_suite`), so a verifier whose
      policy lists the category 5 suite alone never accepts on the strength
      of an ML-DSA-65 signature
      (`category5_verifier_never_accepts_mldsa65_intent`).

  What the model also says, and no theorem softens: a policy that lists both
  standard suites lets the lighter one be chosen (`choose` takes whatever is
  listed, offered and available). Such a peer is only as strong as the
  lighter suite. The default policy lists the category 5 suite alone.

  What is assumed, not proved: unforgeability of the signature scheme. It
  appears as an explicit hypothesis, never as an axiom. Nothing here is a
  computational proof, and nothing here proves that the Rust code implements
  this model. The link is by testing: `tests/lean_models.rs` runs
  `choose_suite`, `check_chosen` and `signed_bytes` against a transcription
  of `choose`, `clientAccepts` and `signedBytes` on random inputs, and checks
  the conclusions of the theorems on the code's own answers. The code also
  refuses badly shaped offers (empty, too long, a zero or repeated
  identifier), which this model does not look at.
-/

import Mathlib.Tactic

namespace PQTGProofs.Suites

inductive Profile where
  | standard
  | compact
  /-- ML-KEM with SLH-DSA (FIPS 205), added on 2026-11-26. -/
  | hash
  deriving DecidableEq, Repr

/-- Signature algorithms. -/
inductive Alg where
  | mldsa87
  | mldsa65
  | falcon512
  | slhdsa256s
  | slhdsa128f
  | slhdsa256f
  deriving DecidableEq, Repr

def Alg.id : Alg → Nat
  | .slhdsa128f => 0x0203
  | .slhdsa256s => 0x0204
  | .falcon512 => 0x0205
  | .slhdsa256f => 0x0206
  | .mldsa65 => 0x0211
  | .mldsa87 => 0x0212

def Alg.profile : Alg → Profile
  | .mldsa87 => .standard
  | .mldsa65 => .standard
  | .falcon512 => .compact
  | .slhdsa256s => .hash
  | .slhdsa128f => .hash
  | .slhdsa256f => .hash

theorem alg_id_injective {a b : Alg} (h : a.id = b.id) : a = b := by
  cases a <;> cases b <;> simp [Alg.id] at h <;> rfl

/-- The three suites: ML-KEM-1024 with ML-DSA-87 (category 5, the default
    since 2026-11-15), ML-KEM-768 with ML-DSA-65 (category 3, the lighter
    option of the standard profile), and ML-KEM-768 with Falcon-512. -/
inductive Suite where
  | std5
  | std3
  | compact
  /-- ML-KEM-1024 with SLH-DSA-SHAKE-256s, category 5: the hash profile's
      default. -/
  | hash5
  /-- ML-KEM-768 with SLH-DSA-SHAKE-128f, category 1: the hash profile's
      fast suite. -/
  | hash1
  /-- ML-KEM-1024 with SLH-DSA-SHAKE-256f, category 5: the hash profile's
      suite with the fast, larger signature (2026-11-27). -/
  | hash5f
  deriving DecidableEq, Repr

def Suite.id : Suite → Nat
  | .std3 => 0x1001
  | .std5 => 0x1002
  | .compact => 0x1101
  | .hash1 => 0x1201
  | .hash5 => 0x1202
  | .hash5f => 0x1203

def Suite.sig : Suite → Alg
  | .std5 => .mldsa87
  | .std3 => .mldsa65
  | .compact => .falcon512
  | .hash5 => .slhdsa256s
  | .hash1 => .slhdsa128f
  | .hash5f => .slhdsa256f

def Suite.profile (s : Suite) : Profile := s.sig.profile

/-- Every suite, for enumeration. -/
def allSuites : List Suite := [.std5, .std3, .compact, .hash5, .hash1, .hash5f]

theorem mem_allSuites (s : Suite) : s ∈ allSuites := by
  cases s <;> simp [allSuites]

theorem suite_id_injective {a b : Suite} (h : a.id = b.id) : a = b := by
  cases a <;> cases b <;> simp [Suite.id] at h <;> rfl

theorem zero_is_not_a_suite (s : Suite) : s.id ≠ 0 := by
  cases s <;> simp [Suite.id]

/-- The offer contains a known suite of a profile other than `p`. -/
def foreign (p : Profile) (offer : List Nat) : Bool :=
  allSuites.any (fun s => decide (s.profile ≠ p) && decide (s.id ∈ offer))

theorem foreign_iff (p : Profile) (offer : List Nat) :
    foreign p offer = true ↔ ∃ s : Suite, s.profile ≠ p ∧ s.id ∈ offer := by
  unfold foreign
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, _, hs⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨s, hs.1, hs.2⟩
  · rintro ⟨s, h1, h2⟩
    exact ⟨s, mem_allSuites s, by simp [h1, h2]⟩

/-- The server's choice: refuse an offer that reaches into another profile;
    otherwise take the first suite of the policy, in the server's order, that
    is offered and available (a key share and a server key exist). -/
def choose (p : Profile) (allowed : List Suite) (avail : Suite → Bool)
    (offer : List Nat) : Option Suite :=
  if foreign p offer then none
  else allowed.find? (fun s => decide (s.id ∈ offer) && avail s)

variable {p : Profile} {allowed : List Suite} {avail : Suite → Bool}
  {offer : List Nat} {s : Suite}

theorem choose_eq_find (h : choose p allowed avail offer = some s) :
    allowed.find? (fun s => decide (s.id ∈ offer) && avail s) = some s := by
  unfold choose at h
  split_ifs at h
  exact h

/-- Whatever is chosen is a suite of the policy. -/
theorem choose_mem_allowed (h : choose p allowed avail offer = some s) :
    s ∈ allowed :=
  List.mem_of_find?_eq_some (choose_eq_find h)

/-- Whatever is chosen was offered. -/
theorem choose_offered (h : choose p allowed avail offer = some s) :
    s.id ∈ offer := by
  have := List.find?_some (choose_eq_find h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- Whatever is chosen is available. -/
theorem choose_available (h : choose p allowed avail offer = some s) :
    avail s = true := by
  have := List.find?_some (choose_eq_find h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-- With a policy whose suites all belong to its profile, the chosen suite
    is in that profile. -/
theorem choose_profile (hpol : ∀ t ∈ allowed, t.profile = p)
    (h : choose p allowed avail offer = some s) : s.profile = p :=
  hpol s (choose_mem_allowed h)

/-- No downgrade: whatever is offered, a standard policy never yields the
    compact suite. -/
theorem no_downgrade (hpol : ∀ t ∈ allowed, t.profile = Profile.standard)
    (avail : Suite → Bool) (offer : List Nat) :
    choose .standard allowed avail offer ≠ some .compact := by
  intro h
  have := choose_profile hpol h
  simp [Suite.profile, Suite.sig, Alg.profile] at this

/-- The same in the other direction: a compact policy never yields a
    standard suite. One profile per peer, both ways. -/
theorem no_silent_upgrade (hpol : ∀ t ∈ allowed, t.profile = Profile.compact)
    (avail : Suite → Bool) (offer : List Nat) (t : Suite)
    (ht : t.profile = Profile.standard) :
    choose .compact allowed avail offer ≠ some t := by
  intro h
  have := choose_profile hpol h
  rw [ht] at this
  cases this

/-- A suite the policy does not list is never chosen, whatever is offered
    and whatever is available. -/
theorem choose_only_listed (t : Suite) (hnot : t ∉ allowed)
    (avail : Suite → Bool) (offer : List Nat) :
    choose p allowed avail offer ≠ some t := by
  intro h
  exact hnot (choose_mem_allowed h)

/-- No downgrade inside the standard profile: a policy that lists the
    category 5 suite alone never yields the category 3 one. -/
theorem no_downgrade_to_std3 (avail : Suite → Bool) (offer : List Nat) :
    choose p [Suite.std5] avail offer ≠ some .std3 :=
  choose_only_listed .std3 (by simp) avail offer

/-- The same inside the hash profile: a policy that lists the category 5
    suite alone never yields the category 1 one. -/
theorem no_downgrade_to_hash1 (avail : Suite → Bool) (offer : List Nat) :
    choose p [Suite.hash5] avail offer ≠ some .hash1 :=
  choose_only_listed .hash1 (by simp) avail offer

/-- One profile per peer, for every pair of profiles: with a well-formed
    policy no offer yields a suite of another profile. `no_downgrade` and
    `no_silent_upgrade` are two cases of it; the hash profile brings four
    more (a standard or a compact policy never yields an SLH-DSA suite, and
    a hash policy never yields a lattice one). -/
theorem no_suite_of_another_profile (hpol : ∀ t ∈ allowed, t.profile = p)
    (t : Suite) (ht : t.profile ≠ p) :
    choose p allowed avail offer ≠ some t := by
  intro h
  exact ht (choose_profile hpol h)

/-- The server's order decides: when the first suite of the policy is
    offered and available, and the offer reaches into no other profile, that
    suite is the choice, whatever else is offered and in whatever order. -/
theorem prefers_first (rest : List Suite) (hforeign : foreign p offer = false)
    (hoff : s.id ∈ offer) (hav : avail s = true) :
    choose p (s :: rest) avail offer = some s := by
  unfold choose
  simp [hforeign, hoff, hav]

/-- An offer that contains a known suite of another profile is refused,
    whatever else it contains. -/
theorem foreign_offer_refused (t : Suite) (hp : t.profile ≠ p)
    (ht : t.id ∈ offer) : choose p allowed avail offer = none := by
  have : foreign p offer = true := (foreign_iff p offer).mpr ⟨t, hp, ht⟩
  simp [choose, this]

/-- The choice depends on which identifiers are offered, not on their order
    or repetition: two offers with the same members give the same choice. -/
theorem choose_ignores_offer_order {o₁ o₂ : List Nat}
    (h : ∀ n, n ∈ o₁ ↔ n ∈ o₂) :
    choose p allowed avail o₁ = choose p allowed avail o₂ := by
  have hf : foreign p o₁ = foreign p o₂ := by
    unfold foreign
    congr 1
    funext t
    simp [h]
  have hpred : (fun t : Suite => decide (t.id ∈ o₁) && avail t) =
      (fun t : Suite => decide (t.id ∈ o₂) && avail t) := by
    funext t
    simp [h]
  unfold choose
  rw [hf, hpred]

/-- The client's check on the answer: the chosen identifier must be one it
    offered. -/
def clientAccepts (offer : List Nat) (chosen : Nat) : Bool :=
  decide (chosen ∈ offer)

/-- An honest server's choice always passes the client's check. -/
theorem honest_choice_passes_client_check
    (h : choose p allowed avail offer = some s) :
    clientAccepts offer s.id = true := by
  simp [clientAccepts, choose_offered h]

/-- The byte string that is signed, over an arbitrary fixed label:
    `label ++ [algorithm id, length of domain] ++ domain ++
     [length of message] ++ message`.
    The multi-byte fields of the code are single fields here. -/
def signedBytes (label : List Nat) (a : Alg) (dom m : List Nat) : List Nat :=
  label ++ (a.id :: dom.length :: (dom ++ (m.length :: m)))

/-- The signed bytes determine the algorithm, the domain and the message.
    The length prefix on the domain is what makes this hold: without it, a
    byte could move between the domain and the message. -/
theorem signedBytes_injective {label : List Nat} {a a' : Alg}
    {dom dom' m m' : List Nat}
    (h : signedBytes label a dom m = signedBytes label a' dom' m') :
    a = a' ∧ dom = dom' ∧ m = m' := by
  unfold signedBytes at h
  have h' := List.append_cancel_left h
  simp only [List.cons.injEq] at h'
  obtain ⟨ha, hlen, hrest⟩ := h'
  obtain ⟨hdom, htail⟩ := List.append_inj hrest hlen
  simp only [List.cons.injEq] at htail
  exact ⟨alg_id_injective ha, hdom, htail.2⟩

section Agreement

-- Abstract keys and signatures.
variable {Key Sig : Type}

-- `Verify k bytes σ`: the signature check of the scheme.
variable (Verify : Key → List Nat → Sig → Prop)

-- `Signed k bytes`: the holder of `k`'s signing key signed `bytes`.
variable (Signed : Key → List Nat → Prop)

/-- Unforgeability of signatures under key `k`, as a hypothesis: whatever
    verifies under `k` was signed by its holder. This is the idealized form of
    EUF-CMA. It is assumed of the scheme; it is not proved here. -/
def Unforgeable (k : Key) : Prop :=
  ∀ bytes σ, Verify k bytes σ → Signed k bytes

/-- What a verifier does: run the choice rule, then check the signature with
    the chosen suite's algorithm, for the expected domain. -/
def Accepts (label : List Nat) (p : Profile) (allowed : List Suite)
    (avail : Suite → Bool) (offer : List Nat) (dom : List Nat)
    (k : Key) (m : List Nat) (σ : Sig) : Prop :=
  ∃ s, choose p allowed avail offer = some s ∧
    Verify k (signedBytes label s.sig dom m) σ

/-- Agreement. If the verifier accepts, signatures under `k` are unforgeable,
    and the holder of `k` signs only byte strings of the form
    `signedBytes label a' dom' m'` that it means (`Meant a' dom' m'`), then
    the holder meant exactly the algorithm of a suite of the verifier's
    profile, the expected domain, and the message the verifier accepted. -/
theorem accepted_implies_signer_agrees
    {label dom m : List Nat} {k : Key} {σ : Sig}
    (Meant : Alg → List Nat → List Nat → Prop)
    (hpol : ∀ t ∈ allowed, t.profile = p)
    (hunf : Unforgeable Verify Signed k)
    (hsigner : ∀ bytes, Signed k bytes →
        ∃ a' dom' m', bytes = signedBytes label a' dom' m' ∧ Meant a' dom' m')
    (hacc : Accepts Verify label p allowed avail offer dom k m σ) :
    ∃ a, a.profile = p ∧ Meant a dom m := by
  obtain ⟨s, hch, hver⟩ := hacc
  obtain ⟨a', dom', m', hbytes, hmeant⟩ := hsigner _ (hunf _ _ hver)
  obtain ⟨rfl, rfl, rfl⟩ := signedBytes_injective hbytes
  exact ⟨s.sig, choose_profile hpol hch, hmeant⟩

/-- Consequence for the downgrade case: if the holder of `k` only ever signs
    with Falcon-512, a verifier whose policy is standard never accepts. -/
theorem standard_verifier_never_accepts_falcon_intent
    {label dom m : List Nat} {k : Key} {σ : Sig}
    (Meant : Alg → List Nat → List Nat → Prop)
    (hpol : ∀ t ∈ allowed, t.profile = Profile.standard)
    (hunf : Unforgeable Verify Signed k)
    (hsigner : ∀ bytes, Signed k bytes →
        ∃ a' dom' m', bytes = signedBytes label a' dom' m' ∧ Meant a' dom' m')
    (honly_falcon : ∀ a' dom' m', Meant a' dom' m' → a' = Alg.falcon512) :
    ¬ Accepts Verify label .standard allowed avail offer dom k m σ := by
  intro hacc
  obtain ⟨a, hprof, hmeant⟩ :=
    accepted_implies_signer_agrees Verify Signed Meant hpol hunf hsigner hacc
  have := honly_falcon _ _ _ hmeant
  subst this
  simp [Alg.profile] at hprof

/-- The same for every profile: if the holder of `k` only ever signs with
    algorithms of other profiles than the verifier's, the verifier never
    accepts. In particular a verifier whose policy is the hash profile never
    accepts on the strength of a lattice signature (ML-DSA or Falcon), and a
    standard or compact one never on the strength of an SLH-DSA signature. -/
theorem verifier_never_accepts_intent_of_another_profile
    {label dom m : List Nat} {k : Key} {σ : Sig}
    (Meant : Alg → List Nat → List Nat → Prop)
    (hpol : ∀ t ∈ allowed, t.profile = p)
    (hunf : Unforgeable Verify Signed k)
    (hsigner : ∀ bytes, Signed k bytes →
        ∃ a' dom' m', bytes = signedBytes label a' dom' m' ∧ Meant a' dom' m')
    (hother : ∀ a' dom' m', Meant a' dom' m' → a'.profile ≠ p) :
    ¬ Accepts Verify label p allowed avail offer dom k m σ := by
  intro hacc
  obtain ⟨a, hprof, hmeant⟩ :=
    accepted_implies_signer_agrees Verify Signed Meant hpol hunf hsigner hacc
  exact hother _ _ _ hmeant hprof

/-- Agreement, to the suite. If the verifier accepts, signatures under `k`
    are unforgeable and the holder of `k` signs only what it means, then the
    holder meant the algorithm of a suite the verifier's policy lists, not
    only an algorithm of its profile. No hypothesis on the policy is
    needed. -/
theorem accepted_implies_signer_meant_a_listed_suite
    {label dom m : List Nat} {k : Key} {σ : Sig}
    (Meant : Alg → List Nat → List Nat → Prop)
    (hunf : Unforgeable Verify Signed k)
    (hsigner : ∀ bytes, Signed k bytes →
        ∃ a' dom' m', bytes = signedBytes label a' dom' m' ∧ Meant a' dom' m')
    (hacc : Accepts Verify label p allowed avail offer dom k m σ) :
    ∃ t ∈ allowed, Meant t.sig dom m := by
  obtain ⟨t, hch, hver⟩ := hacc
  obtain ⟨a', dom', m', hbytes, hmeant⟩ := hsigner _ (hunf _ _ hver)
  obtain ⟨rfl, rfl, rfl⟩ := signedBytes_injective hbytes
  exact ⟨t, choose_mem_allowed hch, hmeant⟩

/-- Consequence inside the standard profile: if the holder of `k` only ever
    signs with ML-DSA-65, a verifier whose policy lists the category 5 suite
    alone never accepts, whatever is offered. -/
theorem category5_verifier_never_accepts_mldsa65_intent
    {label dom m : List Nat} {k : Key} {σ : Sig}
    (Meant : Alg → List Nat → List Nat → Prop)
    (hunf : Unforgeable Verify Signed k)
    (hsigner : ∀ bytes, Signed k bytes →
        ∃ a' dom' m', bytes = signedBytes label a' dom' m' ∧ Meant a' dom' m')
    (honly_65 : ∀ a' dom' m', Meant a' dom' m' → a' = Alg.mldsa65) :
    ¬ Accepts Verify label p [Suite.std5] avail offer dom k m σ := by
  intro hacc
  obtain ⟨t, ht, hmeant⟩ :=
    accepted_implies_signer_meant_a_listed_suite Verify Signed Meant hunf hsigner hacc
  have ht5 : t = Suite.std5 := by simpa using ht
  subst ht5
  have h := honly_65 _ _ _ hmeant
  simp [Suite.sig] at h

end Agreement

end PQTGProofs.Suites
