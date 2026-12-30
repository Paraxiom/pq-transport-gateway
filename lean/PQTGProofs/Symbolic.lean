/-
  PQTGProofs.Symbolic

  Secrecy of the gateway's keys in a symbolic model: what an attacker can
  and cannot compute from everything it sees and holds.

  The model. Messages are terms: atoms, pairs, hashes, keyed hashes (`mac`,
  for HMAC), public keys, KEM ciphertexts, signatures, sealed frames. The
  attacker starts from a set of terms `K` and applies the rules of `Derives`
  as often as it likes: it pairs and splits, hashes, computes a keyed hash
  when it has the key and the message, encapsulates to any key, decapsulates
  when it has the decapsulation key, signs with a key it has, reads the
  message of any signature, seals, and opens a frame when it has the key.
  There is no rule that inverts a hash or a keyed hash, none that opens a
  ciphertext or a frame without the key, none that gets a private key from a
  public one.

  The key schedule is the one of docs/KEY-SCHEDULE.md §4 and §5 (wire 3.2):

      ck0         = hash(D.chain)
      ck1         = mac(ck0, D.mixKem ‖ kem_ss)
      ck2         = mac(ck1, D.mixQkd ‖ qkd)            Hybrid only
      ck3         = mac(ck2 or ck1, D.mixTranscript ‖ transcript)
      session_key = mac(ck3, D.sessionKey)
      k_c2s       = mac(session_key, D.c2s)
      k_s2c       = mac(session_key, D.s2c)

  What is proved:
    * Soundness of the invariant `MayKnow` (`mayKnow_of_derives`): whatever
      the attacker derives satisfies it. Every secrecy result below is this
      theorem plus a computation on terms.
    * Hybrid: the session key is not derivable if the KEM secret is secret,
      and not derivable if the QKD key is secret
      (`hybrid_session_key_secret`). One of the two is enough.
    * The two direction keys are not derivable under the same condition
      (`hybrid_direction_keys_secret`), and the same for a session without
      QKD (`pqc_session_key_secret`).
    * For the messages of one honest handshake and its first frames
      (`view`):
        - with both signing keys and the QKD key in the attacker's hands,
          the session key and a key delivered in a frame stay out of reach
          (`past_session_secret_after_signing_keys_leak`). This is forward
          secrecy with respect to the signing keys;
        - with the decapsulation key and the KEM secret in the attacker's
          hands, a Hybrid session key and the delivered key stay out of
          reach while the QKD key is secret
          (`kem_break_does_not_expose_a_hybrid_session`);
        - with one direction key in the attacker's hands, the other
          direction key, the session key and what was delivered under the
          other key stay out of reach
          (`a_leaked_direction_key_does_not_give_the_other`).
    * Different purposes give different keys: the two record keys differ,
      a session without QKD never has the key of a Hybrid session, and a
      Hybrid session key determines its three inputs
      (`record_keys_differ`, `pqc_and_hybrid_session_keys_differ`,
      `hybrid_session_key_binds_its_inputs`). These are statements about
      terms: in bytes they hold short of a hash collision.
    * Sessions are independent: the session key of another session, handed
      to the attacker, does not help against this one
      (`another_sessions_key_does_not_help`).
    * The key schedule designed for the next wire version, not built yet,
      has the same hybrid property and the same separation of the two
      directions (`v4_direction_keys_secret`,
      `v4_leaked_direction_key_does_not_give_the_other`).
    * The model is not blind. With the decapsulation key the attacker gets
      the KEM secret (`decapsulation_key_gives_the_kem_secret`), and from
      there the key of a session without QKD
      (`ephemeral_key_leak_exposes_a_pqc_session`); with both inputs it gets
      a Hybrid session key (`both_inputs_give_the_hybrid_session_key`).
      Forward secrecy therefore rests on the ephemeral decapsulation key
      being erased, which is a property of the code, not of this model.

  What the model assumes, and what it does not show:
    * Perfect primitives. `mac` hides both its key and its message. For the
      step where a secret enters as the MESSAGE under a chaining key the
      attacker knows (the KEM secret under the public `ck0`; the QKD key
      under `ck1` when the KEM is broken), that is more than the PRF
      property of HMAC-SHA3-256: it is a random-oracle or dual-PRF
      assumption. The hybrid result depends on it.
    * It is a statement about deduction from a set of messages. `hK` in the
      general theorems says every message the attacker holds keeps the
      secrets under a protection it cannot remove; `view` shows the honest
      handshake's messages have that shape. That honest parties never emit
      anything else, in any run, under an active attacker, is not proved
      here. `formal/` checks that with a symbolic tool, within a bound.
    * No probabilities, no key sizes, no timing. Not a computational proof.
    * Nothing proves that the Rust code computes these terms. The link is
      by testing: `tests/lean_models.rs` rebuilds the session key and the
      record keys as the nested keyed hashes written below and compares
      them with what the code derives; the known-answer vectors of
      `tests/vectors/` check the same derivation from an independent
      generator.
    * Wire 2.1 has another, older key schedule (flat labels). It is not
      modelled here.
-/

import Mathlib.Tactic

namespace PQTGProofs.Symbolic

/-- Messages. -/
inductive Term where
  /-- A value with no structure: a secret, a random, a constant. -/
  | atom : Nat → Term
  | pair : Term → Term → Term
  /-- SHA3-256 of a term. -/
  | hash : Term → Term
  /-- HMAC: `mac key message`. -/
  | mac : Term → Term → Term
  /-- The public key of a private key (encapsulation or verification). -/
  | pk : Term → Term
  /-- A KEM ciphertext: `kem ek ss` carries the secret `ss` for the holder
      of the decapsulation key of `ek`. -/
  | kem : Term → Term → Term
  /-- A signature: `sig sk m`. -/
  | sig : Term → Term → Term
  /-- A sealed frame: `aead key plaintext`. -/
  | aead : Term → Term → Term
  deriving DecidableEq

/-- What the attacker can compute from the set `K`. -/
inductive Derives (K : Set Term) : Term → Prop where
  | ax {t} : t ∈ K → Derives K t
  | pair {a b} : Derives K a → Derives K b → Derives K (.pair a b)
  | fst {a b} : Derives K (.pair a b) → Derives K a
  | snd {a b} : Derives K (.pair a b) → Derives K b
  | hash {a} : Derives K a → Derives K (.hash a)
  | mac {k m} : Derives K k → Derives K m → Derives K (.mac k m)
  | pk {s} : Derives K s → Derives K (.pk s)
  | encap {e s} : Derives K e → Derives K s → Derives K (.kem e s)
  | decap {d s} : Derives K (.kem (.pk d) s) → Derives K d → Derives K s
  | sign {k m} : Derives K k → Derives K m → Derives K (.sig k m)
  | readSig {k m} : Derives K (.sig k m) → Derives K m
  | encrypt {k m} : Derives K k → Derives K m → Derives K (.aead k m)
  | decrypt {k m} : Derives K (.aead k m) → Derives K k → Derives K m

/-- The invariant: an over-approximation of what the attacker may come to
    know. `S` is the set of secret atoms; `P` is a set of hashes and keyed
    hashes handed to the attacker as they are (a leaked derived key).

    A ciphertext may be known if its content may be known or its
    decapsulation key may not; likewise a sealed frame. A hash or keyed hash
    may be known if the attacker can compute it from its inputs, or if it
    was handed over. -/
def MayKnow (S : Set Nat) (P : Set Term) : Term → Prop
  | .atom n => n ∉ S
  | .pair a b => MayKnow S P a ∧ MayKnow S P b
  | .hash a => MayKnow S P a ∨ .hash a ∈ P
  | .mac k m => (MayKnow S P k ∧ MayKnow S P m) ∨ .mac k m ∈ P
  | .pk _ => True
  | .kem (.pk d) s => MayKnow S P s ∨ ¬ MayKnow S P d
  | .kem _ s => MayKnow S P s
  | .sig _ m => MayKnow S P m
  | .aead k m => MayKnow S P m ∨ ¬ MayKnow S P k

/-- **Soundness.** If everything the attacker starts with satisfies the
    invariant, so does everything it derives. -/
theorem mayKnow_of_derives {S : Set Nat} {P K : Set Term}
    (hK : ∀ t ∈ K, MayKnow S P t) {t : Term} (h : Derives K t) : MayKnow S P t := by
  induction h with
  | ax h => exact hK _ h
  | pair _ _ iha ihb => simp only [MayKnow]; exact ⟨iha, ihb⟩
  | fst _ ih => simp only [MayKnow] at ih; exact ih.1
  | snd _ ih => simp only [MayKnow] at ih; exact ih.2
  | hash _ ih => simp only [MayKnow]; exact Or.inl ih
  | mac _ _ ihk ihm => simp only [MayKnow]; exact Or.inl ⟨ihk, ihm⟩
  | pk _ _ => simp only [MayKnow]
  | @encap e s _ _ _ ihs => cases e <;> simp [MayKnow, ihs]
  | decap _ _ ihc ihd =>
    simp only [MayKnow] at ihc
    rcases ihc with h | h
    · exact h
    · exact absurd ihd h
  | sign _ _ _ ihm => simp only [MayKnow]; exact ihm
  | readSig _ ih => simp only [MayKnow] at ih; exact ih
  | encrypt _ _ _ ihm => simp only [MayKnow]; exact Or.inl ihm
  | decrypt _ _ ihc ihk =>
    simp only [MayKnow] at ihc
    rcases ihc with h | h
    · exact h
    · exact absurd ihk h

/-- What does not satisfy the invariant cannot be derived. -/
theorem not_derives {S : Set Nat} {P K : Set Term} (hK : ∀ t ∈ K, MayKnow S P t)
    {t : Term} (ht : ¬ MayKnow S P t) : ¬ Derives K t :=
  fun h => ht (mayKnow_of_derives hK h)

/-- A secret atom is never derived. -/
theorem secret_atom_not_derivable {S : Set Nat} {P K : Set Term}
    (hK : ∀ t ∈ K, MayKnow S P t) {n : Nat} (hn : n ∈ S) : ¬ Derives K (.atom n) :=
  not_derives hK (by simp [MayKnow, hn])

/-! ## The key schedule -/

/-- The domain constants of docs/KEY-SCHEDULE.md §2 that the gateway's
    session keys use. Public values. -/
structure Domains where
  chain : Nat
  mixKem : Nat
  mixQkd : Nat
  mixTranscript : Nat
  sessionKey : Nat
  c2s : Nat
  s2c : Nat

/-- `start(D[gateway/v3/chain])`. -/
def ck0 (D : Domains) : Term := .hash (.atom D.chain)

/-- After `mix(D[gateway/v3/mix/kem], kem_ss)`. -/
def ck1 (D : Domains) (ss : Term) : Term := .mac (ck0 D) (.pair (.atom D.mixKem) ss)

/-- After `mix(D[gateway/v3/mix/qkd], qkd_bytes)`, Hybrid only. -/
def ck2 (D : Domains) (ss qkd : Term) : Term := .mac (ck1 D ss) (.pair (.atom D.mixQkd) qkd)

/-- The session key of a Hybrid handshake. -/
def sessionKeyHybrid (D : Domains) (ss qkd tr : Term) : Term :=
  .mac (.mac (ck2 D ss qkd) (.pair (.atom D.mixTranscript) tr)) (.atom D.sessionKey)

/-- The session key of a handshake without QKD (PqcOnly). -/
def sessionKeyPqc (D : Domains) (ss tr : Term) : Term :=
  .mac (.mac (ck1 D ss) (.pair (.atom D.mixTranscript) tr)) (.atom D.sessionKey)

/-- The client-to-server record key. -/
def keyC2S (D : Domains) (sk : Term) : Term := .mac sk (.atom D.c2s)

/-- The server-to-client record key. -/
def keyS2C (D : Domains) (sk : Term) : Term := .mac sk (.atom D.s2c)

/-! ## Secrecy of the session key -/

/-- If a Hybrid session key may be known and no derived key was handed
    over, then both of its inputs may be known. -/
theorem mayKnow_hybrid_inputs {S : Set Nat} (D : Domains) {ss qkd : Nat} {tr : Term}
    (h : MayKnow S ∅ (sessionKeyHybrid D (.atom ss) (.atom qkd) tr)) : ss ∉ S ∧ qkd ∉ S := by
  simp only [sessionKeyHybrid, ck2, ck1, ck0, MayKnow, Set.mem_empty_iff_false, or_false] at h
  exact ⟨h.1.1.1.2.2, h.1.1.2.2⟩

/-- **Hybrid.** The session key is out of the attacker's reach if the KEM
    secret is secret, and also if the QKD key is secret: one is enough.
    `hK` says the attacker's messages do not already expose the secrets in
    `S`. -/
theorem hybrid_session_key_secret {S : Set Nat} {K : Set Term} (D : Domains)
    {ss qkd : Nat} (tr : Term) (hK : ∀ t ∈ K, MayKnow S ∅ t) (h : ss ∈ S ∨ qkd ∈ S) :
    ¬ Derives K (sessionKeyHybrid D (.atom ss) (.atom qkd) tr) := by
  refine not_derives hK fun hk => ?_
  obtain ⟨h1, h2⟩ := mayKnow_hybrid_inputs D hk
  rcases h with h | h
  · exact h1 h
  · exact h2 h

/-- The same for the two record keys derived from a Hybrid session key. -/
theorem hybrid_direction_keys_secret {S : Set Nat} {K : Set Term} (D : Domains)
    {ss qkd : Nat} (tr : Term) (hK : ∀ t ∈ K, MayKnow S ∅ t) (h : ss ∈ S ∨ qkd ∈ S) :
    ¬ Derives K (keyC2S D (sessionKeyHybrid D (.atom ss) (.atom qkd) tr)) ∧
    ¬ Derives K (keyS2C D (sessionKeyHybrid D (.atom ss) (.atom qkd) tr)) := by
  have hsk : ¬ MayKnow S ∅ (sessionKeyHybrid D (.atom ss) (.atom qkd) tr) := fun hk => by
    obtain ⟨h1, h2⟩ := mayKnow_hybrid_inputs D hk
    rcases h with h | h
    · exact h1 h
    · exact h2 h
  constructor <;> refine not_derives hK fun hk => ?_
  · simp only [keyC2S, MayKnow, Set.mem_empty_iff_false, or_false] at hk
    exact hsk hk.1
  · simp only [keyS2C, MayKnow, Set.mem_empty_iff_false, or_false] at hk
    exact hsk hk.1

/-- Without QKD, the session key is out of reach while the KEM secret is
    secret. -/
theorem pqc_session_key_secret {S : Set Nat} {K : Set Term} (D : Domains) {ss : Nat}
    (tr : Term) (hK : ∀ t ∈ K, MayKnow S ∅ t) (h : ss ∈ S) :
    ¬ Derives K (sessionKeyPqc D (.atom ss) tr) := by
  refine not_derives hK fun hk => ?_
  simp only [sessionKeyPqc, ck1, ck0, MayKnow, Set.mem_empty_iff_false, or_false] at hk
  exact hk.1.1.2.2 h

/-- **Sessions are independent.** The attacker is handed the session key of
    another session, one with a different KEM secret. This session's key
    stays out of reach under the same condition as before. -/
theorem another_sessions_key_does_not_help {S : Set Nat} {K : Set Term} (D : Domains)
    {ss ss' qkd qkd' : Nat} {tr tr' : Term} (hne : ss ≠ ss')
    (hK : ∀ t ∈ K, MayKnow S {sessionKeyHybrid D (.atom ss') (.atom qkd') tr'} t)
    (h : ss ∈ S ∨ qkd ∈ S) :
    ¬ Derives K (sessionKeyHybrid D (.atom ss) (.atom qkd) tr) := by
  refine not_derives hK fun hk => ?_
  simp only [sessionKeyHybrid, ck2, ck1, ck0, MayKnow, Set.mem_singleton_iff, Term.mac.injEq,
    Term.pair.injEq, Term.atom.injEq, reduceCtorEq, and_false, false_and, or_false, hne,
    and_true, true_and] at hk
  rcases h with h | h
  · exact hk.1.1.1.2.2 h
  · exact hk.1.1.2.2 h

/-! ## Different purposes, different keys -/

/-- The two record keys of a session are different when their labels are. -/
theorem record_keys_differ (D : Domains) (sk : Term) (h : D.c2s ≠ D.s2c) :
    keyC2S D sk ≠ keyS2C D sk := by
  simp [keyC2S, keyS2C, h]

/-- A session without QKD and a Hybrid session never have the same key,
    whatever their inputs and labels: they differ by a whole chain step. -/
theorem pqc_and_hybrid_session_keys_differ (D : Domains) (ss ss' qkd tr tr' : Term) :
    sessionKeyPqc D ss tr ≠ sessionKeyHybrid D ss' qkd tr' := by
  simp [sessionKeyPqc, sessionKeyHybrid, ck2, ck1, ck0]

/-- The Hybrid session key binds its three inputs: two sessions with the
    same key have the same KEM secret, the same QKD key and the same
    transcript. -/
theorem hybrid_session_key_binds_its_inputs (D : Domains) {ss ss' qkd qkd' tr tr' : Term}
    (h : sessionKeyHybrid D ss qkd tr = sessionKeyHybrid D ss' qkd' tr') :
    ss = ss' ∧ qkd = qkd' ∧ tr = tr' := by
  simp only [sessionKeyHybrid, ck2, ck1, ck0, Term.mac.injEq, Term.pair.injEq, true_and,
    and_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A record key is not the session key it is derived from. -/
theorem a_record_key_is_not_its_session_key (D : Domains) (sk : Term) :
    keyC2S D sk ≠ sk ∧ keyS2C D sk ≠ sk := by
  constructor <;> intro h <;> have := congrArg sizeOf h <;>
    simp [keyC2S, keyS2C] at this <;> omega

/-! ## The model is not blind -/

/-- With the decapsulation key, the attacker opens the ciphertext. -/
theorem decapsulation_key_gives_the_kem_secret {K : Set Term} {dk ss : Term}
    (hct : .kem (.pk dk) ss ∈ K) (hdk : dk ∈ K) : Derives K ss :=
  .decap (.ax hct) (.ax hdk)

/-- With both inputs and the public values, the attacker computes a Hybrid
    session key. -/
theorem both_inputs_give_the_hybrid_session_key {K : Set Term} (D : Domains)
    {ss qkd tr : Term} (hD : ∀ n ∈ [D.chain, D.mixKem, D.mixQkd, D.mixTranscript, D.sessionKey],
      .atom n ∈ K) (hss : Derives K ss) (hqkd : Derives K qkd) (htr : Derives K tr) :
    Derives K (sessionKeyHybrid D ss qkd tr) := by
  have a : ∀ n ∈ [D.chain, D.mixKem, D.mixQkd, D.mixTranscript, D.sessionKey],
      Derives K (.atom n) := fun n hn => .ax (hD n hn)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at a
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  exact .mac (.mac (.mac (.mac (.hash a1) (.pair a2 hss)) (.pair a3 hqkd)) (.pair a4 htr)) a5

/-- With the decapsulation key of a session without QKD, the attacker
    computes its session key. Forward secrecy rests on that key being
    erased. -/
theorem ephemeral_key_leak_exposes_a_pqc_session {K : Set Term} (D : Domains)
    {dk ss tr : Term} (hD : ∀ n ∈ [D.chain, D.mixKem, D.mixTranscript, D.sessionKey],
      .atom n ∈ K) (hct : .kem (.pk dk) ss ∈ K) (hdk : dk ∈ K) (htr : tr ∈ K) :
    Derives K (sessionKeyPqc D ss tr) := by
  have a : ∀ n ∈ [D.chain, D.mixKem, D.mixTranscript, D.sessionKey],
      Derives K (.atom n) := fun n hn => .ax (hD n hn)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at a
  obtain ⟨a1, a2, a3, a4⟩ := a
  exact .mac (.mac (.mac (.hash a1)
    (.pair a2 (decapsulation_key_gives_the_kem_secret hct hdk))) (.pair a3 (.ax htr))) a4

/-- With the session key, the attacker computes a record key. The record
    keys protect nothing against someone who holds the session key. -/
theorem session_key_gives_the_direction_keys {K : Set Term} (D : Domains) {sk : Term}
    (hc : .atom D.c2s ∈ K) (hs : .atom D.s2c ∈ K) (hsk : Derives K sk) :
    Derives K (keyC2S D sk) ∧ Derives K (keyS2C D sk) :=
  ⟨.mac hsk (.ax hc), .mac hsk (.ax hs)⟩

/-! ## One honest handshake, seen from the path -/

/-- The values of one wire 3.2 handshake between an honest client and an
    honest server, and of the first frame each way. -/
structure Handshake where
  /-- Public values, as the attacker sees them. -/
  clientRandom : Nat
  serverRandom : Nat
  helloDigest : Nat
  transcript : Nat
  request : Nat
  /-- The client's ephemeral decapsulation key. -/
  dk : Nat
  /-- The ML-KEM shared secret. -/
  kemSS : Nat
  /-- The Falcon-512 signing keys of the client and of the server. -/
  clientSigKey : Nat
  serverSigKey : Nat
  /-- A key delivered to the client in the first server frame. -/
  delivered : Nat

/-- The public values: the domain constants, the randoms, the two digests
    and the client's request. -/
def publicValues (D : Domains) (h : Handshake) : List Term :=
  [.atom D.chain, .atom D.mixKem, .atom D.mixQkd, .atom D.mixTranscript, .atom D.sessionKey,
   .atom D.c2s, .atom D.s2c, .atom h.clientRandom, .atom h.serverRandom, .atom h.helloDigest,
   .atom h.transcript, .atom h.request]

/-- The messages on the wire that are built from private values: the
    encapsulation key, the verification keys, the signed hello, the
    ciphertext, the signed transcript, and one frame each way under the
    record keys of the session key `sk`. -/
def wireMessages (D : Domains) (h : Handshake) (sk : Term) : List Term :=
  [.pk (.atom h.dk), .pk (.atom h.clientSigKey), .pk (.atom h.serverSigKey),
   .sig (.atom h.clientSigKey) (.atom h.helloDigest),
   .kem (.pk (.atom h.dk)) (.atom h.kemSS),
   .sig (.atom h.serverSigKey) (.atom h.transcript),
   .aead (keyC2S D sk) (.atom h.request),
   .aead (keyS2C D sk) (.atom h.delivered)]

/-- Everything an attacker on the path sees of the handshake, plus `extra`,
    what it holds besides. -/
def view (D : Domains) (h : Handshake) (sk : Term) (extra : List Term) : Set Term :=
  {t | t ∈ publicValues D h ++ wireMessages D h sk ++ extra}

/-- The public values are atoms. -/
theorem publicValues_are_atoms (D : Domains) (h : Handshake) :
    ∀ t ∈ publicValues D h, ∃ n, t = .atom n := by
  intro t ht
  simp only [publicValues, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl⟩

/-- Whether an atom may be known does not depend on what was handed over. -/
theorem mayKnow_atom {S : Set Nat} {P Q : Set Term} {n : Nat}
    (h : MayKnow S P (.atom n)) : MayKnow S Q (.atom n) := by
  simpa [MayKnow] using h

/-- The Hybrid session key with one record key handed to the attacker: if
    the session key may be known, both of its inputs may be known. The
    labels of the session key and of the record key differ. -/
theorem mayKnow_hybrid_inputs_with_a_leaked_record_key {S : Set Nat} (D : Domains)
    {ss qkd : Nat} {tr leaked : Term} (hlab : D.sessionKey ≠ D.c2s)
    (h : MayKnow S {keyC2S D leaked} (sessionKeyHybrid D (.atom ss) (.atom qkd) tr)) :
    ss ∉ S ∧ qkd ∉ S := by
  simp only [sessionKeyHybrid, ck2, ck1, ck0, keyC2S, MayKnow, Set.mem_singleton_iff,
    Term.mac.injEq, Term.atom.injEq, reduceCtorEq, and_false, or_false, hlab] at h
  exact ⟨h.1.1.1.2.2, h.1.1.2.2⟩

/-- **Forward secrecy with respect to the signing keys.** The attacker
    recorded an honest Hybrid handshake and its frames, and later obtains
    both Falcon-512 signing keys and the QKD key. The session key, the
    record keys and the delivered key stay out of its reach, as long as the
    KEM secret and the ephemeral decapsulation key are not among what it
    holds. -/
theorem past_session_secret_after_signing_keys_leak {S : Set Nat} (D : Domains)
    (h : Handshake) (qkd : Nat)
    (hpub : ∀ t ∈ publicValues D h, MayKnow S ∅ t)
    (hss : h.kemSS ∈ S) (hdk : h.dk ∈ S) (hdel : h.delivered ∈ S)
    (hc : h.clientSigKey ∉ S) (hs : h.serverSigKey ∉ S) (hq : qkd ∉ S) :
    let sk := sessionKeyHybrid D (.atom h.kemSS) (.atom qkd) (.atom h.transcript)
    let K := view D h sk [.atom h.clientSigKey, .atom h.serverSigKey, .atom qkd]
    ¬ Derives K sk ∧ ¬ Derives K (keyC2S D sk) ∧ ¬ Derives K (keyS2C D sk) ∧
      ¬ Derives K (.atom h.delivered) := by
  intro sk K
  have hsk : ¬ MayKnow S ∅ sk := fun hk => (mayKnow_hybrid_inputs D hk).1 hss
  have hK : ∀ t ∈ K, MayKnow S ∅ t := by
    intro t ht
    simp only [K, view, Set.mem_setOf_eq, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact hpub t ht
    · simp only [wireMessages, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [MayKnow]
      · simp [MayKnow]
      · simp [MayKnow]
      · have := hpub (.atom h.helloDigest) (by simp [publicValues])
        simpa [MayKnow] using this
      · simp [MayKnow, hdk]
      · have := hpub (.atom h.transcript) (by simp [publicValues])
        simpa [MayKnow] using this
      · exact Or.inl (hpub _ (by simp [publicValues]))
      · refine Or.inr fun hk => hsk ?_
        simp only [keyS2C, MayKnow, Set.mem_empty_iff_false, or_false] at hk
        exact hk.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp [MayKnow, hc, hs, hq]
  refine ⟨not_derives hK hsk, not_derives hK fun hk => ?_, not_derives hK fun hk => ?_,
    secret_atom_not_derivable hK hdel⟩
  · simp only [keyC2S, MayKnow, Set.mem_empty_iff_false, or_false] at hk
    exact hsk hk.1
  · simp only [keyS2C, MayKnow, Set.mem_empty_iff_false, or_false] at hk
    exact hsk hk.1

/-- **The QKD leg carries a Hybrid session when the KEM is broken.** The
    attacker holds the decapsulation key and the KEM secret, and both
    signing keys. While the QKD key is not among what it holds, the session
    key and the delivered key stay out of its reach. -/
theorem kem_break_does_not_expose_a_hybrid_session {S : Set Nat} (D : Domains)
    (h : Handshake) (qkd : Nat)
    (hpub : ∀ t ∈ publicValues D h, MayKnow S ∅ t)
    (hq : qkd ∈ S) (hdel : h.delivered ∈ S)
    (hss : h.kemSS ∉ S) (hdk : h.dk ∉ S)
    (hc : h.clientSigKey ∉ S) (hs : h.serverSigKey ∉ S) :
    let sk := sessionKeyHybrid D (.atom h.kemSS) (.atom qkd) (.atom h.transcript)
    let K := view D h sk
      [.atom h.dk, .atom h.kemSS, .atom h.clientSigKey, .atom h.serverSigKey]
    ¬ Derives K sk ∧ ¬ Derives K (.atom h.delivered) ∧ Derives K (.atom h.kemSS) := by
  intro sk K
  have hsk : ¬ MayKnow S ∅ sk := fun hk => (mayKnow_hybrid_inputs D hk).2 hq
  have hK : ∀ t ∈ K, MayKnow S ∅ t := by
    intro t ht
    simp only [K, view, Set.mem_setOf_eq, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact hpub t ht
    · simp only [wireMessages, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [MayKnow]
      · simp [MayKnow]
      · simp [MayKnow]
      · have := hpub (.atom h.helloDigest) (by simp [publicValues])
        simpa [MayKnow] using this
      · simp [MayKnow, hss]
      · have := hpub (.atom h.transcript) (by simp [publicValues])
        simpa [MayKnow] using this
      · exact Or.inl (hpub _ (by simp [publicValues]))
      · refine Or.inr fun hk => hsk ?_
        simp only [keyS2C, MayKnow, Set.mem_empty_iff_false, or_false] at hk
        exact hk.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [MayKnow, hdk, hss, hc, hs]
  refine ⟨not_derives hK hsk, secret_atom_not_derivable hK hdel, ?_⟩
  exact .ax (by simp [K, view])

/-- **Key separation between directions.** The attacker is handed the
    client-to-server record key of an honest Hybrid session. It can read
    that direction. The server-to-client key, the session key and the key
    delivered under the other direction stay out of its reach. -/
theorem a_leaked_direction_key_does_not_give_the_other {S : Set Nat} (D : Domains)
    (h : Handshake) (qkd : Nat)
    (hpub : ∀ t ∈ publicValues D h, MayKnow S ∅ t)
    (hss : h.kemSS ∈ S) (hdk : h.dk ∈ S) (hdel : h.delivered ∈ S)
    (hdir : D.c2s ≠ D.s2c) (hlab : D.sessionKey ≠ D.c2s) :
    let sk := sessionKeyHybrid D (.atom h.kemSS) (.atom qkd) (.atom h.transcript)
    let K := view D h sk [keyC2S D sk]
    ¬ Derives K (keyS2C D sk) ∧ ¬ Derives K sk ∧ ¬ Derives K (.atom h.delivered) ∧
      Derives K (.atom h.request) := by
  intro sk K
  have hsk : ¬ MayKnow S {keyC2S D sk} sk := fun hk =>
    (mayKnow_hybrid_inputs_with_a_leaked_record_key D hlab hk).1 hss
  have hs2c : ¬ MayKnow S {keyC2S D sk} (keyS2C D sk) := by
    intro hk
    simp only [keyS2C, keyC2S, MayKnow, Set.mem_singleton_iff, Term.mac.injEq,
      Term.atom.injEq, true_and] at hk
    rcases hk with hk | hk
    · exact hsk hk.1
    · exact hdir hk.symm
  have hK : ∀ t ∈ K, MayKnow S {keyC2S D sk} t := by
    intro t ht
    simp only [K, view, Set.mem_setOf_eq, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · obtain ⟨n, rfl⟩ := publicValues_are_atoms D h t ht
      exact mayKnow_atom (hpub _ ht)
    · simp only [wireMessages, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [MayKnow]
      · simp [MayKnow]
      · simp [MayKnow]
      · have := hpub (.atom h.helloDigest) (by simp [publicValues])
        simpa [MayKnow] using this
      · simp [MayKnow, hdk]
      · have := hpub (.atom h.transcript) (by simp [publicValues])
        simpa [MayKnow] using this
      · exact Or.inl (mayKnow_atom (hpub (.atom h.request) (by simp [publicValues])))
      · exact Or.inr hs2c
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      simp [keyC2S, MayKnow]
  refine ⟨not_derives hK hs2c, not_derives hK hsk, secret_atom_not_derivable hK hdel, ?_⟩
  have hframe : Term.aead (keyC2S D sk) (.atom h.request) ∈ K := by
    simp [K, view, wireMessages]
  have hkey : keyC2S D sk ∈ K := by simp [K, view]
  exact .decrypt (.ax hframe) (.ax hkey)

/-! ## The key schedule of the next wire version

  Designed, not built: key derivation `0x0401` of
  docs/design/ALGORITHM-PROFILES-2026-11-09.md §4.3. `Z` is the KEM secret
  followed by the QKD key; the salt is a hash of the transcript; one
  derivation in counter mode gives the two direction keys.

      salt  = hash(D.salt ‖ transcript)
      K     = mac(salt, kem_ss ‖ qkd)
      k_c2s = mac(K, 1 ‖ D.keys ‖ transcript)
      k_s2c = mac(K, 2 ‖ D.keys ‖ transcript)
-/

/-- The constants of the next key schedule: two domain constants and the
    two counter values. -/
structure DomainsV4 where
  salt : Nat
  keys : Nat
  one : Nat
  two : Nat

/-- `K` of the next key schedule, Hybrid mode. -/
def v4K (D : DomainsV4) (ss qkd tr : Term) : Term :=
  .mac (.hash (.pair (.atom D.salt) tr)) (.pair ss qkd)

/-- The client-to-server key of the next key schedule. -/
def v4KeyC2S (D : DomainsV4) (ss qkd tr : Term) : Term :=
  .mac (v4K D ss qkd tr) (.pair (.atom D.one) (.pair (.atom D.keys) tr))

/-- The server-to-client key of the next key schedule. -/
def v4KeyS2C (D : DomainsV4) (ss qkd tr : Term) : Term :=
  .mac (v4K D ss qkd tr) (.pair (.atom D.two) (.pair (.atom D.keys) tr))

/-- **Hybrid, next wire version.** Both direction keys are out of reach if
    the KEM secret is secret, and also if the QKD key is secret. -/
theorem v4_direction_keys_secret {S : Set Nat} {K : Set Term} (D : DomainsV4)
    {ss qkd : Nat} (tr : Term) (hK : ∀ t ∈ K, MayKnow S ∅ t) (h : ss ∈ S ∨ qkd ∈ S) :
    ¬ Derives K (v4KeyC2S D (.atom ss) (.atom qkd) tr) ∧
    ¬ Derives K (v4KeyS2C D (.atom ss) (.atom qkd) tr) := by
  constructor <;> refine not_derives hK fun hk => ?_
  · simp only [v4KeyC2S, v4K, MayKnow, Set.mem_empty_iff_false, or_false] at hk
    rcases h with h | h
    · exact hk.1.2.1 h
    · exact hk.1.2.2 h
  · simp only [v4KeyS2C, v4K, MayKnow, Set.mem_empty_iff_false, or_false] at hk
    rcases h with h | h
    · exact hk.1.2.1 h
    · exact hk.1.2.2 h

/-- Next wire version: with one direction key handed to the attacker, the
    other stays out of reach. The two counter values differ. -/
theorem v4_leaked_direction_key_does_not_give_the_other {S : Set Nat} {K : Set Term}
    (D : DomainsV4) {ss qkd : Nat} (tr : Term) (hcount : D.one ≠ D.two)
    (hK : ∀ t ∈ K, MayKnow S {v4KeyC2S D (.atom ss) (.atom qkd) tr} t)
    (h : ss ∈ S ∨ qkd ∈ S) :
    ¬ Derives K (v4KeyS2C D (.atom ss) (.atom qkd) tr) := by
  refine not_derives hK fun hk => ?_
  have hne : D.two ≠ D.one := fun e => hcount e.symm
  simp only [v4KeyS2C, v4KeyC2S, v4K, MayKnow, Set.mem_singleton_iff, Term.mac.injEq,
    Term.pair.injEq, Term.atom.injEq, reduceCtorEq, and_false, or_false, hne,
    and_true] at hk
  rcases h with h | h
  · exact hk.1.2.1 h
  · exact hk.1.2.2 h

/-- Next wire version: with both inputs and the public values, the attacker
    computes the keys. The model is not blind here either. -/
theorem v4_both_inputs_give_the_keys {K : Set Term} (D : DomainsV4) {ss qkd tr : Term}
    (hsalt : .atom D.salt ∈ K) (hkeys : .atom D.keys ∈ K) (hone : .atom D.one ∈ K)
    (hss : Derives K ss) (hqkd : Derives K qkd) (htr : Derives K tr) :
    Derives K (v4KeyC2S D ss qkd tr) :=
  .mac (.mac (.hash (.pair (.ax hsalt) htr)) (.pair hss hqkd))
    (.pair (.ax hone) (.pair (.ax hkeys) htr))

/-! ## The hypotheses can be met -/

/-- Seven different constants. -/
def exampleDomains : Domains :=
  { chain := 0, mixKem := 1, mixQkd := 2, mixTranscript := 3, sessionKey := 4, c2s := 5,
    s2c := 6 }

/-- A handshake whose values are all different. -/
def exampleHandshake : Handshake :=
  { clientRandom := 10, serverRandom := 11, helloDigest := 12, transcript := 13,
    request := 14, dk := 20, kemSS := 21, clientSigKey := 22, serverSigKey := 23,
    delivered := 24 }

/-- The forward secrecy theorem applies to a handshake whose values are all
    different: with the KEM secret, the decapsulation key and the delivered
    key as the only secrets, and atom 30 as the QKD key, its hypotheses
    hold. So the theorem is not empty. -/
theorem forward_secrecy_applies_to_an_example :
    let D := exampleDomains
    let h := exampleHandshake
    let sk := sessionKeyHybrid D (.atom h.kemSS) (.atom 30) (.atom h.transcript)
    let K := view D h sk [.atom h.clientSigKey, .atom h.serverSigKey, .atom 30]
    ¬ Derives K sk ∧ ¬ Derives K (keyC2S D sk) ∧ ¬ Derives K (keyS2C D sk) ∧
      ¬ Derives K (.atom h.delivered) :=
  past_session_secret_after_signing_keys_leak (S := {21, 20, 24}) exampleDomains
    exampleHandshake 30
    (by
      intro t ht
      obtain ⟨n, rfl⟩ := publicValues_are_atoms _ _ t ht
      simp only [publicValues, exampleDomains, exampleHandshake, List.mem_cons,
        Term.atom.injEq, List.not_mem_nil, or_false] at ht
      simp only [MayKnow, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega)
    (by simp [exampleHandshake]) (by simp [exampleHandshake]) (by simp [exampleHandshake])
    (by simp [exampleHandshake]) (by simp [exampleHandshake]) (by simp)

end PQTGProofs.Symbolic
