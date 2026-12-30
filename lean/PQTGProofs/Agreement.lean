/-
  PQTGProofs.Agreement

  What a party may conclude when a handshake signature verifies (wire 3.2).

  Both signatures of the handshake are made on a hash of length-prefixed
  fields: the client signs its hello, the server signs the transcript. The
  theorems say: if the signature verifies, then the signer stands behind
  exactly the fields the verifier used, every one of them, or else two
  different byte strings with the same hash exist, and the theorem exhibits
  the alternative as such.

  What is proved:
    * the general statement (`accepted_signature_implies_agreement`);
    * for the server's transcript signature: the client that accepts agrees
      with the server on both randoms, the client's KEM key, the server's
      key, the ciphertext, the key mode, the QKD key identifier, the master
      SAE identifier and the QKD key length
      (`client_agrees_with_server`). In particular a key mode changed on the
      path is not accepted;
    * for the client's hello signature: the server that accepts agrees with
      the client on the random, the timestamp, the KEM key, both identity
      keys, the requested size, the SAE identifier and the QKD flag
      (`server_agrees_with_client`). In particular the KEM key is the
      client's own, which is what stops an attacker from presenting a
      client's public keys with a KEM key of its own;
    * both together, for one session (`mutual_agreement`).

  What is assumed, as hypotheses of the theorems, never as axioms:
    * Unforgeability: what verifies under a key was signed by its holder
      (`Unforgeable`). The idealized form of EUF-CMA; not proved.
    * An honest signer that uses its key for this purpose only
      (`SignsOnly`): everything its key signs is the hash of such a field
      list, for a handshake it took part in. This holds two things. One is
      honesty. The other is separation of purposes: in wire 3.2 the same
      Falcon-512 key also signs the frames of the session, and nothing in
      the signed bytes says which purpose a signature serves, so that a
      signed frame is never mistaken for a signed digest rests on the
      shapes of the messages. The next wire version puts the purpose in the
      signed bytes, and the last section of this file proves the agreement
      for it without this second assumption
      (`v4_accepted_signature_implies_agreement`): there the same key may
      sign anything under other domains, and a signature made under one
      domain is refused under another
      (`a_signature_for_another_purpose_is_refused`).
    * No collision is not assumed. It is the other branch of the
      conclusion.

  What is not proved here:
    * Freshness on the server's side. A hello that verifies may be a copy
      of an earlier one. `PQTGProofs.ReplayGuard` bounds how often a hello
      is admitted.
    * That the Rust code builds and checks these fields; the link is by
      reading, tests and the known-answer vectors.
    * Anything computational.
-/

import PQTGProofs.Transcript
import PQTGProofs.Suites

namespace PQTGProofs.Agreement

open PQTGProofs.Transcript
open PQTGProofs.Suites (Alg signedBytes signedBytes_injective)

variable {Digest Key Sig : Type}

/-- Two different byte strings with the same hash. -/
def Collision (H : List Nat → Digest) : Prop :=
  ∃ x y : List Nat, x ≠ y ∧ H x = H y

/-- Unforgeability of signatures under key `k`, as a hypothesis: whatever
    verifies under `k` was signed by its holder. -/
def Unforgeable (Verify : Key → Digest → Sig → Prop) (Signed : Key → Digest → Prop)
    (k : Key) : Prop :=
  ∀ d σ, Verify k d σ → Signed k d

/-- The holder of `k` signs, with this key, only hashes of field lists laid
    out under the domain constant `dom`, and only for field lists it stands
    behind (`Stands`). -/
def SignsOnly (H : List Nat → Digest) (Signed : Key → Digest → Prop) (dom : List Nat)
    (Stands : List Field → Prop) (k : Key) : Prop :=
  ∀ d, Signed k d → ∃ fields, d = H (domainEncode dom fields) ∧ Stands fields

/-- **Agreement.** If a signature verifies on the hash of a field list, then
    the signer stands behind exactly that field list, or the hash has a
    collision. -/
theorem accepted_signature_implies_agreement
    {H : List Nat → Digest} {Verify : Key → Digest → Sig → Prop}
    {Signed : Key → Digest → Prop} {dom : List Nat} {Stands : List Field → Prop}
    {k : Key} {fields : List Field} {σ : Sig}
    (hunf : Unforgeable Verify Signed k)
    (hsigner : SignsOnly H Signed dom Stands k)
    (hacc : Verify k (H (domainEncode dom fields)) σ) :
    Stands fields ∨ Collision H := by
  obtain ⟨fields', hd, hst⟩ := hsigner _ (hunf _ _ hacc)
  by_cases hbytes : domainEncode dom fields = domainEncode dom fields'
  · rw [domainEncode_injective hbytes]
    exact Or.inl hst
  · exact Or.inr ⟨_, _, hbytes, hd⟩

/-- The fields of the wire 3.2 transcript, in order
    (docs/KEY-SCHEDULE.md §4). -/
def transcriptFields (cr sr ek svk ct mode keyId masterSae keyLen : Field) : List Field :=
  [cr, sr, ek, svk, ct, mode, keyId, masterSae, keyLen]

/-- The fields of the wire 3.2 hello digest, in order. -/
def helloFields (cr timestamp ek cvk slh requestedSize saeId qkdCapable : Field) :
    List Field :=
  [cr, timestamp, ek, cvk, slh, requestedSize, saeId, qkdCapable]

/-- **The client's conclusion.** The client checked the server's signature
    on the transcript it computed. Then the server ran a handshake with
    exactly these nine values, or the hash has a collision. `ServerRan`
    takes the nine values in the order of `transcriptFields`. -/
theorem client_agrees_with_server
    {H : List Nat → Digest} {Verify : Key → Digest → Sig → Prop}
    {Signed : Key → Digest → Prop} {dom : List Nat} {svkKey : Key} {σ : Sig}
    {ServerRan : List Field → Prop}
    {cr sr ek svk ct mode keyId masterSae keyLen : Field}
    (hunf : Unforgeable Verify Signed svkKey)
    (hserver : SignsOnly H Signed dom ServerRan svkKey)
    (hacc : Verify svkKey
      (H (domainEncode dom (transcriptFields cr sr ek svk ct mode keyId masterSae keyLen))) σ) :
    ServerRan (transcriptFields cr sr ek svk ct mode keyId masterSae keyLen) ∨ Collision H :=
  accepted_signature_implies_agreement hunf hserver hacc

/-- A key mode changed on the path is not accepted: if the server ran its
    handshake with `mode'` and the client accepted a transcript that says
    `mode`, with the server having run only that one handshake for this
    client random, then the two modes are the same, or the hash has a
    collision. -/
theorem a_changed_key_mode_is_not_accepted
    {H : List Nat → Digest} {Verify : Key → Digest → Sig → Prop}
    {Signed : Key → Digest → Prop} {dom : List Nat} {svkKey : Key} {σ : Sig}
    {ServerRan : List Field → Prop}
    {cr sr ek svk ct mode mode' keyId masterSae keyLen : Field}
    (hunf : Unforgeable Verify Signed svkKey)
    (hserver : SignsOnly H Signed dom ServerRan svkKey)
    (honly : ∀ fields, ServerRan fields → fields.head? = some cr →
      fields = transcriptFields cr sr ek svk ct mode' keyId masterSae keyLen)
    (hacc : Verify svkKey
      (H (domainEncode dom (transcriptFields cr sr ek svk ct mode keyId masterSae keyLen))) σ) :
    mode = mode' ∨ Collision H := by
  rcases client_agrees_with_server hunf hserver hacc with hran | hcol
  · left
    have := honly _ hran (by simp [transcriptFields])
    simp only [transcriptFields, List.cons.injEq, true_and, and_true] at this
    exact this
  · exact Or.inr hcol

/-- **The server's conclusion.** The server checked the client's signature
    on the hello it received. Then the client made a hello with exactly
    these eight values, the KEM key among them, or the hash has a
    collision. -/
theorem server_agrees_with_client
    {H : List Nat → Digest} {Verify : Key → Digest → Sig → Prop}
    {Signed : Key → Digest → Prop} {dom : List Nat} {cvkKey : Key} {σ : Sig}
    {ClientSent : List Field → Prop}
    {cr timestamp ek cvk slh requestedSize saeId qkdCapable : Field}
    (hunf : Unforgeable Verify Signed cvkKey)
    (hclient : SignsOnly H Signed dom ClientSent cvkKey)
    (hacc : Verify cvkKey
      (H (domainEncode dom
        (helloFields cr timestamp ek cvk slh requestedSize saeId qkdCapable))) σ) :
    ClientSent (helloFields cr timestamp ek cvk slh requestedSize saeId qkdCapable) ∨
      Collision H :=
  accepted_signature_implies_agreement hunf hclient hacc

/-- **Both, for one session.** The hello and the transcript carry the same
    client random and the same KEM key. If the server accepted the hello and
    the client accepted the transcript, then the client made that hello and
    the server ran that handshake, or the hash has a collision. -/
theorem mutual_agreement
    {H : List Nat → Digest} {Verify : Key → Digest → Sig → Prop}
    {Signed : Key → Digest → Prop} {domHello domTranscript : List Nat}
    {cvkKey svkKey : Key} {σc σs : Sig}
    {ClientSent ServerRan : List Field → Prop}
    {cr sr ek svk ct mode keyId masterSae keyLen : Field}
    {timestamp cvk slh requestedSize saeId qkdCapable : Field}
    (hunfC : Unforgeable Verify Signed cvkKey) (hunfS : Unforgeable Verify Signed svkKey)
    (hclient : SignsOnly H Signed domHello ClientSent cvkKey)
    (hserver : SignsOnly H Signed domTranscript ServerRan svkKey)
    (haccHello : Verify cvkKey
      (H (domainEncode domHello
        (helloFields cr timestamp ek cvk slh requestedSize saeId qkdCapable))) σc)
    (haccTranscript : Verify svkKey
      (H (domainEncode domTranscript
        (transcriptFields cr sr ek svk ct mode keyId masterSae keyLen))) σs) :
    (ClientSent (helloFields cr timestamp ek cvk slh requestedSize saeId qkdCapable) ∧
      ServerRan (transcriptFields cr sr ek svk ct mode keyId masterSae keyLen)) ∨
      Collision H := by
  rcases server_agrees_with_client hunfC hclient haccHello with h1 | h1
  · rcases client_agrees_with_server hunfS hserver haccTranscript with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h2
  · exact Or.inr h1

/-! ## The next wire version: the purpose is part of what is signed

  Designed, not built (docs/design/ALGORITHM-PROFILES-2026-11-09.md §4.3;
  the signing layer is `src/suite.rs`). A signature is made on
  `signedBytes label algorithm domain message`, and for the handshake the
  message is the hash of a field list. The domain says what the signature is
  for: one domain for the client's hello, another for the server's
  transcript. -/

/-- The holder of `k` signs only byte strings of the form
    `signedBytes label a dom m`, and under each domain only what `Means`
    allows. `Means a dom m` reads: the holder signs message `m` with
    algorithm `a` for the purpose `dom`. -/
def SignsByDomain (Signed : Key → List Nat → Prop) (label : List Nat)
    (Means : Alg → List Nat → List Nat → Prop) (k : Key) : Prop :=
  ∀ bytes, Signed k bytes → ∃ a dom m, bytes = signedBytes label a dom m ∧ Means a dom m

/-- Under the domain `dom`, the holder signs only the hash of a field list
    it stands behind. Nothing is asked of the other domains: the same key
    may sign frames, policies or anything else under them. -/
def DomainIsFor (H : List Nat → List Nat) (Means : Alg → List Nat → List Nat → Prop)
    (dom domConst : List Nat) (Stands : List Field → Prop) : Prop :=
  ∀ a m, Means a dom m → ∃ fields, m = H (domainEncode domConst fields) ∧ Stands fields

/-- **Agreement, next wire version.** If a signature verifies for the
    algorithm `a`, the domain `dom` and the hash of a field list, then the
    holder signed with that algorithm, for that purpose, and stands behind
    exactly that field list; or the hash has a collision. No assumption is
    made about what else the key signs. -/
theorem v4_accepted_signature_implies_agreement
    {H : List Nat → List Nat} {Verify : Key → List Nat → Sig → Prop}
    {Signed : Key → List Nat → Prop} {label dom domConst : List Nat}
    {Means : Alg → List Nat → List Nat → Prop} {Stands : List Field → Prop}
    {k : Key} {a : Alg} {fields : List Field} {σ : Sig}
    (hunf : Unforgeable Verify Signed k)
    (hsigner : SignsByDomain Signed label Means k)
    (hdom : DomainIsFor H Means dom domConst Stands)
    (hacc : Verify k (signedBytes label a dom (H (domainEncode domConst fields))) σ) :
    (Means a dom (H (domainEncode domConst fields)) ∧ Stands fields) ∨ Collision H := by
  obtain ⟨a', dom', m', hb, hmeans⟩ := hsigner _ (hunf _ _ hacc)
  obtain ⟨rfl, rfl, rfl⟩ := signedBytes_injective hb
  obtain ⟨fields', hm, hst⟩ := hdom _ _ hmeans
  by_cases hbytes : domainEncode domConst fields = domainEncode domConst fields'
  · rw [← domainEncode_injective hbytes] at hst
    exact Or.inl ⟨hmeans, hst⟩
  · exact Or.inr ⟨_, _, hbytes, hm⟩

/-- **Purposes do not mix.** If the holder of `k` signs nothing under the
    domain `dom`, then no signature verifies under `dom`, whatever the key
    signed under other domains: a signed frame cannot be presented as a
    signed transcript. -/
theorem a_signature_for_another_purpose_is_refused
    {Verify : Key → List Nat → Sig → Prop} {Signed : Key → List Nat → Prop}
    {label dom : List Nat} {Means : Alg → List Nat → List Nat → Prop}
    {k : Key} {a : Alg} {m : List Nat} {σ : Sig}
    (hunf : Unforgeable Verify Signed k)
    (hsigner : SignsByDomain Signed label Means k)
    (hnever : ∀ a' m', ¬ Means a' dom m') :
    ¬ Verify k (signedBytes label a dom m) σ := by
  intro hacc
  obtain ⟨a', dom', m', hb, hmeans⟩ := hsigner _ (hunf _ _ hacc)
  obtain ⟨rfl, rfl, rfl⟩ := signedBytes_injective hb
  exact hnever _ _ hmeans

/-- The algorithm is under the signature too: if the holder of `k` only
    signs with one algorithm, a signature never verifies for another. -/
theorem a_signature_for_another_algorithm_is_refused
    {Verify : Key → List Nat → Sig → Prop} {Signed : Key → List Nat → Prop}
    {label dom : List Nat} {Means : Alg → List Nat → List Nat → Prop}
    {k : Key} {a only : Alg} {m : List Nat} {σ : Sig}
    (hunf : Unforgeable Verify Signed k)
    (hsigner : SignsByDomain Signed label Means k)
    (honly : ∀ a' dom' m', Means a' dom' m' → a' = only) (hne : a ≠ only) :
    ¬ Verify k (signedBytes label a dom m) σ := by
  intro hacc
  obtain ⟨a', dom', m', hb, hmeans⟩ := hsigner _ (hunf _ _ hacc)
  obtain ⟨rfl, rfl, rfl⟩ := signedBytes_injective hb
  exact hne (honly _ _ _ hmeans)

end PQTGProofs.Agreement
