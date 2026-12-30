/-
  PQTGProofs.Transcript

  The transcript encoding is unambiguous: two different lists of fields
  never encode to the same bytes.

  This is what makes a signature on a transcript mean something. Both sides
  sign and verify a hash of the bytes produced from their own view of the
  handshake fields. If two different sets of fields could produce the same
  bytes, a signature made for one handshake would also verify for another.

  What is proved:
    * the length-prefixed encoding of a list of fields is injective
      (`encode_injective`);
    * so is the layout the handshake uses, a fixed label, fixed-length
      randoms, then length-prefixed fields (`transcript_injective`);
    * two handshakes that differ in a random, or in any field, give
      different transcript bytes (`distinct_randoms_distinct_transcripts`,
      `distinct_fields_distinct_transcripts`);
    * the same for the layout of wire 3.2 and of every input of the key
      schedule, a domain constant and then every part length-prefixed
      (`domainEncode_injective`); and two uses with different domain
      constants of the same length never produce the same input bytes
      (`different_domains_give_different_inputs`). The domain constants in
      use are checked to be different by a Rust unit test
      (`src/kdf.rs`, `ALL_DOMAINS`), not here;
    * without the length prefix the property fails: an explicit pair of
      different field lists with the same concatenation
      (`concatenation_without_lengths_is_ambiguous`).

  The model: a byte is a natural number, and the multi-byte length prefix of
  the code (4 or 8 bytes, big-endian) is one symbol holding the length. A
  fixed-width encoding of a length below its range is injective, so nothing
  is lost for the lengths that occur.

  What is not proved here: anything about the hash applied to these bytes
  (what follows for the signatures made on that hash is in
  `PQTGProofs.Agreement`), nor that the Rust code lays its inputs out this
  way. That link is by testing: `tests/lean_models.rs` checks that
  `kdf::hash` and `crypto::transcript_hash` hash exactly these layouts.

  Mirrors: `transcript` is the wire 2.1 layout (src/crypto.rs,
  `transcript_hash`: label, the two 32-byte randoms without a prefix, then
  three length-prefixed fields). `domainEncode` is the layout of
  `kdf::hash` and `kdf::prf` (src/kdf.rs), which wire 3.2 uses for its
  transcript, its hello digest and every step of its key schedule
  (docs/KEY-SCHEDULE.md §3 and §4).
-/

import Mathlib.Tactic

namespace PQTGProofs.Transcript

/-- A field: a list of bytes. -/
abbrev Field := List Nat

/-- Length-prefixed encoding: each field is written as its length, then its
    bytes. -/
def encode : List Field → List Nat
  | [] => []
  | f :: fs => f.length :: (f ++ encode fs)

/-- The length-prefixed encoding is injective. -/
theorem encode_injective : ∀ {xs ys : List Field}, encode xs = encode ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encode] at h
  | _ :: _, [], h => by simp [encode] at h
  | x :: xs, y :: ys, h => by
    simp only [encode, List.cons.injEq] at h
    obtain ⟨hlen, htail⟩ := h
    obtain ⟨hxy, hrest⟩ := List.append_inj htail hlen
    rw [hxy, encode_injective hrest]

/-- The number of fields is determined by the encoding. -/
theorem encode_determines_field_count {xs ys : List Field}
    (h : encode xs = encode ys) : xs.length = ys.length := by
  rw [encode_injective h]

/-- The handshake transcript layout: a fixed label, the two randoms (fixed
    length, no prefix), then the remaining fields, length-prefixed. -/
def transcript (label cr sr : List Nat) (fields : List Field) : List Nat :=
  label ++ (cr ++ (sr ++ encode fields))

/-- With randoms of the same length on both sides, the transcript bytes
    determine both randoms and every field. -/
theorem transcript_injective {label cr cr' sr sr' : List Nat} {fields fields' : List Field}
    (hcr : cr.length = cr'.length) (hsr : sr.length = sr'.length)
    (h : transcript label cr sr fields = transcript label cr' sr' fields') :
    cr = cr' ∧ sr = sr' ∧ fields = fields' := by
  unfold transcript at h
  have h1 := List.append_cancel_left h
  obtain ⟨hc, h2⟩ := List.append_inj h1 hcr
  obtain ⟨hs, h3⟩ := List.append_inj h2 hsr
  exact ⟨hc, hs, encode_injective h3⟩

/-- Two handshakes with different client randoms have different transcript
    bytes, whatever else they share. -/
theorem distinct_randoms_distinct_transcripts {label cr cr' sr sr' : List Nat}
    {fields fields' : List Field}
    (hcr : cr.length = cr'.length) (hsr : sr.length = sr'.length) (hne : cr ≠ cr') :
    transcript label cr sr fields ≠ transcript label cr' sr' fields' := by
  intro h
  exact hne (transcript_injective hcr hsr h).1

/-- Two handshakes that differ in any field have different transcript
    bytes: a key, a ciphertext, a key identifier, a mode. -/
theorem distinct_fields_distinct_transcripts {label cr cr' sr sr' : List Nat}
    {fields fields' : List Field}
    (hcr : cr.length = cr'.length) (hsr : sr.length = sr'.length) (hne : fields ≠ fields') :
    transcript label cr sr fields ≠ transcript label cr' sr' fields' := by
  intro h
  exact hne (transcript_injective hcr hsr h).2.2

/-- The layout of `kdf::hash` and `kdf::prf`: a domain constant, then every
    part with its length. -/
def domainEncode (dom : List Nat) (parts : List Field) : List Nat :=
  dom ++ encode parts

/-- Under one domain constant, the input bytes determine every part. -/
theorem domainEncode_injective {dom : List Nat} {xs ys : List Field}
    (h : domainEncode dom xs = domainEncode dom ys) : xs = ys :=
  encode_injective (List.append_cancel_left h)

/-- With domain constants of the same length, the input bytes determine the
    domain constant as well as the parts. -/
theorem domainEncode_determines_the_domain {dom dom' : List Nat} {xs ys : List Field}
    (hlen : dom.length = dom'.length) (h : domainEncode dom xs = domainEncode dom' ys) :
    dom = dom' ∧ xs = ys := by
  unfold domainEncode at h
  obtain ⟨hd, hrest⟩ := List.append_inj h hlen
  exact ⟨hd, encode_injective hrest⟩

/-- Domain separation: two uses under different domain constants of the same
    length never feed the same bytes to the hash, whatever their parts. -/
theorem different_domains_give_different_inputs {dom dom' : List Nat} {xs ys : List Field}
    (hlen : dom.length = dom'.length) (hne : dom ≠ dom') :
    domainEncode dom xs ≠ domainEncode dom' ys :=
  fun h => hne (domainEncode_determines_the_domain hlen h).1

/-- Why the lengths are there. Plain concatenation is ambiguous: these two
    different pairs of fields concatenate to the same bytes. -/
theorem concatenation_without_lengths_is_ambiguous :
    ∃ a b c d : Field, (a, b) ≠ (c, d) ∧ a ++ b = c ++ d :=
  ⟨[1], [2, 3], [1, 2], [3], by decide, by decide⟩

/-- The same two pairs, length-prefixed, encode differently. -/
theorem the_same_pairs_are_distinguished_with_lengths :
    encode [[1], [2, 3]] ≠ encode [[1, 2], [3]] := by
  decide

end PQTGProofs.Transcript
