/-
  PQTGProofs.KeyMixing

  Size checks for SHA3-256 key mixing (QKD + PQC hybrid).

  Scope: constants and arithmetic for the `mix_keys` function: the length of
  its label, its output size. Nothing here is a security property, and
  nothing here says what the mixing achieves: that the mixed key stays
  secret when either input stays secret is not stated in this file.
  Collision and preimage resistance of SHA3-256 are assumed.

  Renamed on 2026-11-11, because the names promised more than the
  statements: `domain_separation_prevents_collision`, `pqc_only_fallback`,
  `sha3_256_collision_resistance`, `sha3_256_preimage_resistance`.

  Mirrors: src/crypto.rs (mix_keys, KEY_MIXING_LABEL = "pqtg-key-mixing-v2").
-/

import Mathlib.Tactic.NormNum

namespace PQTGProofs.KeyMixing

/-! ## Key mixing constants -/

/-- SHA3-256 output size in bytes. -/
def sha3_output : ℕ := 32

/-- Domain separator string "pqtg-key-mixing-v2" = 18 bytes. -/
def domain_sep_len : ℕ := 18

/-- PQC shared secret size in bytes (ML-KEM-768 output, also = SHA3-256 output). -/
def pqc_key_size : ℕ := 32

/-- Maximum QKD key size accepted by `mix_keys` (1 MB). -/
def max_qkd_key : ℕ := 1048576

/-- Length-prefix field size used for the QKD-key length frame (`u32`). -/
def length_prefix_size : ℕ := 4

/-! ## Size checks -/

theorem sha3_256_output : sha3_output = 32 := rfl
theorem domain_separator : domain_sep_len = 18 := rfl

/-- The mixed-key output size equals the SHA3-256 output size — derived,
    not a separate fact, to make the dependency explicit. -/
theorem mixed_key_size : sha3_output = 32 := sha3_256_output

/-- The PQC half of the mix is non-empty and exactly 32 bytes. This is the
    *structural* property; that both QKD and PQC inputs actually contribute
    to the output is an operational fact about how `mix_keys` is invoked
    by `src/crypto.rs` (not a parameter-conformance lemma). -/
theorem pqc_half_well_formed : pqc_key_size > 0 ∧ pqc_key_size = 32 := by
  constructor <;> norm_num [pqc_key_size]

/-- The label is not empty. Arithmetic only: it does not show that the label
    keeps this use of SHA3-256 apart from another. -/
theorem domain_separator_nonempty : domain_sep_len > 0 := by
  norm_num [domain_sep_len]

/-- The PQC secret and the hash output have the same size, 32 bytes. -/
theorem pqc_key_size_eq_sha3_output : pqc_key_size = sha3_output := by
  norm_num [pqc_key_size, sha3_output]

/-- 32 bytes are 256 bits. Arithmetic only: it says nothing about the
    entropy of the secret. ML-KEM-768 is NIST security category 3. -/
theorem pqc_secret_bits : pqc_key_size * 8 = 256 := by
  norm_num [pqc_key_size]

theorem qkd_key_max_size : max_qkd_key = 2 ^ 20 := by norm_num [max_qkd_key]

/-- Minimum hash input: domain_sep(18) + length_prefix(4) + qkd(≥0) + pqc(32). -/
theorem mixing_input_size : domain_sep_len + length_prefix_size + pqc_key_size ≥ 54 := by
  norm_num [domain_sep_len, length_prefix_size, pqc_key_size]

/-- Half of the 256 output bits is 128, the generic birthday bound for a hash
    of that size. Arithmetic only: collision resistance is assumed. -/
theorem sha3_256_half_output_bits : sha3_output * 8 / 2 = 128 := by
  norm_num [sha3_output]

/-- The output is 256 bits. Arithmetic only: preimage resistance is assumed. -/
theorem sha3_256_output_bits : sha3_output * 8 = 256 := by
  norm_num [sha3_output]

end PQTGProofs.KeyMixing
