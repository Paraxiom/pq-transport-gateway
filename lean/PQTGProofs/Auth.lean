/-
  PQTGProofs.Auth

  Size checks for the authorized-keys file format (Falcon + SLH-DSA keys).

  Scope: constants and arithmetic for the `authorized_keys` line format
  parsed by `auth.rs`. Nothing here is a security property.

  A line holds two keys, and the gateway matches both against its list. Only
  the Falcon-512 key signs anything in a handshake; the SLH-DSA key is
  matched and signs nothing (README, "Standards status"). So authentication
  rests on Falcon-512 alone. Two theorem names said otherwise and were
  changed on 2026-11-11: `auth_requires_both_keys`, `dual_algorithm_security`.

  Mirrors: src/auth.rs (FALCON_VK_LEN = 897, SLH_DSA_VK_LEN = 32,
                       algorithm = "falcon512+slh-dsa-shake128f").
-/

import Mathlib.Tactic.NormNum

namespace PQTGProofs.Auth

/-! ## Authentication constants -/

/-- Falcon-512 verification key size in bytes. -/
def falcon_pk_size : ℕ := 897

/-- SLH-DSA-Shake128f verification key size in bytes. -/
def sphincs_pk_size : ℕ := 32

/-- Combined verification key: Falcon ‖ SLH-DSA. -/
def combined_pk_size : ℕ := 929

/-- Maximum concurrent connections. -/
def max_connections : ℕ := 100

/-- Algorithm string: "falcon512+slh-dsa-shake128f" = 27 characters. -/
def algorithm_string_len : ℕ := 27

/-! ## Size checks -/

/-- Combined PK: falcon_pk(897) + sphincs_pk(32) = 929 bytes. -/
theorem combined_pk_size_eq :
    falcon_pk_size + sphincs_pk_size = combined_pk_size := by
  norm_num [falcon_pk_size, sphincs_pk_size, combined_pk_size]

/-- Base64-encoded combined PK: ⌈929 × 4/3⌉ = 1240 characters.
    929 bytes → ⌈929/3⌉ × 4 = 310 × 4 = 1240. -/
theorem base64_encoded_pk_size :
    (combined_pk_size + 2) / 3 * 4 = 1240 := by
  norm_num [combined_pk_size]

/-- Algorithm identifier: "falcon512+slh-dsa-shake128f" = 27 characters. -/
theorem algorithm_string : algorithm_string_len = 27 := by rfl

/-- The combined key is the two keys one after the other: 897 + 32 bytes.
    A size only. It does not say that both keys are used to verify: in a
    handshake only the Falcon-512 key is. -/
theorem combined_pk_size_is_sum :
    combined_pk_size = falcon_pk_size + sphincs_pk_size := by
  norm_num [combined_pk_size, falcon_pk_size, sphincs_pk_size]

/-- Falcon PK starts at byte 0 in the combined key. -/
theorem falcon_pk_offset : (0 : ℕ) + falcon_pk_size = 897 := by
  norm_num [falcon_pk_size]

/-- SLH-DSA vk starts at byte 897 in the combined key. -/
theorem sphincs_pk_offset : falcon_pk_size = 897 := by
  norm_num [falcon_pk_size]

/-- Max concurrent connections = 100. -/
theorem max_connections_eq : max_connections = 100 := by rfl

/-- The wildcard `*` is one character. A length only: it does not model
    what the wildcard grants. -/
theorem permission_wildcard_length : String.length "*" = 1 := by decide

/-- Octal 600 (owner read and write) is 384 in decimal. Arithmetic only: it
    does not check the mode of any file. -/
theorem octal_600_eq_384 : 6 * 64 = 384 := by norm_num

/-- The smaller of 128 and 128 is 128. Arithmetic only. The earlier name and
    comment claimed that an attacker must break both Falcon and SLH-DSA. That
    is not what the gateway does: no handshake verifies an SLH-DSA
    signature. -/
theorem min_128_128 : min 128 128 = 128 := by norm_num

end PQTGProofs.Auth
