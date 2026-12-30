/-
  PQTGProofs.Falcon

  Size and number checks for Falcon-512 (round 3 form; FIPS 206 is not final).

  Scope: constants and arithmetic: the modulus, the ring dimension, key and
  signature sizes as `paraxiom-pqc::sign` uses them. Nothing here is a
  security property. Unforgeability of Falcon-512 is assumed.

  Corrected on 2026-11-11:
    * the signature length. Falcon-512 has three signature formats in the
      reference implementation: compressed (variable length, at most 752
      bytes), padded (compressed, then padded to 666 bytes) and constant
      time (each coefficient on 12 bits, 809 bytes). `paraxiom-pqc` produces
      the constant-time format, so a signature is 809 bytes (`sig_len`).
      This file gave 666, the size of the padded format (`sig_padded`),
      which the gateway and the relay never send.
    * `falcon_security_level` said "q^n has log2 > 128" and proved
      12289 > 8192. It is renamed for what it states.

  Mirrors: src/crypto.rs (SIG_ALG = SignAlgorithm::Falcon512).
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace PQTGProofs.Falcon

/-! ## Falcon modulus and ring dimension -/

/-- The Falcon modulus q = 12289. -/
def q : ℕ := 12289

/-- Falcon-512 ring dimension n = 512. -/
def n : ℕ := 512

/-- Falcon-512 public key size in bytes. -/
def pk_size : ℕ := 897

/-- Falcon-512 secret key size in bytes. -/
def sk_size : ℕ := 1281

/-- Falcon-512 signature length as `paraxiom-pqc` encodes it: the
    constant-time format, a header byte, a 40-byte nonce and each of the 512
    coefficients on 12 bits. This is what is on the wire. -/
def sig_len : ℕ := 809

/-- Length of the padded signature format: compressed coefficients, padded
    to a fixed length. Not produced or accepted by this code. -/
def sig_padded : ℕ := 666

/-- Maximum length of the compressed signature format, which has no fixed
    length. Not produced or accepted by this code. -/
def sig_compressed_max : ℕ := 752

/-- Header byte of a signature. -/
def sig_header : ℕ := 1

/-- Nonce (salt) of a signature, in bytes. -/
def sig_nonce : ℕ := 40

/-- Bits per coefficient in the constant-time format. -/
def sig_ct_bits_per_coeff : ℕ := 12

/-! ## Size and number checks -/

/-- q = 12289 is prime. Foundational to the NTRU lattice hardness assumption. -/
theorem falcon_q_prime : Nat.Prime q := by norm_num [q]

/-- q ≡ 1 (mod 512): NTT-compatibility for efficient polynomial multiplication.
    12289 = 24 × 512 + 1. -/
theorem falcon_q_ntt_compat : n ∣ (q - 1) := by norm_num [q, n]

/-- n = 512 > 0. -/
theorem falcon_n_pos : n > 0 := by norm_num [n]

/-- n = 512 = 2^9. -/
theorem falcon_n_power_of_two : n = 2 ^ 9 := by norm_num [n]

/-- Falcon-512 public key = 897 bytes. -/
theorem falcon_pk_size : pk_size = 897 := by rfl

/-- Falcon-512 secret key = 1281 bytes. -/
theorem falcon_sk_size : sk_size = 1281 := by rfl

/-- Falcon-512 signature on the wire = 809 bytes (constant-time format). -/
theorem falcon_sig_len : sig_len = 809 := by rfl

/-- The padded format is 666 bytes. -/
theorem falcon_sig_padded : sig_padded = 666 := by rfl

/-- The 809 bytes add up: a header byte, a 40-byte nonce, and 512
    coefficients on 12 bits each. -/
theorem falcon_ct_layout :
    sig_header + sig_nonce + n * sig_ct_bits_per_coeff / 8 = sig_len := by
  norm_num [sig_header, sig_nonce, n, sig_ct_bits_per_coeff, sig_len]

/-- The constant-time format costs 143 bytes over the padded one. -/
theorem falcon_ct_cost_over_padded : sig_len - sig_padded = 143 := by
  norm_num [sig_len, sig_padded]

/-- The three formats in order of size. -/
theorem falcon_formats_in_order : sig_padded < sig_compressed_max ∧ sig_compressed_max < sig_len := by
  norm_num [sig_padded, sig_compressed_max, sig_len]

/-- Falcon-512 public key fits in a single MTU (897 < 1500). -/
theorem falcon_pk_lt_mtu : pk_size < 1500 := by norm_num [pk_size]

/-- Falcon-512 signature fits in a single MTU (809 < 1500). -/
theorem falcon_sig_lt_mtu : sig_len < 1500 := by norm_num [sig_len]

/-- Falcon-512 pk + sig fits in a ClientHello (897 + 809 < 8192). -/
theorem falcon_pk_plus_sig_lt_clienthello : pk_size + sig_len < 8192 := by
  norm_num [pk_size, sig_len]

/-- q = 12289 is larger than 2^13. Arithmetic only: it is not a statement
    about the security level of Falcon-512, which is NIST category 1. -/
theorem falcon_q_gt_two_pow_13 : q ^ 1 > 2 ^ 13 := by norm_num [q]

/-- q = 12289 is odd. -/
theorem falcon_q_odd : ¬ 2 ∣ q := by norm_num [q]

/-- (q - 1) / n = 24: explicit NTT quotient. -/
theorem falcon_n_dvd_q_sub_one : (q - 1) / n = 24 := by norm_num [q, n]

/-- Combined key material: pk + sk = 2178 bytes. -/
theorem falcon_combined_pk_sk : pk_size + sk_size = 2178 := by norm_num [pk_size, sk_size]

end PQTGProofs.Falcon
