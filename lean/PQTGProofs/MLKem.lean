/-
  PQTGProofs.MLKem

  Size and number checks for ML-KEM-768 (FIPS 203).

  Scope: constants and arithmetic: the modulus, the dimensions and the byte
  sizes used by `paraxiom-pqc::kem`, as FIPS 203 gives them. Nothing here is
  a security property, and nothing here checks the implementation. IND-CCA
  security and the correctness of the lattice arithmetic are assumed from
  FIPS 203 and of the `ml-kem` crate, which states in its README that it has
  never been independently audited.

  Mirrors: src/crypto.rs (KEM_ALG = MlKem768; encapsulate_to, EphemeralKemKey).
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace PQTGProofs.MLKem

/-! ## ML-KEM modulus and ring dimension -/

/-- The ML-KEM modulus q = 3329. -/
def q : ℕ := 3329

/-- The polynomial ring dimension n = 256. -/
def n : ℕ := 256

/-- ML-KEM-768 module rank k = 3. -/
def k : ℕ := 3

/-- ML-KEM-768 public (encapsulation) key size in bytes. -/
def pk_size : ℕ := 1184

/-- ML-KEM-768 secret (decapsulation) key size in bytes. -/
def sk_size : ℕ := 2400

/-- ML-KEM-768 ciphertext size in bytes. -/
def ct_size : ℕ := 1088

/-- ML-KEM-768 shared secret size in bytes. -/
def ss_size : ℕ := 32

/-! ## Size and number checks -/

/-- q = 3329 is prime. Foundational to the module-LWE hardness assumption. -/
theorem mlkem_q_prime : Nat.Prime q := by norm_num [q]

/-- q ≡ 1 (mod 256): NTT-compatibility.
    3329 = 13 × 256 + 1. Enables negacyclic NTT in Z_q[X]/(X^256 + 1). -/
theorem mlkem_q_ntt_compat : n ∣ (q - 1) := by norm_num [q, n]

/-- n = 256 > 0. -/
theorem mlkem_n_pos : n > 0 := by norm_num [n]

/-- n = 256 = 2^8. -/
theorem mlkem_n_power_of_two : n = 2 ^ 8 := by norm_num [n]

/-- ML-KEM-768 module rank k = 3. -/
theorem mlkem_k : k = 3 := by rfl

/-- ML-KEM-768 public key = 1184 bytes. -/
theorem mlkem_pk_size : pk_size = 1184 := by rfl

/-- ML-KEM-768 secret key = 2400 bytes. -/
theorem mlkem_sk_size : sk_size = 2400 := by rfl

/-- ML-KEM-768 ciphertext = 1088 bytes. -/
theorem mlkem_ct_size : ct_size = 1088 := by rfl

/-- ML-KEM-768 shared secret = 32 bytes. -/
theorem mlkem_ss_size : ss_size = 32 := by rfl

/-! ## Z_3329 field properties -/

/-- 3329 is prime (Fact instance for Mathlib typeclass synthesis). -/
instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- The cardinality of ZMod 3329 is 3329. -/
theorem mlkem_Z_q_card : Fintype.card (ZMod 3329) = 3329 := ZMod.card 3329

/-- ZMod 3329 is a field, since 3329 is prime. -/
noncomputable example : Field (ZMod 3329) := inferInstance

/-- ML-KEM-768 public key fits in a single MTU (1184 < 1500). -/
theorem mlkem_pk_lt_mtu : pk_size < 1500 := by norm_num [pk_size]

/-- ML-KEM-768 ciphertext fits in a single MTU (1088 < 1500). -/
theorem mlkem_ct_lt_mtu : ct_size < 1500 := by norm_num [ct_size]

/-- Half the bits of the 32-byte shared secret is at least 128. Arithmetic
    only: it is not a statement about the security level of ML-KEM-768,
    which is NIST category 3. -/
theorem mlkem_half_secret_bits_ge_128 : ss_size * 8 / 2 ≥ 128 := by norm_num [ss_size]

end PQTGProofs.MLKem
