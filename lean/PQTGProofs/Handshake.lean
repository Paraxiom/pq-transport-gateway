/-
  PQTGProofs.Handshake

  Size checks for the v2 KEM-based handshake.

  Scope: constants and arithmetic. The sizes of the handshake fields, the
  framing limits, and that the hellos fit under them. Nothing here is a
  security property. ML-KEM correctness and the security of the primitives
  are assumed from FIPS 203, 204 and 205 and of the crates that implement
  them, none of which this project has had externally audited.

  Removed on 2026-11-11:
    * an axiom, `kem_correctness_abstract`, presented as ML-KEM correctness.
      Its conclusion repeated its hypothesis, so it said nothing about
      ML-KEM. No theorem used it.
    * `transcript_inputs_agree` and `distinct_randoms_yield_distinct_inputs`,
      which added natural numbers and did not model the transcript bytes.
      The statements about the real encoding are in
      `PQTGProofs.Transcript` (`transcript_injective`,
      `distinct_randoms_distinct_transcripts`).
  Corrected on 2026-11-11: the Falcon-512 signature length. `paraxiom-pqc`
  produces the constant-time format, 809 bytes; this file said 666, the
  size of the padded format (see `PQTGProofs.Falcon`).

  Wire protocol (v2, KEM-based):
    ClientHello { client_random, kem_ek, falcon_vk, slh_dsa_vk, … }
    ServerHello { server_random, falcon_vk, slh_dsa_vk, kem_ciphertext, transcript_sig }
  transcript = SHA3("pqtg-transcript-v2" ‖ client_random ‖ server_random
                    ‖ len(ek) ‖ ek ‖ len(falcon_vk) ‖ falcon_vk
                    ‖ len(ct) ‖ ct)
  session_key = SHA3("pqtg-session-v2" ‖ kem_ss ‖ transcript)

  Mirrors: src/proxy.rs (handshake) and src/crypto.rs (transcript_hash,
  derive_session_key, encapsulate_to, EphemeralKemKey::decapsulate).
-/

import Mathlib.Tactic.NormNum

namespace PQTGProofs.Handshake

/-! ## Handshake byte-size constants -/

/-- Client/server random nonce size in bytes. -/
def random_size : ℕ := 32

/-- Falcon-512 verification key size. -/
def falcon_vk_size : ℕ := 897

/-- SLH-DSA-Shake128f verification key size. -/
def slh_dsa_vk_size : ℕ := 32

/-- ML-KEM-768 encapsulation key size on the wire. -/
def kem_ek_size : ℕ := 1184

/-- ML-KEM-768 ciphertext size on the wire. -/
def kem_ct_size : ℕ := 1088

/-- ML-KEM-768 shared secret size (= SHA3-256 output). -/
def shared_secret_size : ℕ := 32

/-- Maximum framed-message size used by `read_framed`. -/
def max_hello_bytes : ℕ := 16384

/-- Maximum encrypted-request size in the session loop. -/
def max_request_bytes : ℕ := 1048576

/-- Connection timeout in seconds. -/
def conn_timeout_secs : ℕ := 30

/-- Length-prefix field width (`u32` big-endian). -/
def length_prefix_size : ℕ := 4

/-- Falcon-512 signature length as `paraxiom-pqc` encodes it: the fixed-length
    form. Checked against the code by the tests of `src/suite.rs` and by the
    relay's layout tests. -/
def falcon_sig_len : ℕ := 809

/-- Domain separator string "pqtg-transcript-v2" (18 bytes). -/
def transcript_domain_sep_len : ℕ := 18

/-- Domain separator string "pqtg-session-v2" (15 bytes). -/
def session_kdf_domain_sep_len : ℕ := 15

/-! ## Sizing lemmas -/

theorem client_random_size : random_size = 32 := rfl
theorem server_random_size : random_size = 32 := rfl
theorem max_hello_size : max_hello_bytes = 2 ^ 14 := by norm_num [max_hello_bytes]
theorem max_request_size_eq : max_request_bytes = 2 ^ 20 := by norm_num [max_request_bytes]
theorem conn_timeout : conn_timeout_secs = 30 := rfl
theorem shared_secret_size_eq : shared_secret_size = 32 := rfl

/-- ClientHello payload (random + ek + falcon_vk + slh_dsa_vk + small overhead)
    fits within the framing limit. -/
theorem client_hello_fits :
    random_size + kem_ek_size + falcon_vk_size + slh_dsa_vk_size + 16 < max_hello_bytes := by
  norm_num [random_size, kem_ek_size, falcon_vk_size, slh_dsa_vk_size, max_hello_bytes]

/-- ServerHello payload (random + 2 vks + ciphertext + Falcon signature
    + small overhead) fits within the framing limit. -/
theorem server_hello_fits :
    random_size + falcon_vk_size + slh_dsa_vk_size + kem_ct_size + falcon_sig_len + 16
      < max_hello_bytes := by
  norm_num [random_size, falcon_vk_size, slh_dsa_vk_size, kem_ct_size,
            falcon_sig_len, max_hello_bytes]

/-! ## Transcript structure

  Bytes hashed by `transcript_hash`:
    domain_sep ‖ client_random ‖ server_random
    ‖ len(ek) ‖ ek ‖ len(falcon_vk) ‖ falcon_vk ‖ len(ct) ‖ ct
  Each `len(_)` field contributes `length_prefix_size = 4` bytes.
-/

def transcript_input_size : ℕ :=
  transcript_domain_sep_len
    + random_size + random_size
    + length_prefix_size + kem_ek_size
    + length_prefix_size + falcon_vk_size
    + length_prefix_size + kem_ct_size

theorem transcript_input_size_eq : transcript_input_size = 3263 := by
  norm_num [transcript_input_size, transcript_domain_sep_len, random_size,
            length_prefix_size, kem_ek_size, falcon_vk_size, kem_ct_size]

/-! ## What the transcript bytes determine

  See `PQTGProofs.Transcript`: the transcript encoding is injective, so two
  handshakes that differ in a random or in any field hash different bytes.
  ML-KEM correctness (both sides derive the same shared secret) is assumed
  from FIPS 203 and is not formalized in this project.
-/

end PQTGProofs.Handshake
