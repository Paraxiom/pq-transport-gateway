/-
  PQTGProofs.Session

  Size checks for PqSession (AES-256-GCM).

  Scope: constants and arithmetic for the session layer: nonce framing and
  wire overhead. Nothing here is a security property. AES-256-GCM is assumed
  secure (NIST SP 800-38D).

  Mirrors: src/crypto.rs (PqSession::{encrypt, decrypt, sign_and_encrypt,
  decrypt_and_verify}; nonce = 4-byte zero prefix ‖ 8-byte u64 counter).

  Not in this file (wire 2.1 / 3.2, 2026-10-14). Each direction has its own
  key (k_c2s, k_s2c, docs/KEY-SCHEDULE.md §5) and its own counter from 0, and
  the receiver accepts only the next expected counter. Those properties are
  stated and proved, for a model of the record layer, in
  `PQTGProofs.RecordLayer` (no replay, no reordering, no (key, nonce) reuse
  with one key per direction, and the reuse that a single key gives).
  `nonce_counter_injective` below speaks about counters within one direction
  and says nothing about keys: up to wire 2.0 / 3.1 it held while one key
  served both directions with both counters at 0. That the Rust code behaves
  as the model does is covered by tests (src/crypto.rs,
  tests/gateway_session.rs, tests/session_model.rs), not by Lean.

  Corrected on 2026-11-11: the Falcon-512 signature length (809 bytes, the
  constant-time format `paraxiom-pqc` produces; this file said 666), and
  with it the overhead of a signed frame. Three theorem names that promised
  more than their statements were changed.
-/

import Mathlib.Tactic.NormNum

namespace PQTGProofs.Session

/-! ## AES-256-GCM session constants -/

/-- AES-256 key size in bytes. -/
def aes_key_size : ℕ := 32

/-- GCM nonce size in bytes (96 bits). -/
def gcm_nonce_size : ℕ := 12

/-- GCM authentication tag size in bytes (128 bits). -/
def gcm_tag_size : ℕ := 16

/-- Session identifier size in bytes. -/
def session_id_size : ℕ := 32

/-- Default of the `key_rotation_hours` configuration setting. -/
def key_rotation_hours : ℕ := 24

/-- Nonce counter occupies bytes 4..12 (8 bytes) of the 12-byte nonce. -/
def nonce_counter_bytes : ℕ := 8

/-- Nonce reserved prefix: first 4 bytes are zero. -/
def nonce_prefix_bytes : ℕ := 4

/-- Falcon-512 signature length as `paraxiom-pqc` encodes it (fixed-length
    form), for the overhead calculation. -/
def falcon_sig_len : ℕ := 809

/-- Length prefix field size in bytes. -/
def length_prefix_size : ℕ := 4

/-! ## Size checks -/

/-- AES key = 32 bytes (256 bits). -/
theorem aes_key_size_eq : aes_key_size = 32 := by rfl

/-- GCM nonce = 12 bytes (96 bits). -/
theorem gcm_nonce_size_eq : gcm_nonce_size = 12 := by rfl

/-- GCM tag = 16 bytes (128 bits). -/
theorem gcm_tag_size_eq : gcm_tag_size = 16 := by rfl

/-- Session ID = 32 bytes. -/
theorem session_id_size_eq : session_id_size = 32 := by rfl

/-- Nonce counter (8 bytes) fits within the nonce field (12 bytes). -/
theorem nonce_counter_fits : nonce_counter_bytes ≤ gcm_nonce_size := by
  norm_num [nonce_counter_bytes, gcm_nonce_size]

/-- Nonce prefix (4 bytes) + counter (8 bytes) = nonce (12 bytes). -/
theorem nonce_zero_prefix : nonce_prefix_bytes + nonce_counter_bytes = gcm_nonce_size := by
  norm_num [nonce_prefix_bytes, nonce_counter_bytes, gcm_nonce_size]

/-- Distinct counters give distinct nonces, within one direction. An
    arithmetic fact about the counter. It says nothing about the key; the
    statement about (key, nonce) pairs is `RecordLayer.no_nonce_reuse`. -/
theorem nonce_counter_injective (c1 c2 : ℕ) (h : c1 ≠ c2) :
    nonce_prefix_bytes + c1 ≠ nonce_prefix_bytes + c2 := by omega

/-- 2^64 messages before the 8-byte counter wraps. -/
theorem max_messages_before_nonce_wrap : 2 ^ 64 = 18446744073709551616 := by norm_num

/-- Sign-and-encrypt wire overhead:
    nonce(12) + length_prefix(4) + signature(809) + tag(16) = 841 bytes. -/
theorem sign_encrypt_overhead :
    gcm_nonce_size + length_prefix_size + falcon_sig_len + gcm_tag_size = 841 := by
  norm_num [gcm_nonce_size, length_prefix_size, falcon_sig_len, gcm_tag_size]

/-- Wire format: nonce ‖ E(len ‖ data ‖ sig).
    The total nonce + tag overhead without signature is 12 + 16 = 28 bytes. -/
theorem sign_encrypt_format : gcm_nonce_size + gcm_tag_size = 28 := by
  norm_num [gcm_nonce_size, gcm_tag_size]

/-- Half the bits of an AES-256 key is at least 128. Arithmetic only: the
    usual reading (Grover's search halves the exponent) is an assumption
    about attacks, not something this states. -/
theorem aes256_half_key_bits_ge_128 : aes_key_size * 8 / 2 ≥ 128 := by
  norm_num [aes_key_size]

/-- The `key_rotation_hours` setting defaults to 24. A constant only: as of
    2026-11-11 the setting is read from the configuration and no code path
    uses it, so no key is rotated on that schedule. -/
theorem key_rotation_hours_default : key_rotation_hours = 24 := by rfl

end PQTGProofs.Session
