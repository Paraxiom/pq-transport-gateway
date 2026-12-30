# Bounded model checks of the gateway session code: results of 2026-11-12

**What this document is.** A record of what was run on 2026-11-12 with Kani
on the harnesses in `kani/`, and what each run shows. It replaces section 6
of `GATEWAY-SESSION-RESULTS-2026-10-15.md`, where one harness of seven
reached a verdict.

**In one sentence.** Five harnesses are verified by the tool; they are
bounded checks of the session logic, with the cipher, the signature check
and two library functions replaced by stand-ins, and they are not proofs
about AES-GCM, HMAC or Falcon.

## Why four harnesses gave no verdict in October

Each of them dropped the error that the session code returns. Dropping an
`anyhow::Error` runs the drop glue of `std::backtrace::Backtrace`, which
holds one loop over frames and one over symbols. The harnesses replace
`Backtrace::capture` by the empty backtrace, but once the error is in its
box CBMC no longer sees that it is the empty one, and it unwinds both loops
to the bound at every place where an error could be dropped.

Measured on 2026-11-12, six minutes into each of the four October
harnesses, by counting the loop iterations CBMC had unwound:

| Harness | Iterations unwound | Of which in the drop of a backtrace |
|---|---|---|
| `b_one_seal_from_any_state` | 350 | 278 |
| `b_no_nonce_repeats_in_a_run_of_seals` | 684 | 679 |
| `c_open_accepts_only_the_expected_nonce_and_moves_only_on_success` | 341 | 259 |
| `c_open_and_verify_never_panics_and_moves_only_on_an_authenticated_frame` | 283 | 259 |

The harnesses now read Ok versus Err and then forget the value
(`core::mem::forget`), so that glue is never entered. The session code
itself drops no error: every error it makes is returned to its caller. What
is left out is therefore "dropping the returned error does not panic",
which is about `anyhow` and the standard library, not about the session.

Two bounds were also too low and would have failed once a verdict was
reached: 22 for a harness that compares 32-byte keys, and 6 for one that
compares 12-byte nonces and builds a 16-byte tag.

## What is replaced, in every harness or in the one named

- **AES-256-GCM**, by the model in `kani/aead-model/`: it records the key
  and the nonce of each call, and the harness chooses whether the call
  succeeds. Nothing is encrypted.
- **`Backtrace::capture` and anyhow's formatter**, by the empty backtrace
  and a fixed message.
- **Falcon-512 verification**, in `c_open_and_verify_*` only, by any
  outcome, error included. The outcome is recorded.
- **`derive_direction_keys`**, in `d_each_end_*` only, by the pair of keys
  the harness chose.
- **`zeroize::optimization_barrier`**, in `d_each_end_*` only, by a function
  that does nothing. The real one is an inline assembly comment, which Kani
  does not support. The zeroing writes still run.

`src/crypto.rs` and `src/kdf.rs` are compiled as they are (`kani/build.rs`).

## Results

Kani 0.67.0, macOS arm64, one harness per run:
`cargo kani -Z stubbing -Z unstable-options --harness <name>`. The verdict is
the tool's own line. In each verified harness, every `assert!` of the
harness has status SUCCESS and none is reported unreachable.

| Harness | Verdict | Time | What it establishes, for the model |
|---|---|---|---|
| `a_session_nonce_is_injective` | SUCCESSFUL | 22 s | For all 64-bit counters, two nonces are equal exactly when the counters are; the layout is four zero bytes and the counter |
| `b_one_seal_from_any_state` | SUCCESSFUL | 47 s | One seal from any counters, either role, any keys, any cipher outcome, a plaintext of up to 3 bytes: at the last counter nothing is sealed; otherwise the cipher is called once with this end's sending key and the nonce of the counter, and the counter moves by one only if a frame is produced |
| `c_open_accepts_only_the_expected_nonce_and_moves_only_on_success` | SUCCESSFUL | 52 s | One open from any state, any nonce, a frame of up to 20 bytes, any cipher outcome: any nonce but the expected one is refused before the cipher is called; the receive counter moves by one only when the frame is accepted |
| `c_open_and_verify_never_panics_and_moves_only_on_an_authenticated_frame` | SUCCESSFUL | 49 s | `decrypt_and_verify` on a frame of up to 40 bytes: no panic; Ok only when the record layer accepted and the signature check, asked once, said yes |
| `d_each_end_seals_with_the_key_the_other_opens_with` | SUCCESSFUL | 61 s | For any pair of direction keys, the constructor gives the client and the server opposite keys and four counters at zero |

**Changed against October.**

- `d_each_end_seals_with_the_key_the_other_opens_with` replaces
  `d_roles_map_the_direction_keys`, which could not run on macOS (the
  domain constants are `LazyLock` statics, and the standard library's `Once`
  there uses `ptr_mask`, which Kani does not support). The new harness
  checks the role mapping for any pair of keys and no longer runs the real
  `derive_direction_keys`. Which domain goes with which key is pinned by the
  known-answer vectors, which run the real function
  (`tests/vectors/gateway-session.json`).
- `c_open_and_verify_*` did not record what the stand-in for Falcon
  answered, so its comment said "and the inner signature verified" and no
  assertion did. It does now.

## The harnesses catch planted bugs

One change at a time in `src/crypto.rs`, the harness run, the file put back.
Each time the tool's verdict was FAILED, on the assertion named.

| Bug planted | Harness | Assertion that failed |
|---|---|---|
| The nonce keeps only the low 32 bits of the counter | `a_session_nonce_is_injective` | `u64::from_be_bytes(tail) == a` |
| A seal does not move the send counter | `b_one_seal_from_any_state` | `s.send_counter == c + 1` |
| A frame out of sequence is not refused | `c_open_accepts_only_the_expected_nonce_and_moves_only_on_success` | `nonce == expected` |
| The answer of the signature check is ignored | `c_open_and_verify_never_panics_and_moves_only_on_an_authenticated_frame` | `FALCON_SAID_YES` |
| The client is given the server's keys | `d_each_end_seals_with_the_key_the_other_opens_with` | `client.send.key == c2s` |

The fourth bug is the one the October version of that harness would have
let through.

## No verdict

| Harness | What happened |
|---|---|
| A run of four seals from any counter, any outcome each (`b_no_nonce_repeats_in_a_run_of_seals`) | No verdict after 10 minutes 44 seconds; stopped by hand, at 11.9 GB of memory |
| The same with two seals | No verdict within a time limit of 6 minutes, where one seal takes under a minute. Why a second seal costs so much was not found. Removed |
| The four direction domains are pairwise distinct, computed by the real SHA3-256 (`d_direction_domains_are_distinct`) | No verdict after 10 minutes 43 seconds; stopped by hand, at 6.1 GB. Removed: it computes four fixed constants, and the unit test `kdf::tests::every_listed_domain_is_distinct_and_stable` establishes the same thing by running the code |

That no nonce repeats in a direction, for a run of any length, follows from
the first two harnesses by an argument that no tool checked: a seal that
produces a frame moves the counter up by exactly one and never wraps
(`b_one_seal_from_any_state`), and different counters give different nonces
(`a_session_nonce_is_injective`). The property tests cover runs directly
(`tests/session_model.rs`).

## Limits

- These are checks of a model of the session logic within stated bounds:
  plaintexts of up to 3 bytes, frames of up to 20 and 40 bytes.
- One machine, one version of the tool, with the machine on battery. Times
  are of the last run of the five together, six runs at once.
- The library version is `paraxiom-pqc` 0.2.1; the session code makes no
  call into it in these harnesses.
