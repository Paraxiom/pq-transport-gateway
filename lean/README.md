# Lean files

What each file states, and what kind of statement it is.

Build and check: `sh lean/check.sh` (Lean 4 v4.27.0, Mathlib v4.27.0). The
build runs `Audit.lean`, which fails if any theorem rests on more than Lean's
own three axioms. No file declares an axiom, leaves a proof open, or hands a
proof to compiled code.

## Two kinds of files

**Size checks.** Arithmetic on constants copied by hand from the standards
and from the Rust code. They catch a wrong number in a document or a format
that does not add up. They are not security properties. A Rust test,
`tests/lean_constants.rs`, reads the constants out of these files and
compares them with what the library really produces: key, ciphertext,
signature and frame sizes, and the suite identifiers.

**Model properties.** A small model of one mechanism, and statements that
hold for every input the model allows, such as every sequence of frames an
attacker can present. They say what the design guarantees. They do not
prove that the Rust code implements the model. That link is by testing: a
transcription of the model's definitions is run against the real functions
on random inputs.

| Model | Test that runs it against the code |
|---|---|
| `RecordLayer.lean` | `tests/session_model.rs` (written before the Lean file, same acceptance rule) |
| `ReplayGuard.lean` | `tests/replay_model.rs`. The guard's own step is also checked on the code, by Verus (`formal/VERUS-REPLAY-RESULTS-2026-11-13.md`) |
| `Suites.lean`, `Transcript.lean`, `Symbolic.lean` (the shape of the key schedule) | `tests/lean_models.rs` |
| `Agreement.lean` | none: it is about abstract signatures. Its encoding is the one of `Transcript.lean` |

## Size checks

| File | Theorems | Checks |
|---|---|---|
| `MLKem.lean` | 13 | ML-KEM-768 sizes and parameters (FIPS 203) |
| `Falcon.lean` | 18 | Falcon-512 sizes and parameters; the signature is 809 bytes in the constant-time format the library produces (a header byte, a 40-byte nonce, 512 coefficients on 12 bits) |
| `Sphincs.lean` | 12 | SLH-DSA-SHAKE-128f sizes and parameters (FIPS 205) |
| `Handshake.lean` | 9 | Sizes of the handshake messages |
| `Session.lean` | 12 | Nonce layout and frame overhead of the session layer |
| `KeyMixing.lean` | 11 | Sizes around the key mixing function |
| `Auth.lean` | 10 | Sizes of the authorized-keys format |
| `ETSI014.lean` | 28 | Limits and status codes of the ETSI GS QKD 014 format |

## Model properties

| File | Theorems | States | Assumes |
|---|---|---|---|
| `RecordLayer.lean` | 9 | For every sequence of frames presented, the accepted counters are consecutive: no replay, no reordering. With one key per direction no two frames share a key and nonce; with a single key the first frame of each direction does | Nothing about AES-GCM itself |
| `Suites.lean` | 23 | For every offer, a standard policy never yields the compact suite, and the reverse. A suite the policy does not list is never chosen, so a policy that lists the category 5 suite alone never yields the category 3 one; the first suite of the policy wins whenever it is offered and available. The signed bytes determine algorithm, domain and message. A verifier that accepts agrees with the signer on all three, and the signer meant the algorithm of a suite the verifier's policy lists: a verifier whose policy lists the category 5 suite alone never accepts on an ML-DSA-65 signature. Categories are not in the model: a policy that lists both standard suites can end on the lighter one | Unforgeability of the signature scheme, as a stated hypothesis of the agreement theorem |
| `Transcript.lean` | 10 | The length-prefixed transcript encoding is unambiguous: two handshakes that differ in a random or in any field give different bytes. The same for the layout of the key schedule's inputs, and two uses under different domain constants never give the same bytes. Without the lengths the encoding is ambiguous, with an explicit example | Nothing about the hash applied to the bytes. That the domain constants differ is a Rust unit test |
| `ReplayGuard.lean` | 15 | The hello replay guard admits a hello at most once when its window is at least 2 × skew + 1 seconds plus the processing delay, for every sequence of presentations. The bound is exact: every shorter window admits some hello twice, the window of 2 × skew that the code had on 2026-11-11 included | One time base for the server's two clocks (a wall clock set back breaks it); a bound on the delay between reading the clocks and running the guard; no restart. Tied to the code by `tests/replay_model.rs` |
| `Symbolic.lean` | 26 | The gateway's key schedule in a symbolic attacker model, and the one designed for the next wire version. The Hybrid session key is out of reach if the ML-KEM secret is secret, and also if the QKD key is secret. A recorded session stays out of reach after both signing keys leak. One direction's record key gives neither the other nor the session key. Another session's key does not help. With the right keys the attacker does compute the session key: the model is not blind | Perfect primitives. HMAC hides a secret message under a known key (a random-oracle or dual-PRF assumption). The attacker's messages keep the secrets under protection, shown for the messages of one honest handshake; not shown for every run under an active attacker. The ephemeral decapsulation key is erased |
| `Agreement.lean` | 8 | When a handshake signature verifies (wire 3.2), the signer stands behind exactly the fields the verifier used: randoms, KEM key, ciphertext, key mode, QKD key identifier, SAE identifiers. Otherwise two different byte strings have the same hash. For the next wire version the same holds with the algorithm and the purpose under the signature: a signature made for one purpose or one algorithm is refused for another | Unforgeability. For wire 3.2, also a signer whose key signs nothing else that could be read as such a digest; the next wire version does not need that. No freshness on the server's side |

## Rules for this folder

- A name says what the statement says, no more.
- A file's header says what is proved, what is assumed and what is not
  proved.
- An assumption about cryptography is a hypothesis of the theorem that needs
  it, never an axiom.
- A new file is added to `PQTGProofs.lean`; `check.sh` refuses a file that
  is not.
