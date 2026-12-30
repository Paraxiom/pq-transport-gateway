# PQTG assurance status

*2026-11-12. One page: what has been tested, what has been checked with
formal tools, and what has not been done. It describes 4.0.0.
The section on 3.1.3 says how the release before it differs.*

**In one sentence.** PQTG is tested, and specific properties are checked
with formal tools in models. It is not certified, not validated, and not
audited or reviewed by anyone outside Paraxiom.

> Note of 25 December 2026: this page was written on 12 November and updated
> to 15 November. Since then wire `4.0` is in the code, with ML-DSA, Falcon
> and SLH-DSA suites; it is off unless a gateway's settings list it. An open
> tunnel can move to another suite. None of the formal tools below covers that
> move. The entries at the top of `docs/CHANGES-IN-DETAIL-4.0.md` give the tests of each step.

## Tested

| What | How | Result |
|---|---|---|
| The whole code | `cargo test --locked`: unit tests, end-to-end sessions over TCP against an emulator of the ETSI GS QKD 014 interface, known-answer vectors | 828 tests pass (2026-11-12, one Mac). Two relay timing tests fail some runs when the machine is loaded, on unchanged code too: they measure the host's scheduling as well as the relay. Since 2026-11-15 the relay's four timing tests are set aside from that run and run on their own after it (`cargo test relay::tests::timing -- --ignored`) |
| The session layer against a model | Property tests, 65,536 cases per variant (2026-10-15) | No failure: every replay, reordering, reflection, bit flip, truncation and forgery is refused |
| Parsers and session frames | Fuzzing, 4 targets, 240 s each (2026-10-15) | 5,162,082 executions, no crash |
| Whether the tests notice a changed line | Mutation testing of the session code (2026-10-15) | 37 mutants: 29 caught, 2 not buildable, 6 missed. Three of the six were real gaps, covered since |
| The formal models against the code | Tests that run the Rust code against each Lean model, and compare the Lean constants with what the library produces | Pass. A model changed on purpose makes them fail |
| The relay on hardware | Two boards with Cortex-A53 processors, `relay-7` (2026-11-06 to 2026-11-13) | Sessions byte-exact. No overrun of the 100 ms window on these runs. On 2026-11-10 a cable pulled in mid-transfer lost no byte, and neither end noticed the dead link by itself. A limit of one minute was added on 2026-11-12. On 2026-11-13, with a build of this line at both ends, the same pull ended the session at both ends about 60 s after the link went down (one run) |

## Checked with formal tools

Lean 4: 204 theorems, no axiom and no open proof; the build fails on either.

| What | Tool | Standing |
|---|---|---|
| Sizes and parameters (113 statements) | Lean | Arithmetic on constants copied from the standards and the code. A test ties the constants to the library |
| Record layer: no replay, no reordering, no nonce reused | Lean | Proved for a model; the model is run against the code |
| Suite choice: no downgrade, from one profile to the other and, since 2026-11-15, from the default suite (ML-DSA-87 with ML-KEM-1024) to the lighter one where the policy does not list it. Signed bytes and transcript encodings: unambiguous | Lean | Proved for a model; run against the code. A policy that lists both standard suites can end on the lighter one: the model has no notion of strength |
| Hello replay guard: a hello is admitted at most once | Lean | Proved for a model, under stated assumptions on the clocks; run against the code. It found a one-second gap, fixed since. The guard's own step is also checked on the code (the Verus row on the guard, below) |
| Hybrid: the session key stays secret if either the ML-KEM secret or the QKD key is secret | Lean | Proved in a symbolic model, under an assumption on HMAC that is stronger than the usual one |
| Forward secrecy after a signing key leaks; keys separate per direction and per session | Lean | Proved in a symbolic model. Rests on the client erasing its one-time key |
| The two ends agree on every signed field | Lean | Proved for a model, assuming signatures cannot be forged |
| The handshakes, the session layer, the relay and its ratchet, the handshake designed for the next wire version | Verifpal | Within the tool's bound (two or three sessions), the session keys stay secret and the server is authenticated. The tool reports two limits, both written in the results files: a recorded hello verifies a second time, which the code refuses with a signed time and a replay guard; and a signed request can be replayed if a direction key leaks. Versions with a check removed show the attack, so the checks can fail |
| The session code itself | Kani | 5 harnesses verified (2026-11-12), with the cipher and the signature check replaced by stand-ins; each fails when its bug is planted. A run of several seals in a row gave no verdict |
| The session code itself: nonces and sequencing | Verus | Three functions checked as they are compiled, for every input (2026-11-13): the nonce is a one-to-one function of the position, a seal and an open move the counters as documented, and no nonce repeats in a direction over a run of any length. The cipher is assumed to answer anything. Ten planted changes are each refused. Not covered: the constructor. The two framing functions have a row of their own, below |
| The session's signed frames: layout and order of the checks | Verus | The two functions every message of a session goes through, checked as they are compiled, for every input (2026-11-14): a frame leaves only as the nonce of its position, then the cipher's answer for the length, the data and a signature made for that data; data comes back only from a frame at the expected position that the cipher opened to exactly a length, that data and a signature, after the Falcon check answered yes for that data under the peer's key. The layout cannot be read two ways. The cipher, the signing layer and the signature check are assumed to answer anything. 26 planted changes and five false claims are each refused. Not covered: that an accepted signature was made by the peer; the callers; how a session is made |
| The relay's record position: nonces across ratchets | Verus | The epoch and the record counter of a direction live in one small file, checked whole (2026-11-13): a record is sealed or opened only under the nonce of the position, a position only moves forward, and no two records sealed through one carry the same nonce, whatever the key. Twelve planted changes are each refused. Verus does not read the relay itself: a test that reads the source holds that the relay has no other way to its cipher. Not covered: which key goes with which epoch, where a COMMIT falls, and that the relay counts each record it accepted |
| The hello replay guard: the code against its model's step | Verus | The guard's five functions checked as they are compiled, for every state of the guard, every identifier and every clock reading (2026-11-13): a call drops what has left the window, then answers a replay, a refusal or a first sight as the step of the Lean model does, and the guard's map and queue always say the same thing. 29 planted changes and four false claims are each refused. No line that runs was changed. The comparison of two clock readings is taken as given. Not covered: the timestamp check and the clock readings in the callers, which stay tied to the model by a test; the length of the window |

"Proved in a symbolic model" means: against an attacker who can read, block
and forge messages, with primitives that are perfect. It is not a proof
about the algorithms themselves, and not a proof about the code.

The Kani and Verus rows are about the code: they read the Rust functions
themselves. What they check is the session's counters and nonces and the
layout of its signed frames, with the cipher and the signature scheme left
out, and the replay guard's bookkeeping, with the clock left out. They are
not a proof that a frame is confidential or authentic, nor that a hello is
admitted at most once: that statement is the Lean row's, for a model.

## Not done

- No audit and no review by an outside party, of the code, of the handshake
  or of the proofs.
- No validation. The cryptographic library has not been through algorithm
  validation, and no module is validated. Its own tests run NIST's published
  test vectors (checked 2026-10-17), which is not a validation.
- No proof at the level of the algorithms (a computational proof).
- Side channels: Falcon signing in the library was checked for timing
  differences on average, on x86-64 and on the Cortex-A53, and none was
  found. Power and electromagnetic leakage were not tested.
- Falcon-512 signs every handshake of wire `3.2`, the default. It is not a published standard
  yet, and it is not on the Cyber Centre's list (ITSP.40.111, as read on
  2026-10-22). ML-DSA-87, the default of the next wire version since
  2026-11-15, and ML-DSA-65, its lighter option, are in the code and their
  rules are proved for a model; both are used by wire `4.0`, off by default.
- The tests use an emulator of the key manager interface, not a vendor's
  key manager.

## Known limits, open

- Wire 2.1: a key marked for it can still be named by someone else, and a
  request it signed replayed, up to that key's limit per minute.
- The signature on a key request covers the request only. If a direction
  key leaks, a signed request can be replayed (threat model, L6).
- A restart empties the hello replay guard.
- A gateway with no audit key in its key store still signs its audit log's
  checkpoints at security category 1, and says so at each start. With an
  audit key, they are signed at category 5 (since 2026-11-14). Records that
  must last should be at category 5.
- No way to revoke a client key other than editing the key file.
- The total load over all clients is not bounded, only each client's.

## The release before this one

That release is 3.1.3, of 13 December 2026. It has the fixes of 3.1.0
(wire 2.1 off by default, SAE IDs bound to clients, limits, the
replay window) and those of the security review of 12 December. It signs with Falcon-512 only and exchanges keys with
ML-KEM-768. Its Lean files are the earlier checks, with one axiom, and are
not tied to the code. Its relay is `relay-4`, not `relay-7`.

## The accurate description

In one sentence: "tested, and checked with formal tools for specific properties in
models; not certified, not validated, not audited by an outside party."

For the session code: "the nonce and sequencing rules
of the session code are checked by Verus for every input, with the cipher
left out." For its signed frames: "the layout of a signed frame and the
order in which a received frame is checked are checked by Verus for every
input, with the cipher and the signature scheme left out."

For the replay guard: "the guard's code is checked by Verus against the
step of its model, for every input, with the clock left out; that a hello
is admitted at most once is proved for the model."

Not established, and not to be claimed: "proven secure", "formally verified" without naming the
property and the model, "validated", "certified", or anything that puts
"FIPS" next to "compliant".
