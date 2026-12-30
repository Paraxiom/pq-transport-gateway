# Verus on the gateway session code: results of 2026-11-13

**What this document is.** A record of what was run on 2026-11-13 with Verus
on the gateway session code (`src/crypto.rs`): what the tool checked, what it
was told without checking, and what it does not cover. It adds to the two
records of the bounded model checks (`KANI-SESSION-RESULTS-2026-11-12.md`,
`KANI-SESSION-RESULTS-2026-11-13.md`).

**In one sentence.** Verus checks, on three functions as they are compiled
and for every input, that a frame's nonce is a one-to-one function of its
position, that a seal and an open move a session's counters as documented,
and from those that no nonce repeats in a direction over a run of any
length; it checks nothing about the cipher.

## Why

The record of 2026-11-12 ends its results with this: "That no nonce repeats
in a direction, for a run of any length, follows from the first two
harnesses by an argument that no tool checked". Kani explores a program up
to a bound, and a run of four seals gave no verdict in ten minutes.

Verus works the other way. A function carries a contract (what it needs,
what it guarantees), the tool proves that the body keeps the contract on
every path and for every input, and a loop is proved through an invariant,
so the length of a run does not enter. The proof search is done by a solver
(Z3). Verus is open source (github.com/verus-lang/verus, MIT licence).

## Set-up

- **Verus** release `0.2026.11.02.8bf68ee` (commit
  8bf68ee741df833ea5d0fe6a2255126fdea87e47), the file
  `verus-0.2026.11.02.8bf68ee-arm64-macos.zip` from the project's release
  page: 29,643,625 bytes, SHA-256
  3086974d1afebf8b9f6fee2939b626486a12248c0dab528b9262ea652b863326, equal to
  the digest GitHub publishes for the file. Its solver is the Z3 it ships,
  version 4.16.0.
- **Rust** 1.99.1 (58cf8f9c3, 2026-10-13), the toolchain this release asks
  for, installed beside the others.
- **Verus's library**, `vstd` `=0.0.0-2026-11-01-0251`, from crates.io, as an
  optional dependency of the gateway behind the feature `verus`, which is
  off by default. It brings six packages with it (`verus_builtin`,
  `verus_builtin_macros`, `verus_state_machines_macros`, `verus_syn`,
  `verus_prettyplease`, `convert_case`). The seven are in `Cargo.lock` with
  their checksums. They are Rust only (two build scripts, which set build
  variables and compile nothing), under MIT or "MIT OR Apache-2.0". A normal
  build compiles none of them.
- macOS, arm64.

The command, from the root of the repository, with the folder of the
release in front of `PATH`:

```
cargo verus verify --features verus --lib
```

`--lib`: the binary compiles the same source files a second time, and Verus
refuses to be told the same assumption twice. Do not run it from inside a
checkout of Verus's own source: cargo then reads that tree's configuration.

## How the specifications are attached

- `src/session_spec.rs` holds the specification and the proofs. It is a
  module under `src/crypto.rs`, compiled only when the flag `verus_only` is
  set, which Verus sets while it runs.
- In `src/crypto.rs`, three functions carry their contract as an attribute,
  `#[cfg_attr(verus_only, verus_spec(...))]`, and two types
  (`PqSession`, `Role`) are marked so that Verus reads them.
- A normal build, with or without the feature, has none of this. It
  compiles the same function bodies Verus read.

One function body changed for this. `session_nonce` wrote the counter with
`u64::to_be_bytes`; Verus has no specification for that function of the
standard library and cannot be given one (the type of its result is written
in a way a specification cannot repeat). The body now writes the eight
bytes one by one. That the bytes are the same is held by three things: a
new unit test (`the_nonce_is_four_zero_bytes_then_the_counter_big_endian`,
which compares with `to_be_bytes` at the edge of every byte and for every
single bit), the published vectors (`tests/kdf_kat.rs`), and the Kani
harness `a_session_nonce_is_injective`, which reads the eight bytes back
with `u64::from_be_bytes` for every counter (rerun below).

Nothing else changed in what a normal build compiles.

## What Verus checked

On commit ef6888f, clean tree. The tool's line: `verification results:: 8
verified, 0 errors`. Its breakdown names six functions; the count also
includes checks inside them, which the tool does not name. Once the
dependencies are built, the whole run takes 2.4 s, of which 0.08 s in the
solver.

| Function | Checked for | What is checked |
|---|---|---|
| `session_nonce` (`src/crypto.rs`) | every counter | The twelve bytes are `nonce_of(counter)`: four zero bytes, then the counter with its most significant byte first |
| `nonce_of_is_injective` (`src/session_spec.rs`, a proof) | every two counters | If their nonces are equal, the counters are equal. Proved by the solver's reasoning on bits |
| `PqSession::encrypt` (`src/crypto.rs`) | every session state, every plaintext of any length, whatever the cipher answers | See below |
| `PqSession::decrypt` (`src/crypto.rs`) | every session state, every frame of any length, every nonce, whatever the cipher answers | See below |
| `any_run` (`src/session_spec.rs`) | every list of calls of any length, from every session state | See below |
| `Role::clone` | | Generated by `derive`; listed by the tool because the type is marked |

Verus also refuses, in a body it checks, arithmetic that could overflow and
an index that could be out of range. The three bodies have neither.

**A seal (`encrypt`).** The receiving side and both keys are untouched.
A frame comes back only if the send counter is below its last value. The
frame then carries the nonce of the counter, it is what the cipher answered
for this plaintext under the sending key and that nonce, and the counter is
one more. If an error comes back, the counter has not moved.

**An open (`decrypt`).** The sending side and both keys are untouched.
A plaintext comes back only if the receive counter is below its last value
and the nonce given is the nonce of the counter. The plaintext is then what
the cipher answered for this frame under the receiving key and that nonce,
and the counter is one more. If an error comes back, the counter has not
moved.

**A run of any length (`any_run`).** One end of a session, in any state. Any
number of seals and opens, in any order, with any plaintexts, frames and
nonces, the cipher answering what it likes each time. Then:

- the two keys are the ones the run started with;
- the n-th frame this end produced carries the nonce of position
  (start + n), and no two frames it produced carry the same nonce;
- the n-th frame it accepted carried the nonce of position (start + n), so
  no nonce was accepted twice and none out of order.

This is the argument of 2026-11-12, now checked by a tool, and for the
receiving side as well.

## What Verus was told and did not check

All of it is in `src/session_spec.rs`, under its first heading.

- **The cipher.** `AeadKey::seal` and `AeadKey::open` may answer anything:
  success or failure, any bytes. Their answer is given a name (`sealed_by`,
  `opened_by`), a relation with no definition and no property, so that a
  contract can say which call a frame came out of. Nothing here is about
  AES-GCM.
- **Two functions of `anyhow`** that its `anyhow!` macro calls to make an
  error from a message. Nothing is assumed about the error. Their names are
  private to that library: if a later version calls something else, Verus
  stops and says so.
- **Three types** (`AeadKey`, `AeadError`, `anyhow::Error`), of which Verus
  knows that they exist.
- **The standard library**, through the specifications Verus's own library
  gives for what the three bodies and the run call: `u64::checked_add`,
  `Option::ok_or_else`, `Result::map_err`, the `?` operator, the comparison
  of two arrays, and in `any_run` what it calls on a `Vec` and on a
  `Result`. Those are assumptions made by Verus's authors.
- **Verus, Z3 and the Rust compiler.** And that the attribute which carries
  a contract does not change the body it is put on: a normal build compiles
  the body without the attribute.

## The specifications catch planted changes

On ef6888f. One change at a time in `src/crypto.rs`, Verus run, the file put
back. Each time the tool's verdict was `7 verified, 1 errors`. With the file
put back: `8 verified, 0 errors`.

| Change planted | Where Verus stops |
|---|---|
| A seal does not move the send counter | `encrypt`: its contract, at the end of the body |
| A frame out of sequence is not refused | `decrypt`: its contract |
| The nonce keeps only the low 32 bits of the counter | `session_nonce`: its contract |
| The send counter moves before the cipher has answered | `encrypt`: its contract, at the exit where the cipher refuses |
| A frame is sealed with the receiving key | `encrypt`: its contract |
| The receive counter moves although the cipher refused the frame | `decrypt`: its contract, at the exit where the cipher refuses |
| The send counter wraps at its last value | `encrypt`: its contract |
| A seal is made under the nonce of the receive counter | `encrypt`: its contract |
| The contract of a seal no longer says which nonce the frame carries | `any_run`: the invariant on the frames produced |
| The contract of an open no longer says which nonce was accepted | `any_run`: the invariant on the frames accepted |

The last two change a contract, not the code: they show that the statement
about runs rests on the two contracts and is not true by itself.

## The other checks on the same commit

- `cargo test`: 886 passed, 0 failed, 2 ignored (881 before; the new unit
  test, in the library and in the binary, and the three tests of
  `tests/session_sources.rs`). `cargo clippy --all-targets -- -D warnings`
  and `cargo fmt --check` pass, with the feature and without.
- The five Kani harnesses, rerun because `session_nonce` changed: all five
  SUCCESSFUL, every check in the harness file at status SUCCESS and none
  unreachable. With the 32-bit bug planted in the new body,
  `a_session_nonce_is_injective` fails on both of its assertions about the
  counter. See `KANI-SESSION-RESULTS-2026-11-13.md`.

## Limits

- **Counters and nonces, not cryptography.** Nothing here says a frame is
  confidential or authentic. The symbolic models (`formal/*.vp`) and the
  cipher's own test cases are where that is looked at.
- **How many times the cipher is called is not covered.** The contract of a
  seal says what the frame returned is; it does not say the cipher was
  called once. The Kani harness `b_one_seal_from_any_state` counts one call,
  for one seal.
- **Who else writes the counters and the keys.** Verus checks the functions
  it is given. That no other function of `src/crypto.rs` touches those four
  private fields is held by `tests/session_sources.rs`, which pins every
  line that names one of them. It reads the source text.
- **The constructor is not specified.** The statement about runs holds from
  any state, so it does not need it. That a new session starts both
  counters at zero and gives the two ends opposite keys is the Kani harness
  `d_each_end_seals_with_the_key_the_other_opens_with` and the unit tests.
- **One end.** Nothing here says that what one end seals the other opens,
  or that the two directions have different keys. Same harness, the
  vectors, and the unit tests.
- **`sign_and_encrypt` and `decrypt_and_verify` are not read by Verus.**
  They use functions of the standard library this release has no
  specification for (`u32::to_be_bytes`, `u32::from_be_bytes`,
  `copy_from_slice`, `split_at`, a range of a `Vec`), and the first two
  cannot be given one. They reach the counters only through `encrypt` and
  `decrypt`: no line of theirs names a counter or a key (the source test).
  The Kani harness `c_open_and_verify_*` covers `decrypt_and_verify` for
  frames of up to 40 bytes.
  *Note of 2026-11-14.* Two things in this paragraph no longer hold. The
  list was wrong: this release does state `copy_from_slice`, `split_at`
  and a range of a `Vec`; what it lacks is the two conversions and
  `to_vec`. And the two functions are now read by Verus, on the branch
  `proofs/verus-framing-2026-11-14`: see
  `VERUS-FRAMING-RESULTS-2026-11-14.md`.
- **The library target.** The binary compiles the same source files a
  second time; Verus was run on the library.
- **The relay's record layer** (`src/relay.rs`) is not covered.
- **A contract says what it says.** The proofs are about the text in
  `src/session_spec.rs` and in the three attributes. Read them.
- One machine, one version of the tool.

## Seen while reading for the specifications

Not found by Verus, which did not read this function. Seen by reading, and
put right later the same day, on the branch
`fix/session-framing-length-2026-11-13`: the comparison moved into a small
function, `framed_data_len`, which Verus checks for every payload length
and every value of the field, for a `usize` of 32 bits as of 64 (its line
on that branch: `9 verified, 0 errors`). With the comparison put back as it
was first written, Verus stops on the sum: "possible arithmetic
underflow/overflow". Three other planted mistakes (an exact fit refused, no
check of room for the field, one byte too many let through) are each
refused. The rest of `decrypt_and_verify` is still not read by Verus. What
was seen:

- `decrypt_and_verify` computes `4 + data_len`, where `data_len` is a
  32-bit length read from an authenticated frame. On a 64-bit target the
  sum cannot overflow. On a 32-bit target it can, for the four largest
  values of the length, and the function then panics. Only the peer that holds
  the session key can send such a frame. The gateway is built for 64-bit
  targets. Writing the comparison as `payload.len() - 4 < data_len` removes
  the case.

## Later the same day

Commit c71eedf adds the relay's record position
(`VERUS-RELAY-RESULTS-2026-11-13.md`). What Verus is told without checking
moved with it from `src/session_spec.rs` to `src/assumed_spec.rs`, word for
word, so that the two sets of proofs share it. The tool's line on that
commit is `24 verified, 0 errors`: the 8 above, unchanged, and 16 for the
relay.

## What Verus could take next

- The two framing functions, once their length arithmetic is written in a
  form Verus reads. That is a change to the code, to decide. (Done on
  2026-11-14, on a branch: `VERUS-FRAMING-RESULTS-2026-11-14.md`.)
- The relay's record layer and its ratchet counters (`src/relay.rs`).
- The replay guard (`src/replay.rs`), which has a Lean model and property
  tests: Verus would check the Rust itself.
