# Verus on the session's signed frames: results of 2026-11-14

**What this document is.** A record of what was run in the night of 13 to
14 November 2026 with Verus on the two functions of the gateway session
that sign and frame a message (`PqSession::sign_and_encrypt`,
`PqSession::decrypt_and_verify`, in `src/crypto.rs`): what changed in them,
what the tool checked, what it was told without checking, and what it does
not cover. It follows `VERUS-SESSION-RESULTS-2026-11-13.md`, which has the
set-up and the command, and which listed these two functions as not read.

**In one sentence.** Every request and every response of a gateway session
goes through these two functions, and Verus now checks them as they are
compiled, for every input: a frame leaves only as the nonce of the sending
position, then the cipher's answer for the length of the data, the data and
a signature the signing layer made for that data; data is handed back only
from a frame at the expected position, which the cipher opened to exactly a
length, that data and a signature, and whose signature the Falcon check
accepted for that data under the peer's key; nothing is checked about the
cipher, about Falcon, or about the code that calls the two functions.

## Why

The session record of 2026-11-13 checks the two functions underneath
(`encrypt`, `decrypt`): nonces and order. Its limits say that the two
functions on top "are not read by Verus". But the gateway calls only those
two: once each, in its session loop (`src/proxy.rs`). So the statement about
runs (no nonce twice) reached real traffic through a test that reads the
source, and the layout of a signed frame, and the order in which a received
frame is checked, were held by tests and by one bounded model check (frames
of up to 40 bytes, with stand-ins).

## What changed in the session code

Commit 5c5037f. No wire change: every published vector passes as it is.

- **The length field is written and read byte by byte**, in two small
  functions (`length_field`, `length_from_field`), and no longer with
  `u32::to_be_bytes` and `u32::from_be_bytes`, which Verus cannot be given a
  specification for. A unit test compares each with the function it
  replaces, at the edges of every byte and for every single bit. Another
  opens a signed frame with the plain `decrypt` and reads the layout with
  `u32::to_be_bytes`, so that the layout is held by something other than the
  function that reads it back.
- **One new refusal.** Data longer than the four-byte length field can say
  (more than 4,294,967,295 bytes) is refused before anything is signed.
  Until now its length was cut to its low 32 bits without a word, and the
  frame would have left with a length that was not the data's. The gateway
  cannot reach that size: a request is refused above 1 MiB, and a key
  response carries one key whose size is held to a setting. A unit test
  makes the call with such data (on 64-bit targets).
- **The two capacity hints saturate.** They were sums of lengths
  (`4 + data.len() + sig.len()`), which Verus cannot show to stay in range.
  A hint changes how memory is asked for, not what is written.
- `decrypt_and_verify` names the copy of the data it returns before
  returning it, where it returned the expression.
- The contracts of `encrypt` and `decrypt` each gain two lines: the role and
  the peer's key are untouched.
- Four proof steps inside three bodies, behind the flag only Verus sets. A
  normal build has none of them.

## What Verus checked

On 5c5037f. The tool's line: `verification results:: 34 verified, 0
errors`: the 25 of the earlier records and 9 here, which are the seven
functions and proofs new in the table below and two steps on bits that the
tool counts apart. Once the dependencies are built the run takes about 3 s,
of which 0.4 s in the solver.

| Function | Checked for | What is checked |
|---|---|---|
| `length_field` | every length | The four bytes are `be32_of(len)`: the length, most significant byte first |
| `length_from_field` | every four bytes | They are the field of the length that comes back |
| `four_bytes_are_one_length`, `be32_of_is_injective` (proofs) | every four bytes; every two lengths | Reading four bytes as a length and writing it again gives the same four bytes; two lengths with the same field are the same length |
| `a_signed_payload_reads_one_way` (a proof) | every two pairs of data and signature, the data fitting the field | If the two payloads (length, data, signature, end to end) are the same bytes, the data are the same and the signatures are the same. The layout cannot be read two ways |
| `PqSession::sign_and_encrypt` | every state, data and signing key, whatever the signing layer and the cipher answer | The receiving side, both record keys, the role and the peer's key are untouched. A frame comes back only for data that fits the length field, only below the last counter value, and it is: the nonce of the sending counter, then the cipher's answer, under the sending key and that nonce, for the length, the data and a signature the signing layer made for this data with this key, as a key response at the server end and as a request at the client end. The counter is then one more. On an error it has not moved |
| `PqSession::decrypt_and_verify` | every state and every frame, whatever the cipher and the signature check answer | The sending side, both record keys, the role and the peer's key are untouched. Data comes back only from a frame of at least twelve bytes whose first twelve are the nonce of the receiving counter, whose rest the cipher opened, under the receiving key and that nonce, to exactly the length of that data, that data and a signature, and for which the Falcon check answered yes on that data and that signature under the peer's key. The counter is then one more. A frame that is refused has moved nothing, or it is a frame at the expected position that the cipher opened: the counter is then one more |
| `PqSession::encrypt`, `PqSession::decrypt` | as on 2026-11-13 | As on 2026-11-13, and: the role and the peer's key are untouched |
| `any_run` (`src/session_spec.rs`) | every list of calls of the four functions, of any length, in any order | See below |

**Any run (`any_run`).** It was about the two functions underneath. It now
takes the four: any number of calls, in any order, to seal, to open, to
sign and seal, to open and verify, with any data, frames and nonces, from
any state, the cipher, the signing layer and the signature check answering
what they like. Then, as before, the n-th frame this end produced carries
the nonce of position (start + n), so no two carry the same nonce; and the
n-th frame the cipher opened for it carried the nonce of position (start +
n), so no nonce was accepted twice and none out of order. A signed frame
that the cipher opened and that was then refused (a length that does not
fit, a signature the check did not accept) counts among the opened ones:
its position is used up.

## From the checked functions to the gateway

Verus does not read `src/proxy.rs`. What ties the two:

- **The gateway's session loop calls each function once**, and nothing else
  of a session: it hands `decrypt_and_verify` the bytes of a frame as they
  arrived, ends the session on any error, and writes what
  `sign_and_encrypt` returns. That is by reading.
- **`tests/session_sources.rs`**, extended. It already pinned every line
  that names a session's two counters and two record keys. It now pins the
  same for the role and for the peer's key: each is given once, where a
  session is made, and read after that; and no other file of `src/` names
  the peer's key, which is a public field. Two planted source changes
  (another file writing the peer's key; the role written after the session
  is made) each fail it.

## What Verus was told and did not check

All of it is in `src/assumed_spec.rs`.

- **The cipher**, as before: it may answer anything, and its answer is
  named.
- **The signing layer** (`signing::sign`): it may succeed or fail, with any
  bytes. Its answer is named, so that the contract can say that what is
  sealed is that answer for this data. Nothing says the bytes are a valid
  signature.
- **The Falcon check** (`PqKeyExchange::verify_falcon`): it may answer
  anything. When it answers yes, that is named, so that the contract can
  say data comes back only after a yes for exactly those bytes. Nothing
  says a yes means the peer signed: that is what Falcon and the library
  are for.
- **A copy of a slice as a vector** (`to_vec`) has the same bytes. Verus's
  library leaves this function out.
- **The standard library**, through the specifications Verus's own library
  gives for the rest: `split_at` and `copy_from_slice` on a slice, a range
  of a `Vec`, `extend_from_slice`, `with_capacity`, `saturating_add`, the
  conversion of a `usize` to a `u32`, the `?` operator.
- **`anyhow`'s two functions** that make an error, as before.
- **Verus, Z3 and the Rust compiler**, and that the attribute which carries
  a contract does not change the body it is put on.

## The specifications catch planted changes

One change at a time, Verus run, the file put back; 31 changes. Each time
the tool reported errors and verified fewer than 34. With the files put back
(same SHA-256 as before): `34 verified, 0 errors`.

Sixteen in the code (`src/crypto.rs`):

| Change planted | Where Verus stops |
|---|---|
| The length field holds the length of the signature | `sign_and_encrypt` |
| The data is put after the signature | `sign_and_encrypt` |
| Data too long for the field is cut, not refused | `sign_and_encrypt`: its contract |
| Each end signs as the other end's kind of message | `sign_and_encrypt`: its contract |
| The signature is made over the length field, not the data | `sign_and_encrypt`: its contract |
| The frame leaves without its nonce in front | `sign_and_encrypt` |
| The length field is written least significant byte first | `length_field`: its contract |
| The length field is read with two bytes swapped | `length_from_field`: its contract |
| The answer of the signature check is not looked at | `decrypt_and_verify` |
| The data is taken one byte early | `decrypt_and_verify` |
| The nonce is not read from the frame: any first twelve bytes pass | `decrypt_and_verify` |
| The signature is checked under another key than the peer's | `decrypt_and_verify` |
| The check is given the signature as the data and the data as the signature | `decrypt_and_verify` |
| What comes back is the data and the signature together | `decrypt_and_verify` |
| The length field is believed without being held to the payload | `decrypt_and_verify`: the split could fall outside the payload |
| A frame shorter than a nonce is not refused | `decrypt_and_verify`: its contract |

Ten in what is stated:

| Change planted | Where Verus stops |
|---|---|
| The rule stated for the signing layer says nothing | `sign_and_encrypt` |
| The rule stated for the signature check says nothing | `decrypt_and_verify` |
| The rule stated for copying a slice no longer says the bytes are the same | `decrypt_and_verify` |
| The contract of a seal no longer says the role and the peer's key stay | `sign_and_encrypt` |
| The contract of an open no longer says the peer's key stays | `decrypt_and_verify` |
| The signed payload is specified without its length field | `sign_and_encrypt`, `decrypt_and_verify`, `a_signed_payload_reads_one_way` |
| The two kinds of signature are specified the other way round | `sign_and_encrypt` |
| The contract of `sign_and_encrypt` no longer says the counter moves | `any_run` |
| The contract of `decrypt_and_verify` says nothing of a refused frame | `any_run` |
| The length field is specified least significant byte first | `length_field`, `four_bytes_are_one_length` |

Five are the claim "false", written where everything assumed and
everything asked for is in force: at the end of each of the two functions,
where the length field is read, and in the run after a signed frame was
sealed and after one was opened. Each was refused. So the contracts do not
hold by way of a contradiction in what is assumed.

## The other checks on the same commit

All were run on the tree of 5c5037f with the documents of the commit that
carries this record on top; those add text and nothing that compiles.

- `cargo test`: 907 passed, 0 failed, 2 ignored (901 before; three unit
  tests, in the library and in the binary). `cargo clippy --all-targets --
  -D warnings` passes with the feature and without. `cargo fmt --check`
  passes.
- The five Kani harnesses on the gateway session code, rerun on this
  commit, which changes a function one of them reads
  (`decrypt_and_verify`): all five SUCCESSFUL (0.2 s, 18 s, 13 s, 16 s and
  30 s of verification). Their planted bugs were not planted again.
- Not done: a run on the boards. They run a build of ed544a6, which has
  none of this.

## A correction to the session record

The record of 2026-11-13 says this release of Verus has no specification
for `copy_from_slice`, for `split_at` and for a range of a `Vec`. That was
wrong: its library states all three, and the two functions use them as they
were. What it lacks, for these two functions, is the two conversions
between a length and four bytes, and `to_vec`. The session record carries a
note.

## Seen while reading

Not changed here, and not read by Verus: `write_frame` in `src/proxy.rs`
writes the length of a frame on the wire the way `sign_and_encrypt` wrote
its own, cut to four bytes. It is not reachable either, for the same
reason.

## Limits

- **The layout and the order of the checks, not cryptography.** Nothing
  here says a frame is confidential, or that an accepted signature was made
  by the peer.
- **The signature covers the data only**: no session, no direction, no
  position. That is limit L6 of the threat model, unchanged, and the
  contract says the same thing in its own words: the signing layer is asked
  to sign the data.
- **A signed frame that is refused after the cipher opened it has used up
  its position.** The gateway ends the session on that error. A caller that
  went on would see the next frame refused or accepted at the next
  position, never the same position twice.
- **The peer's key is a public field.** Inside this crate nothing writes it
  after the session is made (the source test). A program that uses the
  library could. The contract speaks of the key the session holds at the
  call.
- **How a session is made is not read by Verus**: which key goes to which
  direction, the check of the peer key's length. The Kani harness on the
  role mapping and the unit tests look at those.
- **The callers are not read** (see above).
- **The library target**, as in the session record.
- **A contract says what it says.** The proofs are about the text of the
  contracts and of `src/session_spec.rs`. Read them.
- One machine, one version of the tool.
