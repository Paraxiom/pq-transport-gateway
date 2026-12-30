# Verus on the hello replay guard: results of 2026-11-13

**What this document is.** A record of what was run on 2026-11-13, at
night, with Verus on the hello replay guard (`src/replay.rs`): what the tool
checked, what it was told without checking, and what it does not cover. It
follows `VERUS-SESSION-RESULTS-2026-11-13.md`, which has the set-up and the
command, and `VERUS-RELAY-RESULTS-2026-11-13.md`.

**In one sentence.** Verus checks the guard's own Rust, for every state of
the guard, every identifier and every clock reading, against the step of the
model that `lean/PQTGProofs/ReplayGuard.lean` reasons about: a call drops
from the front what has left the window, then answers a replay, a refusal or
a first sight exactly as the model's step does, and the guard's map and
queue always say the same thing; the clock is left out, and so is the code
that calls the guard.

## Why

The Lean file proves, for a model, that a hello is admitted at most once
when the window is long enough. Its own header says what it leaves open:
"What is not proved: that the Rust code implements this model. The link is
by testing". The test is `tests/replay_model.rs`, which runs the guard and
the gateway's admission function against a transcription of the model on
random runs.

This record is about that link, for the guard. The model's guard is a list
and three lines. The Rust guard is a hash map and a queue kept side by side,
with a loop that sweeps. Verus reads the Rust and checks that it does what
the three lines say, on every input, not on the runs a test happened to
draw.

## What changed in the guard

No line that runs. With the lines for Verus taken out and comments aside,
`src/replay.rs` differs from the file before by one `impl` block split in
two (the two functions that compute the window's length are in a block
Verus does not read; see the limits).

What was added is for Verus only, and a normal build compiles none of it:

- a contract on each of the five functions of the checked block (`new`,
  `check_and_insert`, `sweep`, `len`, `is_empty`);
- an invariant on the sweep's loop;
- five statements inside three bodies (`new`, `check_and_insert`, `sweep`),
  marked `verus_only`, which are steps of the proof: they call on the two
  assumptions, name the guard as it stood before a change, and call a
  proof;
- in `src/lib.rs`, two compiler features switched on only while Verus runs:
  one lets an invariant be written on a loop, the other lets
  `src/assumed_spec.rs` state what the standard queue's `front` answers.

Commit 3b65c53. The same constructs, in a file of their own, compile and
run without Verus on Rust 1.78.0, 1.85.0, 1.88.0 and 1.99.1.

## What Verus checked

On 3b65c53. The tool's line: `verification results:: 42 verified, 0
errors`: the 25 of the two earlier records and 17 here, which are the fifteen functions of the table below and two loops (the
tool counts a loop apart from the function it is in). Once the dependencies
are built the run takes about 3 s, of which 0.3 s in the solver.

The specification is in `src/replay_spec.rs`. Its model is the Lean one,
written again: `swept` is the Lean `sweep` (entries leave from the front for
as long as the front one is no longer inside the window), and `step` is the
Lean `step` once the timestamp check has passed.

| Function | Checked for | What is checked |
|---|---|---|
| `ReplayGuard::new` | every window and cap | A new guard remembers nothing, has the window and the cap it was given, and its map and queue agree |
| `ReplayGuard::sweep` (and its loop) | every guard whose map and queue agree, every reading | What is left is the model's sweep of what was there, in the same order; the map and the queue still agree; the loop ends |
| `ReplayGuard::check_and_insert` | every such guard, every identifier, every reading | The verdict is the verdict of the model's step, and what the guard remembers afterwards is what the model's step leaves: after the sweep, `Replay` if the identifier is among what is left, and nothing changes; else `Full` if what is left has reached the cap, and nothing changes; else `Fresh`, and the identifier is remembered at the back with this reading. The map and the queue still agree; the window and the cap have not changed |
| `ReplayGuard::len`, `ReplayGuard::is_empty` | every such guard | The number of entries, and whether there is none |
| `forgot_the_oldest`, `remembered` (proofs) | every guard | The two changes a guard goes through (the oldest entry leaves; a new identifier comes in at the back) keep the map and the queue in agreement |
| `what_is_inside_the_window_stays` (a proof) | every list of entries and every reading | The model's sweep takes away nothing that is still inside the window at that reading |
| `a_second_sight_inside_the_window_is_a_replay` (a proof) | every list of entries, cap, identifier and reading | If the identifier is held and its first sight is still inside the window at the reading presented, the model's step answers `Replay`, whatever the cap and whatever else is held |
| `any_presentations` (`src/replay_spec.rs`) | every list of identifiers and readings, of any length, presented to a new guard | See below |
| `swept`, `run` | | That the two definitions end (they call themselves on a shorter list) |
| `Verdict::clone` | | Generated by `derive`; listed by the tool because the type is marked |
| The two assumptions written as proofs | | Listed by the tool; nothing is checked in them (see below) |

**Any run (`any_presentations`).** A new guard, with any window and any cap.
Any number of presentations, each any identifier with any clock reading, the
readings in any order. Then the verdicts the guard gives are the verdicts of
the model over the same run, one for one. This also shows that the five
contracts fit together: a guard out of `new` meets what the other functions
ask for, and still does after any number of calls.

"The map and the queue agree" is one statement, `wf`, in
`src/replay_spec.rs`: every entry of the queue is in the map with its
reading, no identifier is in the queue twice, the map holds nothing the
queue does not, and the two have the same number of entries.

## From the checked functions to their callers

Verus does not read the code that calls the guard (`proxy::admit_hello_v3`
in the gateway, `admit_client` in the relay). Every checked function that
takes a guard asks that its map and its queue agree. Callers cannot break
that, and none of the three reasons is Verus:

- **The language.** The guard's four fields are private to `src/replay.rs`,
  and nothing is derived for the type, so a guard cannot be copied. A guard
  is changed through `&mut self`, so two calls cannot overlap.
- **`tests/replay_sources.rs`.** It pins, in `src/replay.rs` outside its
  unit tests: the functions there are and which block each is in; that each
  function of the checked block carries a contract and the loop its
  invariant; every line that names the map or the queue; the one place a
  guard is written out, in `new`; that the window and the cap are never
  written again. A line that touches the map or the queue from the block
  Verus does not read, or a second place that makes a guard, fails that
  test. `for_skew`, in that block, has one line and goes through `new`.
- **`tests/verus_only_sources.rs`.** It reads every file under `src/` and
  holds the uses of the flag `verus_only` to a short list: an attribute
  that carries a contract or marks an item, the two compiler features, and
  `#[cfg(verus_only)]` in front of a module, an import or a proof step. So
  that flag hides no line of a normal build from Verus, and shows Verus no
  line that changes what a function does. This holds for the session code
  and the relay's position as well. It is about that one flag: the test
  does not look at the other conditions a build can have.

## What Verus was told and did not check

All of it is in `src/assumed_spec.rs`, with the reason for each.

- **The clock.** A clock reading (`Instant`) and a length of time
  (`Duration`) are opaque. Two things are assumed: the clock's subtraction
  (`Instant::duration_since`) answers the same for the same two readings,
  and comparing two lengths of time answers the same for the same two
  lengths. Nothing else: not that time moves forward, not that a later
  reading gives a longer time, not what a second is. The guard's test, "the
  time from the first sight to this reading is shorter than the window", is
  given a name (`inside`) and no property.
- **The identifier as a key of the map.** Two 32-byte identifiers are the
  same key exactly when their bytes are the same, and one identifier always
  hashes to the same value. Verus's library states this for the number
  types and asks for an assumption for any other key.
- **The queue's `front`**: the first element, or nothing when the queue is
  empty. Verus's library states the queue's other functions and leaves this
  one out.
- **The standard library**, through the specifications Verus's own library
  gives for the rest of what these functions call: on the hash map, `new`,
  `contains_key`, `len`, `insert`, `remove`, `is_empty`, and that the
  standard hasher is a proper one; on the queue, `new`, `push_back`,
  `pop_front`; what the run calls on a `Vec`.
- **Verus, Z3 and the Rust compiler**, and that the attribute which carries
  a contract does not change the body it is put on.

## The specifications catch planted changes

One change at a time, Verus run, the file put back; 33 changes. Each time
the tool reported errors and verified fewer than 42. With the files put back
(same SHA-256 as before): `42 verified, 0 errors`.

Sixteen in the code (`src/replay.rs`):

| Change planted | Where Verus stops |
|---|---|
| The age test lets through an entry whose age equals the window (`<=` for `<`) | `sweep`: what the loop must leave |
| A swept entry leaves the queue and stays in the map | `sweep`: the proof that the map and the queue still agree no longer applies |
| A swept entry leaves the map and stays in the queue | `sweep`: the same |
| The sweep stops after one entry | `sweep`: what the loop must leave |
| The sweep drops everything, inside the window or not | `sweep`: the loop's invariant |
| No sweep before the identifier is looked up | `check_and_insert`: its contract |
| The cap is looked at before the identifier | `check_and_insert`: its contract |
| The cap lets one entry too many in (`>` for `>=`) | `check_and_insert`: its contract |
| A first sight goes into the map and not into the queue | `check_and_insert`: the proof that the map and the queue still agree no longer applies |
| A first sight goes into the queue and not into the map | `check_and_insert`: the same |
| A first sight is put at the front of the queue | `check_and_insert`: its contract |
| A first sight is answered `Fresh` and not remembered | `check_and_insert`: its contract |
| An identifier that is held is answered `Fresh` | `check_and_insert`: its contract |
| A new guard takes a cap of zero whatever is asked | `new`: its contract |
| `len` answers half the count | `len`: its contract |
| `is_empty` answers the opposite | `is_empty`: its contract |

Thirteen in what is stated, which show that the results rest on what the
statements say:

| Change planted | Where Verus stops |
|---|---|
| The rule stated for the queue's `front` no longer says which element it gives | `sweep` |
| The rule stated for the clock's subtraction says nothing | `sweep` |
| The assumption on comparing two lengths of time is not called on | `new` |
| The assumption on the identifier as a key is not called on | `new` |
| `wf` no longer says that no identifier is in the queue twice | `forgot_the_oldest`, `remembered` |
| `wf` no longer says that the map and the queue have the same count | `check_and_insert`, `len`, `is_empty` |
| `wf` no longer says that the map holds nothing the queue does not | `forgot_the_oldest`, `remembered`, `check_and_insert` |
| The model's cap is one entry looser (`<` for `<=`) | `check_and_insert` |
| The model's sweep drops what is inside the window | `sweep`, `what_is_inside_the_window_stays` |
| The model remembers a first sight at the front | `check_and_insert` |
| The contract of `check_and_insert` no longer says what is remembered afterwards | `any_presentations` |
| The contract of `check_and_insert` no longer says which verdict comes back | `any_presentations` |
| The contract of `sweep` no longer says what is left | `check_and_insert` |

Four more are the claim "false", written where everything assumed and
everything asked for is in force: at the end of a first sight in
`check_and_insert`, inside the sweep's loop, in `new` right after the two
assumptions are called on, and at the end of the run. Each was refused. So
the contracts do not hold by way of a contradiction in what is assumed or
asked for.

The two source tests were tried the same way, on `src/replay.rs`: a second
write to the queue from the block Verus does not read, a guard written out
a second time, a contract taken off a checked function (each fails
`tests/replay_sources.rs`), and a line behind `#[cfg(not(verus_only))]`
(fails `tests/verus_only_sources.rs`).

## What this does and does not add to the Lean result

The Lean theorem is about the model: a list of entries, clock ticks as
whole numbers, and assumptions on how the clocks are read. With this record
the chain reads:

- **Checked by Verus:** the Rust guard's step is the step written in
  `src/replay_spec.rs`, for every input.
- **By reading, side by side:** that the step in `src/replay_spec.rs` is the
  step in the Lean file. Each is a few lines: a sweep from the front while
  the front entry has left the window, then the three cases.
- **Still by testing (`tests/replay_model.rs`):** the timestamp check that
  comes before the guard and the order in which the gateway reads its
  clocks, which are in `proxy::admit_hello_v3` and not in the guard; and
  that Rust's clock subtraction and comparison behave as the model's
  arithmetic on ticks (the subtraction stops at zero).
- **Assumed, in Lean and here alike:** how the clocks behave in a real run.

So "admitted at most once" is still a statement proved for a model, under
its clock assumptions. What has changed is that the guard's part of the
link from model to code is checked on the code, and no longer only tested.

## The other checks on the same commit

All were run on the tree of 3b65c53 with the documents of the commit that
carries this record on top; those add text, and a comment in each of two
files (`tests/replay_model.rs`, the Lean file), and nothing else that
compiles.

- `cargo test`: 905 passed, 0 failed, 2 ignored (901 before; the two tests
  of `tests/replay_sources.rs` and the two of
  `tests/verus_only_sources.rs`). `cargo clippy --all-targets -- -D
  warnings` passes with the feature and without. `cargo fmt --check`
  passes.
- `sh lean/check.sh` passes: 199 theorems, none resting on more than Lean's
  own three axioms. The guard's Lean file changed by a comment.
- The five Kani harnesses were not rerun: they are about the session code,
  which this commit does not touch.
- Not done: a run on the boards. Nothing that runs changed in the guard.

## Limits

- **A guard, not a handshake.** Nothing here says a hello is authentic: the
  guard is handed identifiers of hellos whose signature the caller has
  already checked.
- **The length of the window is not Verus's.** `window_for_skew` and
  `for_skew` are outside the checked block, because a length of time is
  opaque to Verus. Their arithmetic is held by unit tests, and that the
  length is enough is the Lean result.
- **The callers are not read.** The timestamp check, the reading of the two
  clocks, the lock around the guard, and what is done with a verdict are in
  the gateway and the relay.
- **The sweep stops at the first entry still inside the window**, as the
  model's does. If readings arrive out of order, an older entry behind it
  stays until that one leaves. That errs on the side of remembering longer;
  the cap bounds the memory either way.
- **Nothing about time.** Whether an entry is "inside the window" is the
  guard's own comparison of two clock readings, taken as given.
- **A restart empties the guard**, as before.
- **The library target**, as in the session record.
- **A contract says what it says.** The proofs are about the text of the
  five contracts and of `src/replay_spec.rs`. Read them.
- One machine, one version of the tool.

## What Verus could take next

Of the three candidates the relay record listed, the length check of the
session's framing was taken the same evening, the relay's record parsing
was looked at and left to tests (branch
`test/relay-body-layout-2026-11-13`, whose plan entry says why), and this
is the third. A further step would be on the callers: the gateway's
admission function, which holds the timestamp check and reads the clocks.
It uses much that Verus does not read (the signature check, the system
clock), so it would first have to be cut the way the relay's record
position was.
