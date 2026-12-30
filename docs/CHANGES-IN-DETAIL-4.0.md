# The changes of 4.0.0, in detail

The development entries behind the 4.0.0 section of `CHANGELOG.md`, newest
first. Each describes the code as it stood on its date, so a later entry can
supersede an earlier one. Branch names and commit numbers are those of
Paraxiom's development repository. The entries already published with 3.1.0
are in `CHANGELOG.md` and are not repeated here.


### The switch of suite inside an open tunnel joins trunk (2026-12-19)

- The branch `feat/tunnel-switch-2026-12-08` (the
  four entries of 2026-12-10 below) is joined with trunk as it stood at
  d127162 (the entries of 2026-12-13 and 2026-12-14 below). Two files were
  joined by hand, `src/relay.rs` and this one; the others joined by
  themselves.
- **Where the two met.** Trunk counts each hello that opens a session
  against its client's allowance of handshakes a minute, as one step with
  first sight in the replay guard (`Gateway::admit_counted`). The branch
  reads the hello that opens a tunnel against two targets, the second for
  a client that answers switches. Joined, each reading counts. A hello
  refused for its target is refused before the count and before the guard,
  so a hello is counted once, and the allowance is one for a client over
  both targets.
- **The hello of a switch, inside an open tunnel, is not counted** against
  that allowance, and is remembered in the listener's replay guard as on
  the branch. The gateway asks for it and takes one hello for each ask; a
  hello nobody asked for is refused before the guard. So a client cannot
  add to these, and an order of the root that moves every tunnel of one
  client at once is not held back by a bound made against abuse. What this
  changes in what trunk said of the guard: beside the hellos counted, it
  holds one entry for each ask the gateway made of an open tunnel and its
  device answered, for the length of its window. The notes in
  `src/relay.rs`, `src/handshake4.rs` and `docs/KEY-SCHEDULE.md` §16 say
  so.
- `Gateway::admit`, which counts nothing, is now called by the program for
  that one hello; its note said the program never called it, and the mark
  that let it go unused is gone.
- `handle_inbound` takes eight arguments since trunk's limiter and the
  branch's hub of switches met in it. The lint that counts arguments is set
  aside for that function, as it is in five other places of the code.
- **Tests added at the seam** (`tests/tunnel_switch.rs`, over real
  sockets): `a_client_that_answers_switches_is_held_to_its_allowance_of_handshakes`,
  `the_allowance_of_handshakes_is_one_over_the_two_targets_of_a_tunnel`,
  `a_switch_inside_an_open_tunnel_is_not_counted_against_the_allowance`.
- **Sentences brought up to date.** The four entries below, `SPECS.md`
  §4.4 and §4.5 and `docs/THREAT-MODEL.md` L5c said "not in trunk" or "on
  the branch"; they now name this merge.
- **One test of trunk fails on the computer this merge was made on, before
  the merge and after it:**
  `tests/connection_limit.rs::one_source_address_cannot_take_every_place`
  binds the address 127.0.0.2, which macOS does not give its loopback
  interface unless it is added. Not changed here.
- **Checked on the result**, on one computer (macOS): 1,637 tests pass, 1
  fails (the one named above, as on trunk before the merge), 10 left aside
  as before. Trunk at d127162 alone: 1,541 pass, 1 fails, 10 left aside;
  the branch adds 93 and this merge 3. Four mistakes planted at the seam,
  one at a time, each caught: a tunnel under one target not counted, under
  the other, an allowance for each target, the hello of a switch counted.
  Format and lints clean. Verus after a clean: 51 verified, no error; it
  covers nothing of the switch, and `ReplayGuard::check_and_insert_if`
  stays outside its proof. The four timing tests alone, six runs: five
  clean, and in one `commit_positions_take_the_same_time_under_every_policy`
  saw four records where it expects five in each direction, two messages
  of the application having merged into one record, which its own note
  gives as what a thread that wakes more than 40 ms late does. They
  measure a tunnel that takes no switch. No symbolic model, no Lean
  statement and no Verus contract covers the switch or this join. Nothing
  was run on a board.

### `paraxiom-pqc` 0.3.5 (2026-12-14)

From 0.3.2. Two crates change in `Cargo.lock`: `paraxiom-pqc` and
`paraxiom-ml-dsa` (0.1.0-rc.7 to rc.9). What PQTG gets from them: ML-DSA's
sampling of the secret vectors no longer branches on a key's bytes (a timing
difference measured on signing with a key used again), and a failure of the
operating system's random source during a hedged signature is an error of the
call instead of a panic. Keys and signatures are the same bytes as before.
The Falcon signing module, where a signing fault becomes
`PqcError::Sign("FaultDetected")`, is the same byte for byte (read again,
`signing.rs`). Nothing changes on the wire or in the settings.

### The replay guard remembers counted hellos only, carried to trunk (2026-12-13)

On the branch `fix/replay-guard-on-trunk-2026-12-13`, from trunk. The two
fixes of the published line (11d1241, 2ef1af0), carried by their meaning:
trunk's code differs too much for the patches to apply.

- **The gateway, wire 3.2.** A hello was put in the replay guard as soon as
  its signature and timestamp were good, and only then checked for its SAE
  ID and counted against the client's handshake allowance. A client refused
  by either was remembered all the same: one authorized client could fill
  the guard, and a full guard refuses every client. The SAE check now comes
  before the guard, and first sight and the count are one step under the
  guard's lock, so a hello is remembered only if it is counted.
  `tests/gateway_session.rs`:
  `a_client_over_its_handshake_limit_does_not_fill_the_replay_guard` (run
  before this change, skipped, and failing: "hello replay cache full at 4
  entries") and `hellos_refused_for_their_sae_do_not_fill_the_replay_guard`.
- **The gateway, wire 4.0 (trunk only), had the same flaw.** Its hello was
  remembered by `handshake4::Gateway::admit` and counted against the
  client's allowance afterwards. `Gateway::admit_counted` now takes the
  count, and asks it under the guard's lock, after every other check: a
  hello over the allowance is refused and not remembered. The SAE ID was
  already checked before the guard there. `Gateway::admit` keeps its
  signature and counts nothing. `tests/gateway_v4.rs`:
  `a_client_over_its_allowance_of_handshakes_does_not_fill_the_replay_guard`,
  which fails on trunk before this change.
- **The relay server had no limit on handshakes per client.** It put every
  signed, fresh hello in its replay guard: one allow-listed client, or
  anyone where `relay.allow_any_client` is on, could fill the guard (65,536
  hellos, 242 s), and a full guard refuses every new tunnel. The server now
  counts handshakes per client and minute, `client_handshakes_per_minute`
  under `[relay]`, default 600, 0 refused at load: by fingerprint where
  clients are listed, by source address where any client is accepted, and
  under wire 4.0 (trunk only) by client of the clients' file, over all its
  keys. First sight and the count are one step, as in the gateway, so a
  hello over the allowance is refused and not remembered. The number 600 is
  a bound on abuse chosen in the review of the published line, not a
  measured value. `server_handshake` keeps its signature and puts no limit;
  `server_handshake_limited` counts, and the server itself counts in both
  of its handshakes. `tests/relay_replay_guard.rs` is the published file:
  trunk's earlier form of it drove `server_handshake`, which still has no
  limit, and failed ("relay hello replay cache full at 4 entries").
  `tests/tunnel_v4.rs`:
  `a_client_gets_its_allowance_of_tunnels_a_minute_and_another_still_gets_in`.
- **`ReplayGuard::check_and_insert_if` is outside the Verus proof.** The
  guard's checked functions (`new`, `check_and_insert`, `sweep`, `len`,
  `is_empty`) and their proof are unchanged. The new function sits in a
  block of its own that Verus does not read: it calls `sweep`, `len` and
  `check_and_insert`, reads the map once to find a replay before the
  caller's condition is asked, and changes a guard only through
  `check_and_insert`. Nothing about it was checked by Verus, which was not
  run for this change. `tests/replay_sources.rs` now lists that third block
  and its one line that reads the map.

### The switch of suite inside an open tunnel, fourth step: the tunnel renews its keys with its suite's own key exchange (2026-12-10)

On the branch `feat/tunnel-switch-2026-12-08`, on top of the third step
(8102a3d): commit 0e827a9. Joined with trunk by the merge of 2026-12-19 (the entry on it, above).

- **What changes.** A tunnel that takes switches of suite (its client set
  `relay.answer_switch`) makes the key exchange of its own key changes,
  the offers and the COMMITs of `docs/KEY-SCHEDULE.md` §6, with the key
  encapsulation of the suite it is on: ML-KEM-1024 under std-5, hash-5 and
  hash-5f, ML-KEM-768 under std-3, compact and hash-1. Before, every
  tunnel used ML-KEM-768 there, whatever its suite.
- **At a switch** each direction changes at the record at which it takes
  the secret of the switch, at both ends, and that direction alone. An
  offer is of the key encapsulation of the direction that carries it, at
  the record that carries it; a COMMIT uses the oldest valid offer with
  the key encapsulation that offer was made with. The offer accounting did
  not change. So an offer made before a switch is still used, once, and
  the offers after it are of the suite moved to.
- **The sizes.** The records of such a tunnel have fields of the size of
  ML-KEM-1024 from the first record, under every suite: an offer slot is
  1,568 bytes (1,184 before) and a COMMIT's ciphertext field 1,568 (1,088
  before). A key or a ciphertext of ML-KEM-768 sits at the start of its
  field with zeros after it, which the receiver checks before anything
  else. A record's size does not show the key encapsulation, and a switch
  changes no size. The largest record is 68,705 bytes (67,937 before).
- **This changes the records of a tunnel that takes switches** as the
  first three steps of this branch made them. Those steps were in no
  release, and came into trunk together with this one. Every other session, `relay-7` and a tunnel
  under wire 4.0 that takes no switch, has the records and the key
  exchange it had: their vectors and their tests did not change.
- **The work that hides what a COMMIT carries** (the throwaway key
  generation, encapsulation and decapsulation) is of the key encapsulation
  the real work in its place would have. Such a tunnel holds a throwaway
  key pair of each size, so opening one costs one more key generation and
  one more encapsulation than before.
- **Not done, and not to be claimed.**
  - A tunnel that takes no switch renews with ML-KEM-768 under every
    suite, std-5 included, as before. So does every session of `relay-7`.
  - The first key change of a direction after a switch can still use an
    offer made before it.
  - A tunnel that takes switches is told from one that does not by the
    sizes of its records.
  - A switch across signature families; a session of key delivery; the
    page: as after the third step.
  - No symbolic model, no Lean statement and no Verus contract covers this
    exchange. No new vector: no label and no key derivation changed.
    Nothing was run on a board.
- **One test of trunk changed.**
  `seal_refuses_more_than_one_record_carries_and_spends_nothing` compared
  the largest record of a session with a constant that is now the largest
  of a tunnel that takes switches. It still holds the size it held,
  67,937 bytes, and says by how much the other is larger.
- **Tests.** `src/relay.rs`: the fields and the sizes under a suite of
  each key encapsulation, and those of a tunnel that takes no switch; the
  key changes of a tunnel under each, every ML-KEM operation counted by
  size; a switch there and back, with any number of key changes while one
  direction has moved and the other has not; the throwaway work in that
  state; what a wide field holds after ML-KEM-768 material.
  `tests/tunnel_switch.rs`, over real sockets: a tunnel that opens under
  std-5 carries from its first records and moves to std-3.
  `tests/reload_cli.rs`: the two programs say, each for its two
  directions, that the offers are ML-KEM-1024 from the step of the switch
  on.

### The switch of suite inside an open tunnel, third step: the order of the root asks (2026-12-10)

On the branch `feat/tunnel-switch-2026-12-08`, on top of the second step
(6497ce3): commit 8102a3d. Joined with trunk by the merge of 2026-12-19 (the entry on it, above).

- **The rule when a switch fails:** the tunnel keeps running on the old
  suite with an alarm until the order's second moment, then closes.
- **What changes.** The gateway program now asks of its own. From the
  first moment of an order of the root that retires the suite a tunnel is
  on, it asks that tunnel's device to move, inside the open tunnel, to the
  suite a hello of that client would get under the order: the suite
  adopted if the client's line has it, otherwise the first suite of the
  line the order leaves, in both cases one the gateway holds a handshake
  key for. A tunnel that moves is not closed at the order's second moment.
- **Once.** The gateway asks once for an order. If the switch does not
  take place it asks once more after each reload of the clients' file,
  since the file may then list what was missing. A reload while the ask is
  under way changes nothing. Found by running the program itself: the
  reload signal that puts an order in force also reads the clients' file
  again, and a first version asked twice for it.
- **When a switch does not take place** (the device's settings do not
  list the suite, it holds no key for it, it does not answer in time, the
  clients' file does not let its new key in): the tunnel keeps running on
  the suite it was on, each end says why, the audit log has an alarm
  `tunnel_switch_failed` with the client, the suite asked for, the order's
  serial and the reason, and the tunnel is closed at the order's second
  moment, as every tunnel on a retired suite is.
- **Nowhere to move.** A tunnel whose client's line has no suite the
  order leaves, or none the gateway holds a key for, is asked nothing.
  The same alarm, once, says so and gives the moment it will be closed.
- **The audit log** has a line `tunnel_switch` when a tunnel moved: the
  client, the suite it was on, the suite it is on, what the handshake of
  the switch exchanged keys with and was signed with, and the serial of
  the order that asked for it (none for a switch a caller of the library
  asked for). A relay that stands alone opens no audit log, as before:
  its log says the same.
- **For a caller of the library:** `SwitchReport` has the order's serial;
  what an end is told of a switch (`SwitchLink`) carries it too.
- **Not done, and not to be claimed.**
  - A tunnel whose client did not set `relay.answer_switch` is not asked:
    it is closed at the order's second moment, as before. No session of
    key delivery is moved.
  - A switch across signature families: a client of the clients' file has
    one. An order that leaves ML-DSA for SLH-DSA moves no tunnel today.
  - The key exchange of the tunnel's own renewals is still ML-KEM-768
    under every suite.
  - The page does not show a switch.
  - No symbolic model, no Lean statement and no Verus contract covers
    these messages, the step that takes their secret, or the rule that
    says when the gateway asks. Nothing was run on a board: the two
    programs ran on one computer.
- **Tests.** `src/tunnel_switch.rs` (what an order asks of a tunnel:
  nothing, not before its first moment, which suite, nowhere);
  `tests/tunnel_switch.rs` over real sockets (an order moves the tunnel
  whose device answers, at its first moment and not before, with the
  audit line, and closes the other at its second; a switch that fails
  leaves the tunnel until the second moment, with the alarm, and is asked
  once more after a reload; a tunnel with nowhere to move is said once
  and closed); `tests/reload_cli.rs`, with the program itself at both
  ends (the gateway's, with a root, an order file signed by a stand-in
  for the module that holds the root key, and the reload signal; the
  device's, set as a relay client that answers asks): the open tunnel
  moves, is asked once, and outlives the second moment, while a tunnel
  that does not answer is closed at it.

### The switch of suite inside an open tunnel, second step: the keys (2026-12-10)

On the branch `feat/tunnel-switch-2026-12-08`, on top of the first step
(4c8f577): commit 6497ce3. Joined with trunk by the merge of 2026-12-19 (the entry on it, above). The entry above makes the order
of the root ask; this one is as the second step stood.

- **This entry is the second of the four steps**: the tunnel's keys take
  the secret of the handshake the first step runs.
- **What changes.** When the hello and the answer of a switch have passed,
  each direction of the tunnel mixes what that handshake gave into its
  next key, at one record, at both ends at once, and the tunnel stays
  open. Two messages more: a confirmation (`DONE`) from the device, then
  one from the gateway. Each is the data of the record at which its
  sender's direction changes key (`docs/KEY-SCHEDULE.md` §17).
- **The key after.** `prf(key before, D[relay/v9/switch/ratchet], next
  epoch, fresh, physical, what the direction takes)`, where what the
  direction takes is a PRF of the new handshake's key of that direction
  over its transcript. Keyed by the key before, so never weaker than it;
  under a domain of its own, so never the step that took no such secret.
- **On the wire.** One flag more on a COMMIT, `0x04`, valid only on a
  COMMIT that carries a message of a switch: types `0x4c` to `0x4f`. No
  new field. Such a COMMIT may come before the usual end of its epoch. A
  tunnel that was not opened to take the messages of a switch refuses it,
  as before.
- **No moment out of step.** The sender seals such a record only when it
  holds what its direction takes; the receiver refuses one, before any
  change, when it holds nothing for the direction. A confirmation counts
  only if it came in such a record, and no other message may come in one:
  an end says the tunnel moved only when the keys did.
- **What lets the tunnel in follows it.** Once both confirmations have
  passed, the gateway judges the tunnel by the suite it moved to and by
  the key that signed the hello of the switch: an order's second moment
  no longer closes it for the suite it opened under, and a reload that
  takes away the line of the key it opened with leaves it open.
- **When a switch does not finish** the tunnel stays open on the suite it
  was on. One direction may have taken the secret and the other not: both
  ends of that direction took it at the same record, and the key is no
  weaker for it.
- **Not done, and not to be claimed.**
  - "PQTG switches live" of the program as shipped: only a caller of the
    library makes the gateway ask (`RelayServer::ask_to_switch`). The
    binary never does, so it still closes a tunnel on a retired suite at
    an order's second moment. The order that makes it ask is the next
    step.
  - A switch across signature families: a client of the clients' file has
    one.
  - The key exchange of the tunnel's own renewals is still ML-KEM-768
    under every suite.
  - No line in the audit log for a switch, and the page does not show one.
  - No symbolic model, no Lean statement and no Verus contract covers
    these messages or the step that takes their secret. Nothing was run
    on a board.
- **Changed since the first step.** `Report::Completed` no longer says
  that no key changes; `Report::Moved` is new; a refusal of the answer no
  longer follows a "finished" at the gateway with nothing after: the
  gateway now waits for the device's confirmation, and says so if it does
  not come.
- **Tests.** `src/relay.rs` (the record: both ends step at it to the key
  the rule gives; what the sender and the receiver refuse, each before
  any change; two ends with different secrets part at the next record;
  the twenty type bytes a tunnel that takes switches knows);
  `src/tunnel_switch.rs` (the five messages; what each end holds for the
  two directions and when; a confirmation outside its record; every
  give-up and every message out of place; both ends against the tunnel's
  own records, with no socket); `tests/kdf_kat.rs` with
  `tests/vectors/relay-v9.json`, from the independent generator (what a
  direction takes, five steps beside the ordinary step from the same
  inputs); `tests/tunnel_switch.rs` over real sockets (a tunnel moves and
  back while it carries; a hash suite; under an order of the root, the
  tunnel that moved outlives the second moment and the one that did not
  is closed; the moved tunnel rests on its new key at a reload).

### The switch of suite inside an open tunnel, first step: the messages (2026-12-10)

On the branch `feat/tunnel-switch-2026-12-08` (4c8f577). Joined with trunk by the merge of 2026-12-19 (the entry on it, above). The
entry above adds the keys; this one is as the first step stood.

- **This entry is the first of the four steps.** It changes no key.
- **What it is.** Inside a tunnel opened under wire 4.0, the gateway asks
  the device to move to another suite, and the two run the handshake of
  wire 4.0 under that suite, as three messages carried by the tunnel: the
  ask, the device's hello, the gateway's answer (`src/tunnel_switch.rs`;
  `docs/KEY-SCHEDULE.md` §16 gives the bytes). When they have passed, each
  end has proved to the other that it holds its key of the new suite's
  signature algorithm, for this tunnel. The tunnel keeps carrying the
  application's bytes throughout, on the same connection.
- **What it is not, yet.** The two keys that handshake ends with are wiped
  at once: the tunnel's keys do not change, and the tunnel still counts as
  being on the suite it opened under. Nothing makes the gateway ask but a
  caller of the library (`RelayServer::ask_to_switch`): the binary never
  asks. So a tunnel on a retired suite is still closed at the order's
  second moment, as before.
- **Tied to the tunnel.** The hello of a switch is addressed to a hash of
  the install identifier and of a binding drawn from the key and the
  transcript of the handshake that opened the tunnel. The target is under
  the device's signature and in what the gateway signs, so a hello signed
  for one tunnel is refused by every other tunnel, by the opening of a
  tunnel and by key delivery. Someone between the two who forged the old
  algorithm holds two tunnels with two bindings: the switch fails at both
  ends.
- **Judged as an opening.** The gateway judges the hello against the
  clients' file and the order of the root in force at that moment, the
  clock and the listener's replay guard, and then: it is signed by a key
  of the client that opened the tunnel, for the suite asked. The device
  answers only for a suite its settings list, with a key it holds, and
  judges the answer against the gateway's pinned key of the new algorithm.
- **Which tunnels.** Only those whose client said it answers such asks,
  by a second target in the hello that opens the tunnel. New setting, at a
  client whose tunnels open under 4.0: `relay.answer_switch = true`
  (default false). A client that sets it opens no tunnel at a server from
  before this entry, which does not know the target. A server has nothing
  to set and serves both kinds of client.
- **Each ask has a number.** The gateway numbers its asks on a tunnel and
  every message carries the number of its ask. An ask replaces the one
  before it; an end waits 60 seconds for the next message, then gives the
  ask up; a message that comes for an ask no longer under way is set aside
  and its sender told "too late". Found while testing: without the number,
  the first hello of two asks made in a row was taken for the second ask's
  and both failed.
- **Whatever a switch does, the tunnel stays open**, and each end says what
  happened: asked, finished, or failed with the reason (in the log, and to
  a caller of the library on `switch_reports`).
- **On the wire.** No change to the messages of wire 4.0 and none to the
  record format but one bit of the record's type, inside the encryption,
  that marks a record's data as a message of the switch. Such a record has
  the size and the place of a data record of the same length.
- **Not done, and not to be claimed.**
  - "PQTG switches live": not yet. This step changes no key.
  - A switch across signature families: a client of the clients' file has
    one family, so a device moves from ML-DSA-65 to ML-DSA-87, or from one
    SLH-DSA to another, and no further.
  - The key exchange inside a running tunnel is still ML-KEM-768 under
    every suite.
  - No line in the audit log for a switch, and the page does not show one.
  - An observer who cannot decrypt sees that records were added, their
    sizes and their times: that a switch took place, and with a hash suite
    the size of its signatures.
  - A message that arrives at an end while four wait to be judged there
    is dropped (said in the log): that switch then fails by the patience.
  - No symbolic model, no Lean statement and no Verus contract covers
    these messages. Nothing was run on a board.
- **Tests.** `src/tunnel_switch.rs` (the bytes of the messages and what
  does not read; the three messages; a hello signed for one tunnel refused
  in another; an answer to another hello; a hello used twice; the wrong
  suite; two asks in a row; an end that gave up; messages that have no
  place, at each end; the device's reasons); `src/handshake4.rs` (five
  purposes, each hello refused under the four others); `src/relay.rs` (the
  mark on a record, the binding at both ends, the patience of the task);
  `src/config.rs` (the setting); `tests/kdf_kat.rs` with
  `tests/vectors/relay-v9.json`, from the independent generator (the two
  targets, the binding, the bytes of the messages); `tests/tunnel_switch.rs`
  over real sockets (the tunnel carries before, while and after; a hash
  suite, whose hello and answer are about 50 KB each; a client that does
  not answer is asked nothing; each failure leaves the tunnel open and is
  said at both ends; a reload lets the next ask through).

### An order of the root to change suites, signed with LMS (2026-12-07)

On the branch `feat/suite-order-lms-2026-12-07`, merged into trunk on
2026-12-08.

- Three points were decided: a switch inside the open tunnel; the
  key exchange follows the suite; the order to switch is signed with LMS.
  **This entry is the third point only.** The first two are not built: a
  tunnel on a retired suite is still closed, at the order's second moment,
  and its device dials again.
- **What an order is.** "Move to suite X from the moment A; refuse the
  suites Y from the moment R", for one gateway or for every gateway that
  trusts the root, with a serial that goes up (`src/suite_order.rs`, which
  gives the bytes).
- **Who signs it.** The root key, with HSS, the multi-tree form of LMS
  (RFC 8554, RFC 9858, NIST SP 800-208): a signature that rests on a hash
  function alone, so that the order to leave an algorithm does not rest on
  that algorithm. The gateway holds the root's public key and verifies
  (`paraxiom-pqc`, feature `lms-verify`, through the provider). It never
  signs with LMS: that key and its count belong in a module that does not
  export them.
- **Settings**, all under `[security]`, none by default:
  `suite_order_root` (the root's HSS public key, in hexadecimal, in a
  file), `suite_order` (the file an order arrives in) and
  `suite_order_obeyed` (where the last order obeyed is remembered; by
  default the order file's path with `.obeyed`). They need `key_store`,
  whose install identifier says which gateway this is. A gateway without
  them obeys no order and behaves as before.
- **When it is read.** At the start, and at each SIGHUP, before the
  clients' file. Refused, with the order in force left in force and an
  alarm `suite_order_refused` in the audit log: a signature that does not
  verify, bytes that do not read as an order to the byte, a suite this
  build does not know, an order for another gateway, a serial below the
  last one obeyed, another order under a serial already obeyed, and a
  missing file once an order was obeyed. An order put in force writes a
  `suite_order` line in the audit log.
- **A restart does not undo an order.** The gateway remembers the last
  serial it obeyed. It does not start with an older order's file, with no
  order file, or with what it remembered made unreadable.
- **What an order does.** From its first moment, a hello that would get a
  retired suite gets the suite adopted if the client's line has it and the
  hello offers it, otherwise the first suite of the line that is not
  retired, otherwise the retired one. From its second moment a retired
  suite is refused (`Refused::Retired`, said in the log with the suite and
  the order's serial), for key delivery and for a tunnel, and a tunnel
  open on it is closed by the gateway, at that moment or at once when an
  order already due is put in force. A client on a suite the order does
  not retire sees nothing.
- **Not done, and not to be claimed.**
  - No switch inside an open tunnel, and the key exchange inside a running
    tunnel is still ML-KEM-768 under every suite.
  - An order adds no suite to a client's line and gives no device a key: a
    device that is to move must already be allowed the suite adopted and
    hold a key for its signature. A device still has one signature family.
  - An open session of key delivery on a retired suite is not closed at
    the second moment (as at a reload); its client opens no other.
  - The page does not show the order in force.
  - The moments are read on the gateway's clock, in whole seconds.
  - Whoever can write the gateway's files can still take the root out of
    its configuration: the order protects against a forged or replayed
    order, not against the machine's own administrator.
  - No module signs here. The signer of the tests and of
    `examples/bench_order_signer.rs` is a stand-in that keeps the root's
    private key in a file: for the bench only.
  - No symbolic model, no Lean statement and no Verus contract covers the
    order. Nothing was run on a board.
- **The library.** `paraxiom-pqc` 0.3.2 from crates.io, with its feature
  `lms-verify` (published on 8 December 2026). The branch was first built
  against a checkout of the library's main branch; the `src/` folder of the
  published 0.3.2 is the same, file for file, and the suite, the timing
  tests and Verus were run again on it. The fault text of `src/signing.rs`
  was read again against 0.3.2.
- **Tests.** `src/suite_order.rs` (the bytes, strict reading, what an
  order refuses and when, the suite a hello gets under it);
  `tests/suite_order.rs`, with a signer of another implementation, since
  nothing in `src/` signs (the signature, another root, another gateway,
  serials, the files, the order book across reloads and restarts, a root
  of two trees); `src/handshake4.rs` (a hello judged under an order);
  `tests/tunnel_v4.rs` (two tunnels closed at the second moment, a third
  left open; an order already due); `tests/gateway_v4.rs` (key delivery);
  `tests/reload_cli.rs` (the binary itself: SIGHUP, a forged order, an
  older order, three restarts).

### The clients' file is read again without a restart (2026-12-03)

- **Before:** `security.authorized_keys` was read at the start alone. A
  new client, a client taken out or a change of a client's suites took a
  restart, which closes every tunnel and every session, those of the
  clients the change does not concern too.
- **Now:** the signal SIGHUP (`kill -HUP <pid>`; with systemd,
  `ExecReload=/bin/kill -HUP $MAINPID` and `systemctl reload`) makes the
  gateway read the file again and put it in force, for key delivery (every
  wire version) and for a tunnel under wire 4.0. The process, its
  listeners and its keys stay as they are (`src/reload.rs`,
  `src/live.rs`). Until now SIGHUP stopped the gateway.
- **All or nothing.** A file that is not there, that cannot be read, or
  that holds one line that does not read is refused whole: who was let in
  stays let in, the log names each such line, and the audit log gets an
  alarm (`clients_file_reload_refused`). A start is as before: there such
  a line lets nobody in and the others stand.
- **What is open.** A hello is judged whole against the file in force
  when it arrives. A tunnel under wire 4.0 that is open stays open if the
  new file would still open it (same client, same key, its suite still in
  the client's list, `tunnel=yes` still there); if not, the gateway closes
  it at the reload and the audit log says why. A session of key delivery
  that is open is **not** judged again: it ends when its client closes it;
  its client opens no other once its line is gone.
- **The audit log** gets a `policy_loaded` line at each reload put in
  force, as at a start, with a `reload` part that names the wire 4.0
  clients that came in, went out and changed. The page reads the last
  such line: a client taken out keeps its row and is no longer shown as
  registered.
- **`splice_with`** stops its two tasks when it is dropped before they
  end. Left alone they held the sockets and carried the tunnel on, so a
  tunnel could not be closed from outside. A caller that awaits it to its
  end sees no difference.
- **Not read again** (a restart, as before): the configuration file, so
  the wire versions, the listeners, the limits and the clients of a
  `relay-7` tunnel; and the key store, so a new handshake key of the
  gateway.
- **What it does not do.** A client still has one profile
  (`src/policy.rs`, rule 4), so a device that moves from ML-DSA to SLH-DSA
  gets a new key and a new line, and its tunnel under the old key is
  closed at the reload: the move takes no restart, and it is not yet one
  step. Keys for two profiles during a bounded move are a later part.
- **Tests.** `tests/tunnel_v4.rs` (three: a client added while a tunnel
  stays open; a device moved from ML-DSA-87 to SLH-DSA-SHAKE-256f while
  another device's tunnel stays open; a tunnel closed when its suite or
  its `tunnel=yes` goes), `tests/gateway_v4.rs` (key delivery: added,
  refused twice, taken out, and the audit log), `tests/reload_cli.rs` (the
  binary, with the real signal), and unit tests in `src/policy.rs`,
  `src/live.rs` and `src/console.rs`.
- **Checked on 3 December, from a clean build:** 1,488 tests pass in the
  plain run; the four timing tests pass, run alone after it; Verus says 51
  verified, 0 errors, as on trunk; the format check and the lints are
  clean. Seven mistakes planted one at a time were each caught by a test:
  the suite not judged again at a reload; a file with a refused line put
  in force; a dropped splice leaving its tasks running; key delivery
  keeping the file of before; the tunnel keeping the file of before; a
  missing file emptying the list; the page adding a reload to what was
  before. The Lean build was not run again: no Lean file and no constant
  changed.
- **One time, and what it is:** on the Mac that built it, a debug build,
  with the machine busy, about 0.3 s from the reload to the first bytes
  back through a tunnel under `hash-5f`, the handshake with its two
  SLH-DSA signatures included (`a_device_moves_from_ml_dsa_to_slh_dsa_
  without_a_restart` prints it). It is not a time on a board.
- **Not done:** no run on a board; no symbolic model says anything of a
  reload; the tunnel of `relay-7` is not concerned.

### The fast SLH-DSA suite of category 5, on `paraxiom-pqc` 0.3.0 (2026-11-27)

- **`paraxiom-pqc` 0.2.1 to 0.3.0** (published the same day): it adds
  SLH-DSA-SHAKE-256f. PQTG signs through `sign::sign` alone, whose
  behaviour did not change; what 0.3.0 changes in `sign_randomized` is not
  used here. The read that a version change asks for was made: the
  library's Falcon signing module is the same byte for byte, falcon-rs did
  not move, so a signing fault reaches PQTG in the same words
  (`the_fault_text_was_read_from_these_dependency_versions`).
- **A third suite in the hash profile: `hash-5f`**, ML-KEM-1024 with
  SLH-DSA-SHAKE-256f (suite 0x1203, signature 0x0206, a new identifier:
  the design had reserved none). Category 5 like `hash-5`, with a signature
  of 49,856 bytes in place of 29,792, made in 1.34 s on a Kria board where
  SLH-DSA-SHAKE-256s takes about 13 (both measured earlier, for other
  work: 3 and 15 November). A client's hello is 51,604 bytes, the largest
  of this build, under the 64 KiB of wire 4.0.
- **Given only where a line lists it** (`suites=hash-5f`), like `hash-1`.
  The profile's default stays `hash-5`. `hash-5f` is of category 5 and is
  not reported as a lighter suite.
- **The key store** takes an SLH-DSA-SHAKE-256f key as a gateway's
  handshake key and as a client's, and for nothing else: the audit key and
  the organization's key stay SLH-DSA-SHAKE-256s. A key of it is tried
  when the key store loads it, not at every start, so a gateway that holds
  none pays nothing for it.
- Checks: the suite end to end over sockets for key delivery and for a
  tunnel; the clients' file; one more handshake and one more key
  fingerprint in the vectors of the independent implementation; the Lean
  model with the suite (207 theorems, unchanged in number). **Not done:**
  nothing run on a board; no symbolic model with the hash profile.

### SLH-DSA as a choice of signature: the hash profile (2026-11-26)

- **A third profile, `hash`, with two suites** of wire 4.0, for key
  delivery and for a tunnel alike: `hash-5`, ML-KEM-1024 with
  SLH-DSA-SHAKE-256s (0x1202, category 5, the profile's default), and
  `hash-1`, ML-KEM-768 with SLH-DSA-SHAKE-128f (0x1201, category 1), for a
  client whose line says `suites=hash-1`. SLH-DSA (FIPS 205) is the standard
  made from SPHINCS+; its security rests on a hash function alone. The
  signature identifiers are those the design reserved, 0x0204 and 0x0203.
- **Nobody gets it by default.** A client is of the hash profile when its
  line in the clients' file starts with `slh-dsa-shake-256s` or
  `slh-dsa-shake-128f`; a client has one profile, as before. A gateway
  answers with SLH-DSA when its key store holds a `gateway-handshake` key
  of that algorithm (`--generate-keys --alg slh-dsa-shake-256s --role
  gateway-handshake`); a client's key is made the same way with `--role
  gateway-client`.
- **What it costs, measured or counted.** A client's hello is 31,540 bytes
  under `hash-5` and 18,420 under `hash-1` (8,903 under `std-5`). So **a
  hello of wire 4.0 may now be 64 KiB, where it was 16**: that is what a
  peer can make a gateway hold before it has shown who it is. A gateway
  that does not list 4.0 keeps 16 KiB, and the earlier versions keep it on
  every gateway. One SLH-DSA-SHAKE-256s signature takes about a second on
  a desktop processor and about thirteen on a Kria board (measured on 15
  November for the audit key); a handshake has two, one on each side, so
  **`hash-5` does not complete on the boards within the tunnel's ten
  seconds**. `hash-1` signs in about 0.4 s there. A key of
  SLH-DSA-SHAKE-256s also makes a trial signature each time the key store
  is opened.
- **Not changed:** the key exchange is ML-KEM under every suite, so a
  session of the hash profile still rests on a lattice for its secrecy.
  The design of 9 November kept SLH-DSA out of handshakes for its size and
  time; this reverses that, as an option.
- **Not there:** SLH-DSA-SHAKE-256f, the fast form of category 5 (49,856
  bytes), which fits under the new limit and would suit the boards: the
  released cryptographic library (`paraxiom-pqc` 0.2.1) does not offer it.
  `relay-7` has no hash profile.
- Checks: the two suites end to end over sockets, for key delivery with a
  key from the key manager mixed in (`tests/gateway_v4.rs`) and for a
  tunnel (`tests/tunnel_v4.rs`); the clients' file
  (`a_client_of_the_hash_profile_has_hash_5_unless_its_line_says_otherwise`);
  two more handshakes in the vectors of the independent implementation
  (`handshake-v4.json`, eight now), which holds the 64 KiB limit too; the
  Lean model of the suites has the third profile and three more theorems
  (`no_downgrade_to_hash1`, `no_suite_of_another_profile`,
  `verifier_never_accepts_intent_of_another_profile`; 207 in all). No
  symbolic model was run for the new profile.

### A tunnel under the handshake of wire 4.0, with the suite the client chooses (2026-11-26)

- **`[relay] handshake = "4.0"`** opens a tunnel under the same handshake
  as key delivery: the same suites, the same named clients, the same pins.
  `relay-7` stays the default, and a pair that does not ask sees no change.
  A server under 4.0 takes its keys from the key store and its clients
  from the clients' file; a client reads a settings file
  (`relay.client_settings`), as `--fetch-keys` does.
- **A hello says what it is for**, with no change to the format: a hello
  that opens a tunnel is addressed to a hash of the install identifier
  under `relay/v8/target`. Key delivery refuses it, and the tunnel refuses
  a hello made for keys.
- **`tunnel=yes`** on a client's line lets it open a tunnel; without it the
  client is served keys only.
- The record layer is untouched: its two first keys come from the
  handshake's keys under `relay/v8/key/c2s` and `relay/v8/key/s2c`
  (`docs/KEY-SCHEDULE.md`, section 15). `tunnel_open` in the audit log
  carries the client's name and the suite.
- **Not built, refused in words:** a key from a key manager mixed into a
  tunnel's handshake; physical keys with this handshake. Owed: planted
  mistakes, and a symbolic model of the two handshakes composed.
- Checks: `tests/tunnel_v4.rs` (two gateways over sockets, each suite,
  each refusal), vectors `relay-v8.json` from the independent
  implementation.

### A diagram on the page, and the tunnel in the audit log (2026-11-22)

- **The tunnel server writes to the audit log**, when it runs inside a
  gateway (a standalone relay opens no audit log, and writes none of this):
  `tunnel_open` (the peer's address, the client's fingerprint as the
  allow-list has it, the wire version, and what a tunnel of that version
  exchanges keys and signs with), `tunnel_closed` (the bytes carried each
  way, as counts, or why it ended) and `tunnel_refused` (the reason). The
  tunnel still reads nothing of what it carries, and no line holds any of
  it. `tests/tunnel_audit.rs` opens a real tunnel, uses it, closes it, has a
  client that is not listed refused, and reads the log.
- **A tab, Diagram**, after Overview: on the left the places clients come
  from, by the address the gateway sees them at, with their clients; on the
  right this gateway and its key manager; between them a line for each link
  the log has seen, a tunnel (open since, or closed with its counts) and the
  key delivery (the suite of the latest session, its algorithms by name, the
  keys delivered, an alarm in red).
- **Names are the operator's, the rest is the log's.** `--label
  ADDRESS=NAME` names a place (up to 16), `--key-manager NAME` names the
  key manager, for instance for what it is on a bench. `--application FILE`
  shows what the application behind the tunnel last received, as that
  application wrote it for display (a title, up to 12 lines, a time): the
  gateway does not read its tunnel, so this is the application's own
  account, read from a file and shown as written.
- `/state.json` gains `tunnels`, `labels`, `key_manager`, `application`, and
  two totals, `tunnels` and `tunnels_open`. A refusal by the tunnel counts
  with the others.
- In English and French; the test of the French lists covers the tunnel's
  sentences and the reason it gives a client that is not listed.

### The page's header and modes, and a site's algorithms in view (2026-11-22)

- **The ludicrous mode is removed**, from the page (button, styles, the
  `#ludicrous` address word) and from the terminal display (`--hud
  --ludicrous` is now refused like any unknown option). Day and dark stay.
- **The header carries the Paraxiom logo**, drawn in the page itself (no
  file is fetched; it takes the page's text colour in both modes), and
  "PQTG" as a wordmark in a sans-serif face of the system in place of the
  box-drawing letters.
- **A card of the overview shows the algorithms of the latest session**:
  the suite, then its key exchange and its signature by name, with
  "(Dilithium)" beside ML-DSA, the name it is still called by. "What just
  happened" keeps to the latest round: no session from more than five
  seconds before the newest.
- The page has no switch between Falcon and ML-DSA, and should not: it only
  reads the log and sends the gateway nothing. Which signature is used is
  the client's offer and the gateway's file. A client that changes its
  offer is shown at once.

### The console opens on an overview, and can show two sites (2026-11-22)

- **Why:** The page never said what it was showing.
- **A first tab, Overview**, before Live and Inventory. One sentence says
  what is read (the log of one gateway, or of two). A card for the gateway:
  the last key its key manager gave or a later alarm, its counts, its last
  refusal. Under it, "What just happened": the latest session of each
  client, three at most, in numbered steps (the suite agreed; the key taken
  from the key manager and named in the signed answer; hybrid or
  post-quantum only; the keys delivered; an alarm in red).
- **`--site NAME --peer NAME=LOG`**: a second gateway on the same page, read
  from its own audit log by the same process, on the same machine. `--peer`
  needs `--site`, and the two names must differ. Nothing is fetched from
  another site, and the link between two key managers is not seen from the
  page: it says so.
- **`/state.json` gains** `sessions` (one row per session: time, client,
  peer address, suite, key mode, the identifier of the key from the key
  manager, the count of keys delivered, the kinds of alarms raised for it),
  `site` and `peer` (the second gateway's own summary under its name). A
  row holds names, counts and identifiers, never a key. `cbom.json` is
  unchanged and stays this gateway's.
- **One claim on the page, and what carries it:** "the gateway opened the
  client's sealed requests: both ends held the same session keys". A key is
  recorded as delivered only after the gateway opened the client's sealed
  request under the session's keys, and in a hybrid session those keys
  depend on the key from the key manager (`handshake4`, the test with the
  wrong key).
- All of it in English and French; the test of the French lists covers the
  new sentences. Looked at in a browser with one gateway, with two, with
  the link cut and restored, and with markup in the sites' names and in the
  log (shown as text).

### The console's page in French (2026-11-22)

- **Two buttons, EN and FR**, beside the display modes. The choice is kept
  in the browser; `+fr` or `+en` at the end of the page's address sets it;
  with neither, a browser set to French gets French.
- **What is in French:** every fixed text of the page, what the page writes
  itself, the sentences the console builds from the log (activity, traffic,
  inventory) and the gateway's ten reasons for refusing a wire 4.0 hello.
  Dates and numbers follow the language.
- **What stays as written:** an alarm's record, what a malformed hello or a
  refused offer was told, a reason of an earlier wire version, client and
  profile names, the names of the wire's messages, and the words of a
  network assessment. The file `cbom.json` is the same in both languages.
- **How:** two lists in `assets/console/console.js`, the English then the
  French, one line per sentence. `/state.json` is unchanged and stays in
  English, as the log is. A sentence from the log is matched against the
  second list only, a text over 600 characters is never matched, and all of
  it is still written as text, never as markup.
- **Kept honest by a test** (`every_text_of_the_page_and_every_sentence_of_
  the_console_has_its_french`): it reads the two lists and fails when a
  marked text of the page, a sentence the script writes, a sentence the
  console builds from each kind of log line, or a reason of
  `handshake4::Refused` has no French line. A reason added to the gateway
  stops the test from building. 16 planted mistakes, all caught.
- Checked in a browser (Chrome, headless, driven over its debugging port):
  both buttons by click, in both directions, no script error; a log with
  every kind of line and every reason; markup and a 180 kB reason in the log
  stay text and do not slow the page; the network section with a sample
  assessment attached, whose own words stay as written.
- Client names in the table no longer break across lines.

### The client command no longer calls its key a QKD key (2026-11-22)

- `--fetch-keys` printed "Hybrid: a QKD key is mixed into the session's
  keys". The client fetches that key from its key manager and cannot know
  how it was made; on a bench the key manager is a stand-in that serves
  random numbers. It now prints "Hybrid: a key from the key manager is mixed
  into the session's keys", and for a session without one "PqcOnly: no key
  from a key manager in the session's keys". The same reasoning as the
  key's label of 21 November, on the client's side. Text only.

### A client's line can list its suites: `suites=` (2026-11-22)

- **The gateway said one thing and did another.** `--print-policy` and the
  start log said of a client with an `ml-dsa-65` line that it "is let in
  with the lighter suite". The wire 4.0 handshake gave every client of the
  standard profile the default suite alone and refused that client at its
  fourth check. Found by reading `policy::lighter_note` beside
  `handshake4::policy_of` on 2026-11-22. The generated `authorized_keys`
  template said the same untrue thing, and is corrected.
- **Now a line of wire 4.0 may say `suites=`**: `suites=std-3` for a client
  on the lighter suite (ML-KEM-768 with ML-DSA-65), or `suites=std-5,std-3`
  for a client that moves from one key size to the other. The order is the
  gateway's: it takes the first suite of the list that the client offers.
  Without `suites=` a client has the default suite of its profile and no
  other, as before: `std-5`, or `compact`.
- **Said once for a client.** A line without `suites=` takes the list
  another line of the same client gives. Two lines of one client that give
  different lists refuse the client whole. A suite of another profile than
  the line's key, a suite named twice, an unknown name or an empty list
  refuses the line.
- **A key that cannot sign in is named.** A registered key whose algorithm
  is the signature of no suite of its client's list is refused by the
  handshake, as before. The gateway now says so at start (a warning with
  the line number) and in `--print-policy`, with what to add. An
  `ml-dsa-65` line with no `suites=` for its client is such a key.
- **What changes for someone who reads the output.** `--print-policy` shows
  each client's suites and titles the section "Wire 4.0", saying whether
  `proxy.versions` lists it. The start log says "Wire 4.0" where it said
  "Next wire version", and no longer says that no handshake uses these
  lines. The `policy_loaded` line of the audit log has a `suites` field for
  each client. Nothing changes on the wire, and a clients' file that worked
  keeps working.
- To serve `std-3` a gateway needs a handshake key of that size
  (`--generate-keys --alg ml-dsa-65 --role gateway-handshake`); without one
  the client's offer finds no suite in common.
- Tests: the registry's rules for `suites=`, the handshake with a client on
  the lighter suite, a client that moves and one that stays refused, and
  one gateway serving a client on `std-3` over a socket.

### A key's label says only what the gateway knows (2026-11-21)

- **Until now the gateway wrote `algorithm: "QKD-BB84"` and
  `qkd_enhanced: true` on every key it handed out**, whatever key manager
  stood behind it. The gateway relays keys; it does not know how they were
  made, and with a bench stand-in that serves random numbers the label was
  untrue. Found by reading `process_key_request` on 2026-11-21.
- **Now** `algorithm` is `"key-manager"` and `qkd_enhanced` is `false`,
  unless the operator declares otherwise in the configuration:
  `qkd.declared_key_source` (1 to 64 printable ASCII characters, for
  example `"QKD system of site 102"`) and `qkd.declared_qkd` (`true` or
  `false`). Each is the operator's word, repeated by the gateway and not
  verified by it. Neither is inferred from the other.
- **A change a client can see.** The fields of a key response and their
  order are the same, so a client decodes it as before; the two values
  differ. A client that tested `qkd_enhanced` now reads `false` from a
  gateway whose operator declared nothing. A client that needs to know a
  key is a QKD key must still learn it by another road
  (`docs/CLIENT-INTEGRATION.md`).
- Eight tests; four planted mistakes, each caught.

### A console and a terminal display: what a gateway is doing (2026-11-18)

- **`--console [--listen ADDRESS:PORT]`** (`src/console.rs`, the page in
  `assets/console/`) serves a page that shows the gateway's last start: who
  it is, a head-up display of sessions agreed, keys delivered, keys taken
  from the key manager, refusals and alarms, its clients with the suite and
  key mode of each one's last session, a feed of events, and a
  cryptographic inventory. Three display modes: day, dark, ludicrous.
- **`--hud [--once] [--plain] [--ludicrous] [--width N]`** (`src/hud.rs`)
  draws the same reading in a terminal. It opens no port. Text from the
  log is cleaned of every control character before it is written, so a
  line a stranger caused cannot drive the terminal.
- **Both only read.** They read the gateway's configuration for the path
  of the audit log, and that log. They open no key store, hold no key of
  the gateway, talk to no key manager and send the gateway nothing.
  Everything shown is in the audit log, and the log holds no key.
- **What guards the page.** An access key of 32 random bytes, new at each
  start, printed with the page's address and asked for the data (the page
  itself holds none); the `Host` of a request must be the console's own
  address, which refuses a site that points a name at this machine; the
  script and the style are two files of the binary and the policy sent
  with every answer allows nothing inline and nothing from elsewhere;
  every value from the log is written as text; GET for five paths only.
  It listens on 127.0.0.1:8480 unless told.
- **What does not.** Plain HTTP: on another address than this machine's
  own, the page and the key cross the network in clear. An SSH tunnel to
  127.0.0.1, or `--hud`, avoids that.
- **The cryptographic inventory** lists each algorithm the log names (the
  gateway's handshake keys, its clients' keys, the suites of the sessions
  agreed, what protects a wire 4.0 session, what signs and chains the audit
  log) with its NIST category, its standard and the sessions that used it,
  and gives the same list as a CycloneDX 1.6 file (`/cbom.json`), a
  function of the log. It is an inventory of what was configured and
  agreed, not a proof of what runs; an earlier wire version is listed by
  its handshake signature only; the file is not checked against the
  CycloneDX schema.
- **Traffic on each link.** A button of the display opens what each link
  carried, message by message, as the gateway recorded it: the two hellos
  (clear and signed, with their sizes), the key requests and responses
  (sealed), and what came from the key manager (on this machine). A key is
  shown by its identifier and its length; its bytes are not in the log and
  are shown nowhere. It is the gateway's record, not a capture of the wire.
- **Neither checks the log.** A line someone edited is shown as written:
  `--verify-audit-log` checks the chain and the signatures.
- **Three new audit events**, so that there is something to show for wire
  4.0: `wire4_ready` at a start (install identifier, handshake key
  fingerprints) and `session` at each agreed session (client name, wire
  version, suite, key mode, peer address, and the sizes of the two
  hellos), and `key_delivered` at each key delivered (its identifier, its
  length, the size of the sealed message; never the key). A gateway with
  `audit_enabled = false` writes neither, and both displays stay empty.

### Wire 4.0: a client, as a command (2026-11-18)

- **`--fetch-keys SETTINGS [--count N]`** (`src/client4.rs`) connects to
  one gateway with wire 4.0, runs the handshake with the client's own key,
  and asks for N keys in the session. It prints what was agreed (the
  suite, the key mode, the policy serial, the start of the session's
  identifier) and for each key its identifier, its length and the first 8
  bytes of its SHA3-256, so that two ends can be compared. It prints no
  key.
- **The settings file** names the gateway by address and by install
  identifier, pins its handshake keys by fingerprint, names the client's
  key store and the suites to offer (`["std-5"]` unless given). A key it
  does not know is refused. One gateway, one version, one profile: nothing
  retries with less.
- **A QKD key.** With `sae_id` and a `[key_manager]` the client asks for a
  QKD key; in a Hybrid session it fetches the key the gateway names from
  its own key manager (`dec_keys`, under the gateway's SAE ID) and mixes
  it. `accept_pqc_only = false` refuses a session without one.
- **The policy serial.** `serial_file` remembers the highest serial seen
  from the gateway; a lower one refuses the handshake with an alarm, and
  the file is not lowered.
- **A client's key has a role in the key store:** `gateway-client`
  (identifier 8), of ML-DSA-87, ML-DSA-65 or Falcon-512.
  `--generate-keys --alg A --role gateway-client` makes one and prints
  the line the gateway's operator adds to `authorized_keys`. A key of any
  other role signs no hello (`ClientHelloV4::sign_with_key`,
  `ClientHandshake::start_with_key`), and a key past its end does not
  either.
- **What `--generate-keys` says of a `gateway-handshake` key** is now
  true to the listener: a gateway that lists 4.0 signs with it.
- **Over a socket** (`tests/gateway_v4.rs`): the command's own code
  fetches three keys on the default suite with a QKD key from a key
  manager emulator, then one on the compact suite, from one gateway; a
  wrong target is refused by the gateway; a gateway with a lower serial
  than the file's is refused by the client.
- **Planted mistakes:** 15 in the command and the role; the tests catch
  14, and the fifteenth cannot occur (a lower serial is refused by the
  handshake before the file is written).
- **Not built:** a client that keeps a session open or reconnects; a
  client's install record. Not run on the boards.

### Wire 4.0: the gateway answers it, where its settings list it (2026-11-18)

The first change to what a gateway can do. **Off by default:** a gateway
whose `proxy.versions` does not name `"4.0"` refuses a 4.0 hello at the
version, as before, and nothing else in it changes. Wire 2.1 and 3.2 are
untouched.

- **The setting.** `proxy.versions` takes `"4.0"`, alone or beside the
  others: `versions = ["3.2", "4.0"]` serves today's clients and the new
  ones on one port.
- **The gateway's 4.0 keys come from the key store**
  (`security.key_store`): its `gateway-handshake` keys sign the
  transcripts, one per signature algorithm it serves, and its install
  identifier is the target a hello must name. A gateway that lists 4.0
  and has no key store, or no `gateway-handshake` key that still signs,
  does not start. At start it logs the install identifier and the
  fingerprints a client pins.
- **The clients are the registry's lines** of `authorized_keys`
  (`<algorithm> <key> client=<name> [profile=] [sae=]`), which the gateway
  already read and printed.
- **The handshake** (`ProxyServer::handshake_v4`) is the one of
  `src/handshake4.rs`: the nine checks, then the client's allowance of
  handshakes (counted per client name, over all its keys), then a QKD key
  from the key manager if the client asked for one and its SAE ID is bound
  to its key, then the answer. A key manager that gives no key makes the
  session PqcOnly, said under the gateway's signature, with the alarm of
  3.2; the client decides whether it takes that.
- **The session** is the one of `src/session4.rs`. The requests inside it
  are the same as in 3.2 (`KeyRequest`, `KeyResponse`), without the
  signatures.
- **A refusal before the hello's signature verified is recorded as
  "unauthenticated"**, and names no client.
- **Over a socket** (`tests/gateway_v4.rs`, with a key manager emulator):
  one gateway serves a client on ML-KEM-1024 with ML-DSA-87 and a QKD
  key, then a client on ML-KEM-768 with Falcon-512; no key is drawn for a
  hello that is refused, replayed or over its allowance; a gateway that
  does not list 4.0 refuses it at the version; one that lists it and
  cannot sign it does not start.
- **Planted mistakes:** 12 in the listener and the setting, all caught.
- **Settled here, open to change:** the requests inside a
  session keep the encoding of 3.2; the policy serial is 0; the two
  limits per client are those of 3.2.
- **Not built:** a limit on the records of unauthenticated refusals; a
  refusal for a client allowed Hybrid only; a session's maximum life; a
  `suites=` option; the reference client as a program. Not run on the
  boards.

### Wire 4.0: the session, with no signature inside a message (2026-11-18)

No gateway speaks it yet.

- **A frame** (`src/session4.rs`, `Session4`) is the 12-byte nonce, then
  AES-256-GCM of the message under the key of its direction: the message
  and 28 bytes, with no length and no signature inside. Under wire 3.2 the
  long-term Falcon key signed every message; in 4.0 it signs the handshake
  and nothing after. A frame is authentic because only the two ends of the
  signed handshake hold the keys.
- **The same rules and the same code as 3.2 for the rest.** `Session4`
  wraps `crypto::PqSession` and calls the two functions Verus checks
  (`encrypt`, `decrypt`): one key and one counter per direction, a frame
  taken only at the next position, a refused frame moves nothing, no
  counter wraps. It offers no function that signs or checks a signature,
  and the session under it holds no key of the peer
  (`PqSession::without_peer_key`). A session is now built in one place
  (`with_keys`), and `tests/session_sources.rs` lists the new lines.
- **The session's identifier is the handshake's transcript**, which both
  ends hold.
- **The handshake hands over to it:** `Answer::session` at the server,
  `Accepted::session` at the client. A client that fetched another QKD key
  than the gateway drew finishes the handshake and cannot open a frame.
- **What a leaked key gives, tested.** Whoever holds one session's
  client-to-server key can put a request into that session, which under
  3.2 they could not. They cannot read the answers, and the key serves no
  other session. This trade is the design's (section 4.3).
- **Planted mistakes:** 10, of which the tests catch 9; the tenth (a
  lower minimum length of a frame) is refused by the cipher.
- **Not built:** a limit on a session's life, in time and in messages;
  the requests inside a session; the listener.

### Wire 4.0: what each end checks, and in which order (2026-11-18)

No gateway speaks it yet. `src/handshake4.rs` is the two ends of the
handshake, built on the messages below, with no socket and no key manager:
it is given bytes, the clock and, in Hybrid, the QKD key, and gives back
the bytes to send and the session's keys, or a refusal that names the
check that failed.

- **The server** (`Gateway::admit`, then `Admitted::respond`) checks, in
  order: the bytes are a well-formed 4.0 hello; its target is this
  gateway's install identifier; the client's key is in the registry of
  clients; the key's algorithm is one the client's policy signs with; the
  SAE ID is one this key may name; the offer holds one profile, the
  client's, and a suite of its policy with a key share and a server key;
  the hello's signature verifies; its time is within the allowed skew; it
  was not seen before. The first six do no cryptography.
- **Nothing is spent on a stranger.** Until the signature has verified,
  the replay guard is not touched and no key is drawn, and
  `Refused::proves_the_client` says that a record of the refusal must not
  name the client: a stranger can copy a public key.
- **The gateway signs with a `gateway-handshake` key of the key store**,
  of the chosen suite's algorithm and not past its end. A relay key of
  the same algorithm is not taken.
- **A QKD key goes only to a client that asked for one** and named an SAE
  ID that the registry binds to its key.
- **The client** (`ClientHandshake::start`, then `finish`) checks, in
  order: a well-formed answer; a suite it offered; a server key it pins
  for that algorithm, before the signature; the transcript signature; a
  key mode it accepts (PqcOnly only if it said so, Hybrid only if it
  asked); a policy serial not lower than the highest it has seen, else an
  alarm; then it decapsulates. It is set up with one profile and at least
  one pin, and has no path that retries with less.
- **A client's policy, until a registry line can name suites:** the
  default suite alone for the standard profile, the compact suite for the
  compact one. Settled here, open to change: a client's own
  key must be of the signature algorithm of a suite of its policy, so a
  standard client that signs with ML-DSA-65 is refused under the default
  policy; and the hello's time is checked after its signature, as in 3.2.
- **Tried against planted mistakes:** 33 planted one at a time, among
  them each check removed and three pairs of checks swapped; the tests
  catch all 33.
- **Not built:** the limit of handshakes per client, the call to the key
  manager, the refusal when a client allowed Hybrid only gets no key, the
  audit records, the session layer, the listener.

### Wire 4.0: the two hello messages, the signatures and the keys (2026-11-18)

No gateway speaks it yet. This is the first part of the handshake in which
the client and the server sign with ML-DSA-87 by default (ML-DSA-65 and
Falcon-512 where a peer's policy says so) and the suite is offered, chosen
and signed.

- **The messages** (`src/wire4.rs`): `ClientHelloV4` and `ServerHelloV4`
  with their exact bytes, written without `bincode` so that a client in
  another language needs only the tables of `docs/KEY-SCHEDULE.md`,
  section 14. The first 11 bytes are what a gateway of today reads as the
  version `"4.0"`, so today's version check tells the three versions
  apart. The client's hello names the gateway it means by its install
  identifier, carries its offer and one key share for each key
  encapsulation algorithm of it.
- **An encoding is unique.** What is read writes back to the same bytes;
  everything else is refused, by name. That is what lets each end sign the
  bytes as they travel.
- **What is signed.** The client signs every field of its hello. The
  server signs a transcript of the client's hello, the client's signature
  and every field of its own hello: both versions, the offer, the choice,
  the key mode, the QKD key's identifier and length, the policy serial.
  The algorithm and the purpose are inside each signature
  (`suite::signed_bytes`), and each has its own site at the one place that
  signs (`SignSite::GatewayV4ClientHello`, `GatewayV4Transcript`).
- **The keys** (key derivation `0x0401`): a salt from the transcript, one
  extract over the ML-KEM shared secret followed in Hybrid by the QKD key,
  one derivation that gives the two record keys. The shape is SP 800-56C's
  two-step method; whether an evaluation lab accepts this exact form is
  not known.
- **Key encapsulation for either parameter set** (`EphemeralKem`,
  `encapsulate`): ML-KEM-1024 or ML-KEM-768, by the suite.
- **Sizes**, one suite, one key share, a 12-byte SAE ID: the client's
  hello is 8,903 bytes with the default suite, 6,561 with the lighter one,
  3,006 with the compact one.
- **Checked against a second implementation**
  (`tests/vectors/handshake-v4.json`, `tests/wire4_kat.rs`): six
  handshakes written by the Python generator from the document.
- **Tried against planted mistakes and a fuzzer.** 40 mistakes planted
  one at a time in the new code: the tests catch 38, and the two others
  are refused by a second check behind the one removed. A fuzz target for
  the two readers (`fuzz/fuzz_targets/wire4_hello.rs`, nine seeds) ran
  1.5 million inputs in two minutes with no failure: nothing is read that
  does not write back to the same bytes.
- **Settled here, open to change:** the explicit byte layout
  in place of `bincode`, with the 11-byte prefix; every variable field
  behind a 2-byte length; the policy serial sent as 0 until signed policy
  changes exist; the transcript taken over the bytes as they travel.
- **Not built:** the order of the server's checks with the registry of
  clients, the replay guard and the key manager; the client's checks (the
  pin, the serial, the key mode rule); the session layer without
  signatures; a role in the key store for a client's key; the listener.
  Nothing here was run on the boards.

### Identity and revocation: the check against a status log, without a network (2026-11-16)

Nothing in the gateway or the relay calls it yet.

- **What it answers** (`src/statuslog/check.rs`, `Checker`): does the log,
  as its witnesses cosigned it, still vouch for this record now? Revoked,
  stale, allowed or unknown, in that order, and only "allowed" admits. A
  revocation is said even when the head is stale.
- **It trusts no single node of the log.** It is given the log's
  configuration, keeps its own copy of the entries, and takes a head only
  when ten rules hold, in order: the head is of this log; the writer's
  signature and k cosignatures verify; it is within the limit of entries;
  it is not dated ahead of the clock; the log did not shrink; the same
  size has the same root; time did not go back; the entries given are
  exactly the missing ones; each has its place under the log's own rules,
  every revocation's signature verified; and they lead to the head's root.
  A refusal changes nothing.
- **The decision "organization only", for whoever does not keep the log.**
  Witnesses cosign that a log only grew and read no entry, so a keeper can
  get a head cosigned over a revocation nobody signed. A checker does not
  take that head and does not read around the entry: it stays on the head
  it holds, which ages, and then refuses every record. A keeper can stop a
  log; it cannot take one record back. Tested with real keys.
- **Age by two clocks.** The caller gives the wall clock and a clock that
  only goes forward. A head's age is the larger of the two measures, so a
  wall clock set back does not keep a head fresh. No function reads a
  clock.
- **What the caller does first, and the check does not:** verify the
  record itself (its organization's signature against a pinned
  fingerprint, its dates, the key the peer proved).
- **Not built:** asking a log over a network, and how often; anything kept
  on disk (a checker that starts again starts stale); the call from a
  relay's or a gateway's handshake.

### Identity and revocation: what the status log lists (2026-11-16)

Nothing in the gateway or the relay reads it yet, and no command writes an
entry. Until now an entry of the log was bytes.

- **Who may revoke: the organization that signed the record, and nobody
  else** (decided 2026-11-16). The organization signs a second statement
  with the same key (`install_record::revoke`, a signing site of its own,
  the new domain `install/v1/revocation`): its key's fingerprint, the
  record's identifier, a date and a reason of at most 256 printable
  characters.
- **Two entries** (`src/statuslog/entry.rs`; `docs/KEY-SCHEDULE.md`,
  section 13). One lists a record: its organization and its identifier, 68
  bytes. One revokes a record: the organization's statement, whole, with
  its public key and its signature, about 30,000 bytes. Each is written
  one way, and every other byte string is refused.
- **The rules of a log**, for a record named by its organization and its
  identifier: listed once, revoked once by a statement whose signature
  verifies, and not listed after it was revoked. A revocation may come
  first. They are held where an entry is added (`entry::add_entry`, under
  the lock of the entries file) and again by whoever reads a log
  (`entry::Listing`).
- **What whoever keeps the log cannot do:** make a revocation. A reader
  verifies each revocation's signature itself, and a log with a revocation
  nobody signed is refused whole, from that entry on. A statement signed
  with some other organization key about a record's identifier is an entry
  about something else, and the record's status does not move.
- **What the keeper can still do, and nothing here prevents:** leave a
  record or a revocation out, and stop the log, after which its heads go
  stale and every record is refused.
- **A record's status** in a log: revoked, listed or unknown. Final once
  revoked.
- **Not covered:** the other records of the same install. A revocation
  takes back one record; the record before it, if it has not ended, stays
  listed until its own revocation. Whether one statement should take back
  every record of an install is not decided.
- Known answers from the independent generator
  (`tests/vectors/statuslog-entry-v1.json`,
  `tests/statuslog_entry_kat.rs`): the revocation's message, both entries
  for each of the three published records, and the root of a small log.

### Bench: the audit key timed on the boards (2026-11-15)

No change to the code that runs. `benches/audit.rs` also times an audit key
of the key store, and this is what it gave on the two bench boards.

- **What is timed**, beside the identity's SLH-DSA-SHAKE-128f key as
  before: an audit key (SLH-DSA-SHAKE-256s, category 5), through the code
  that uses it. Its key pair. A checkpoint (`AuditLog::checkpoint_now`):
  one signature through the one place that signs, and the line written.
  The log's verifier on a run of one event and one checkpoint. And what a
  start pays, the key store loading the key (`keystore::load`): a trial
  signature and its verification. The checkpoints that are timed are then
  checked by the verifier, under that key and no other.
- **On the boards** (both Cortex-A53 at 1.33 GHz; built from commit 29f5446
  for aarch64 with rustc 1.99.1; one run on each, relay idle), the Kria's
  figures: a checkpoint with an audit key takes 12.97 s, and loading the
  key 12.98 s; a key pair takes 1.08 s; the verifier takes 18.6 ms for a
  run of one checkpoint. With the identity's key a checkpoint's signature
  takes 0.41 s and its verification 24 ms, as on 6 November. The second
  board gives the same within a few percent. On an Apple M1 the checkpoint
  takes 1.16 s: the boards are eleven times slower, as they are for the
  identity's key.
- **What an audit key costs there.** Thirteen seconds each time the key
  store is opened, for each key of this algorithm in it: at every start of
  the gateway, and for every key command. Thirteen seconds of one core per
  checkpoint, on a background thread and never on a request's path: 4.3 %
  of one core at one checkpoint per 300 s. When 1000 events come in less
  than that, about 77 a second, the checkpoints follow one another, each
  covering what was logged while the one before was being signed. One core
  of the four then signs without a pause, and an event waits up to two
  signatures, about 26 s, for the one that covers it. With the identity's
  key that wait is under a second.
- **What it is not:** a gateway under load with an audit key on a board.
  The two load runs of 6 November were made with the identity's key and
  were not repeated. These are one run on each board, idle.

### Identity and revocation: the log's writer, without a network (2026-11-15)

No wire change, and nothing in the gateway or the relay uses it. The second
part of the status log's node on this line: the writer itself, called
through functions, with no socket in front of it yet
(`src/statuslog/writer.rs`).

- **A tick** reads the entries added since the last one, and proposes a
  head when none was proposed yet, when the log grew, or when the last
  proposal is `head_refresh_ms` old. The head is dated by the clock its
  caller gives, not before the proposal before it, and signed once. Nothing
  a caller hands in makes the writer sign.
- **A cosignature** is taken only for one of the last eight proposals,
  from a witness the log's configuration lists, when it verifies over that
  very proposal. A witness counts once.
- **What is served as cosigned** is the newest proposal that k witnesses
  cosigned; after a start, the last head of the chain.
- **The chain** gets a line when a head of a new size reaches k, with the
  proof from the chain's last head. If the line cannot be added, the
  cosignature counts all the same and the answer says why.
- **The writer's key** is the key of the key store that the log's
  configuration names; a key store without it is refused. No date is
  looked at: what a writer key past its end may still do is not decided.
- **Different from the demo of 9 November.** A proposal dated further ahead
  of the clock than a witness accepts is replaced at once, where the demo
  waited for the clock to pass it unless the log grew. A writer that starts
  again dates its first proposal no earlier than its chain's last head. A
  log over `max_log_entries` is not proposed and the tick says why, where
  the demo proposed heads no witness would cosign. What a tick did, and
  what became of a cosignature, are returned to the caller, where the demo
  wrote them to its log. Entries are handed out up to a number of bytes as
  well as a count, since an entry may now be 65,536 bytes. Of the demo's
  timers the writer takes one, `head_refresh_ms`, held under the log's
  `max_cosign_age_ms`.
- **Not built.** The socket and its limits, the messages, and the loop
  that reads the clock; the witness that asks over a network; the other
  settings of a node.
- **Checks.** From a clean build of the crate: the plain run passes 1,235
  tests and sets 10 aside; the relay's four timing tests then pass on their
  own in both programs. Clippy with `-D warnings`, with and without the
  Verus feature, and fmt are clean. Verus: 51 verified, 0 errors.
  Thirty-four changes planted against the new tests are each caught. The
  tests have witnesses cosign under their own rules, with their own state
  files. Not tested: a proposal that leaves the last eight between the two
  looks a cosignature gets, which needs two threads at the right moment.

### Identity and revocation: the files a log's writer keeps (2026-11-15)

No wire change, and nothing in the gateway or the relay reads them. The
first part of the status log's node on this line: the writer's two files,
without the writer (`src/statuslog/store.rs`; `docs/KEY-SCHEDULE.md`,
section 12).

- **The entries** (`entries.bin`): records of a length and an entry's
  bytes, added one at a time by one function. It holds the file alone
  while it reads what is there, lets its caller refuse on what is there,
  writes and syncs. An entry is bytes here, 1 to 65,536 of them. What an
  entry says is the next part's, and that part waits for the answer on who
  may revoke a record.
- **The chain of heads** (`heads.jsonl`): one line per cosigned head of a
  new size, with the proof that the log only grew since the line before.
  One function adds a line, and only a line that verifies after the last
  one. A writer holds the chain alone: a second writer on the same folder
  is refused, since two writers of one log sign two histories.
- **Checked by anyone** (`verify_chain`, `verify_files`): every line under
  the log's policy, and the entries giving the root of every head. A check
  changes nothing.
- **After a crash.** A last line of the chain cut short is dropped when the
  writer starts, and the count of bytes dropped is kept for it to say. A
  record of the entries cut short is not repaired: it stops the writer
  until a person has looked. A write that fails, on a full disk say, is
  undone: the file is cut back to the length it had.
- **Whose files.** The folder is made for its owner alone and the files
  with mode 0600. A writer refuses a folder or a file that group or others
  can write, and a symbolic link in their place.
- **Different from the demo of 9 November.** A length of zero is refused,
  so a tail of zeros does not read as entries. A failed write is undone. A
  full log is refused where an entry is added, with the reason, where the
  demo's witnesses would have stopped cosigning with none. A second writer
  is refused. The chain is read line by line, each line bounded, and a line
  must be written the one way. Every head of the chain is compared with the
  entries, not the last one only. A tail longer than a line can be is not
  cut. An entry may be 65,536 bytes where the demo's took 1,024: room for a
  statement signed with the organization's key, whose signature is 29,792
  bytes.
- **Not built.** The writer's loop and what it serves, the witness that
  asks it over a network, a second binary; what an entry says; a command
  that repairs an entries file.
- **Checks.** From a clean build of the crate: the plain run passes 1,215
  tests and sets 10 aside; the relay's four timing tests then pass on their
  own in both programs. Clippy with `-D warnings`, with and without the
  Verus feature, and fmt are clean. Verus: 51 verified, 0 errors.
  Forty-three changes planted against the new tests are each caught. Not
  planted, because no test here can see it: the shared lock a reader of
  the entries takes while an entry is being added.

### Identity and revocation: the status log's configuration (2026-11-15)

No wire change, and nothing in the gateway or the relay reads it. The
fourth part of the status log on this line: the one file its nodes share
(`src/statuslog/config.rs`).

- **What it holds.** Which log it is, the writer's key, 1 to 32 witnesses,
  how many of them must cosign a head, and four limits: the most entries a
  head may cover, how old a head may be when a witness cosigns it, how far
  ahead of a clock a head may be dated, and how old a cosigned head may be
  for whoever checks the log.
- **The file alone decides.** Every field is written, and none has a value
  of its own when it is left out: two nodes that hold the same file hold
  the same limits whatever build they run. A field the file does not know
  refuses it.
- **A key is written twice,** the key itself and its fingerprint, and the
  two must agree. A person compares fingerprints with what `--print-keys`
  prints; a key pasted under the wrong name, or cut short, is refused.
- **What it gives:** the policy a head is checked under and the three
  numbers a witness is given, which until now only tests wrote by hand. A
  head signed and cosigned with keys of a key store is taken under the
  policy the file gives.
- **Not here.** A node's own settings, where the writer listens and how
  often each node asks, which the demo of 9 November held in the same file:
  they come with the node. No command writes or prints the file yet.
- **Checks.** From a clean build of the crate: the plain run passes 1,191
  tests and sets 10 aside; the relay's four timing tests then pass on their
  own in both programs. Clippy with `-D warnings`, with and without the
  Verus feature, and fmt are clean. Verus: 51 verified, 0 errors. Seventeen
  changes planted against the new tests are each caught.

### Bench: the three suites' algorithms timed on the boards (2026-11-15)

No change to the code that runs. A third benchmark, and what it gave on the
two bench boards.

- **`benches/suites.rs`**, beside the handshake's and the audit log's: for
  each key encapsulation algorithm of the suites a key pair, an
  encapsulation and a decapsulation; for each signature algorithm a key
  pair, a signature on a transcript hash and its verification, all through
  the provider and `suite::SigIdentity`. `cargo bench --bench suites`.
- **On the boards** (both Cortex-A53 at 1.33 GHz; built from commit 8f441b7
  for aarch64; one run on each, relay idle), the Kria's figures: ML-KEM-1024
  0.75, 0.85 and 1.75 ms for a key pair, an encapsulation and a
  decapsulation (ML-KEM-768: 0.51, 0.58, 1.22 ms); ML-DSA-87 7.09 ms to sign
  and 2.05 ms to verify (ML-DSA-65: 5.55 and 1.24 ms; Falcon-512: 4.35 and
  0.34 ms). The second board gives the same within a few percent.
- **What the default costs there:** 9.1 ms for a signature and its check,
  where the lighter suite takes 6.8 ms; inside the 10 ms set on 2026-10-22
  for that board on average, with little room, since an ML-DSA signature
  does not take the same time twice.
- **What it is not:** a timing of a handshake of the next wire version.
  None exists. `docs/SIGNATURE-SUITES-2026-11-11.md` has the table, the
  reading and a sum of the parts.

### Identity and revocation: the commands for an install's record (2026-11-15)

No wire change, and no handshake reads a record yet. The next part of the
record's layer: three commands, so that a record can be asked for, signed
and checked by hand (`src/recordcli.rs`; `SPECS.md`, section 4.1.1).

- **`--print-install-request`**, on an install: prints what the install
  states about itself, its identifier and the keys of its key store that
  have not ended, by fingerprint.
- **`--sign-install-record REQUEST --name NAME --out RECORD`**, where the
  organization's key is: makes the record from the request and from what
  the organization says (`--days`, `--sae`, `--key-manager`), signs it, and
  writes it as a new file, never over another. With `--after PREVIOUS` the
  record given is checked first and the new one is its successor.
- **`--check-install-record RECORD --organization FINGERPRINT`**, anywhere:
  is this a record that organization signed, and does it hold now; with
  `--after`, does it follow the record given. No configuration, no key
  store, no signature. Exit code 0 or 1.
- **Who says what.** The install says what only it knows. The organization
  says everything else at the moment it signs: its own key, the serial and
  the record before, the dates, the name, the SAE IDs, the key manager. No
  field of a record has two sources.
- **A written record carries the organization's public key** (64 bytes),
  outside what is signed. It counts only as the key the record names, and
  the checker gives the fingerprint of the key they trust: a record is
  checked with a fingerprint and the file, as an audit log is. **The
  written form of a record changed in place** for this (one more field): no
  record had been written outside the tests, and one written by a build of
  14 or 15 November is refused.
- **In the library** (`src/install_record.rs`): `InstallRequest`, what an
  install states about itself; `record_for_request`, the record an
  organization makes from it; `SignedRecord::verify_pinned`, the check
  against a fingerprint; and a signed record holds the organization's
  public key as a field.
- **The binary** now holds the record's module, and the status log's for
  the way values are written. Nothing in the gateway or the relay runs or
  checks a status log.
- **What the commands do not do.** A request carries no proof that the
  install holds the keys it lists: whoever brings it answers for that. The
  organization's memory of what it signed is the files it keeps. A record
  that verifies was signed and holds by its dates: whether it was revoked
  since is the status log's part, which is not built. A change of the
  organization's own key is not built.
- **Checks.** From a clean build of the crate: the plain run passes 1,183
  tests and sets 10 aside; the relay's four timing tests then pass on their
  own in both programs. Clippy with `-D warnings`, with and without the
  Verus feature, and fmt are clean. Verus: 51 verified, 0 errors. Twenty
  changes planted against the new tests are each caught. The three commands
  were also run through the binary itself, with two key stores and the
  files carried between them (`tests/install_record_cli.rs`).

### Next wire version: ML-DSA-87 with ML-KEM-1024 is the default suite (2026-11-15)

No wire change: no handshake carries a suite yet, and wire `2.1`, `3.2` and
`relay-7` are as they were. A change of the default that the next wire
version will have, decided on 15 November ("87 default"), with a Common
Criteria evaluation in view.

- **The default suite** is ML-KEM-1024 with ML-DSA-87, category 5
  (`std-5`, identifier 0x1002; the algorithms' identifiers are 0x0112 and
  0x0212, as the design had reserved them). Until this change the only
  standard suite was ML-KEM-768 with ML-DSA-65 (`std-3`), and it was the
  default.
- **ML-DSA-65 with ML-KEM-768 stays, as the lighter option** of the
  standard profile. A peer gets it only where its policy lists it: a policy
  that names nothing lists the default suite alone, and no offer moves such
  a peer to the lighter suite.
- **A policy that lists both is only as strong as the lighter suite.**
  Whoever can forge an ML-DSA-65 signature can answer with the lighter
  suite in the peer's name; the server's order of preference does not
  protect against that. It is for the time a peer moves from one to the
  other. The code, the documents and a symbolic model say so.
- **Falcon-512** is unchanged: the compact option, in a profile of its own.
- **Provider.** It offers ML-DSA-87 and ML-KEM-1024, tries both at every
  start with the others, and is run against NIST's ACVP cases for both
  (`tests/provider_acvp.rs`). And it now refuses to verify a signature of
  an algorithm it does not offer, where it answered yes or no before: its
  own description said it verifies what it offers. Nothing in PQTG asked it
  for another algorithm.
- **Key store and key commands.** `ml-dsa-87` is a key algorithm (0x0212; a
  key file is 2,656 bytes). `--generate-keys --alg ml-dsa-87` makes a
  gateway or a relay handshake key; `ml-dsa-65` and `falcon-512` still do.
  A gateway may hold a key of each.
- **Client lines.** `authorized_keys` takes `ml-dsa-87` lines. An
  `ml-dsa-65` line is how the lighter suite is listed for a client. The
  gateway says, at start and in `--print-policy`, which clients are let in
  with the lighter suite, and which hold keys of both sizes and are
  therefore only as strong as the lighter one. The sample file the gateway
  writes shows an `ml-dsa-87` line.
- **Status log.** Its heads are signed and cosigned with ML-DSA-87 (4,627
  bytes) where they were with ML-DSA-65 (3,309 bytes), and its two key
  roles take `ml-dsa-87` only. Changed in place, under the same domains: no
  head had been signed outside the tests. **A status log key made with a
  build of 14 or 15 November is refused**; make a new one. Nothing in the
  gateway or the relay runs a status log.
- **Proofs.** The Lean model of the choice rule has the third suite and 23
  theorems where it had 18 (204 in all): a suite the policy does not list
  is never chosen, for any offer; the first suite of the policy wins
  whenever it is offered and available; a verifier whose policy lists the
  default suite alone never accepts on an ML-DSA-65 signature, under the
  unforgeability hypothesis. Two symbolic models were added: a broken
  lighter suite gives nothing against a peer whose policy lists the default
  alone (saturated too), and a peer whose policy also lists the lighter one
  loses its server check. The symbolic models of the whole handshake name
  the standard suite's identifier `alg_mldsa65` and were not rerun: a
  symbolic model has no parameter sets.
- **What it costs.** A signature is 4,627 bytes where ML-DSA-65's is 3,309,
  a verification key 2,592 where it was 1,952, a key share 1,568 where it
  was 1,184 and a ciphertext 1,568 where it was 1,088. In time, the
  signature benchmark of 2026-11-06 on the Kria (Cortex-A53, one run) gives
  ML-DSA-87 at 5.86 ms to sign and 1.95 ms to verify, against 4.61 ms and
  1.18 ms for ML-DSA-65. (Measured through PQTG itself on both boards the
  same day, with ML-KEM-1024: the entry above.)
- **What it does not say.** That this code is compliant with anything.
  CNSA 2.0 (the United States' algorithm suite for national security
  systems) asks for this pair, and the network device profile lists it as
  read on 9 November; which parameter sets an evaluation accepts is for the
  evaluation lab to say, and that answer is still to come. Nor that this
  handshake is a channel that profile evaluates: as read the same day, it
  takes IPsec, SSH, TLS, DTLS or HTTPS as its trusted channels and leaves
  out software-only products. The default gives the handshake the
  parameter sets the lists name, and no more than that.
- **Checks.** From a clean build of the crate: the plain run passes 1,118
  tests and sets 10 aside; the relay's four timing tests then pass on their
  own in both programs. Clippy
  with `-D warnings`, with and without the Verus feature, and fmt are
  clean. Verus: 51 verified, 0 errors. Lean: 204 theorems, no axiom, no
  open proof. The five model checks of the session code were rerun, since
  the provider changed, and verify. Twenty changes planted against the new
  tests are each caught. Two were not at first, and showed two things that
  are fixed here: the random test that runs the choice rule against its
  model seldom offered the two standard suites together, so it now builds
  such offers on purpose; and the provider verified what it does not offer.

### Tests: the relay's timing tests are run on their own, after the rest (2026-11-15)

No change to the relay. A change to how four of its tests are run, decided
on 15 November.

- **What was wrong.** The four tests of `relay::tests::timing` measure
  time, and so the host's scheduling with the relay's. Run among the other
  tests, many of which load every core, they failed in some runs on a busy
  machine, on unchanged code: noted on 2026-11-12, and seen again on
  2026-11-15, when 2 full runs of 4 on `trunk` had one or two of them fail
  while 3 runs of them alone all passed.
- **Now.** Each of the four is set aside from the plain run, and they are
  run on their own after it: `cargo test relay::tests::timing -- --ignored`.
  The continuous integration does both, in that order, and the
  contributing guide names the command.
- **So that they are not forgotten.** `tests/timing_tests_run_alone.rs`
  reads the sources: every test of that module carries the mark, no other
  test does, the continuous integration runs them after the plain run, and
  the guide names the command. A timing test added without the mark, or
  the second run dropped, fails there.
- **What it costs.** A plain `cargo test` no longer runs those four. Who
  runs only that has not checked the relay's timing.
- **Checks.** From a clean build of the crate: the plain run passes 1,106
  tests and sets 10 aside (these four in each of the two programs that
  hold them, and one that only runs as a child process); the four timing
  tests then pass on their own in both programs. Clippy with `-D warnings`,
  with and without the Verus feature, and fmt are clean. Verus: 51
  verified, 0 errors. Three changes planted against the new test are each
  caught.

### Identity and revocation: the record of an install, signed by its organization (2026-11-14)

No wire change, and nothing in the gateway or the relay uses it yet. The
first part of the record's layer, opened by a decision of 14 November: an
organization key signs each install's record.

- **The organization's key** is a key of the key store with a new role,
  `organization`, SLH-DSA-SHAKE-256s only (category 5, like the audit
  key). `--generate-keys --alg slh-dsa-shake-256s --role organization`
  makes one, and says that it does not belong on an install. It signs
  through `src/signing.rs`, at a site of its own.
- **The record** (`src/install_record.rs`): the organization's key by its
  fingerprint, the install's identifier, a serial, the record before it,
  two dates, a name, the install's keys (role, algorithm, fingerprint, end
  of validity), the SAE IDs it serves and the key manager it stands in
  front of. Someone who holds the organization's public key checks any
  install's record with it, and takes the install's keys from the record.
- **What is signed** is a layout of the fields as bytes, hashed under a
  domain of the key schedule; the same layout under a second domain is the
  record's identifier, which the next record of the install names as its
  parent (`docs/KEY-SCHEDULE.md`, section 11). The identifier is of the
  statement, not of a signature.
- **One way to write a record.** Keys and SAE IDs in order, nothing twice,
  a key under one role, an organization key never listed. A record that
  breaks a rule is not signed, is refused when read, and is refused when
  checked, before its signature is looked at.
- **The chain.** `follows` says whether a record is the next one for the
  same install: the same install and organization key, the next serial,
  the parent, and a date that does not go back.
- **Written form:** JSON, fingerprints in their printed form, read with
  unknown fields refused. Reading does not verify: that takes the
  organization's key.
- **Known answers** from the independent generator
  (`tests/vectors/install-record-v1.json`,
  `tests/install_record_kat.rs`): three records, each with its message,
  its identifier and its written form. `kdf-domains.json` gained the two
  constants; no other vector file changed.
- **Model.** The shape (a first record, a pointer to the one before, an
  identifier of the installation that outlives its keys) follows a
  published paper, cited in the module. The format and the code are
  written here.
- **Tests.** Seven for the record, two for the known answers. Twenty-six
  changes planted in the new code are each caught.
- **Not here.** No command makes, signs or checks a record yet, and no
  handshake reads one. Whether a record still holds is the status log's
  part, whose entries will list record identifiers. The links an install
  terminates come with the map. A change of the organization's own key is
  not handled: the next record wants the same one.
- **Choices made on this branch,** open to change: fingerprints in a
  record, not whole public keys; a name of 64 bytes at most; at most 16
  keys and 64 SAE IDs; the key manager as a name of 128 printable
  characters at most.
- **Checks.** From a clean build of the crate, on 15 November: 1,112 tests
  pass and 2 are ignored in a full run. Clippy with `-D warnings`, with and
  without the Verus feature, and fmt are clean. Verus: 51 verified, 0
  errors. The Kani harnesses were not run again: the two files their crate
  compiles did not change.
- **Seen that morning, about the relay's timing tests and not about this
  change.** In other runs of the suite one to three of the four tests of
  `relay::tests::timing` failed (a delivery some 20 ms later under one
  policy than under another, frames cut differently, an overrun). They
  failed the same way on `trunk`, in 2 runs of 4, and passed alone in 3
  runs of 3. The machine the checks run on had two system services taking
  more than two of its ten cores; the day before, the same tests had held
  in every run. This branch does not touch them, nor `src/relay.rs`. A
  suite that passes or fails by the load of its machine is a weaker check:
  how those four tests are run is to be settled.

### Relay on the boards: a cut link ends an idle session too (2026-11-15)

- **What ran.** The cable pull of 2026-11-13 again, on the build of
  `trunk` (7bf0442) at both ends, this time with two sessions open before
  the pull: one with data in flight, and one idle (64 bytes echoed, then
  silence for 51 s before the pull). The cable was out for 2 min 48 s.
- **The idle session.** Each end ended it by itself 41 s after its link
  went down: 41.2 s at the client end, where the application's connection
  was closed, and 41.0 s at the server end, where the relay connection and
  the connection to its backend were both gone. This is the case the entry
  of 2026-11-13 said was not tried.
- **Why 41 s and not 60.** The relay probes a silent connection after 30 s
  and then every 10 s, and gives it up one minute after the last answer
  (`src/relay.rs`, keepalive and the dead-link limit). The last answered
  probe was 21 s before the pull. So an idle session ends between about 30
  and 60 s after a link dies, by where the cut falls between two probes.
  This is read from the settings: no packet was captured.
- **The session with data in flight** ended as on 2026-11-13: 59.4 s after
  the link went down at the client end, 61.5 s at the server end. The test
  tool was set to wait 300 s, so the relay ended it.
- **After the cable came back.** Three short sessions and a 1 MiB echo
  came back intact within four seconds, through the same two relay
  processes: neither had restarted. Not a measure of how fast it recovers.
- **In the journals.** Every key step with a physical key, no error, no
  overrun warning, no signing fault record. At the default level the relay
  logs nothing when a session ends, so the times come from two watchers
  that read the link state and the connection counts ten times a second.
- **What this does not show.** It is one run, and the idle time is one
  point in a 30 s cycle. A link that degrades without dropping was not
  tried, nor a cut shorter than a minute.
- **Seen again, about the bench and not the relay.** While the cable was
  out, the client board routed the cable's address through the local
  network's gateway. No session was opened then. A route that refuses
  those addresses when the cable is out would close it; it is not set.

### Identity and revocation: the witness's own rules and its memory (2026-11-14)

No wire change, and nothing in the gateway or the relay uses it yet. The
third part of the status log on this line. The demo had these rules inside
its network node; here they come first, alone, with no network.

- **The rules** (`src/statuslog/witness.rs`). A witness cosigns a head only
  when the log's writer signed it, it is a head of this log, it is not over
  the size limit, it is fresh, time did not go back, the log did not
  shrink, the log did not fork at the same size, and, when the log grew, a
  consistency proof from the last head cosigned verifies. They are the
  demo's, in the demo's order, with one added: an empty log has the empty
  log's root.
- **One way to a cosignature.** `Witness::cosign` makes every check itself,
  signs, writes its state to disk, and only then hands the cosignature out.
  If the state cannot be written, nothing is handed out. `Witness::examine`
  says what the witness would do and signs nothing, so a caller learns that
  a proof is needed before it asks for one.
- **The memory.** The state file holds the writer's signed proposal and the
  witness's own cosignature on it, where the demo kept loose fields. So it
  is checked when it is read: a state for another log, cosigned by another
  key, signed by another writer, or changed by hand is refused, and the
  witness does not start on it. The file is replaced in one step (written
  beside it, synced, renamed, the folder synced).
- **Asked for the same proposal again,** the witness hands back the
  cosignature it made then and signs nothing: a cosignature lost on the way
  can be had again. The demo sent nothing in that case. The same head
  signed again by the writer gets a new cosignature, since the one held
  covers the other signature.
- **Evidence.** For a fork or a rewrite, one value holds the two heads the
  writer signed, each with the writer's signature, the witness's own
  cosignature on the first, and the proof that was offered. Anyone can
  check it with the writer's public key.
- **Tests.** Twelve for the witness, two for the file write, one of which
  reads the code for the order of the sync and the rename, which no run can
  show. Twenty-one changes planted in the new code are each caught.
- **Not here.** The witness that asks a writer over the network and writes
  its evidence to a file, the log's configuration, the entries, and the
  checks in the relay and in the gateway.
- **What it does not protect.** Whoever can put an older state file back
  makes the witness forget what it cosigned since. A counter outside the
  file would close that; none is used. A first cosignature takes the
  history up to that head on trust.
- **Checks.** From a clean build of the crate: 1,082 tests pass and 2
  are ignored. Clippy with `-D warnings`, with and without the Verus
  feature, and fmt are clean. Verus: 51 verified, 0 errors. The Kani harnesses were not
  run again: the two files their crate compiles did not change.

### Relay on the boards: a build of `trunk` on both, the session runs again (2026-11-15)

- **What ran.** Both boards (Cortex-A53) got a build of commit 7bf0442,
  the line's `trunk` of 14 November, through the install kit's update,
  the server first. Against the build of 2026-11-13 the relay has its
  record position and its hello replay guard in the form Verus checks. The
  relay wire version is unchanged, `relay-7`.
- **A mixed pair, once.** Between the two updates the server ran this build
  and the client the one of 2026-11-13. Three short sessions and a 1 MiB
  echo came back intact. The other direction, a new client with an old
  server, was not run.
- **The set of 2026-11-06 again,** both ends on this build, after the same
  short test as for the mixed pair: five echoes of 1 MiB, one session of
  70,000 round trips and 16 sessions opened at once, 22 sessions, all
  intact.
- **One long session:** 1,500,000 round trips came back intact in 694 s,
  across 22 epoch boundaries each way (700 s on 2026-11-13, over the direct
  cable; this run went over the local network). One run each, so the two
  times say "the same" and nothing finer.
- **In the journals.** Every key step of these runs took a physical key.
  No warning but the standing one about the pad at each start, no error,
  and no overrun warning. The installed service logs at the default level,
  so the per-session count of overruns is not there; a warning would be.
  Neither end kept a signing fault record, and neither relay restarted.
- **What this does not show.** One run of each. The cable pull on this
  build came an hour later: the entry above.

### Identity and revocation: the status log's signed heads, their keys in the key store (2026-11-14)

No wire change, and nothing in the gateway or the relay uses it yet. The
second file of the status log on this line, by the same route as the tree:
a new file, held to this line's rules.

- **Signed heads** (`src/statuslog/head.rs`): a tree head, the writer's
  signature on it, the witnesses' cosignatures, and the k of n policy that
  says when a head is believed, as the demo of 9 November had them. The two
  messages signed are the demo's, byte for byte, under the same two domain
  constants (`statuslog/v1/writer-head`, `statuslog/v1/head`).
- **What changed against the demo.**
  - Every signature is made through `src/signing.rs`, at a site of its own
    (the writer's, a witness's), so a signing fault stops the process there
    as anywhere. Every verification is asked of the provider.
  - The keys are keys of the key store, with two new roles,
    `status-log-writer` and `status-log-witness`, ML-DSA-65 only. The demo's
    own key file is not brought over. A key has one role: the writer's key
    does not cosign, a witness's key signs no head, and neither signs a
    handshake or an audit checkpoint.
  - A witness is named by the fingerprint of its key, the one the key store
    prints, where the demo gave it an identifier of its own. The demo's
    third domain is not brought over.
  - The function that cosigns refuses, by itself, a proposal the writer did
    not sign, and a witness key that is the writer's. In the demo its caller
    checked.
  - A head read from its written form is refused when it holds a field that
    is not a head's, and a 32-byte value is taken in lowercase only.
- **Key commands.** `--generate-keys --alg ml-dsa-65 --role
  status-log-writer` (or `status-log-witness`) makes such a key, and
  `--print-keys` lists it with its fingerprint.
- **Key schedule** (`docs/KEY-SCHEDULE.md`, section 10): the two domains,
  the two messages and the written form of a head. Known answers from the
  independent generator (`tests/vectors/statuslog-head-v1.json`,
  `tests/statuslog_head_kat.rs`): four heads, from an empty log to the
  largest numbers, each with both messages and its written form.
  `kdf-domains.json` gained the two constants; no other vector file changed.
- **A rule that held and was not checked.** Since the provider layer, every
  signature in `src/` is verified through the provider. No test read the
  sources for that: the scan for signers lets verification through, on
  purpose. `tests/provider_sources.rs` now refuses the library's verifier
  named in any other file, in tests too, and its signature module taken
  whole. A change planted in the new file found the gap: it named the
  verifier there, and every test passed.
- **Tests.** Sixteen for the heads, one for the hex helper, two for the
  known answers, two for the new source rule. Nineteen changes planted in
  the new code are each caught, the one above only since its rule exists.
  A twentieth was wrong rather than the tests: it took the name of an
  algorithm from the signature library, which is allowed.
- **Not here.** The witness that keeps state (it refuses a head that
  rewrites what it cosigned, and a head that is not fresh), the node, the
  log's configuration, the entries, and the checks in the relay and in the
  gateway.
- **Choices made on this branch,** open to change: a witness named by its
  key's fingerprint; ML-DSA-65 and nothing else for the two roles; lowercase
  only for a written 32-byte value.
- **Checks.** From a clean build of the crate: 1,068 tests pass and 2
  are ignored. Clippy with `-D warnings`, with and without the Verus
  feature, and fmt are clean. Verus: 51 verified, 0 errors. The Kani harnesses were not
  run again: the two files their crate compiles did not change.

### Identity and revocation: the status log's tree, on this line (2026-11-14)

No wire change, and nothing in the gateway or the relay uses it yet. It is
the first file of the status log brought onto this line, by a route that
merges nothing: each of the demo's own files comes as a new file and is held
to this line's rules.

- **The tree** (`src/statuslog/merkle.rs`): the Merkle tree of RFC 9162
  section 2.1 with SHA3-256, as the demo of 9 November had it. One change:
  SHA3-256 is asked of the cryptographic provider, where the demo called
  the hash crate itself. The bytes hashed are the same.
- **Known answers** (`tests/vectors/statuslog-tree-v1.json`,
  `tests/statuslog_tree_kat.rs`): the leaf hashes, the root of every size,
  all 28 inclusion paths and all 28 consistency proofs of a seven-leaf log,
  from the independent generator, which gained the tree written from the
  RFC's text. The same generator code reproduces the roots the demo
  published for its own leaves.
- **The source tests read folders.** The tests that hold this line's rules
  on the source tree (only the provider names a cryptographic crate, only
  one place reaches a signer, the Verus flag, the session's fields) read
  `src/` one level deep and stopped at a folder. They now read every folder
  under it and name a nested file by its path.
- **Tests.** The tree's own ten, one for the known answers, one in each of
  two source tests for the walk. Six changes planted in the tree file are
  each caught: four by the known answers, one by the test on the
  cryptographic crates and one by the test on signers, which shows that
  both read the new folder.
- **Checks.** From a clean build of the crate: 1,047 tests pass and 2 are
### Policy per peer: the audit log records who is let in at each start (2026-11-14)

No wire change. The audit log gains one kind of line; its format, its chain
and its verifier are unchanged, and an earlier verifier reads the new line
as an ordinary event.

- **`policy_loaded`.** With the audit log on, each start of the gateway
  writes one line after `startup`: the wire versions it speaks
  (`proxy.versions`); each of today's keys by the fingerprint its client
  presents, with its wire version and its SAE IDs; each client of the next
  wire version with its profile and its keys' fingerprints; each refused
  line with its reason. Fingerprints only, no key.
- **Why.** The allowed-keys file can change between two starts. The log now
  says, under its signature, who was let in at each start, to whoever
  checks it later without the file.
- **Not yet:** a standalone relay has no audit log, so it records nothing.
- **Tests.** One for the record's content, and the test that starts the
  gateway now reads the line from the log and checks the log. Four changes
  planted in the code are each caught.
- **Checks.** From a clean build of the crate: 1,055 tests pass and 2 are
  ignored. Clippy with `-D warnings`, with and without the Verus feature,
  and fmt are clean. Verus: 51 verified, 0 errors. The Kani harnesses were
  not run again: the two files their crate compiles did not change.

### Policy per peer: the registry of the clients of the next wire version (2026-11-14)

No wire change, and today's lines of `authorized_keys` are read as before.
No handshake uses the new lines yet: no code speaks the next wire version.

- **A second kind of line in `authorized_keys`,** one key per line:
  `<algorithm> <base64 public key> client=<name> [profile=<name>]
  [sae=<ids>] [comment]`, with `ml-dsa-65` or `falcon-512`. The gateway
  reads them at start into a client registry (`src/policy.rs`), finds a
  key by its fingerprint, and says how many clients it registered and
  which lines it refused.
- **The rules.** The algorithm fixes the profile, and `profile=` must
  agree with it. A client has one profile: one with keys of both is
  refused whole. A key on two lines is refused on both. SAE IDs are bound
  to the key. An option the line does not know refuses the line, so a
  mistyped `profle=compact` is never taken for a comment.
- **A refusal does not stop the gateway.** The line authorizes nobody, is
  reported with its number, and the rest of the file is read, as for
  today's lines.
- **`--print-policy`** prints today's keys by wire version and the clients
  of the next wire version with their profile, their keys' fingerprints,
  their SAE IDs and every refused line. It reads the daemon's own
  configuration and makes no signature.
- **Today's reader** leaves the new lines to the registry: it no longer
  calls them unsupported.
- **One shared check.** The form of a public key (its length, and for
  Falcon-512 its header byte) is checked by one function for key files
  and for these lines (`keystore::check_public_key`).
- **Tests.** Eight for the registry, one for the two readers of the one
  file, one that runs `--print-policy` and the gateway's start. Thirteen
  changes planted in the code are each caught.
- **Checks.** From a clean build of the crate: 1,053 tests pass and 2 are
  ignored. Clippy with `-D warnings`, with and without the Verus feature,
  and fmt are clean. Verus: 51 verified, 0 errors. The Kani harnesses were
  not run again: the two files their crate compiles did not change.

### Audit log: checkpoints signed by the audit key, at category 5 (2026-11-14)

No change to a log an identity signs: its lines are written byte for byte as
before, and the chain, the checkpoint message and the vectors are the same.

- **Which key signs.** A gateway whose configuration names a key store
  (`security.key_store`) opens it at start and signs its audit log with the
  store's audit key, SLH-DSA-SHAKE-256s, category 5. A signature is 29,792
  bytes, so a checkpoint line is about 40 KB where it was about 23 KB. With
  no key store named, or no audit key in it, the persisted identity's
  SLH-DSA-SHAKE-128f key signs as before, at category 1, and the gateway now
  says so at each start, with the command that makes an audit key.
- **The key is chosen once, at start:** the audit key made first among those
  that have not ended. If every audit key has ended, the one that ended last
  still signs, and a line at each start says that it has ended and how to
  make the next one. A log signed by a key past its date is worth more than
  one that is not signed, or signed at a lower category; the end date marks
  when to rotate and revokes nothing.
- **A key store that is named and does not open stops the start,** before
  the audit log is opened.
- **The log names its key.** The first line of a run the audit key signs
  carries `"audit_key": {"alg", "public"}` and no `slh_dsa_vk`. Its
  checkpoints say `"alg": "slh-dsa-shake-256s"`.
- **The verifier finds the key by its fingerprint.**
  `--verify-audit-log <log> [proxy.pub] [--audit-key FINGERPRINT]...`: each
  `--audit-key` is a fingerprint as `--print-keys` prints it. The verifier
  computes the fingerprint of the public key the log carries and accepts the
  run only when it is one given. A run signed by a key that was not given is
  a failed check. Refused as well: a first line that names two keys, an
  audit key of another algorithm or length, a checkpoint that names another
  algorithm than its run's. The report says which key signed each run and
  how many runs are at category 1. With an audit key given, the built-in
  path of `proxy.pub` may be absent.
- **An earlier verifier refuses a run the audit key signs:** it finds no
  `slh_dsa_vk` equal to its own. 3.1.0 and earlier cannot check such a run.
- **Not measured:** one SLH-DSA-SHAKE-256s signature on the boards'
  processors. It takes about 1.2 s on an Apple M1. On the boards it is paid
  once at each start, when the key is tried, and once per checkpoint, on a
  background thread. Checkpoints come at most every
  `audit_checkpoint_secs` seconds (300 unless set). (Measured since, on
  2026-11-15: 13 s; see the entry of that day on the audit key.)
- **Different from the design note.** The note had the log carry the
  key's fingerprint and the verifier take the public key as a file. Here
  the log carries the public key, as it already did for the identity's, and
  the verifier takes the fingerprint: nothing new has to be exported.
- **Tests.** Three for the audit key's path in the log (signing, the
  verifier, eight changes to a log, three wrong sets of keys, the verifier
  of before), one for the key that ended last, one that runs the checking
  command with fingerprints, and one that starts the gateway on four key
  stores. Fifteen changes planted in the code are each caught.
- **Checks.** 1,034 tests pass and 2 are ignored. Clippy with
  `-D warnings`, with and without the Verus feature, and fmt are clean.
  Verus: 51 verified, 0 errors. The Kani harnesses were not run again: the
  two files their crate compiles did not change.

### Key store: the install's identifier and the key commands (2026-11-14)

No wire change. Every published vector passes as it is. The gateway and the
relay still load today's identity file, and nothing signs with a key of the
store yet.

- **The folder says which install it is.** Making a key store folder draws
  32 random bytes and writes them once, as 64 hexadecimal characters, in
  `install.id`, for the owner alone. It is the one name the folder takes
  besides `*.key`. A folder without it, or with one that is not exactly
  that, does not open.
- **One field names the folder.** `security.key_store` in the
  configuration, optional. A file written before it existed parses as
  before, and the daemon's checks do not look at it.
- **Three commands** (`src/keycli.rs`, SPECS.md section 4.1). They read the
  daemon's configuration file for their paths and nothing else.
  - `--generate-keys --alg A --role R [--days N]` makes one key in the
    store: `ml-dsa-65` or `falcon-512` as `gateway-handshake` or
    `relay-handshake`, `slh-dsa-shake-256s` as `audit`; 365 days unless
    said, 3650 at most.
  - `--migrate-identity` copies the two keys of today's identity into the
    store as its legacy pair, unchanged: the pair gives the fingerprint
    clients pin today, and each key signs what the identity's public key
    verifies. The identity file stays. Run again, it adds what is missing
    and changes nothing else, so a run cut short between the two files is
    finished by the next. A store that holds another identity's legacy keys
    is refused and left as it is.
  - `--print-keys` lists today's identity and every key of the store, and
    says which key of a role is the current one.
- **An audit key is category 5 and nothing else.** The audit role no longer
  takes SLH-DSA-SHAKE-128f. The identity's key of that algorithm enters the
  store as a legacy key and stays one. No key file of the other kind
  exists: the key store is in no release.
- **The signing fault record.** A key signs once when it is loaded, so each
  of the three commands looks for a record first, as the daemon does, and
  with one stops with exit code 86 before it loads or makes a key.
- **Unchanged, and one difference from the design note.**
  `--generate-keys` with no option still makes today's identity file where
  `PQTG_IDENTITY_KEY` says. `--print-fingerprint` still prints the
  identity's one line, which the install kit reads; the design note gave
  that name to the listing of the store, which is `--print-keys` here.
- **Tests.** Ten for the commands, two for the configuration field, two
  for the identifier, and four that run the binary
  (`tests/key_store_cli.rs`). Twelve changes planted in the code are each
  caught by them. One guard has no test that reaches it: the comparison of
  the pair's fingerprint after the copy, which can differ only if the
  machine faults.
- **Checks.** 1,024 tests pass and 2 are ignored (the unit tests run in the
  library and again in the binary, which now compiles the key store too).
  Clippy with `-D warnings`, with and without the Verus feature, and fmt
  are clean. Verus: 51 verified, 0 errors. The five Kani harnesses verify
  again, the session file having gained one accessor.

### Key store: the audit key's algorithm, offered and tried with the key (2026-11-14)

No wire change. Every published vector passes as it is.

- **What is new.** The provider offers SLH-DSA-SHAKE-256s, the algorithm
  decided on 13 November for the audit key (category 5; a signature is
  29,792 bytes). Nothing signs with it yet: the audit log still signs its
  checkpoints with the SLH-DSA-SHAKE-128f key of the identity.
- **The check at startup leaves it out.** A starting process makes and
  verifies one signature with every other algorithm the provider offers.
  One SLH-DSA-SHAKE-256s signature takes about 1.2 s on an Apple M1 with
  optimized code, and longer on the boards, where the faster
  SLH-DSA-SHAKE-256f takes 1.3 s (measured on 6 November; SHAKE-256s was
  not measured there). A gateway that has no audit key would pay that at
  every start for nothing.
- **A key of it signs nothing before its own trial.** The key store
  already makes a key sign a fixed message when it loads its file, and
  checks the signature under the public key of the same file. For this
  algorithm that trial is the only one: `signing::sign` refuses a
  SLH-DSA-SHAKE-256s key that has not passed it. So it stays true that no
  algorithm signs for real in a process before it has signed and verified
  once there.
- **Tests.** The startup check makes one trial signature for each offered
  algorithm but this one. A key of it signs nothing before its trial,
  signs its trial, and signs a checkpoint once the key store has marked
  it; the same secret key taken straight to the provider signs nothing. An
  audit key file whose bytes are not a key pair does not load. A test
  that reads the code (`tests/fault_stop_sources.rs`) holds that only
  `keystore::load` marks a key as tried, after it has checked the trial,
  and that `sign` asks before it reaches the signer; three changes planted
  in the code each make it fail.
- **Test builds.** Dependencies are now optimized in test builds
  (`[profile.dev.package."*"]` in `Cargo.toml`): one SLH-DSA-SHAKE-256s
  signature took about 50 s unoptimized. This crate's own code is not
  optimized there, and release builds are unchanged.
- **Checks.** 955 tests pass. Verus: 51 verified, 0 errors. The five Kani
  harnesses compile the provider's file, which changed, and were rerun:
  all five verify.
- **Settled on this branch, open to change.** That the startup check leaves
  the algorithm out is one of four points the key store waited on; the
  work plan records all four with their reasons.
- **Which key of a role signs.** The second of those points, built the
  same day: when the folder holds two keys of one role and one algorithm,
  the one made first signs through its last second, then the next one
  (`KeyStore::signer`, rule 12 of `src/keystore.rs`). The order of adding
  does not decide, a key of another role or algorithm never signs in its
  place, and of two made in the same second the smaller fingerprint
  signs. Three tests. Nothing in the gateway or the relay asks the store
  yet. 960 tests pass.

### The session's signed frames checked by Verus (2026-11-14)

No wire change. Every published vector passes as it is.

- **What is new.** Verus now checks the two functions every message of a
  gateway session goes through, `PqSession::sign_and_encrypt` and
  `PqSession::decrypt_and_verify`, as they are compiled and for every
  input. Until now it checked the two functions underneath (`encrypt`,
  `decrypt`) and did not read these.
- **What it shows.** A frame leaves only as the nonce of the sending
  position, then the cipher's answer for the length of the data, the data
  and a signature the signing layer made for that data. Data is handed back
  only from a frame at the expected position, which the cipher opened to
  exactly a length, that data and a signature, and whose signature the
  Falcon check accepted for that data under the peer's key. The layout
  cannot be read two ways. And the statement about runs (no nonce twice,
  none out of order) now covers any mix of the four functions.
- **What it does not show.** Nothing about the cipher or about Falcon:
  both are assumed to answer anything, and nothing says an accepted
  signature was made by the peer. The signature still covers the data only
  (threat model, L6). The code that calls the two functions is not read.
  The limits are in `formal/VERUS-FRAMING-RESULTS-2026-11-14.md`.
- **Changes to compiled code.** The length field of a signed frame is
  written and read byte by byte (same bytes; a unit test compares with
  `to_be_bytes` and `from_be_bytes`). Two capacity hints saturate.
- **One new refusal.** Data longer than the four-byte length field can say
  (4 GiB) is refused before anything is signed. Its length used to be cut
  to four bytes without a word. The gateway cannot reach that size.
- **A test extended.** `tests/session_sources.rs` now also pins every line
  that names a session's role or its peer's key, and holds that no other
  source file names the peer's key, which is a public field.
- **Bounded model checks.** The five Kani harnesses were rerun on the
  changed session code: all five verify.
- **A correction.** The session record of 2026-11-13 said this release of
  Verus has no specification for three slice functions the two functions
  use. It has; the record carries a note.

### The hello replay guard checked by Verus against its model's step (2026-11-13)

No wire change, and no change to a line that runs.

- **What is new.** Verus now checks the hello replay guard
  (`src/replay.rs`): the five functions that make a guard, present an
  identifier to it, sweep it and count it, as they are compiled, for every
  state of the guard, every identifier and every clock reading. The
  specification and the proofs are in `src/replay_spec.rs`.
- **What it shows.** The guard's Rust does what the step of its Lean model
  says (`lean/PQTGProofs/ReplayGuard.lean`): a call drops from the front
  the entries that have left the window, then answers a replay if it still
  holds the identifier, a refusal if the cap is reached, and otherwise a
  first sight, which it remembers with this reading. The hash map and the
  queue the guard keeps side by side always say the same thing. Over any
  run of presentations to a new guard, its verdicts are the model's.
- **Why.** The Lean result (a hello is admitted at most once) is about a
  model, and the model was tied to the code by a test on random runs. For
  the guard, that tie is now checked on the code itself.
- **What it does not show.** Nothing about time: the comparison of two
  clock readings is taken as given. Nothing about the code that calls the
  guard: the timestamp check and the reading of the clocks, in the gateway
  and in the relay, stay tied to the model by `tests/replay_model.rs`. The
  length of the window is not Verus's to check. "At most once" is still a
  statement proved for a model, under its clock assumptions. The limits
  are in `formal/VERUS-REPLAY-RESULTS-2026-11-13.md`.
- **What Verus is told without checking** (`src/assumed_spec.rs`): that the
  clock's subtraction and the comparison of two lengths of time answer the
  same for the same values; that a 32-byte identifier is a plain key of
  the standard hash map; what the standard queue's `front` answers.
- **Two new tests.** `tests/replay_sources.rs` pins every line of the guard
  that names its map or its queue, and the one place a guard is made.
  `tests/verus_only_sources.rs` holds, for every source file, that the
  flag Verus sets keeps out of a normal build only contracts,
  specifications and proof steps: that flag hides no line that runs from
  Verus, and shows it none that a normal build lacks. That covers the
  session code and the relay's position too.
- **For a build.** Nothing changes. `src/lib.rs` switches on two compiler
  features only while Verus runs.

### Key store, first parts: what a key file holds, and the file on disk (2026-11-13)

Nothing in the gateway or the relay uses it yet: they read and write no key
file with it, and no handshake takes a key from it.

- A new module, `src/keystore.rs`, has the record of one stored key and its
  bytes. A key file holds one key, with its algorithm, its role (gateway
  handshake, relay handshake, audit, or one of the two keys of today's
  identity), when it was made and when it stops being valid.
- The algorithms: ML-DSA-65 and Falcon-512 for handshakes, with the
  identifiers of the suite registry; SLH-DSA-SHAKE-256s for the audit key,
  and SLH-DSA-SHAKE-128f for the key today's identity brings with it. The
  identifier of ML-DSA-87 stays reserved and is refused by name.
- Each algorithm has one length for its secret key and one for its public
  key. A file with any other length is refused, so reading a file never
  adds a length taken from the file to anything.
- Today's identity file and a key file of this format both start with
  `PQTG`. The next byte tells them apart, and each reader refuses the
  other's file, with the reason.
- On disk, a key file is made with mode 0600 before a byte is written, and
  an existing file is never replaced. Today's identity file is written
  first and restricted after. A file that group or others can reach is
  refused before it is read, and the permissions are read from the open
  file, so the file checked is the file read.
- A key is tried when its file is loaded: it signs a fixed message, and the
  signature must verify under the public key of the same file. A file
  whose two keys do not belong together stops the start, not the first
  handshake.
- Key files live in a folder that is its owner's alone (mode 0700) and
  holds key files named `*.key` and nothing else. Opening the folder loads
  and tries every key in it; a link, a folder, a note or a backup copy
  stops the start, and so does a key that is there twice in one role.
- A stored key has a fingerprint of its own: the hash of its algorithm's
  identifier and its public key, under a new domain
  (`identity/v2/fingerprint`), printed with the algorithm in front
  (`ml-dsa-65:SHA3-256:...`). Today's fingerprint covers the two keys of
  an identity together and is unchanged. The rule is in
  `docs/KEY-SCHEDULE.md`, section 9, with vectors from the independent
  generator.

### The relay's record position checked by Verus (2026-11-13)

No wire change. The relay's published vectors pass as they are.

- **What is new.** A direction of a relay session keeps its epoch and its
  record counter, which together are the nonce of a record, in a small type
  of its own (`src/relay_position.rs`). Verus checks every function of that
  file, for every input. The relay goes through those functions to seal a
  record, to open one, to count an opened record and to ratchet.
- **What it shows.** A record is sealed or opened only under the nonce of
  the position. A position only moves forward. So, over any calls in any
  order, no two records sealed through a position carry the same nonce,
  across ratchets and whatever the key. And a receiver that counts each
  record it accepted accepts no nonce twice.
- **How it reaches the relay.** Verus does not read `src/relay.rs`. The two
  numbers are private to the checked file, and a new test
  (`tests/relay_position_sources.rs`) pins every line of the relay that
  names its record cipher or its position, so that a second way to either
  fails the tests.
- **What it does not show.** Nothing about the cipher, about which key goes
  with which epoch, or about where a COMMIT falls. That the relay counts
  each record it accepted is in the relay's own code. The limits are in
  `formal/VERUS-RELAY-RESULTS-2026-11-13.md`.
- **Changes to compiled code.** The nonce is written byte by byte, as for
  the gateway session. In a ratchet the position moves just before the key
  is derived, where it moved just after; nothing in between can fail. The
  record counter is refused at its last value, where it would have wrapped;
  that value is not reachable in practice. Error texts are the same.
- **Not done.** No run on the boards with this change.

### Tests: the relay takes a record body written one way, or refuses it (2026-11-13)

No change to the code that runs.

- Five tests more on the relay's parsing of a record body, which reads a
  type and a length from bytes that arrive. A body cut short at any
  length, or with bytes after it, is refused and never a panic. Each byte
  of a body changed, one at a time: refused, or another body written the
  one way. Each of the 256 type bytes: a verdict, and eight are known.
  3,000 bodies with one thing changed, and random bytes: a verdict, and
  what is taken, put together again, is the same bytes.
- Six mistakes planted in the parsing are each caught by the tests: five by
  these, one by a test that was there.
- This was looked at for Verus first. It does not fit: the one length that
  comes from the bytes goes through the padding rule, which uses bit
  functions Verus's library has no specification for, and that rule is
  already run over every length a record can carry.

### The session's nonce rule checked by Verus, for runs of any length (2026-11-13)

No wire change. Every published vector passes as it is.

- **What is new.** Verus, a program verifier for Rust, now checks three
  functions of the gateway session code as they are compiled, for every
  input: `session_nonce`, `PqSession::encrypt` and `PqSession::decrypt`.
  Each carries a contract, written next to it in `src/crypto.rs`; the
  specification and the proofs are in `src/session_spec.rs`.
- **What it shows.** A frame's nonce is a one-to-one function of its
  position. A seal gives a frame only with the nonce of the send counter,
  and the counter then moves by one; on an error it does not move. An open
  accepts only the nonce of the receive counter. And from those: over any
  number of seals and opens, in any order, no two frames an end produced
  carry the same nonce, and the frames it accepted came in order. The
  bounded model checks of 2026-11-12 had left that last step to an argument
  no tool had checked.
- **What it does not show.** Nothing about the cipher, which is assumed to
  answer anything. Nothing about `sign_and_encrypt` and
  `decrypt_and_verify`, which Verus cannot read as they are written, nor
  about the relay. The limits are listed in
  `formal/VERUS-SESSION-RESULTS-2026-11-13.md`.
- **One change to compiled code.** `session_nonce` writes the eight bytes of
  the counter one by one and no longer calls `u64::to_be_bytes`, which
  Verus has no specification for. The bytes are the same: a new unit test
  compares the two, and the Kani harness on that function, rerun, holds for
  every counter.
- **For a build.** Nothing changes. The contracts are behind a flag only
  Verus sets. `Cargo.toml` gains one optional dependency, Verus's library,
  behind the feature `verus`, which is off by default; `Cargo.lock` gains
  its seven packages, all Rust.
- **To run it.** Verus release 0.2026.11.02.8bf68ee and Rust 1.99.1, then
  `cargo verus verify --features verus --lib`. After the first build it
  takes a few seconds.
- **A new test.** `tests/session_sources.rs` pins every line of
  `src/crypto.rs` that names a session's counters or keys, so that a new
  line that could write one fails the tests.

### A length check in the session's signed frames, written without a sum (2026-11-13)

No wire change.

- **What was wrong.** `decrypt_and_verify` compared a payload's length with
  `4 + data_len`, where `data_len` is the 32-bit length field of a frame.
  Where a `usize` has 32 bits, that sum overflows for the four largest
  values of the field, and the function then panicked. Only the peer that
  holds the session key can send such a frame. Where a `usize` has 64 bits,
  which is all the gateway is built for, the sum cannot overflow.
- **What changed.** The comparison is made on what follows the length
  field, in a small function (`framed_data_len`), and the data and the
  signature are split without a sum. The error texts are the same.
- **How it is held.** Verus checks the new function for every payload
  length and every value of the field, for a `usize` of 32 bits as of 64,
  and it refuses the comparison as it was first written. Two unit tests
  cover the edges, and the largest values of the field through
  `decrypt_and_verify`.

### Relay on the boards: a cut link ends the session after one minute (2026-11-13)

- **What ran.** Both boards (Cortex-A53) got a build of this line, commit
  ed544a6, the one in which all cryptography goes through the provider.
  The relay wire version is unchanged, `relay-7`.
- **An uninterrupted run first.** One session of 1,500,000 round trips
  over the direct cable came back intact in 700 s, across 22 epoch
  boundaries each way. No overrun of the 100 ms COMMIT window on this run.
  Short sessions and a 1 MiB echo before and after it, intact.
- **The cable pull.** In a second run the cable was pulled in mid-transfer,
  as on 2026-11-10. Each end ended the session by itself about a minute
  after its link went down: 59.7 s at the server end, where the relay
  connection and the connection to its backend were both gone, and 59.3 s
  at the client end. The test tool was set to wait 300 s for an answer, so
  it was the relay that ended the session. On 2026-11-10 neither end had
  noticed while the cable was out.
- **After the cable came back.** A fresh client opened three short sessions
  and a 1 MiB echo, intact, each with a physical key.
- **The unit test on Linux.** The test that reads the limit back from a
  socket, which the entry of 2026-11-12 says had not been run, passes on
  Linux (in a container, aarch64).
- **What this does not show.** It is one run. It says nothing of a session
  with no data in flight when the link dies: that is keepalive's part and
  was not tried. The logs do not name the cause of the session's end; the
  timing does. The tool stops when its connection closes, before it
  compares what it had received.
- **Also seen.** Neither end kept a signing fault record, and the server's
  journal for the run holds no warning and no error. The provider's check
  at startup took about half a second on this processor.

### The provider does all of PQTG's cryptography (2026-11-13)

No wire change, no change to any file format. Every published vector passes
as it is.

- Until now the provider (`src/provider.rs`) held the signing keys and made
  and checked the signatures. It now also does key encapsulation
  (ML-KEM-768), hashing and keyed hashing (SHA3-256, HMAC-SHA3-256), record
  encryption (AES-256-GCM) and random bytes. The rest of the code asks the
  provider of the process and names none of those crates:
  `tests/provider_sources.rs` reads the sources for that.
- Handles. A decapsulation key is a handle of the provider, as signing keys
  already were. A record key, once the provider has taken it, is a key that
  seals and opens and does not give itself out.
- Startup. Besides one trial signature per algorithm, the provider must
  decapsulate what it encapsulates, give the published SHA3-256 and
  HMAC-SHA3-256 answers for a published input, seal a published AES-256-GCM
  test case to its published ciphertext and tag, open it and refuse it with
  one bit changed, and draw two buffers of random bytes that are neither
  empty nor the same. The process does not start otherwise.
- One behaviour changes: when the random source fails while an audit log is
  opened, the opening returns the error where it used to stop the thread.
- The five bounded model checks of the session code were rerun on the
  changed code and still verify, and each still fails when its bug is
  planted. Record: `formal/KANI-SESSION-RESULTS-2026-11-13.md`.
- Sizes. The lengths of the handshake's keys, ciphertexts and shared
  secret are written once, in the registry (`src/suite.rs`), and the length
  checks read them from there.
- Conformance. `tests/provider_acvp.rs` runs the provider against the
  subsets of NIST's ACVP files that `paraxiom-pqc` ships, for the
  algorithms the provider offers: ML-KEM-768 (key pairs from NIST's seeds,
  the rejection value, the check of encapsulation keys), ML-DSA-65 and
  SLH-DSA-SHAKE-128f (verification, key pairs, and SLH-DSA signatures byte
  for byte), and the library's fixed Falcon-512 signature. It is a few
  dozen cases on one build, not a validation. Most of NIST's signature
  cases use a context, which the provider does not offer, so few of them
  are known answers for it.

### Proofs: the bounded model checks of the session code reach a verdict (2026-11-12)

- Since 2026-10-15 one Kani harness of seven had a verdict. The cause is
  found: the harnesses dropped the error the session code returns, and the
  drop of an `anyhow` error carries the standard library's backtrace
  clean-up, whose loops CBMC unwound to the bound. They now read Ok versus
  Err and forget the value. The session code drops no error itself.
- Five harnesses are verified (Kani 0.67.0, about a minute each): the nonce
  is injective in the counter; one seal from any state; one open from any
  state; `decrypt_and_verify`; the role mapping of the constructor for any
  pair of direction keys. Each fails when the bug it is for is planted in
  `src/crypto.rs`.
- The `decrypt_and_verify` harness now ties Ok to the answer of the
  signature check. Before, a version that ignored the answer passed it.
- Not obtained: a run of several seals in a row (no verdict with four seals
  in ten minutes, nor with two in six). The harness on the four direction
  domains is removed; a unit test does that by running the code.
- These are bounded checks of the session logic, with AES-256-GCM, Falcon
  verification, `derive_direction_keys` (one harness) and an inline assembly
  barrier of `zeroize` (same harness) replaced by stand-ins. Record:
  `formal/KANI-SESSION-RESULTS-2026-11-12.md`.

### Proofs: the relay handshake with the suite rules, modelled before any code (2026-11-12)

- `formal/pqtg-relay-suites.vp`: the relay-7 handshake with a signature
  suite offered by the client and chosen by the server, each under its
  sender's signature, and every signature over the algorithm id and a
  domain. Verifpal 1.4.10, two sessions and saturated at three: the four
  direction keys stay secret, the server is authenticated, and the offer,
  the choice and both versions cannot be changed on the path. The hello can
  be replayed as a message, as in relay-7.
- Two mutants, one leaving the offer out of the hello digest and one
  leaving the choice out of the transcript: each fails on its own query and
  only there.
- Results, reading and limits: `formal/README.md`, last section. It is a
  design; no relay speaks it.

### A provider under the signing function: signatures (2026-11-12)

First part of the provider layer of the design
(`docs/design/ALGORITHM-PROFILES-2026-11-09.md` §4.8). No wire change, no
change to the identity file, and every existing vector passes.

- `src/provider.rs`: a `CryptoProvider` trait and its one implementation,
  `ParaxiomPqc` (the `paraxiom-pqc` crate, keys in memory). It reports its
  name, its version and its validation reference, of which it has none. It
  generates signing keys, takes them from the identity file and gives them
  back for it, signs and verifies. It offers Falcon-512, SLH-DSA-SHAKE-128f
  and ML-DSA-65, and refuses any other algorithm by name.
- **Key handles.** The gateway, the relay, the audit log and the suite
  module no longer hold a signing key. They hold a `KeyHandle`, which shows
  its algorithm and can be passed back to the provider. This is the seam a
  hardware module will fit: its handle will carry a name, and the key will
  stay inside. `PqKeyExchange::falcon_signing_key` and
  `PqSession::sign_and_encrypt` take and return handles; code that only
  passes one to the other compiles unchanged.
- **The fault stop covers every provider.** `signing::sign` is still the one
  way to a signature. It now calls the provider's signer, `raw_sign`, under
  the same stop, so a fault or a panic in any provider latches, records,
  logs, audits and exits 86. `tests/fault_stop_sources.rs` reads the
  sources for both halves: only `src/provider.rs` names a signer of
  `paraxiom-pqc`, once, and only `src/signing.rs` calls `raw_sign`, once.
- **Startup check.** Before it reads its configuration the binary logs the
  provider's name, version and validation reference, and makes and verifies
  one trial signature with each algorithm on offer. A provider that cannot
  stops the start.
- Not in this part: key exchange, key derivation, record encryption and
  random bytes still call their crates directly; sizes are not registry
  lookups yet; the conformance test on the library's ACVP files is not
  written; there is no provider for a hardware module.
- Tests: `provider.rs` (every offered algorithm signs and verifies through
  the trait, and not for another message, key or algorithm; a key written
  out and read back; an algorithm not on offer; a handle prints no key; the
  stated library version is the locked one); `signing.rs` with a fake
  provider (a fault and a panic from a provider get the whole response; a
  slow signature overtaken by a fault is dropped; the startup check signs
  once per algorithm); the source-reading test and its own self-tests. The
  model-checking crate compiles the provider module verbatim.

### Relay: a link that dies with data in flight is given one minute (2026-11-12)

- **The finding.** On 2026-11-10 a cable was pulled between two boards in
  mid-transfer, for 77 s. No byte was lost and new sessions worked 8 s
  after it came back, but neither relay end noticed the dead link by
  itself. Keepalive, which the relay has had since September, probes only a
  connection on which nothing is outstanding. With data in flight the
  kernel retransmits instead, for about a quarter of an hour by default,
  and until then both ends hold the session.
- **The change.** Every relay socket now carries a limit of 60 s on how
  long sent data may stay unacknowledged (`TCP_USER_TIMEOUT`,
  `DEAD_LINK_TIMEOUT` in `src/relay.rs`): the same minute keepalive gives
  an idle peer. After it the kernel reports an error and the relay ends
  the session, as it does for any broken connection. Linux only; on other
  systems the relay has keepalive alone. `socket2` is now named with its
  `all` feature, which this option needs and which was already on through
  another dependency.
- **The price.** A link that goes away for more than a minute and comes
  back finds its sessions ended, and the applications reconnect. Before,
  the old session could have resumed.
- **What was checked, and what was not.** The limit equals the keepalive
  budget (a test). The Linux part compiles for Linux, and a misspelling
  planted in it is reported, on a compiler too old to build the rest of
  the crate. A test reads the option back from a socket, on Linux only: it
  has not been run, because this work was done on a Mac. The cable pull
  has not been repeated on the boards.

### Documents: assurance status, physical keys, the Cortex-A53 (2026-11-12)

- `docs/ASSURANCE-STATUS-2026-11-12.md`: one page on what has been tested,
  what has been checked with formal tools and with which standing, what has
  not been done (no audit, no validation, no outside review), the known
  limits, and the accurate description.
- No strength is claimed for a physical key: threat model O8, and one
  sentence each in `docs/KEY-SCHEDULE.md` §6, `docs/PHYSICAL-PAD.md` and
  `SPECS.md` §9.
- `SPECS.md` §5: the Cortex-A53 row said "Expected" and "untested with
  paraxiom-pqc 0.2.0". It now says what was run on the two boards on
  2026-11-06 with 0.2.1, that there was no overrun on these runs at the
  default window, and what was not measured.

### Proofs: agreement for the next wire version, without the assumption wire 3.2 needs (2026-11-11)

- `lean/PQTGProofs/Agreement.lean`, three more theorems (8). In the next
  wire version a signature is made on a label, the algorithm identifier, a
  domain and the message. So: if a signature verifies for an algorithm, a
  domain and the hash of a field list, the holder of the key signed with
  that algorithm, for that purpose, and stands behind exactly those fields,
  or the hash has a collision. Nothing is assumed about what else the key
  signs. A signature made for another purpose, or with another algorithm,
  is refused.
- For wire 3.2 the corresponding theorem needs the assumption that the key
  signs nothing else that could be read as a digest. This is the formal
  reason for putting the purpose in the signed bytes.

### Proofs: the wire 4.0 handshake modelled before any code (2026-11-11)

- **New: 16 Verifpal models of the handshake designed for the next wire
  version**, `formal/pqtg-v4-*.vp`, with their outputs and a runner,
  `formal/run-v4.sh`. Results and limits:
  `formal/V4-HANDSHAKE-RESULTS-2026-11-11.md`.
- Within the tool's bound: the direction keys, the delivered key and the
  request stay confidential with the QKD key public, with the ML-KEM secret
  leaked, and when both signing keys and the QKD key leak afterwards; the
  server is authenticated; the offer, the chosen suite, the key mode and
  the server's parameters cannot be replaced on the path.
- Controls and mutants: with both inputs of the key schedule leaked
  everything is lost; each of four mutants that leaves one value out of a
  signature finds the attack on that value and nowhere else; without the
  check of the hello signature the server shares its keys with the
  attacker.
- One leaked direction key lets the attacker put a request into that
  session, as the design states for a session layer without a signature
  inside each message.
- Two families of models, because the full model with keys leaked in a
  later phase gave no verdict in 72 minutes: core models for what leaks
  (seconds each, saturated), full models for what can be changed on the
  path.
- No code changed. Wire 4.0 does not exist as code.

### Falcon-512 signature formats named correctly (2026-11-11)

- The correction of the signature length below called 809 bytes "the
  fixed-length encoding" and 666 "the maximum of the variable-length
  encoding". That was imprecise. Falcon-512 has three formats: compressed
  (variable length, at most 752 bytes), padded (666 bytes) and constant
  time (809 bytes: a header byte, a 40-byte nonce, 512 coefficients on 12
  bits). `paraxiom-pqc` produces the constant-time format, as its source
  shows. `Falcon.lean` now names the three and checks that the 809 bytes
  add up; `SPECS.md`, `docs/SIGNATURE-SUITES-2026-11-11.md`, the comment in
  `src/suite.rs` and the Lean headers say the same. The length itself, 809,
  was right and is unchanged.

### Proofs: three more Lean models are run against the code (2026-11-11)

- **New: `tests/lean_models.rs`.** A transcription of the Lean definitions
  on one side, the real functions on the other, on random inputs:
  - `Suites.lean` against `src/suite.rs`: whatever `choose_suite` chooses,
    the model chooses too; on a well-shaped offer the two agree exactly;
    the conclusions of the Lean theorems hold on the code's own answers;
    `signed_bytes` is the layout of the model.
  - `Transcript.lean` against `kdf::hash` and `crypto::transcript_hash`:
    they hash exactly the layouts the Lean file proves unambiguous.
  - `Symbolic.lean` against `derive_v3_session_key` and
    `derive_direction_keys`: the keys are the nested keyed hashes of the
    model.
- Seen to fail with the transcription changed in four places (the refusal
  of a foreign offer, the domain's length in the signed bytes, the order of
  the chain steps, the length prefix of the encoding).
- No code changed. The code refuses badly shaped offers that the Lean model
  of the choice does not look at; the test states that difference.

### Proofs: the Lean constants are compared with the code (2026-11-11)

- **New: `tests/lean_constants.rs`.** It reads the sizes out of the Lean
  files and compares each with what the code and the crypto library
  produce: an ML-KEM key, ciphertext and secret; a Falcon-512 key and
  signatures of several messages; an SLH-DSA key and signature; a sealed
  record and a signed frame; the suite and algorithm identifiers. Seen to
  fail with the earlier wrong Falcon-512 length (666) put back in one Lean
  file.
- `lean/PQTGProofs/Symbolic.lean`: three theorems for the key schedule
  designed for the next wire version, which is not built: both direction
  keys are out of reach if either input is secret, one leaked direction key
  does not give the other, and with both inputs the attacker computes the
  keys.

### Proofs: the key schedule against a symbolic attacker, and agreement on the signed fields (2026-11-11)

- **New: `lean/PQTGProofs/Symbolic.lean`**, 23 theorems. A symbolic
  attacker model (terms, and the rules by which an attacker computes new
  terms from what it holds) and the wire 3.2 key schedule in it.
  - Hybrid: the session key is out of the attacker's reach if the ML-KEM
    secret is secret, and also if the QKD key is secret.
  - Forward secrecy with respect to the signing keys: a recorded honest
    handshake and its frames stay out of reach after both Falcon-512 keys
    and the QKD key leak.
  - One direction's record key gives neither the other direction's key nor
    the session key. Another session's key does not help.
  - Positive controls: with the decapsulation key, or with both inputs, the
    attacker does compute the session key.
  - Limits, in the file's header: perfect primitives; HMAC must hide a
    secret message under a known key, which is a random-oracle or dual-PRF
    assumption and more than the PRF property; a statement about deduction
    from the messages of an honest handshake, not about every run under an
    active attacker; the ephemeral decapsulation key must be erased.
- **New: `lean/PQTGProofs/Agreement.lean`**, 5 theorems. If a handshake
  signature verifies, the signer stands behind exactly the fields the
  verifier used, or two different byte strings have the same hash. For the
  server's transcript signature, the client's hello signature, and both for
  one session. Hypotheses: unforgeability, and a signer whose key signs
  nothing else that could be read as such a digest. Wire 3.2 does not
  enforce the second in the signed bytes (the same key signs the session's
  frames); the next wire version does.
- `lean/PQTGProofs/Transcript.lean`: three more theorems, for the layout of
  `kdf::hash` and `kdf::prf`: under one domain constant the bytes determine
  every part, and two uses under different domain constants never give the
  same bytes.
- `docs/THREAT-MODEL.md` §5: forward secrecy was "Argued, not proved" and is
  now "Proved in a symbolic model"; rows added for the hybrid property, key
  separation and agreement, each with its assumptions. L3 reworded.

### Proofs: the hello replay guard, and a window one second too short (2026-11-11)

- **New: `lean/PQTGProofs/ReplayGuard.lean`**, 15 theorems, a model of the
  timestamp check and the replay guard of the v3 hello. For every sequence
  of presentations, a hello is admitted at most once when the guard
  remembers it for at least `2 × skew + 1` seconds plus the processing
  delay. The bound is exact: for every shorter window the file gives a run
  that admits one hello twice.
- **What it found.** The code remembers for `2 × skew` seconds. The
  timestamp check works in whole seconds, so a timestamp is acceptable for
  `2 × skew + 1` seconds. A hello first seen when dated exactly `skew`
  seconds ahead of the server can be admitted a second time during the
  last of those seconds. Cost: one QKD key and one encapsulation, no
  secret. Gateway and relay, and public main. This entry changes no code;
  the correction for the gateway is the first entry of this list.
- **New: `tests/replay_model.rs`** ties the model to the code. It runs the
  real `ReplayGuard` and the real `admit_hello_v3` against a transcription
  of the Lean definitions on random runs, checks the at-most-once
  conclusion, and plays the run that separates the two windows. The tests
  were seen to fail with the window shortened by a second and with the
  transcription changed in two places.
- `docs/THREAT-MODEL.md` §5: the row on mutual authentication now
  describes wire 3.2 (it said "server→client only", which is wire 2.1),
  and a row was added for the replay guard with its assumptions: a wall
  clock that is not set back, a bounded processing delay, no restart.

### Proofs: the older Lean files say what they check (2026-11-11)

- **The axiom is gone.** `kem_correctness_abstract` in
  `lean/PQTGProofs/Handshake.lean` assumed what it concluded and no theorem
  used it. `lean/Audit.lean` now runs in every build and fails it if a
  theorem rests on more than Lean's own three axioms; it was seen to fail
  on a planted axiom, an open proof and a proof by compiled code.
- **Names match statements.** 16 theorems of the size-check files were
  renamed because the name promised a security property and the statement
  was arithmetic (for example `sha3_256_collision_resistance`, which said
  that 256 / 2 = 128). The statements are unchanged.
- **Falcon-512 signature length corrected** in `Falcon.lean`,
  `Handshake.lean`, `Session.lean` and `SPECS.md`: 809 bytes, the
  fixed-length encoding `paraxiom-pqc` produces, not 666. The overhead of a
  signed frame is 841 bytes, not 698. `SPECS.md` also gave 7,856 bytes for
  an SLH-DSA-SHAKE-128f signature; it is 17,088.
- **New: `lean/PQTGProofs/Transcript.lean`**, 7 theorems. The
  length-prefixed transcript encoding is unambiguous: two handshakes that
  differ in a random or in any field give different transcript bytes. It
  replaces two theorems of `Handshake.lean` that modelled the transcript
  as a sum of numbers.
- `docs/THREAT-MODEL.md` §5: "Proved by test" is now "Tested"; the row that
  read "FIPS 203/204/205 parameter conformance, proved by Lean, 95 lemmas"
  now says what those files are (size checks on constants copied by hand)
  and rows were added for the record layer model, the suite rules and the
  transcript encoding. `lean/README.md` lists every file. No Rust code
  changed.

### Audit log: no second checkpoint right after a count-triggered one

- An event logged while a checkpoint triggered by the event count was
  being signed asked for another checkpoint, since the count of signed
  events moves only once the checkpoint is written. `notify_one` kept that
  request, so the checkpointer signed a second checkpoint at once, for
  just the events logged meanwhile. On the Kria under load (GitHub issue
  12, next entry) that doubled every count-triggered checkpoint: twice the
  signing work, and about 30 % on top of the event lines instead of 15 %.
- A wake-up by an event now signs only once `checkpoint_every` events are
  unsigned. The timer still signs whatever is unsigned, and
  `checkpoint_now` is unchanged. The line format and the vectors are
  unchanged.
- Test: `an_event_during_a_signature_waits_for_the_next_count` logs an
  event while a count-triggered checkpoint is being signed. Before the fix
  it found a third checkpoint; now it finds two, and the count still
  triggers the next one.
- GitHub main (d3ad323) still has the defect.

### Specs: audit checkpoints and log growth measured on the Kria (GitHub issue 12)

- `SPECS.md` §5 gets the first board measurements of the audit log, on a
  Kria KR260 (Cortex-A53 at 1.33 GHz), 2026-11-06, one run each:
  - 411 ms to sign one checkpoint (SLH-DSA-SHAKE-128f, median of 100,
    `benches/audit.rs`) and 26 ms to verify one;
  - the log's growth under two synthetic loads, with the gateway built
    from f47646a: 666 B per key request at a low load (198 requests in
    660 s, 70 % of the log in checkpoints) and 216 B per request at a busy
    one (4,000 requests in 150 s, doubled checkpoints included). The line
    sizes and the 300 s timer match §5, and `--verify-audit-log` exits 0
    on both logs.
- Found: a checkpoint triggered by the event count was followed 0.41 s
  later by a second one whenever an event arrived during its signature;
  the second covered the events logged meanwhile. In the busy run this
  happened to all four count-triggered checkpoints, and each second one
  covered 8 to 11 events, about 30 % on top of the event lines instead of
  15 %. The log still verified. Fixed in the entry above.

### Relay: one more stack copy of a shared secret wiped (R1-P6)

- When a COMMIT encapsulates to the peer's offer, the sealing path copied
  the shared secret into the material it absorbs after the record is on
  the wire, and left the original copy on the stack unwiped. That copy is
  now wiped at once, as the throwaway branch already did, so both branches
  do the same 32-byte wipe inside the COMMIT window. This is the copy the
  `relay-7` review named (R1-P6); it was the same in `relay-6`. Checked by
  reading the code; no test can observe a stack wipe.
- Not addressed: Rust moves still leave other copies, on the opening path
  and inside the ML-KEM calls, and an early error return skips the wipe of
  the absorbed copy. Memory hygiene stays partial, as `docs/THREAT-MODEL.md`
  T12 says. The wire is unchanged.

### Threat model: management access to the hosts is out of scope (O7)

- New out-of-scope item O7 in `docs/THREAT-MODEL.md`: who can log in to or
  administer a host, how, and the tools that install and update it.
  Whoever can do that controls the relay's identity key, its pad and its
  configuration. PQTG protects the data between relays, not the hosts;
  securing management access is the deployer's responsibility. The summary
  in `SPECS.md` now covers O1 to O7.

### Relay: the wire version is signed, and the first data record carries a spare offer (`relay-7`)

`relay-6` documented two gaps and left them open. Its wire version was under
no signature, so an on-path attacker could rewrite it, and only the record
type values kept the two layouts apart. And the race between the two
opening COMMITs could starve the first scheduled key change, from epoch 1 to
2, of fresh ML-KEM (Module-Lattice-Based Key-Encapsulation Mechanism)
material: when the peer's opening COMMIT happened to use an end's only
offer, the peer had no offer left for its next change. `relay-7` closes both
in one wire change. The small additions that cost nothing on the wire are
marked "Addition" below.

- Wire version `relay-7`. It does not interoperate with `relay-6` or any
  earlier relay version, at either end: an honest peer is refused at the
  version check, and a `relay-6` peer whose version was rewritten on the
  path is refused at the server's hello signature check. So both bench
  boards (the server and the client), the devnet relays, the RPC
  (remote procedure call) canary and the WAN (wide area network) relay must
  each be upgraded together with their peers. One end upgraded alone
  refuses every session and delivers no data.
- The version is signed. The client's version is a part of the hello digest
  the client signs, and both versions are parts of the transcript the server
  signs (`docs/KEY-SCHEDULE.md` §6). Each end still compares the peer's
  version with its own first, reading it before the rest of the hello, so an
  honest peer of another version still gets "relay version mismatch: peer
  offered ..., expected relay-7". A version rewritten on the path to the
  receiver's own is refused at a signature check: by the server before it
  reaches its backend or encapsulates, by the client before it decapsulates.
  Either way the end that refuses derives no key first. When the client is
  that end, the server has already answered and may have used one pad key,
  as in `relay-6` whenever a client drops a session right after the server
  answered.
- Addition: the transcript the server signs also covers both SLH-DSA
  (Stateless Hash-Based Digital Signature Algorithm) keys, the timestamp and
  the client's hello signature, so it covers every field of both hellos but
  its own signature; and each end refuses a hello with any byte after its
  last field, once the version check has passed. Two refusal texts now name
  what the signature covers: "relay hello signature does not verify under
  the presented falcon_vk (it covers the version)" and "relay server
  transcript signature did not verify (it covers both versions); refusing
  the session".
- Derivations: the hello digest and the transcript moved to `relay/v7/hello`
  and `relay/v7/transcript`, which replace the two `relay/v4` paths in the
  registry (still 20 paths; `kdf::RELAY_HELLO` and `kdf::RELAY_TRANSCRIPT`
  keep their names). The directional keys and the ratchet step keep their
  rules and their labels (`relay/v4/key/*`, `relay/v5/ratchet`); their
  input, the transcript, is new, so no `relay-7` key equals a `relay-6` one
  without a SHA3-256 (Secure Hash Algorithm 3, 256-bit output) collision.
  The gateway's derivations are untouched. Vectors: new
  `tests/vectors/relay-v7.json`, with a transcript of two different
  versions so that a swap shows. `tests/vectors/relay-v5.json` is kept
  frozen and only read: the generator recomputes every value in it from the
  `relay-5` rules, which shows the key and ratchet rules did not change.
- Record type values moved again, sharing none with `relay-6` (`0x10` to
  `0x23`) or `relay-5` (`0x00` to `0x05`): `0x30` DATA, `0x31` DATA with an
  empty offer slot, `0x32` DATA with an offer, `0x33` DATA with two offers,
  and `0x40` to `0x43` COMMIT, with the KEM (key encapsulation mechanism)
  flag `0x01` and the PHYSICAL flag `0x02`.
- The spare. The first data record of each direction (type `0x33`) carries
  two offers, the first and a spare. The spare stays valid only when the
  peer's opening COMMIT used the first offer ("offer first"); the peer then
  uses it at its epoch 1 to 2 change. Otherwise ("COMMIT first") both ends
  drop it, its key is wiped, and everything goes on as in `relay-6`. Both
  ends decide from the same fact, whether the peer's opening COMMIT carried
  the KEM flag. A COMMIT with the KEM flag uses the oldest valid offer its
  sender holds, and the receiver decapsulates under the key behind the
  oldest of its own; no record names its offer. The spare is a real offer in
  every session, so the record has the same size whatever the race did.
- With the default COMMIT window the binary practically always takes
  "COMMIT first": an end opens the peer's first offer only after it has
  sealed its own opening COMMIT (inferred from the code; all 58 opening
  steps logged each way on the boards on 2026-11-03 and 2026-11-04 took a
  physical key and no ML-KEM material). There the spare is always dropped,
  and the binary behaves inside as `relay-6` does. The spare fixes "offer
  first", which a window of 0, a library caller, or a future change of
  scheduling reaches.
- Addition: receivers enforce the slot schedule, each refusal before
  anything is spent: a record with two offers anywhere but as the first data
  record of its direction (R1), a first data record without two offers (R2),
  an offer that would make this end hold more than two valid offers of the
  peer's (R3), and, as before, a COMMIT with the KEM flag when this end has
  no valid offer outstanding (R4).
- Addition, the stop rule: once a direction has changed its offer accounting
  for a record, an error on that record ends the direction, and every later
  seal or open on it fails with "relay: this direction stopped after an
  earlier error", so a library caller that retries cannot make the two ends
  take different offers. A receiving direction that stops, or is dropped,
  wipes its end's offer keys and owes nothing more; from then on every key
  made for a slot is wiped at once, with the record sizes and the work
  unchanged. `splice` already stopped each direction at its first error, so
  the binary behaves as before; a library caller that retried after a late
  error now gets "stopped".
- Library API (application programming interface):
  `relay::relay_hello_digest` takes the version first, six arguments in all
  (`version`, `client_random`, `timestamp`, `kem_ek`, `falcon_vk`,
  `slh_dsa_vk`), where it took the last five. `relay::relay_transcript`
  takes twelve, in the order of `docs/KEY-SCHEDULE.md` §6
  (`client_version`, `client_random`, `timestamp`, `kem_ek`,
  `client_falcon_vk`, `client_slh_dsa_vk`, `hello_sig`, `server_version`,
  `server_random`, `server_falcon_vk`, `server_slh_dsa_vk`, `kem_ct`),
  where it took six (`client_random`, `server_random`, `kem_ek`, `kem_ct`,
  `client_falcon_vk`, `server_falcon_vk`). `relay::RELAY_VERSION` is
  `"relay-7"`. On a `DirectionalCipher` that met an error after its offer
  accounting changed, every later `seal`, `seal_opening_commit` and `open`
  fails with "relay: this direction stopped after an earlier error". A
  receiving `DirectionalCipher` that is dropped wipes the keys behind its
  end's offers, so a caller that drops its receiving half loses them.
  `offer_slots_sent` counts the first data record as two offers, and
  `ml_kem_operations` as two key generations.
- Sizes: the first data record of each direction is 1,184 bytes larger:
  2,657 bytes with up to 256 bytes of data (1,473 in `relay-6`), and 67,937
  with 64 KiB, now the largest record (`MAX_CONTROL_LEN` is 2,368). That is
  2,368 bytes more per session in all. Every other record, both hellos
  (3,009 and 2,905 bytes), and the record counts and nonces are unchanged.
- Cost: one more ML-KEM key generation per end per session, so two per
  session counting both ends: the spare's, made in every session and under
  every policy, even when the spare is void at once, so that the work shows
  neither the race nor the policy. It runs inline on the sending task, at the
  first data record, not inside a COMMIT window. Inside the windows there is
  no new ML-KEM or pad work, only small queue operations under the lock
  `relay-6` already takes there: marking the opening COMMIT sealed when it
  takes its offer, dropping a void spare (a 64-byte wipe), and, on a late
  refusal, which ends the direction, wiping up to two offer keys as it
  stops. Beyond that, healing after a memory compromise is `relay-6`'s, and
  every key change that `relay-6` makes fresh, `relay-7` makes fresh too;
  both rest on the argument in `docs/KEY-SCHEDULE.md` §6 and on the bounded
  checks below.
- What backs the claims:
  - The version binding, that a rewritten version gets past no signature
    check, is tested (`the_version_is_under_the_hello_signature`,
    `a_rewritten_client_version_is_refused_at_the_hello_signature`,
    `a_rewritten_version_is_refused_at_the_client_transcript_check`, and the
    known-answer tests of `relay-v7.json`) and symbolically checked: in
    Verifpal 1.4.10 models of the handshake with both versions
    (`formal/pqtg-relay-handshake-version-r7.vp`), no attack on either
    version was found at 1 session, at 2 sessions or saturated at 3, while
    the control (`relay-6`'s coverage) and the two mutants that each leave
    one version out of its signature found their attacks at every bound
    (`formal/README.md`); in the same runs both directional keys stayed
    secret at both ends. No attack found within that bound; not a proof.
  - That the end that refuses derives no key first, and that `relay-6` and
    `relay-7` never finish a handshake, are tested (the server's
    encapsulation count and the client's decapsulation count in the first
    two tests above, a genuine `relay-6` hello rewritten to say `relay-7`
    among their cases, and `a_relay6_client_is_refused_at_the_hello` and
    `a_relay6_server_is_refused_by_the_client`) and were seen in the run of
    the two binaries below. The Verifpal models do not cover them: they have
    the same version's signing form at both ends, and none of their queries
    asks what an end derives before it refuses.
  - The `relay-6` and `relay-7` binaries were run against each other on one
    Mac on 2026-11-05, in a scripted check outside the repository: through a
    forwarder, both ways round, honest and with the client's version
    rewritten in place, and with controls (`relay-6` with `relay-6`,
    `relay-7` with `relay-7`) that carried data both ways before and after.
    The server refused at admission every time, with the exact text
    expected; no byte came back; the backend saw no connection; the client
    application got no byte and saw the close within 12 ms; no ratchet step
    was logged; and both copies of the pad stayed byte for byte as they were.
    A start draws no pad key: the first is drawn by the first session's
    opening COMMIT.
  - The offer accounting is argued in `docs/KEY-SCHEDULE.md` §6. A model of
    it, searched under every interleaving of up to seven seals per end for
    five epoch shapes, gave no counterexample within that bound, which is
    not a proof; the code was checked against that model after every event
    at three seals per end, with its keys, a passive follower and the fresh
    changes compared with `relay-6`'s accounting (every change fresh here
    and not under `relay-6` was an epoch 1 to 2 change in "offer first").
    The two decisions about the spare that must each sit in one critical
    section were tested with the other direction of the same end acting
    before each acquisition of the link lock, and after the last, in each of
    their four halves. Tested, not proven.
  - Mutants, each run in a scratch copy of the tree against the tests named
    for it, not against the full suite: every one of the 46 the test plan
    lists (45 run in the build; the 46th, a transcript without the client's
    SLH-DSA key, run after review) made a test named for it fail, and so did
    8 more forms added after review (the two decisions about the spare split
    at other places, on the receiving side too, and a slot key kept in a race
    with the stop).
  - Timing: the in-repository timing tests pass on `relay-7` with its new
    record lengths: no overrun on these runs. The timing harness outside
    the repository knows `relay-6` sizes and was not rerun. For the board
    runs, see "Boards" below.
- Tests, in `src/relay.rs` unless named: new
  `the_version_is_under_the_hello_signature`,
  `a_rewritten_client_version_is_refused_at_the_hello_signature`,
  `a_rewritten_version_is_refused_at_the_client_transcript_check`,
  `kat_relay_v7_through_the_hello_structs`,
  `the_relay6_hello_digest_matches_the_frozen_vectors`,
  `a_hello_with_trailing_bytes_is_refused`,
  `a_later_version_with_an_extra_field_gets_a_version_mismatch`,
  `the_hellos_keep_their_sizes_and_the_version_offset`,
  `the_first_data_record_carries_two_offers`,
  `the_first_scheduled_change_is_fresh_in_both_race_outcomes`,
  `offer_accounting_model_holds_under_every_interleaving`,
  `the_kth_kem_commit_uses_the_kth_valid_offer_under_crossing`,
  `records_that_break_the_slot_schedule_are_refused`,
  `offer_keys_are_dropped_when_used_voided_stopped_and_at_session_end`,
  `healing_follows_relay6`, `a_direction_stops_after_a_late_error`,
  `offers_are_used_oldest_first` and `the_spare_decisions_are_atomic`; in
  `tests/kdf_kat.rs`, `kat_relay_v7_hello_transcript_keys_and_ratchet` and
  `kat_relay_v5_frozen`. Renamed and extended:
  `relay6_records_are_refused_under_the_right_key_and_nonce`,
  `a_relay6_client_is_refused_at_the_hello` and
  `a_relay6_server_is_refused_by_the_client`. Extended:
  `an_observer_sees_the_same_records_under_every_policy_and_opening_race`
  (the offer accounting against a model, and two more positive controls),
  `every_commit_costs_one_encapsulation_and_one_decapsulation` (now under
  Off, Preferred and Required), and the timing tests' record lengths.
- Boards (2026-11-06): `relay-7` replaced `relay-6` at both ends together,
  after a test pair on the boards. No overrun on these runs on the A53 at
  the default 100 ms window, in the test pair or on the installed relays:
  1 MiB echoes, 70,000 round trips across the epoch 1 to 2 boundary, and
  16 sessions opened at once, all intact. A margin probe at 10 ms had 2
  overruns, at the server, while it sealed opening COMMITs in the burst,
  the longest 22.5 ms; at 25 ms, none. Every opening step of the 98
  sessions read "with a physical key", so every session took "COMMIT
  first" and dropped its spare (inferred from those labels and the code).
  The setup and the details are in `docs/PHYSICAL-PAD.md`.
- Not done: the cost of ML-KEM on the Kria's Cortex-A53 processor, a wire
  capture of the first data record's timing under Off against Required, and
  a rerun of the timing harness.

### Signing faults: the stop survives a reboot (the fault record)

The stop on a signing fault (below) ended at the next reboot. systemd
forgets a unit's failed state at boot and starts an enabled unit again, so
a power cut, a reset, or an attacker who can cycle the power brought the
relay back; and on the boards, which run no audit log, the journal was the
only trace of the fault, which one board keeps in memory only. The
rule since 2026-11-05: "On a fault the relay also writes the fault record to a file on the
board's disk; the service refuses to start while that file exists, even
after a reboot, until someone reads it and removes it by hand."

- New environment variable `PQTG_FAULT_RECORD`
  (`signing::FAULT_RECORD_ENV`): the absolute path of the fault record.
  Unset or empty, nothing changes. It only names where the record goes: it
  can neither set the latch nor stop a running process.
- On a fault, right after the latch and before the ERROR line, the process
  writes the record there (`src/fault_record.rs`): a plain-text file with
  the time in UTC (Coordinated Universal Time), the process id, the
  version, the role, the signature, the algorithm, the kind, the cause and
  its Debug form, and the exit code, one field per line, then what
  happened and what to do. It goes first because
  it is the one trace that survives a reboot, and so that the ERROR line
  can say where it is. It is written durably and never over anything: a
  temporary file created new (mode 0600, so a symbolic link there is
  neither followed nor replaced), synced, hard-linked to its final name (a
  hard link never replaces an existing name, where a rename would), the
  temporary name removed and the folder synced. When anything already
  exists at the record's name, the record goes beside it, as `.1` up to
  `.99`. The step gets at most 2 seconds (`FAULT_REPORT_LIMIT`), like the
  ERROR line and the audit event, so a stalled disk delays the exit by at
  most about 6 seconds in all. The stop never waits on the record: one that
  cannot be written is reported in the ERROR line, and the process stops
  all the same.
- At startup, before the configuration is read, and so before any
  signature, connection or pad key, in every mode (gateway, relay server,
  relay client), `signing::check_fault_record_at_startup` lists the
  record's folder. While any entry there has a name that starts with the
  record's name (the record, one written beside it, a temporary file a
  crash left, a symbolic link even to nowhere, anything), the binary logs
  one ERROR line that starts with `SIGNING FAULT RECORD:` and exits with
  code 86. The line names up to three entries and counts the rest; it shows
  the first lines of an entry only when it is a regular file that begins
  with the record's first line, `PQTG signing fault record`, and of any
  other only what it is and its size, so that a variable naming the wrong
  place (a prefix of a pad's file name, say) cannot put a secret in the
  log; and it says when no entry shown begins like a record. It never
  follows a link it sees, opens only what it saw as a regular file, and
  removes nothing. With no record there, it proves that one could be
  written: it creates a test file in the folder, under a name that cannot
  start with the record's (`.pqtg-write-check-<process id>-<random>`),
  writes a line and removes it. Where that fails (another owner, a file
  system remounted read-only, a full disk) or takes over 2 seconds, and for
  a `PQTG_FAULT_RECORD` that is not an absolute path or whose file name
  leaves no room for the temporary name in 255 bytes, or a folder that
  cannot be read, the start stops with an ordinary error (exit code 1): a
  fault in that run could not be recorded. The commands that make no
  signature (`--generate-keys`, `--print-fingerprint`,
  `--verify-audit-log`, `--generate-pad`) do not check. The `relay_wan`
  example, in its server and client modes, and `relay_demo` make the same
  check before they sign.
- Exit code 86 now also means a start refused because a record exists.
  `tests/fault_stop_sources.rs` allows exactly two places in `src/` to ask
  for it, by name: the response to a fault (`stop`) and the refused start
  (`startup_check`).
- The record is not signed (a signature is exactly what the process must
  not make), and anyone with root or physical access can remove it:
  `docs/THREAT-MODEL.md` T15 lists its limits. What an operator does,
  removing the record by hand included: SPECS.md section 10.
- The board kit, from version 2026-11-05.1, sets `PQTG_FAULT_RECORD` in its
  relay unit, skips the unit while a record exists
  (`ConditionPathExists=!` and `ConditionPathExistsGlob=!`: systemd 252 and
  257 take a symbolic link to nowhere for no file under the first), lets
  the relay write the record's folder and nowhere else but its pad, and
  starts nothing while a record exists, whatever the flags.
- Two reviews of this change, the same day, found the kit's purge unsafe and
  the tests short; fixed here before the change was committed:
  - `uninstall.sh --purge` read the names of the state folder line by line,
    so a name with a line break that the relay's account planted in the
    record folder (where the running relay may write) steered root's erase
    onto any root-owned file with one name, outside the state folder; a
    name with terminal codes reached root's terminal raw; and a record
    written while the purge waited at its prompt was erased. Now the purge
    refuses (exit 4) while a record exists, stops the relay and looks
    again before it removes anything (exit 4 if a record appeared, or if
    the relay stopped on a fault during the run and left none), refuses
    (exit 1) while the record folder holds anything but records or any
    name in the state folder holds a line break, erases nothing in the
    record folder, and escapes every name it prints.
    `install.sh` and `update.sh` refuse (exit 1) while the record folder
    holds anything but records, and while a drop-in for the relay unit
    holds a setting that can undo the stop (an empty condition or
    `RestartPreventExitStatus=`, the variable unset or overridden, another
    command, other mounts).
  - No test ran the binary itself with a record: moving the startup check
    after the relay starts passed every test. `tests/fault_record_cli.rs`
    now does, and fails on that change and on the check removed.
  - The record's syncs and the record step's own 2-second limit were not
    tested: a source scan in `tests/fault_stop_sources.rs` now checks that
    the file is synced before it is linked and the folder after, and a
    child process with only the record's disk stalled checks the limit.
  - A record folder the relay could not write let it run with nothing to
    keep it stopped after a fault, and the startup check put the text of
    any file whose name started with the record's name into the log: the
    write test and the first-line rule above.
  - systemd 257 was seen to restart the relay after it was killed, while a
    record existed, without testing the unit's conditions: the binary's own
    check held. The docs no longer say that systemd skips the unit at
    every start, and they quote both wordings of `systemctl status`.
- New tests: in `fault_record::tests` (the variable; a record written
  under its name with nothing left beside it; an existing record kept and
  the next written beside it; symbolic links, to a file or to nowhere, at
  the record's name and at the temporary name, neither followed nor
  replaced; every final name taken; no folder; what the startup check sees
  and how it describes a link, a folder, a large file and terminal codes);
  in `signing::tests` (the record written before the ERROR line, which
  names it, with every field; a multi-line panic kept to one line per
  field; a record beside an existing one; the ERROR line for every outcome
  of the record, "not confirmed within 2 s" for a write that did not
  finish; a stalled write bounded; the startup check refusing with 86 on a
  record, a record beside it, a temporary file, a link and a folder,
  without following anything, and starting normally without one; a record
  path that triggers nothing by itself; an unreadable folder an error, not
  a start; and in child processes, with the production effects and a real
  record file: the record of each fault, a fault followed by a refused next
  start, a record beside the name and a temporary file refusing the start,
  a record path alone that lets the process start and sign, no record path
  and no record, the disk under the record stalled with the journal and
  the audit log, which still exits with 86 after about 6 seconds, and the
  record's disk stalled alone, which holds the exit up for 2 seconds and no
  more); the write test (a folder that cannot be written stops the start
  with exit code 1, never 86, and the test file is never named like a
  record) and the first-line rule (a file that is no record has its size
  shown, never its text); `tests/fault_record_cli.rs` (the binary itself:
  with a record and no configuration, exit 86 before the configuration is
  read, where exit 1 is the control without a record; as a standalone
  relay server and client with a pad, exit 86 before it listens or touches
  the pad, then a normal start once the record is gone, leaving nothing in
  the folder; without the variable, a record changes nothing; a folder it
  cannot write, exit 1); and in `tests/fault_stop_sources.rs`, the record's
  syncs. The other tests that run the binary remove `PQTG_FAULT_RECORD`
  from its environment, so that the shell's cannot leak in.
- No wire, key schedule, vector or dependency change.
- The library now builds on Unix targets only: `src/fault_record.rs` uses
  `std::os::unix` with no fallback, where every Unix-only call before it
  had one. The boards and continuous integration (CI) run Linux, and no
  other target is listed in SPECS.md.

### Signing faults stop the process (exit code 86)

`paraxiom-pqc` 0.2.1 (falcon-rs 0.3.1) checks every new Falcon-512 signature
against the public key before it returns it. When the check fails, it wipes
the signature and returns `PqcError::Sign("FaultDetected")`: failing hardware
or a fault attack corrupted the computation. Until now PQTG hid such a fault.
It wrapped it into an ordinary error; the gateway's per-connection line
printed only the outermost context, "Handshake failed", which blamed the
client; on the relay paths the error reached DEBUG lines that the default
filter (`pq_qkd_proxy=info`) hides; nothing was audited; and the next
connection signed again. (Release review of 2026-11-04.)

- One chokepoint, `src/signing.rs`, now makes every signature in the crate:
  the relay client's hello, the relay server's handshake transcript, the
  gateway's wire 2.1 and 3.2 handshake transcripts and its key responses
  inside a session, the wire 3.2 client hello and session requests (library
  API), and the audit log's SLH-DSA checkpoints. `tests/fault_stop_sources.rs`
  checks that nothing else in `src/` names a signer.
- On `Sign("FaultDetected")`, and on a panic inside the signer, and on
  nothing else, the chokepoint sets a process-wide latch first (from then on
  the process makes no signature of any kind), logs one ERROR line with the
  cause, the role and the signature, appends a `signing_fault` event to the
  audit log if one is running (written, flushed and synced; it requests no
  checkpoint, and none follows it), then exits with code 86,
  `FALCON_FAULT_EXIT_CODE`, without draining connections. The panic is there
  because falcon-rs panics when the state of its pseudo-random number
  generator (PRNG) is corrupted, and the per-connection task would otherwise
  catch that panic and let the process go on signing. Other signing errors
  stay ordinary errors: a malformed key gives `Sign("FormatError")`, as
  before, and `Sign("SizeError")` stays ordinary too. No configuration key,
  flag, environment variable or cargo feature reaches the stop
  (`PQTG_FAULT_RECORD`, above, only names where its record goes); the
  tests inject its effects and a fake signer instead. What an operator
  does: SPECS.md section 10. What it costs: `docs/THREAT-MODEL.md` T15.
- The ERROR line and the audit event get at most 2 seconds each
  (`FAULT_REPORT_LIMIT`), so a stalled journal or disk cannot keep a
  faulted process alive: it exits at most about 4 seconds after the fault
  (about 6 with the record, above).
- Under systemd, set `RestartPreventExitStatus=86` beside
  `Restart=on-failure`, or the supervisor undoes the stop. The board kit's
  relay unit does from kit version 2026-11-04.3; its update script rewrites
  the unit as well as the binary, and it and the install script refuse to
  restart a relay that stopped with 86 unless given `--after-signing-fault`.
  A reboot still started the relay again (systemd forgets the failed state
  at boot); the fault record, above, now keeps it stopped across reboots.
- The gateway's per-connection error line prints the whole cause chain
  (`{:#}`), at the same level as before. So do the relay's per-connection
  DEBUG lines and the "relay server exited" and "relay client exited" lines.
- An ordinary signing error now reads, for example, "Falcon-512 signing
  failed for the gateway's handshake transcript signature (wire 2.1):
  Sign(\"FormatError\")" instead of "Falcon sign: Sign(\"FormatError\")".
- Audit log: new event type `signing_fault`, reserved like `checkpoint` and
  `segment_start`, whose `kind` says `fault_detected` or `signer_panic`. The
  format, `--verify-audit-log` and `tests/vectors/audit-v1.json` are
  unchanged: the verifier reads the event as an ordinary line after the
  segment's last checkpoint (`tests/audit_verify_cli.rs`).
- No wire, key schedule, vector or dependency change.
- The fault is matched on the exact text `paraxiom-pqc` 0.2.1 gives
  falcon-rs 0.3.1's fault. No public input makes the real signer fault, so a
  test (`signing::tests::the_fault_text_was_read_from_these_dependency_versions`)
  fails when either version changes in `Cargo.lock`, to force a fresh read
  of both crates.
- New tests: in `signing::tests` (the classification; the whole response
  with a recording latch, log, audit sink and exit, in that order, for a
  reported fault and for a panicking signer, also inside a tokio task; that
  a latched chokepoint refuses without calling the signer; that an ordinary
  error changes nothing, with a fake signer and with the real one given a
  corrupted key; a signature finished after the latch is dropped; a fault
  or a panic that loses the race reports nothing; the time limit on a
  stalled report step; and the production effects in child processes,
  which exit with 86: the process-wide latch refusing every later Falcon and
  SLH-DSA signature, a panicking signer, no log subscriber, and a stalled
  journal and disk); in `audit::tests` (no checkpoint is requested or
  written after the fault line, and the verifier reads it); one test per
  module that each signing site names itself at the chokepoint; and
  `tests/fault_stop_sources.rs`, which also catches a signer taken as a
  value and a call on a line holding a URL, and counts the signer calls in
  all of `src/signing.rs` but its test modules.

### Relay: uniform, padded records (`relay-6`)

A capture of `relay-5` between two boards on 2026-11-03 showed that record
sizes leak what the encryption hides. Without decrypting anything, an
observer could tell whether a session used a physical key policy at all (Off
sent no opening COMMIT, so data started in epoch 0, which the nonce shows in
clear), whether each ratchet step used a physical key (its 16-byte id made a
COMMIT 16 bytes larger), whether a step used fresh ML-KEM material (a
1,088-byte ciphertext, and a new 1,184-byte offer only after a COMMIT that
had used one), and every message's exact length. `relay-6` closes that size
channel, and holds every COMMIT position to a fixed time window, so that the
timing there does not show the policy, a physical key's use or ML-KEM use
either, while the work fits inside the window. It does not hide the number
of records, the timing of the application's own traffic, or that the
traffic is a PQTG relay.

- Wire version `relay-6`. It does not interoperate with `relay-5` or any
  earlier relay version, so the devnet relays, the RPC (remote procedure
  call) canary and the WAN (wide area network) relay must each be upgraded
  together with their peers. An honest `relay-5` peer is refused at the
  hello, at either end. The version field is under no signature, so an
  on-path attacker can rewrite it and let the two ends finish a handshake
  with the same keys; each end then refuses the other's first record before
  using any of it (as too short, or as an unknown type), because the two
  versions share no record type value (`docs/KEY-SCHEDULE.md` §6). `relay-5`
  itself was never released; it ran on the bench boards.
- No derivation changed. `relay-6` keeps every label (`relay/v4/hello`,
  `relay/v4/transcript`, `relay/v4/key/*`, `relay/v5/ratchet`), and
  `tests/vectors/relay-v5.json` and `tests/kdf_kat.rs` are unchanged.
- Record layout, inside the encryption: type, control fields, a 4-byte data
  length, the data, zero padding. New type values: `0x10` DATA, `0x11` DATA
  with an empty offer slot, `0x12` DATA with an offer, and `0x20` to `0x23`
  COMMIT, with a KEM flag (`0x01`) and a PHYSICAL flag (`0x02`).
- Every direction opens with a COMMIT under every policy, Off included, so
  epoch 0 holds exactly one record everywhere. Under Off, or Preferred with
  no key ready, it carries no physical key and adds no secrecy; it is there
  so that every session looks the same. Every receiver, whatever its policy,
  now refuses anything else in epoch 0, and refuses data in the opening
  COMMIT; Required also refuses an opening COMMIT without a physical key.
- Every COMMIT is the same size: it always carries a 1,088-byte ML-KEM
  ciphertext field and a 16-byte key id field, zero-filled when unused, and
  its flags say which are real. A zero-filled field never reaches
  decapsulation or the physical key source.
- Offer slots: the end that opens a COMMIT puts a 1,184-byte slot in its
  next non-COMMIT record, holding an offer when one is owed and zeros
  otherwise. The first data record of each direction carries exactly one
  slot, which also stands for the peer's opening COMMIT, so both outcomes of
  the opening race look the same. Still at most one offer outstanding. When
  the peer's opening COMMIT used our first offer, our next offer can only go
  out in the slot that the peer's next COMMIT makes due, so that next COMMIT
  goes without ML-KEM material. An end settles the slot (and the offer) a
  COMMIT makes due as soon as the COMMIT has passed its checks, before it
  takes the physical key or decapsulates, and does both of those outside the
  lock its sending side takes: neither then moves the slot, and neither holds
  up the sending side, except where a pad's disk lock makes a draw at a
  boundary, with the pad's pool of keys drawn ahead empty, wait for a take
  at the same end. A COMMIT naming a key the source
  does not hold is therefore refused after its slot was settled (the epoch,
  the counter and the key source as they were); that end opens nothing more
  in that direction either way.
- Padding: the data area is Padmé (Nikitin et al., PETS (Privacy Enhancing
  Technologies Symposium) 2019) of the data length, with a floor of 256
  bytes (`PAD_FLOOR_BYTES`, `PADDING_SCHEME`). Record sizes, after the 4-byte
  length field in front of each record:

  | Data | `relay-6` | `relay-5` |
  |---|---|---|
  | 4 bytes | 289 | 33 |
  | 300 bytes | 337 | 329 |
  | 1,500 bytes | 1,569 | 1,529 |
  | 64,000 bytes | 65,569 | 64,029 |
  | 64 KiB (65,536 bytes) | 65,569 | 65,565 |

  The first data record of each direction carries 1,184 bytes more (its
  offer slot), and every COMMIT 1,104 bytes more than a data record, so the
  opening COMMIT is 1,393 bytes (45 in `relay-5` with a physical key). Above
  the floor the padding is under 6.25% (2,047 bytes at most, on 32,769
  bytes of data), and there are 129 padded sizes from 0 to 64 KiB. Small
  messages pay most: a 4-byte message costs 256 more bytes than before.
  `splice` still seals one record per read, of at most 64 KiB, so a message
  that is all there when it reads goes out as records of 64 KiB and a
  remainder, each padded, and one that arrives in pieces goes out piece by
  piece.
- The receiver refuses a record whose declared data length is over 64 KiB
  or does not match its padded area, whose padding is not all zeros, or
  whose unused fields are not all zeros, before it acts on anything in it.
- Library API: `DirectionalCipher::seal_opening_commit` returns
  `Result<Vec<u8>>`: it always seals a record now, where it returned `None`
  under Off and under Preferred with no key ready. `DirectionalCipher::seal`
  refuses anything in epoch 0 under every policy, and more than
  `MAX_DATA_BYTES` (64 KiB) of data, before it spends any slot, offer or
  key. New: `MAX_DATA_BYTES`, `PAD_FLOOR_BYTES`, `PaddingScheme`,
  `PADDING_SCHEME`, `padded_data_len` and
  `DirectionalCipher::offer_slots_sent`. `RekeyLink::new()` returns a
  `Result` (it makes the session's throwaway ML-KEM key pair, below), and
  `RekeyLink` no longer implements `Default` (the derived one never
  offered).
- Logs: a hash-only opening COMMIT, routine under Off, is logged at DEBUG,
  not WARN.
- Timing at COMMIT positions (added 2026-11-04, within `relay-6`; no wire
  change). Measured before it: from the server hello to each opening COMMIT,
  on a Mac with a pad (2026-11-03), a median of 12.7 ms at the client under
  Preferred and 12.3 ms under Required, against 1.15 ms under Off and 1.19
  ms with an empty pad, and at the server 8.2 and 7.8 ms against 0.35 and
  0.41 ms; on the boards (`relay-5`, Required) 3.7 to 4.0 ms at the server
  and 5.4 to 9.4 ms at the client. The time a COMMIT took showed the policy
  and, under Preferred, whether a step drew a key, and the same work changed
  where `splice` cut the following bytes and which record carried the next
  offer slot. Now:
  - Every COMMIT position takes a fixed window `D` at both ends, under every
    policy, Off included (`relay::CommitWindow`, `[relay] commit_window_ms`,
    default 100 ms, about ten times the slowest draw above, at most 10,000).
    The sender sends the opening COMMIT no earlier than `D` after `splice`
    starts, and a boundary COMMIT no earlier than `D` after the read that
    supplied its data returned, reading nothing meanwhile. The receiver
    delivers a COMMIT's data, and opens or delivers nothing after it, no
    earlier than `D` after the COMMIT was read in full; a record it refuses
    ends the session at that point too. Drawing and taking keys,
    encapsulating, decapsulating, sealing and ratcheting all happen inside.
    While the work fits, the times an end sends records and delivers data at
    COMMIT positions, the cuts after a COMMIT and the slot placement do not
    depend on the policy, a key's use, a pad that ran out, or ML-KEM use.
  - Bursts: at most two COMMIT positions have their window open at once in
    all of a relay's sessions (`DEFAULT_COMMIT_SLOTS`), under every policy,
    Off included. A COMMIT position, or a refused record, waits for a place
    before its window starts and keeps it until the window ends, however
    soon its work was done; places go in the order they were asked for, and
    a window that waited starts at the moment the window before it in that
    place ended, so the host's load does not build up over a burst. Before
    this (a review on 2026-11-04), a burst of sessions opening at once queued
    one write and `fsync` per session behind the pad's disk lock, inside
    their windows: on a Mac under heavy load, from about twelve sessions at
    once the windows overran under Required and Preferred and never under
    Off, so a burst (a reconnect after the link dropped, many local
    connections) told an observer the policy. Now the pad work in one window
    waits for at most two other writes and `fsync`s, and a burst waits for
    places the same way under every policy.
  - Work that runs past `D` (an overrun) sends the record, or delivers the
    data, at the end of the first whole number of windows the work fits in,
    so that step's timing shows how many windows the work took, not how
    long (before the review it went out as soon as the work was done).
    Overruns are counted per session (`Spliced::overruns`) and in total
    (`CommitWindow::overruns`) and logged at WARN with the time the work
    took. `commit_window_ms = 0` holds nothing, takes no place and is meant
    for tests; the relay logs a WARN at startup when it is set.
  - Constant ML-KEM work: each session makes a throwaway ML-KEM key pair and
    one ciphertext to it (`crypto::ThrowawayKem`); every COMMIT sealed does
    exactly one encapsulation (to the peer's offer, or else to the throwaway
    key), every COMMIT opened exactly one decapsulation (the real one, or
    else the throwaway ciphertext), and every offer slot one key generation,
    filled or empty. The throwaway outputs are wiped and go nowhere: not into
    a key, not into the offers in hand or what is owed, not onto the wire.
  - The work at a COMMIT runs on tokio's blocking pool, and the task that
    waits for it yields, so a write and `fsync` (or ML-KEM) holds up no other
    task's timers or network reads and writes. In the timing test, with the
    work done in place and both ends on one runtime, a 30 ms draw or take
    held up other tasks' reads and window timers by up to about 40 ms.
  - Pad: up to `ready_keys` (`[relay.physical]`, default 4, at most 64, 0
    for none) of this side's keys are drawn ahead by a thread of the pad's
    own, each erased on disk and flushed before it enters the pool, and held
    in memory (`Zeroizing`), in a ring of slots allocated once; a key's slot
    is wiped when it leaves, and every slot when the pad fails or is
    dropped. A draw takes from the pool with no disk work and without
    waiting on the thread's; with the pool empty (always at the first draw
    after a start, and during a burst, when the thread draws nothing while a
    draw or a take waits for the disk) it draws from the file as before. A
    take still erases and flushes before it returns, and waits for at most
    one of the thread's draws. The thread starts at the first draw (so
    checking the configuration erases nothing), ends once its side is used
    up or the pad has failed (a read, write or sync error on the thread
    stops the pad, as one anywhere else does), and is stopped and joined
    when the pad is dropped. `PhysicalPad::remaining` counts the pool's keys
    as still left, and so do the WARN lines for a side running low and
    running out. Keys in the pool when the relay stops are lost, never
    reused; the peer keeps its copies of them, unused, so the two copies of
    a stream no longer match slot for slot (`docs/PHYSICAL-PAD.md`, bench
    procedure).
  - Costs: about `2D` added to each connection's first exchange (the window
    at the sender of each opening COMMIT, then at its receiver); a pause of
    about `D` at each end of a direction at every epoch boundary, every
    65,536 records; about `K` windows for a burst of `K` sessions to open,
    since every opening takes a window at each end in each direction, and a
    wait of that order for the COMMIT positions of the relay's other
    sessions meanwhile, since they share the places; up to
    `ready_keys` pad keys of the restarted relay's own side lost per restart;
    and a little ML-KEM work a real step might not need:
    one key pair and ciphertext per session, one encapsulation per COMMIT
    sealed and one decapsulation per COMMIT opened that use the throwaway
    key, and one key generation per empty slot. Plus one thread per pad, a
    hand-off to the blocking pool at every COMMIT, and a connection that ends
    on a refused record closing `D` after that record arrived, not at once.
  - Library API: new `CommitWindow` (with `with_slots` and `slots`),
    `DEFAULT_COMMIT_WINDOW`, `MAX_COMMIT_WINDOW`, `DEFAULT_COMMIT_SLOTS`,
    `splice_with` and `Spliced`; sessions share places only through clones
    of one `CommitWindow`, as a relay server's or client's sessions do;
    `RelayServer::with_commit_window` and `RelayClient::with_commit_window`
    (and `commit_window`); `DirectionalCipher::ml_kem_operations`;
    `crypto::ThrowawayKem`; `PhysicalPad::with_ready_keys`, `ready_keys` and
    `pooled`, `DEFAULT_READY_KEYS` and `MAX_READY_KEYS`. `splice` and
    `splice_with_idle_timeout` hold COMMIT positions to the default window.
    `PhysicalPad::open` keeps no pool until `with_ready_keys` says so; the
    binary's configuration gives it 4 by default.
- What still shows (`docs/THREAT-MODEL.md`, T14): the handshake's sizes and
  timing, the number of records and, away from COMMIT positions, their
  timing, each record's epoch and counter (in clear in the nonce, and a
  function of the record count under the fixed schedule), each record's
  padded size, the windows themselves and the wait for places in a burst
  (both the same under every policy), and every overrun, as a whole number
  of windows. The sizes are the same for the same record data lengths and
  the same interleaving of the two directions, and the windows keep the
  sender's work at a COMMIT from changing the cuts and the slots after it,
  while the work fits. Out of scope: network jitter, other load on the host,
  processor cache effects, and what someone on the host can watch (the
  pad's refill thread writes and flushes the file after keys are used).
- Tests: an observer-equivalence test runs five scripted sessions in both
  directions (message sizes from 0 to 64 KiB, and a 100,000-byte message cut
  as `splice` cuts one that is all there at once, with epochs of three
  records) under Off, Preferred with keys, with none and running out
  mid-session, and Required. Three of the scripts are the same traffic in
  three orderings of when the first offer arrives (both outcomes of the
  opening race among them), one seals a COMMIT while a slot is due, and one
  opens two COMMITs before the next data record. It asserts that every run
  of the same traffic shows the same nonces and lengths, that every record
  follows the slot rule as the test states it on its own, that the runs
  differ inside, and that restoring a variable-size COMMIT or dropping the
  empty offer slot would break the equality. Each of the following, made to
  the code, fails at least one test: those two changes; a COMMIT that drops
  a due slot (when it carries a physical key, ML-KEM material, or anything);
  a slot that follows only the COMMITs that did, or did not, use our offer;
  a slot for the opening COMMIT; an offer owed after every COMMIT; an offer
  in a refused record stored; a seal that draws its key, or spends its slot,
  before it refuses; a second opening COMMIT; and, for the receiving side,
  the physical key taken under the lock, the slot settled after the key, or
  the key behind our offer taken after it (a test holds `take_key` at a gate
  and seals from the other direction meanwhile). Unit tests of the padding
  (values, bounds over every length to 64 KiB, and the rule as worded in
  `docs/KEY-SCHEDULE.md`), of malformed records, of the epoch 0 rules under
  every policy at both ends, of a zero-filled field never reaching
  decapsulation or the key source, of `relay-5` hellos refused at both ends
  and `relay-5` records refused under the right key and nonce, and of the
  record sizes above. Existing tests are updated where every direction now
  opens with a COMMIT.
- Tests for the timing changes: `relay::tests::timing::commit_positions_take_the_same_time_under_every_policy`
  runs two ends on tokio runtimes of their own with an observer on the
  encrypted path and applications writing on a fixed schedule, key sources
  that take 30 ms per draw and per take, an 80 ms window and epochs of three
  records, under Off, Preferred, Preferred out of keys and Required: every
  frame and delivery around the opening COMMITs and a boundary each way
  comes within 10 ms of Off (lateness against the window and the
  applications' own write times, the least of five runs, a run the host
  pushed past the window set aside at most three times), nothing goes
  before its window ends, the frames are the same, and with the window at 0
  the same work shows (the positive control).
  `a_burst_of_sessions_waits_for_places_the_same_way_under_every_policy`
  opens eight sessions at once on key sources whose draws and takes run one
  at a time, 15 ms each: no overrun, every delivery within 20 ms of Off,
  and, as the positive control, overruns under Required and none under Off
  with a place for every window. `a_burst_of_sessions_over_real_pads_does_not_overrun_the_default_window`
  opens sixteen at once over two copies of a pad, at the default window and
  places, with and without a pool: no overrun.
  `an_overrun_is_counted_and_logged` checks the count per session and in
  total, the WARN line, and that an overrunning record goes out at the end
  of a whole number of windows. `every_commit_costs_one_encapsulation_and_one_decapsulation`
  counts the ML-KEM work on all four kinds of COMMIT and on filled and empty
  slots, by the cipher's counters and where `src/crypto.rs` calls the ML-KEM
  primitives, once each has returned (test builds only), and checks the
  epoch keys against the key schedule and every unused field on the wire.
  `running_out_with_a_pool_behaves_as_without_one` runs a
  pad dry under Preferred and Required with and without a pool. The pad's
  unit tests check, with a stand-in file whose syncs on the refill thread
  can be held or made to fail, that a key enters the pool only once its
  erasure is flushed, that a draw from the pool does no disk work and waits
  for none, that a take waits for at most one of the refill thread's draws,
  that keys left in the pool stay erased and are never handed out by a
  reopened pad, that the thread stops on drop and ends once its side is
  used up, that a failed write or sync on the refill thread stops the pad,
  wipes the pool and ends the thread, that the WARN lines for a side
  running low and running out come at the same hand-outs with a pool as
  without one, that a key's slot in the pool reads zero once the key is
  handed out, and that running out with a pool is running out without one.
  Each of the new and changed tests above was seen to fail with the
  property it checks taken out of the code (the places, the rounding of
  overruns, the refill thread's error handling and exit, the pool's count
  of keys left, the ML-KEM work, the wipe of a pooled key's slot).
  `spliced_sessions_ratchet_with_a_pad_at_every_boundary` and
  the binary's pad test now run with a pool and check the new exact relation
  (each copy erased the keys its end sent and drew ahead, and the keys it
  took); the other pad tests open their pads without one. Configuration
  tests cover `commit_window_ms` and `ready_keys`.

### Relay: physical keys in the ratchet (`relay-5`)

On the wire, `relay-6` (above) supersedes this version; its derivations and
policies carry over unchanged, and its record layout does not.

The relay ratchet can now absorb a key from a physical link at each epoch
boundary, beside the fresh ML-KEM secret it has absorbed since `relay-3`. An
epoch key that took both stays secret as long as either one does.

- Wire version `relay-5`. A ratchet step is now `HMAC-SHA3-256(k(n),
  D[relay/v5/ratchet] ‖ len ‖ be32(n+1) ‖ len ‖ fresh ‖ len ‖ physical)`,
  either input empty when absent; the length prefixes keep the two inputs
  apart. The handshake derivations are unchanged. A `relay-4` peer is refused
  at the version check, so all relays upgrade together.
- Library API: `relay::ratchet_step` takes the physical key as a fourth
  argument.
- Two new record types: a COMMIT with an ML-KEM ciphertext and a 16-byte key
  id (`0x04`), and a COMMIT with a key id only (`0x05`). Only the id travels;
  the key never crosses the relay connection.
- Keys come from a `PhysicalKeySource`, this end of a link to one peer: each
  end sends from its own stream and finds the peer's keys by id; single use,
  non-blocking, one source per link for every session with that peer in
  either role. `RelaySession::use_physical_keys` sets the source and a policy
  after the handshake: `Off` (the default, no change in behaviour),
  `Preferred` or `Required`.
- `Required`: each direction closes epoch 0 with a physical key before any
  data, so no data rests on the handshake key alone (only the empty opening
  COMMIT, which names the key, is sealed under it). The sender fails closed
  when no key is ready; the receiver accepts nothing in epoch 0 but that empty
  opening COMMIT, and refuses any later COMMIT without a physical key. With
  Required at both ends this keeps the session's integrity even if ML-KEM is
  broken during it; each end's policy governs only what that end accepts.
- `Preferred`: the same when a key is ready, with a WARN and no physical key
  otherwise, and the receiver accepts COMMITs without one. When a key was
  ready at the start it protects recorded data against a later ML-KEM break,
  but not the session's integrity against a break during it. See
  `docs/KEY-SCHEDULE.md` §6.
- Fixed a race that `relay-3` and `relay-4` already had: a COMMIT that did not
  use our ML-KEM offer (hash-only, and now physical-only) made us send a new
  offer and drop the key behind the old one, so a COMMIT crossing it in
  flight was decapsulated under the wrong key and the session failed. Now a
  new offer is sent only once the peer has used the last one.
- `DirectionalCipher` now wipes its own copy of the epoch key when dropped.
  The AES round keys inside its cipher still hold the key: the `aes` crate is
  built without its `zeroize` feature (`docs/THREAT-MODEL.md` T12).
- Every relay server, with or without physical keys, now dials its backend
  after admitting the client and before sending the server hello, and the
  dial counts against the 10-second handshake timeout (it had no timeout
  before). A backend that cannot be reached therefore fails the handshake:
  the client gets no server hello, and no session forms, so with physical
  keys neither end draws one. Dialling after the server hello, as before,
  let the client spend its opening key while the server, closing at once,
  never took it: with a pad, that key stayed in the server's copy for good.
  No change to the wire format.
- The binary takes physical keys from a pad file, a bench stand-in for a
  physical link (next section); no source for a real link ships yet. Epochs
  still count records (65,536 per epoch), so after the opening COMMIT a
  quiet link reaches its next physical key slowly.
- Vectors in `tests/vectors/relay-v5.json` (the four shapes of a step)
  replace `relay-v4.json`. Verifpal models `formal/pqtg-relay-ratchet-link*.vp`.

### Relay: a pad file as a bench stand-in for a physical link

Two relays can now run `relay-5` with physical keys, Required or Preferred,
from a pad: a file of random keys written once and copied to both ends. A pad
is not a physical link. Its keys are only as secret as the file and every
copy of it; it is for exercising the physical key path on a bench. No change
to the wire format, the key schedule or the record types. See
`docs/PHYSICAL-PAD.md`.

- `physical_pad::PhysicalPad`, a `PhysicalKeySource` backed by a pad file.
  Format version 1: magic `PQTG-PAD`, version, a random 16-byte pad id, n
  keys per side, then side a's n keys and side b's, 32 bytes each. Each end
  is one side and sends from that side's stream. A key id is the pad id's
  first 11 bytes, the side (`a` or `b`) and the index (big-endian u32); an
  end refuses an id from another pad, from its own stream, past n, or
  already used.
- Single use survives restarts and crashes, on storage that honours `fsync`
  and writes an aligned 32-byte block whole (`docs/PHYSICAL-PAD.md`): before
  a key is returned its slot is overwritten with zeros and the file is synced
  (`fsync`), and a zeroed slot counts as used. The sending cursor resumes at
  the first non-zero slot. The tests check that order against a stand-in for
  the file; what a disk does across a power cut is argued, not tested.
  An exclusive lock keeps a second relay process from opening the same copy;
  the lock is advisory, so other programs can still read or write the file.
  After a read, write or sync error the pad hands out no more keys. Erasing
  on use gives forward secrecy at the level of the file only (flash storage,
  copy-on-write file systems and backups can keep old bytes, and a key whose
  COMMIT the other end never opened stays in the other end's copy).
- WARN once when fewer than 10% of this side's keys remain, and once when
  none do.
- Configuration: an optional `[relay.physical]` table with `pad`, `side`
  (`"a"` or `"b"`) and `policy` (`"required"` or `"preferred"`); absent, the
  relay uses no physical keys, as before. Checked at load: the pad opens for
  reading and writing, gives no permissions to group or others (0o600 or
  stricter), has a valid header, and is not locked by another relay process.
  A pad is one link with one peer, so it is refused on a server with more
  than one `authorized_clients` entry or with `allow_any_client`, on a client
  with `allow_unpinned`, and with the relay off. Any other table under
  `[relay]` is refused at load (`Config::parse`), so a name misspelt after
  `relay.`, such as `[relay.phyiscal]`, stops the relay instead of running it
  without physical keys. A misspelling before the dot, such as
  `[relays.physical]`, makes a separate top-level table, which is still
  ignored, as are keys that are not tables, such as `enabled` in the deploy
  examples.
- `RelayServer::with_physical_keys` and `RelayClient::with_physical_keys`;
  each session attaches the source right after its handshake, before
  `splice` seals the opening COMMIT.
- Every connection the relay client accepts spends one key from each side
  when its handshake completes, whether or not it carries data, so health
  checks and port probes on the client's listening port spend keys too
  (`docs/PHYSICAL-PAD.md`, "Running out, and sizing").
- `pq-qkd-proxy --generate-pad <path> --pad-keys <n>` writes a new pad from
  the operating system's random source, with mode 0o600, refuses to
  overwrite a file, and prints the pad id and n.
- Tests: unit tests of the pad (both directions, refused ids, the width of
  the pad id check, restarts, zeroed slots, running out and its two log
  lines, concurrent senders, damaged headers, a pad larger than the
  generator's 2,048-slot chunk, the lock, the generator, no keys after a
  read or write error, and the order erase, sync, return against a stand-in
  file), of the configuration (a misspelt table included), of the policy
  `use_physical_keys` sets, and of the command. End to end over TCP
  (Transmission Control Protocol) with two copies of one pad: a relay server
  and a relay client under Required with three connections; each end's
  policy, each Required end facing a Preferred peer that sends it data in
  epoch 0; a backend that cannot be reached; the binary itself, run as a
  relay server and a relay client in two processes; and a spliced session
  with small epochs, so later boundaries draw keys too. They check on disk
  which keys each copy erased.
- `File::try_lock`, used for the lock, needs Rust 1.89 or later.
