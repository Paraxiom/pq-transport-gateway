# Pad file: a bench stand-in for a physical link

*Introduced 2026-11-03 with `relay-5`; the relays now speak `relay-7`. Neither
`relay-6`, which padded their records, nor `relay-7`, which signs the wire
version and puts a second offer in each direction's first data record,
changed anything about the pad's format. Keys drawn
ahead of need (the pool) added 2026-11-04. Implemented in
`src/physical_pad.rs`, configured by `[relay.physical]` (`src/config.rs`),
written by `pq-qkd-proxy --generate-pad`. Tests: `src/physical_pad.rs`,
`tests/physical_pad.rs`, and `spliced_sessions_ratchet_with_a_pad_at_every_boundary`
in `src/relay.rs`.*

The relay ratchet of PQTG (the Post-Quantum Transport Gateway) can absorb,
at each epoch boundary, a 32-byte key that both ends of a physical link hold,
beside the fresh ML-KEM (Module-Lattice-Based Key-Encapsulation Mechanism)
secret it already absorbs (`docs/KEY-SCHEDULE.md` §6). A pad lets two relays
run that path on a bench before any link is wired in: a file of random keys,
written once and copied to both ends.

**A pad is not a physical link.** Its keys come from the operating system's
random source on the machine that wrote it, and they are only as secret as
that file and every copy of it: whoever reads a copy before a key is used
knows that key. A pad shows that the relays handle physical keys correctly
from end to end (key ids, single use, the policies, running out, crashes); it
says nothing about how secret the keys of a real link would be. As with any
physical key, a pad key enters the ratchet through a pseudorandom function,
so what it adds is computational (`docs/KEY-SCHEDULE.md` §3). No strength
is claimed for a pad key, nor for the keys of any link
(`docs/THREAT-MODEL.md`, O8).

## Format, version 1

```
offset      length  field
0           8       magic, the eight characters "PQTG-PAD"
8           4       format version, big-endian, 1
12          16      pad id, random, never all zero
28          4       n, keys per side, big-endian, at least 1
32          32 n    side a's keys, key i at 32 + 32 i
32 + 32 n   32 n    side b's keys, key i at 32 + 32 n + 32 i
```

The file is exactly `32 + 64 n` bytes, so every key slot is 32-byte aligned.
A slot of 32 zero bytes is a used key; the generator never writes one. A
file of any other length, magic or version, with an all-zero pad id, or with
n = 0, is refused when it is opened.

Each end of the link is one side, `a` or `b`, and sends from that side's
stream; it receives from the other side's. The two streams never share a
key, so the two directions of the link never do either.

## Key ids

The 16-byte id that travels in a COMMIT record, inside the authenticated
encryption, names a key without being part of it:

```
bytes 0..11   the first 11 bytes of the pad id
byte  11      the side whose stream holds the key: 0x61 ('a') or 0x62 ('b')
bytes 12..16  the key's index in that stream, big-endian, from 0
```

An end refuses, and logs at WARN with the reason:

- an id from another pad (two random pad ids share their first 11 bytes with
  probability 2^-88);
- an id naming its own stream, which would let one key serve both
  directions (the log asks whether both ends are configured as the same
  side);
- an index past n;
- a key already used.

The relay then refuses the COMMIT and ends the session
(`docs/KEY-SCHEDULE.md` §6).

## Single use, across restarts and crashes

Every key taken from the file, this end's own (handed out at once, or put
in the pool of keys drawn ahead, next section) or the peer's key an id
names, is taken under the pad's disk lock and in this order:

1. read the slot; if it is all zero the key was used, so skip it (when
   sending) or refuse it (when receiving);
2. overwrite the slot with zeros;
3. `fsync` the file;
4. only if steps 2 and 3 both succeeded, let the key read in step 1 go on:
   to the relay, or into the pool.

Why no key can be returned twice:

- A key leaves the file only once its slot is zero on stable storage. Every
  later read of that slot sees zeros and hands nothing out: in the same
  process (the operating system's cache holds the zeros), and after a
  restart or a crash (the disk does).
- A crash before step 3 completes means the key was never returned, so
  nothing used it. After the restart the slot still holds the key, or zeros,
  and either way it is handed out at most once from then on.
- A crash after step 3 loses the key unused: the slot reads zero, so it is
  skipped. A lost key is never reissued.
- Within a process, keys leave the file one at a time under the disk lock,
  the sending cursor only moves forward, and the pool hands each key it
  holds out once, so concurrent sessions each get a different key. Across
  processes, the pad takes an exclusive lock on the
  file (`flock`) when it opens it, and a relay refuses to open a copy
  another process has locked, so two relays can never read one slot before
  either has erased it. The lock is advisory: it binds only programs that
  take it too. A backup agent, `cp` or an editor can still read or rewrite
  the pad while the relay runs. The lock goes with the process, so a crash
  leaves nothing to clean up.
- On open, the sending cursor resumes at the first non-zero slot of this
  side. Correctness does not depend on where it starts: a used slot reads
  zero wherever the cursor begins.
- After a read, write or sync error the pad hands out nothing until the
  relay restarts, rather than use a key whose erasure is in doubt; the keys
  in its pool, though properly erased, are wiped and lost too. Under
  Required, sessions then fail closed.
- The receiving end enforces single use on its own: it refuses an id it has
  already taken. So if one end's copy were replaced by an older one, a
  session fails for every key that end reissues and the other end had taken.
  A key whose COMMIT the other end never opened (see the next section) is
  different: the other end still holds it, so it is accepted when it comes
  again, and it feeds a second session with no warning. The two epoch keys
  it fed stay unrelated, because each session starts from its own handshake
  key, but the key was used twice.

Two assumptions sit under this:

- `fsync` returns only once the data is on stable storage. Storage that
  reports a flush it has not done can bring an erased key back after a power
  cut, and no software on top of it can tell.
- An aligned 32-byte write lands whole or not at all. Storage that writes
  each sector whole gives this, since an aligned 32-byte slot never straddles
  a sector. If it failed while a crash interrupted an erasure, the
  half-erased slot would be handed out once after the restart; it would not
  match the peer's copy, so the session would fail at its first data record,
  but data sealed in that epoch would rest on the handshake key and on
  whatever was left of that key.

The tests check the order of the four steps against a stand-in for the file,
which records what was on stable storage when a key was returned, or put in
the pool. What a disk does across a power cut is argued above, not tested.

Each key costs one small write and one `fsync`. This end's own keys are
drawn ahead of need by the pad's refill thread (next section), except the
first after each start and any drawn while the pool is empty, which are
drawn at the COMMIT, inside the sending end's window; the peer's keys are
taken when a COMMIT names them, on tokio's blocking pool, inside the
receiving end's COMMIT window (`docs/KEY-SCHEDULE.md` §6, "Timing at
COMMIT positions"). How long an `fsync` takes depends on the storage. A pad
never waits for key material to arrive: when this end's stream is used up
it returns none at once.

## Keys drawn ahead

Without a pool, a draw at a COMMIT writes and flushes the file on the
relay's record path, which takes time that handing out a key held in memory
does not. With `ready_keys` above 0 (`[relay.physical]`, default 4, at most
64), the pad keeps a pool of up to that many of its own side's keys, drawn
ahead:

- Each key is erased on disk and flushed (steps 1 to 3 above) before it
  enters the pool, and is held in memory (`Zeroizing`) until it is handed
  out. The pool is a ring of slots allocated once, at its full size; a key
  is copied in when it enters and copied out when it leaves, and its slot is
  wiped then. When the pad fails or is dropped, every slot is wiped.
- A draw takes the oldest key in the pool, with no disk work, and never
  waits on the refill thread's disk work. With the pool empty it draws from
  the file itself, as a pad without a pool does; it then waits for at most
  the one draw the refill thread may have under way. Keys are handed out in
  the order of the stream either way.
- A take (the peer's key, by id) still reads, erases and flushes its slot
  before it returns, and waits for at most one of the refill thread's draws:
  the pool's lock is never held during disk work, the disk lock is held for
  one slot at a time, and the refill thread starts no draw while a draw or a
  take waits for the disk.
- So during a burst of sessions, each taking the peer's key, the refill
  thread refills almost nothing: once the pool is empty, every draw goes to
  the file, and every draw and take waits its turn at the disk lock. The
  relay keeps that queue short: at most two COMMIT windows are open at once
  in all its sessions (`docs/KEY-SCHEDULE.md` §6, "Timing at COMMIT
  positions"), each doing at most one draw or take.
- The refill thread is started by the first draw, so a pad that is opened
  and closed again, as the relay's check of its configuration at startup
  does, erases nothing, and neither does a relay that never carries a
  session. That first draw, after every start, comes from the file. The
  thread ends once its side is used up or the pad has failed (after a read,
  write or sync error on the thread itself, as on any other), and is
  stopped, and waited for, when the pad is dropped.
- Keys still in the pool when the relay stops are lost: erased on disk,
  never handed out, so never reused. The peer keeps its copies of them,
  unused (next section). So each stop of the relay costs up to `ready_keys`
  keys of this end's side.

With `ready_keys = 0` there is no pool and no thread: each key is drawn from
the file when it is needed, as before 2026-11-04. The pool is a means of
keeping a COMMIT's work short, not the guarantee: the COMMIT window hides
the work either way, as long as it fits.

## Forward secrecy, and its limits

Erasing on use gives the pad forward secrecy at the level of the file: once
both ends have used a key, neither copy holds it, so a copy stolen later does
not reveal it. That stops at the file:

- On flash storage (SD (Secure Digital) cards, eMMC (embedded MultiMediaCard),
  solid-state drives) an overwrite usually goes to a new place in the chip,
  and the old bytes can stay readable there until the device reuses it.
  Copy-on-write file systems, and file systems that journal file contents,
  likewise keep the old block for a while. Snapshots and backups keep whole
  copies of the pad.
- A key one end used whose COMMIT the other end never opened stays in the
  other end's copy for good: it is never named again, so never used and
  never erased there. That happens when the connection is cut, or an end
  crashes, between the two. Whatever was sealed under that key then rests on
  that copy staying secret, as well as on ML-KEM. (A backend that cannot be
  reached does not cause it: the relay server reaches its backend before it
  answers the client, so the handshake fails before either end draws a
  key.)
- Until it is used, every key is in both copies, so whoever reads a copy
  knows every key still to come. Epoch keys then rest on ML-KEM alone, as
  they would with no pad at all.
- Up to `ready_keys` of this end's keys sit in the relay's memory, already
  erased from its copy, until they are used: whoever can read the relay's
  memory reads them. When the relay stops they are lost from this end, but
  the peer's copy keeps them for good, since they are never named and so
  never taken there. They protected nothing, so a copy stolen later reveals
  nothing that was sealed, but the advice after this list applies to them
  as to every unused key.
- The machine that generated the pad holds a copy unless it is deleted.

So: generate the pad on one of the two machines, copy it to the other over a
channel you trust, and delete every other copy, including any left on a
machine used for the transfer. Do not stage a pad in a folder that syncs to
a cloud service or is backed up. Never restore an older copy of a pad: if
one end's copy is restored, most of its sessions fail, but a key the other
end never took is accepted a second time (see above); if both are, used
keys are reused silently. To start over, generate a new pad.

## Running out, and sizing

Each session (one TCP (Transmission Control Protocol) connection through the
relay pair) draws one key from each side's stream when it opens: each
direction closes epoch 0 with a physical key before it carries any data. It
draws one more per direction every 65,536 records that direction sends.
Reconnects and redials draw keys too. Each relay also erases up to
`ready_keys` of its own side's keys ahead of need, from its first session
on, and loses them each time it stops (see "Keys drawn ahead"): with the
default of 4 and one restart a day, about 1,500 keys a year per side.

The keys are drawn as soon as the handshake completes, whether or not the
connection then carries anything. So each connection to the relay client's
listening port spends one key from each side once its handshake completes,
including health checks, port probes and reconnect loops that send no data.
Keep that port on loopback, reachable only by the application it serves,
and do not health-check it by connecting to it. A session that fails still
spends what it drew: under Required, once one side has run out, each new
attempt still spends a key from the other side's stream before it fails. A
backend that cannot be reached costs nothing: the relay server reaches its
backend before it answers the client, so the handshake fails before either
end draws a key.

The relay logs at WARN once when fewer than one key in ten is left on its
side, and once when none is left; keys in the pool count as left until they
are handed out. With none left, a session that needs one fails under the
Required policy and goes on without one under Preferred
(`docs/KEY-SCHEDULE.md` §6). A pad of 100,000 keys per side is 6,400,032
bytes.

## Configuration

```toml
[relay]
commit_window_ms = 100               # optional; every COMMIT position takes this long

[relay.physical]
pad = "/etc/pq-qkd-proxy/link.pad"   # this end's copy
side = "a"                           # "b" at the other end
policy = "required"                  # or "preferred"; the same at both ends
ready_keys = 4                       # optional; keys drawn ahead, 0 to 64
```

`pad`, `side` and `policy` are required, `ready_keys` is optional (default 4,
0 for no pool, at most 64), and an unknown field is refused. So is any
other table under `[relay]`, so a name misspelt after `relay.`, such as
`[relay.phyiscal]`, stops the relay at startup instead of leaving it to run
without physical keys. A misspelling before the dot, such as
`[relays.physical]`, makes a separate table that is still ignored; the
startup line naming the pad (step 5 below) is the check. Without the table
the relay uses no physical keys, as before. At load the relay
checks that the pad opens for reading and writing, gives no permissions to
group or others (0o600, or stricter), has a valid header, and is not locked
by another relay process; that `side` and `policy` are valid; and that the
pad has one peer:

- a server with a pad must name exactly one client in `authorized_clients`,
  and must not set `allow_any_client`;
- a client with a pad must pin its server (`pin`), and must not set
  `allow_unpinned`;
- a pad with `relay.mode = "off"` is refused.

One copy serves one relay process. A node that both accepts from a peer and
dials it runs a relay server and a relay client, two processes, so each of
those two connections needs a pad of its own: two pads for that pair of
nodes.

## Bench procedure

The goal: two relays on two lab boards (an AMD Kria KR260 and a
second board, both aarch64 Linux), physical keys Required, one pad between them.

1. Build `pq-qkd-proxy` for each board, with Rust 1.89 or later (the pad's
   lock uses `File::try_lock`), and on each run
   `pq-qkd-proxy --generate-keys`, then `pq-qkd-proxy --print-fingerprint`.
   The client's fingerprint goes in the server's `authorized_clients`, the
   server's in the client's `pin`.
2. On one board, write the pad:
   `pq-qkd-proxy --generate-pad /etc/pq-qkd-proxy/link.pad --pad-keys 100000`.
   It prints the pad id. The file is created with mode 0o600, and an existing
   file is never overwritten.
3. Copy it to the same path on the other board over a channel you trust (for
   example `scp -p`, which keeps the mode), and keep no other copy.
4. Configure the server board with `side = "a"` and the client board with
   `side = "b"`, both with `policy = "required"`. The rest of each file is as
   in `examples/deploy/relay-server.toml` and `relay-client.toml`.
5. Start both. Each logs the pad id at startup: it must be the same at both
   ends. Each also logs how many keys it draws ahead, how long every COMMIT
   position takes, and how many may be open at once. Each connection then
   logs, at each end, a
   `RATCHET send epoch 0 -> 1 before any data` line and a
   `RATCHET recv epoch 0 -> 1` line, each ending `with a physical key`. With
   a COMMIT window above 0 that is practically always what they read: an end
   opens the peer's first ML-KEM offer only after it has sealed its own
   opening COMMIT (inferred from the code, and what every opening step
   logged on the boards on 2026-11-03 and 2026-11-04 read;
   `docs/KEY-SCHEDULE.md` §6, "Offer slots"). `with fresh ML-KEM material
   and a physical key` there would mean the peer's offer came first, which a
   window of 0 or a library caller can reach. A `COMMIT window overrun` WARN
   line means the work at a COMMIT took longer than the window, and its
   timing showed; raise
   `commit_window_ms` until none appear, with bursts of connections as well
   as single ones.
6. After the run, compare the two copies stream by stream; with a pool they
   do not match slot for slot. In each side's stream, the copy at the end
   that sends from it has erased a run of keys from the start: every key
   that end sent, the keys still in its pool, and the keys its pool held
   each time that relay stopped (lost, never used). The other copy has
   erased exactly the keys it took, those named by the COMMITs it opened;
   the keys lost to a stop, and any whose COMMIT it never opened, stay in
   it, unused (see "Forward secrecy, and its limits"). So after
   a run with the default pool of 4 and no restart, each stream shows up to
   4 more keys erased in the sending end's copy than in the other, and each
   restart of the sending relay adds up to 4 more. With `ready_keys = 0`
   both copies erase the same keys.

If a session fails, the WARN lines name the cause: both ends set to the same
side, two different pads, or a side with no keys left. A pad that another
relay process has locked, or that gives group or others any permission,
stops the relay at startup with an error instead.

## First run on the boards (2026-11-03)

The relay server ran on the second board (side a) and the relay client on the KR260
(side b), over a home LAN, with policy Required at both ends and a pad of
2,000 keys per side.

- Ten connections ran: bulk echoes, a plaintext marker and two ping-pongs.
  Each one ratcheted from epoch 0 to 1 with a physical key, in both
  directions, before any data. All data came back intact.
- Both ping-pongs crossed 65,536 records. Both directions then ratcheted
  from epoch 1 to 2 with fresh ML-KEM material and a physical key, without
  reconnecting. 70,000 four-byte round trips took 27.0 s.
- Both copies of the pad ended with the same 12 slots erased on each side.
  That was `relay-5`, before the pool: with the default pool of 4 the
  sending end's copy of each stream now shows up to 4 more (step 6 above).
- A capture on the server's network port showed no plaintext and no TLS.
  Records are not padded, though, so their sizes reveal:
  - the handshake (3,009 and 2,905 bytes);
  - each ratchet and its kind;
  - whether a physical key was used, because its 16-byte id makes a COMMIT
    16 bytes larger: the opening COMMIT was 45 bytes, where one without a
    key would be 29;
  - each message's exact length.

  Under Required, the physical-key signal tells an observer nothing. Under
  Preferred, it marks the epochs that had no physical key. Making every
  COMMIT the same size would close that; it is a wire change.

That wire change is `relay-6` (`docs/KEY-SCHEDULE.md` §6), which closes the
size channel the capture showed. Every session opens with a COMMIT under
every policy; every COMMIT is the same size (1,393 bytes with up to 256
bytes of data), with its ML-KEM ciphertext field and its key id field
zero-filled when unused; ML-KEM offers travel in slots of a fixed schedule,
filled or empty; and every message is padded (Padmé, above a 256-byte
floor). For the same cuts of the application's bytes into records and the
same interleaving of the two directions, the record count, lengths and
nonces are then the same whether the policy is Off, Preferred or Required,
whether a physical key or an ML-KEM offer was in hand, and whichever end's
first record arrived first.

Sizes were not the only channel. Drawing a key from a pad means writing the
file and calling `fsync`, which takes time that a zero-filled field does
not, and so does taking one. On a Mac with a pad, through a logging
forwarder (`relay-6`, 2026-11-03), the median time from the server hello to
each opening COMMIT was 12.7 ms at the client under Preferred with a pad and
12.3 ms under Required, against 1.15 ms under Off and 1.19 ms with an empty
pad; at the server, 8.2 and 7.8 ms against 0.35 and 0.41 ms. On the boards
(the `relay-5` capture above, Required, four connections) the server's
opening COMMIT came 3.7 to 4.0 ms after the server hello and the client's 5.4
to 9.4 ms (client times include the network and the hello's checks). So the
time before the opening COMMIT told a physical-key policy from Off, and
under Preferred the time a boundary took could tell whether it drew a key.
The relay also reads the application's next bytes only once it has sent the
previous record, so bytes written while it drew a key went out together,
and the number and sizes of the records after a COMMIT, and which record
carried the next offer slot, could show the same things.

Since 2026-11-04 every COMMIT position takes a fixed window at both ends,
under every policy (`[relay] commit_window_ms`, default 100 ms, about ten
times the slowest draw above): the sender sends each COMMIT no earlier than
the window after the start (the opening COMMIT) or after the read that
supplied it (a boundary), and reads nothing meanwhile; the receiver delivers
a COMMIT's data, and anything after it, no earlier than the window after
the COMMIT arrived. The draw, the take and the ML-KEM work, which is now the
same on every path, all happen inside, off the relay's worker threads. The
pool above keeps a draw off the disk while it holds a key; the first draw
after a start, and any draw while the pool is empty, still reads, erases
and flushes its slot inside the window, as every take does. At most two
windows are open at once in all of a relay's sessions, each keeping its
place until it ends, so a burst of sessions queues at most a few flushes
inside any one window, and waits for places the same way under every
policy; without that, on a Mac under heavy load, a burst of about twelve
sessions or more overran the windows under Required and never under Off
(review of 2026-11-04). While the work fits inside the window, the time a
COMMIT takes no longer shows the policy, a key's use, a pad that ran out, or
ML-KEM use, and neither do the cuts or the slots after it
(`docs/KEY-SCHEDULE.md` §6). Work that runs past the window (a slow card
under load, say) shows again, rounded up to a whole number of windows; the
relay counts each such overrun and logs it at WARN with the time the work
took. The price is about twice the window on each connection's first
exchange, a pause of about the window at each end at every epoch boundary,
and about one window per session when many open at once. Nor do `relay-6`
and `relay-7` hide the handshake, the number of records, or the length of
what each read returned to within its padded size (`docs/THREAT-MODEL.md`,
T14). Both carry more bytes than `relay-5` for small messages (a 4-byte
message becomes a 289-byte record, where it was 33), and their COMMIT
windows add their pauses, so the round-trip time above does not carry over.
`relay-7` also makes each direction's first data record 1,184 bytes larger
than `relay-6` does (2,657 bytes with up to 256 bytes of data), for its
second offer. The window's default comes from the measurements above.
`relay-6` ran on the boards from 2026-11-04 to 2026-11-06, with no overrun
at the default window, one session at a time and in a burst of 16 sessions
opened at once. `relay-7` has run on them since 2026-11-06, after a test
pair showed no overrun at the default window there (next section).

## `relay-7` on the boards (2026-11-06)

Setup: `relay-7` (commit f47646a) at both ends, the server on the second board
(side a, as a service) and the client on the KR260 (side b, started by
hand); policy Required at both ends; one pad of 100,000 keys per side; up
to 4 keys drawn ahead; every COMMIT position 100 ms, with at most 2 open at
once. Of these settings, only the wire version is signed and compared
between the two ends. The policy, the window and the pool are each end's
own, and each end applies its own policy to the COMMITs it receives.

- First, a test pair: a second server and client with fresh identities and
  a test pad of 2,000 keys per side, run before the installed relays were
  changed. At the default window, 5 echoes of 1 MiB, 70,000 four-byte round
  trips across the epoch 1 to 2 boundary, and 16 connections opened at once
  all came back intact, with no overrun at either end.
- Shorter windows, as a margin probe: no overrun at 25 ms. At 10 ms, 2 at
  the server, both while sealing its opening COMMIT during the burst of 16
  (11.4 and 22.5 ms), and none at the client. `relay-6` at 10 ms, on
  2026-11-05, had 3, all while opening a received COMMIT during the burst,
  the longest 15.2 ms. That is one run each, so the difference shows
  neither a gain nor a loss.
- Then the installed relays, upgraded together: the same three runs, 22
  sessions, all data intact. Every session ratcheted from epoch 0 to 1 with
  a physical key in both directions, and the ping-pong, in both directions
  too, from epoch 1 to 2 with fresh ML-KEM material and a physical key.
  Neither end logged an overrun.
- In all 98 sessions (22, 27 and 27 in the test pair at 100, 25 and 10 ms,
  and 22 on the installed relays), every opening step at both ends read
  `with a physical key`. So every session took "COMMIT first", and the
  spare was dropped in each (inferred from those labels and the code; no
  log line names the spare).
- The installed relays' pad: in each stream, the sending end's copy erased
  27 more keys, the 23 it sent (22 opening COMMITs and one epoch boundary)
  and the 4 of its pool; the other copy erased exactly those 23 (step 6
  above).

No overrun on these runs on the A53. The relay logs a duration only for an
overrun, so the work at every other position is known only to fit its
window, and the wire timing was not captured on the boards.
