# The gateway gives WireGuard its preshared key: models and results (2026-12-09)

Added to this repository on 2026-12-10, on top of 3.1.0; not in a release. The program:
`pqtg-wgkey` (`src/wgkey.rs`, `docs/WIREGUARD-KEY.md`).

**The models came first, from a prototype, on 9 December 2026.** They were written against a
later relay handshake than the one 3.1.0 ships, which is not released. On 10 December the two
base models that contain the relay's handshake (`pqwg-handoff.vp`, `pqwg-joined.vp`) were set on
the handshake of `relay-4`, the one this version ships, as `pqtg-relay-handshake-clientauth.vp`
writes it; the variants were written again from them and all 19 were run again, the nine expected
to hold also saturated. Every result code is the same as on 9 December. The tables below are those
of 10 December. Sections 1 and 2 are otherwise as they were written before the program existed.
What ties the program to them is in section 3.

## The idea

WireGuard is not post-quantum by itself. Its handshake keeps one slot for that: an optional
preshared key, mixed in last (`wireguard.com/protocol`, read 2026-12-09: "If an additional
layer of symmetric-key crypto is required (for, say, post-quantum resistance)"). A helper
beside the gateway draws a 32 byte key at one site, sends it to the other site through a
relayed connection, and each end gives it to its own WireGuard. It does so again every
minute, each time over a new relay connection, so each key travels under its own ML-KEM
exchange. The gateway's protocol does not change.

A round has four messages inside the relay's session: the key (A to B), a tag of it (B to A),
"commit" (A to B), then B gives the key to its WireGuard and answers "applied", then A gives
the key to its own.

## What was run, outside this repository

On 2026-12-09, with a prototype helper in Python beside that later, unreleased relay, unchanged:

- one run in two Linux containers on one computer met its 8 expectations of 8, written
  beforehand (13 renewals of 13 in step, tunnel up, no wait over 2.5 s between two ping
  answers; a wrong key at one end stops the tunnel 180 s after its last good handshake; one
  renewal through the gateway's link, which runs beside the tunnel, brings it back);
- one run against a real OPNsense 26.7 in a virtual machine met its 5 expectations of 5
  (10 renewals of 10 in step through OPNsense's interface for programs; a ping every 50 ms
  across three renewals lost nothing).

The first try against OPNsense failed nine rounds of nine, through the test's own virtual
network: site B took each new key and site A could not. That state, B ahead of A, is what
the Lean file below is about. Not run: a real link, a VLAN, two firewalls kept in step,
traffic forwarded between two networks during a key change.

## 1. Symbolic models (Verifpal 1.4.10, active attacker)

Three base models; the variants are written from them by `make-wg-variants.py`, so a variant
cannot drift from its base. 19 models. Run: `sh formal/run-wg.sh`, a few seconds each.

| Base model | What it describes |
|---|---|
| `pqwg-wireguard-psk.vp` | WireGuard's handshake with its preshared key, as its protocol page describes it. The key is simply held by both ends. |
| `pqwg-handoff.vp` | One round of the helper: the relay's shipped handshake (`relay-4`, as in `pqtg-relay-handshake-clientauth.vp`), then the four messages under the session's two keys. |
| `pqwg-joined.vp` | The two in one run: the key WireGuard mixes in is the very value that travelled through the relay. |

Result codes: one letter per query in order (`c` secrecy, `a` authentication), `0` holds, `1`
attack found.

### The joined model

Queries in order: the data; the preshared key; the data key at A; the data key at B; the first
data packet comes from A; WireGuard's second message comes from B.

| Model | What the attacker gets | 2 sessions | Saturated |
|---|---|---|---|
| `pqwg-joined.vp` | nothing | `c0c0c0c0a0a0` | unchanged, search exhausted at 3 sessions |
| `pqwg-joined-harvest.vp` | after the run: the four Curve25519 private keys (static and ephemeral, both ends) and both gateways' long term signature keys | `c0c0c0c0a0a0` | unchanged, exhausted at 3 |
| `pqwg-joined-dh-now.vp` | during the run: the four Curve25519 private keys | `c0c0c0c0a0a0` | unchanged, exhausted at 3 |
| `pqwg-joined-kem-broken.vp` | during the run: the relay's ML-KEM secret; Curve25519 untouched | `c0c1c0c0a0a0` | unchanged, exhausted at 3 |
| `pqwg-joined-kem-broken-dh-later.vp` | both | `c1c1c1c1a0a0` | control, not run |

Reading. Recording the tunnel today and breaking Curve25519 later gives nothing, in this
model, even with both gateways' identity keys. With the relay's ML-KEM broken the preshared
key falls, as it must, and the data holds: the tunnel is then as good as WireGuard alone,
never worse. The data falls only when both are broken.

### WireGuard with a preshared key, alone

Queries in order: the data; the data key at A; at B; the two authentications.

| Model | What the attacker gets | 2 sessions | Saturated |
|---|---|---|---|
| `pqwg-wireguard-psk.vp` | nothing | `c0c0c0a0a0` | unchanged, exhausted at 3 |
| `-dh-later` | after the run: the four Curve25519 private keys | `c0c0c0a0a0` | unchanged, exhausted at 3 |
| `-dh-now` | during the run: the same | `c0c0c0a0a0` | unchanged, exhausted at 3 |
| `-nopsk-dh-later` | no preshared key (a public value), and after the run the four Curve25519 private keys | `c1c1c1a0a0` | control |
| `-nopsk-leaked-dh-later` | the same, the key private then leaked | `c1c1c1a0a0` | control |
| `-psk-known` | the preshared key is public; Curve25519 holds | `c0c0c0a0a0` | not run |
| `-psk-leaked-now` | the same, the key private then leaked | `c0c0c0a0a0` | not run |
| `-psk-later` | after the run: the preshared key; Curve25519 holds | `c0c0c0a0a0` | not run |
| `-psk-later-dh-later` | after the run: the preshared key and the four Curve25519 private keys | `c1c1c1a0a0` | control |

Reading. `-nopsk-dh-later` is WireGuard alone against the attacker who records: the data
falls. That is what the key adds. `-psk-later-dh-later` says a key kept on a disk is worth
protecting for as long as the traffic it covered matters. On OPNsense this is concrete: its
interface for programs saves the configuration at each change and keeps the one before, so
22 renewals left 22 keys in its history (seen on 2026-12-09). A helper for OPNsense should
give WireGuard the key at run time only.

### The hand-off alone

Queries in order: the key at A; the key at B; then each of the four messages of a round can
only come from the other gateway.

| Model | What the attacker gets | 2 sessions | Saturated |
|---|---|---|---|
| `pqwg-handoff.vp` | nothing | `c0c0a0a0a0a0` | unchanged, exhausted at 3 |
| `-ids-later` | after the run: both gateways' long term signature keys | `c0c0a0a0a0a0` | unchanged, exhausted at 3 |
| `-tag-public` | the tag of the key, which the helper writes in its log | `c0c0a0a0a0a0` | not run |
| `-kem-broken` | during the run: the relay's ML-KEM secret | `c1c1a1a1a1a1` | control |
| `-nopin` | neither gateway holds the other's key beforehand (no `--pin`, no `--client`) | `c1c1a1a1a1a1` | control |

### What is known already, and what is new

WireGuard's handshake has proofs by its authors and others (`wireguard.com/formal-verification`,
read 2026-12-09: Tamarin, by Donenfeld and Milner; computational proofs by Dowling and
Paterson, and by Lipp with CryptoVerif; a ProVerif model from Noise Explorer). That page says
nothing of the preshared key or of quantum attackers. The table "WireGuard with a preshared
key, alone" restates in this folder's tool a property that is WireGuard's own design. What is
new here is the hand-off and the joined model. No published proof of that combination was
looked for: not claimed as a first.

### Honest scope

- Symbolic and bounded: ideal primitives, two sessions per end, three in the saturated runs.
- Models, not code. The mapping is at the top of each model.
- Verifpal 1.4.10 has missed an attack when a value was `knows public` and found it when the
  value was private and leaked (`upstream/VERIFPAL-ISSUE-2-*.md`). The verdicts that used the
  public form were asked again in the other form: same answers.
- In the model the tag is a perfect hash of the key. In the prototype it was the first 32 bits
  of a SHA3-256 of a 256 bit random key: it narrows the key by at most 32 bits. An argument in
  words, not a result of the tool.
- Left out: what a gateway and its own WireGuard say to each other on the site's network;
  WireGuard's sealed copy of the initiator's public key, its two flood protection fields and
  its running hash; the relay's SLH-DSA keys and the timestamp of its hello (public values),
  left out as in the relay's own models; the steps of the relay's record keys, one every
  65,536 records, which a round of a few short records does not reach.
- One round per model. Rounds are independent because each opens a new relay connection; that
  is by construction and is not checked here.
- These questions were written the afternoon of the trial, after its results were known. The
  controls are what keeps them honest.

## 2. The order of a round (`lean/PQTGProofs/WireGuardKey.lean`)

WireGuard holds one preshared key per peer; if the ends differ, the next handshake fails. The
file models the rounds (five steps; a lost message, a timeout, a crash, a failed step are
steps that do not happen) and proves the four statements below. It imports nothing. Checked on
10 December 2026 with Lean 4.27.0, the version this folder names (`cd lean && lean
PQTGProofs/WireGuardKey.lean`): no error, no `sorry`, and `#print axioms` lists only Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) for its six theorems. The
whole folder was not built on that day.

| Theorem | Statement |
|---|---|
| `a_never_ahead` | Whatever was lost, timed out or failed, A's WireGuard never holds a newer key than B's. |
| `in_step_after_apply` | Right after A gives its WireGuard the key of a round, both ends hold that key. |
| `clean_round_repairs` | From any state in which B holds no key of a round A has not started, one round with nothing lost puts the ends in step. |
| `short_difference_unseen` | If the ends differ for 54 s or less, WireGuard has a handshake attempt after the repair and before it refuses data. |

What this says to build (built since, section 3):

1. A failed round is tried again within seconds. The prototype waited for the next round, 60 s
   later; the bound is 54 s.
2. When B has applied and A has not, A finishes alone with the key it drew.
3. One round at start, after any restart.

## 3. The program, and what ties it to the models (written 2026-12-09, evening)

`pqtg-wgkey`: `src/wgkey.rs`, `src/bin/pqtg-wgkey.rs`, `docs/WIREGUARD-KEY.md`. The three things
of section 2 are in it: a failed try is tried again after 2 s, 4 s, then every 8 s; when B has
applied and A's own step fails, A keeps the key and finishes alone (the log says "applied
alone"); a round runs at start.

| Model | What ties the code to it | How |
|---|---|---|
| `WireGuardKey.lean`, statements 1 to 3 | `tests/wgkey_model.rs`. The real two ends of a round are driven through random runs: messages delivered, connections cut with what they carried, timeouts, a WireGuard that refuses the key, a command that reports a failure after WireGuard took the key, restarts of either helper, connections that reach B out of order. After every event, what the code did is read as a state of the model: the move must be one of the model's five steps or no move, the invariant must hold, and each stand-in for WireGuard must hold the key of the round the model says. Every run ends with one clean round, which must leave both with the same key. | By running, not by proof |
| the same | Four deliberate breakages of the code, each caught by those tests: A applies before B's answer; A forgets the key B holds when something fails; B says "applied" when its WireGuard refused; B applies on the key alone, without "commit". | Controls, run once on 2026-12-09 on the copy the program was written in, not kept as tests and not run again here |
| `WireGuardKey.lean`, statement 4 | `three_tries_at_their_longest_fit_the_bound` in `src/wgkey.rs`: three tries at a whole round, each at its longest, the two waits between them and A's own step add up to 49 s, under the 54 s. | Arithmetic on the program's constants |
| `pqwg-handoff.vp`, `pqwg-joined.vp` | The same four messages in the same order, inside one relayed connection per key. | By reading. No test ties them: the secrecy and the origin of the messages are the relay's, and for the helper the relay is a connection |

Where the program differs from the prototype the models were written from:

- A fifth message, "failed", from B to A in place of "applied", when B's WireGuard did not take
  the key. **The symbolic models do not have it.** It travels in the same session as the four
  others. Its effect at A is that A applies nothing and starts a new round, which is also what a
  cut connection does.
- The tag's domain string, the names of the JSON fields, and round numbers taken from A's clock
  so that they rise across restarts. Nothing in the models depends on these.

Tests over real sockets, with a stand-in for WireGuard that can refuse (`tests/wgkey_loopback.rs`):
B applies before A in every round; A finishes alone when its own step fails; a new round follows
when B cannot apply; the relay out of reach then back; B's "applied" lost on the way, which
leaves B ahead until the first retry; the program itself between two commands; no key in any
log.

A trial with a real WireGuard, outside this repository, the same evening: two Linux containers on
one computer, the kernel's WireGuard, the later relay unchanged, this program in place of the
prototype. One run met its 8 expectations of 8, written beforehand: 12 renewals of 12 in step; a
round at start and after a restart; with A's own step made to fail, B ahead for 6.0 s and A
finishing alone with the same key; with B reporting a failure after its WireGuard took the key, a
new round 2.3 s later; with the relay out for 17.8 s, the two ends still in step and a round 3.7 s
after its return; a wrong key put by hand repaired by the next round; no wait over 2.5 s between
two ping answers in any phase. Not on a real link, not on OPNsense.

**On this line, 2026-12-10.** The program as it is here differs from that evening's in two places:
it draws its key from the operating system's random source and computes its tag with SHA3
directly, where the copy it was written in goes through one module for both. Its tests pass here
(13 in `src/wgkey.rs`, the tag's known answer among them; 6 in `tests/wgkey_model.rs`; 7 in
`tests/wgkey_loopback.rs`), and so does the rest of this repository's suite with it (`cargo test`
ended with 0, no test failed, none ignored). The same trial was run again with this program and the relay that
3.1.0 ships: one run met its 8 expectations of 8 (12 renewals of 12 in step; B ahead for 6.0 s
when A's own step was made to fail; a new round 2.0 s after B's reported failure; the relay out
for 18.6 s and a round 3.1 s after its return; no wait over 2.5 s between two ping answers). A
round took 24 ms (median) against 230 ms the evening before: the two relays differ in what they
do when a connection opens.

## Not done

- A check of the program by proof (Kani, Verus). What ties it to the Lean model is tests.
- The "failed" message in the symbolic models.
- A run on a real link, behind a firewall, or on OPNsense, with this program.
- A computational proof.
- Many peers, renewal in both directions at once, two gateways at one site.
- A review by anyone outside.
