# The gateway gives WireGuard its preshared key

*Added 2026-12-10, on top of 3.1.0; this branch carries it on 3.1.3. Not in
a release. Implemented in
`src/wgkey.rs`, run by the program `pqtg-wgkey`
(`src/bin/pqtg-wgkey.rs`). Tests: `src/wgkey.rs`, `tests/wgkey_model.rs`,
`tests/wgkey_loopback.rs`. Models: `formal/pqwg-*.vp`,
`lean/PQTGProofs/WireGuardKey.lean`,
`formal/WIREGUARD-KEY-RESULTS-2026-12-09.md`.*

## In plain words

WireGuard is not post-quantum by itself: its key exchange is Curve25519.
Its handshake keeps one slot for that, an optional preshared key of 32 bytes
that it mixes in last. Whoever records the tunnel today and breaks
Curve25519 later still needs that key.

`pqtg-wgkey` fills the slot and keeps refilling it. At one site it draws a
key, sends it to the other site through PQTG's relay, and each site gives it
to its own WireGuard. It does so again every minute, each time over a new
relay connection, so each key travels under its own ML-KEM (Module-Lattice-Based
Key-Encapsulation Mechanism) exchange.

Think of two people who change the combination of a shared lock every
minute. The one who picks the new combination sends it by a courier they both
trust, waits to hear "I have set it", and only then sets it on their own
side. If the answer never comes, they pick a fresh combination and start
again; they never set one the other has not confirmed.

Nothing changes in WireGuard, and nothing changes in the gateway's protocol:
the helper is a client of the relay like any other.

## What it is not

- It does not make the tunnel's data pass through the gateway. WireGuard
  carries the data as before; the relay carries one small key a minute.
- It does not derive the key from anything. The key is 32 bytes from the
  operating system's random source.
- It is not tried on a real link. Against a firewall it has run twice, on
  one OPNsense in a virtual machine on our own computer. See "Where it has
  run" below.
- If the relay's ML-KEM exchange were broken, the preshared key would be
  known, and the tunnel would be as strong as WireGuard alone, not weaker:
  shown in a symbolic model (`formal/pqwg-joined-kem-broken.vp`).

## Where it has run

- **This version on 3.1.3, against OPNsense**, on 2026-12-15: one trial,
  OPNsense 26.7 (the official image, on FreeBSD 15.1) in a virtual machine
  on our own computer, as site A, the site that draws the key; site B a
  Linux container with the kernel's WireGuard. The rounds went through
  `relay_wan`, the example program of 3.1.3 (`relay-4`). Site A's helper
  gave each key to OPNsense's WireGuard over `ssh`, through a key that may
  run one command only. Nothing of the program is installed on the
  firewall; the trial's own measuring scripts ran on the virtual machine,
  through its console, not over `ssh`.
  That run met its 10 expectations of 10, written beforehand (listed in "On
  OPNsense" below). 31 rounds in all, each applied at both ends with the
  same tag; OPNsense's saved configuration held the starting key only.
  Measured, not among the ten: after a real restart of WireGuard on the
  firewall, the tunnel was out for 62.4 s with a round every 60 s, and for
  16.0 s with a round every 15 s. A round took 194 ms (median), most of it
  the `ssh` connection.
- **The same program on 3.1.0, against OPNsense**, on 2026-12-10: the same
  setup. The script counted 8 of its 10 expectations. One miss was the
  script's (it counted a log file twice under two names); the other was
  the restart: the call it used restarts nothing on 26.7 (see "On
  OPNsense"). Both were fixed for the trial of 2026-12-15.
- **This version, through the relay that 3.1.0 ships** (`relay-4`, the
  example program `relay_wan`): its tests, and one trial on 2026-12-10 in two
  Linux containers on one computer, with the kernel's WireGuard. That run met
  its 8 expectations of 8, written beforehand: a round at start; 12 renewals
  of 12, one every 20 s, the same key at both ends each time; a round at
  once after both helpers restart; site A finishing alone when its own step
  was made to fail (site B ahead for 6.0 s); a new round 2.0 s after site B
  took the key and reported a failure; the relay out for 18.6 s, then a
  round 3.1 s after its return; a wrong key put by hand repaired by the next
  round; no wait over 2.5 s between two ping answers; no key in what the
  helpers and the relay wrote. A round took 24 ms (median).
- **The same program on a later relay, not released**, on 2026-12-09: the
  same trial, 8 expectations of 8. There a round took 230 ms: the two
  relays differ in what they do when a connection opens.
- **A prototype in Python**, kept outside this repository, on 2026-12-09,
  beside that later relay: one run against an OPNsense 26.7 in a virtual
  machine met its 5 expectations of 5.
- **Not yet:** a real link, a firewall between the two relays, a firewall
  other than that one virtual machine, a deployed relay (the gateway with a
  `[relay]` section), more than one peer.

## A round

Site A draws the key; site B applies it first.

```text
  A -> B   the key, 32 bytes                    {"v":1,"r":R,"t":"psk","k":"…"}
  B -> A   its tag, eight hex digits            {"v":1,"r":R,"t":"ack","tag":"…"}
  A -> B   commit                               {"v":1,"r":R,"t":"commit"}
           B gives the key to its WireGuard
  B -> A   applied (or failed)                  {"v":1,"r":R,"t":"applied"}
           A gives the key to its WireGuard, last
```

Four lines of JSON inside one relayed connection; the connection ends with
the round. `R` is the round's number, which only rises (site A's clock, in
milliseconds). The tag is the first 32 bits of SHA3-256 over a domain and the
key: it lets the two logs be compared, and narrows a 256 bit random key by at
most 32 bits.

WireGuard holds one preshared key per peer. If the two ends hold different
keys, the next handshake fails, and 180 seconds after the last good one the
tunnel refuses data. So the order matters, and it is proved for a model
(`lean/PQTGProofs/WireGuardKey.lean`) that the code is run against
(`tests/wgkey_model.rs`):

| What the model proves | What the program does about it |
|---|---|
| Whatever is lost, times out or fails, A never holds a newer key than B. | A gives the key to its WireGuard only after B's "applied" for that round. |
| When the two differ, it is B that is ahead, and A still has the key it drew. | If A's own step fails, A keeps the key and tries that step again, alone, with no new round. The log says "applied alone". |
| One round with nothing lost puts the two in step from any state. | One round at start. A failed round is followed by a new one. |
| A difference of 54 seconds or less is not seen by the traffic. | A failed try is tried again after 2 s, then 4 s, then every 8 s. Three tries at their longest fit in 54 s. |

## Setting it up

Each site runs WireGuard, a PQTG relay, and the helper. The relay's two
ends identify each other as they do for any use (`--pin`, `--client`).

The lines below use `relay_wan`, the example program, which is what the
helper has been run through. A deployed relay is the gateway with a
`[relay]` section (`examples/deploy/relay-client.toml`,
`examples/deploy/relay-server.toml`); the helper has not been run through
one.

Site B, which receives:

```sh
relay_wan server 0.0.0.0:7443 127.0.0.1:7500 --client <fingerprint of A's relay key>
pqtg-wgkey serve --listen 127.0.0.1:7500 --wg wg0 --peer <A's WireGuard public key>
```

Site A, which draws:

```sh
relay_wan client 127.0.0.1:7001 <site B>:7443 --pin <fingerprint of B's relay key>
pqtg-wgkey renew --relay 127.0.0.1:7001 --every 60 --wg wg0 --peer <B's WireGuard public key>
```

`--wg wg0 --peer KEY` runs `wg set wg0 peer KEY preshared-key /dev/stdin`.
For anything else, give a command after `--`: it receives the key in base64,
with a newline, on its standard input, and must exit with 0 only if WireGuard
took the key. The key is never on a command line.

```sh
pqtg-wgkey serve --listen 127.0.0.1:7500 -- ssh firewall wg set wg0 peer <key> preshared-key /dev/stdin
```

(An example of the form. In the trials on OPNsense the firewall was site A,
and its helper ran
`pqtg-wgkey renew --relay 127.0.0.1:7001 --every 60 -- ssh -T -i <key> -o BatchMode=yes -o IdentitiesOnly=yes -o StrictHostKeyChecking=yes root@<firewall>`
(the trial's port and file options left out); see "On OPNsense" below.)

To see that the two ends agree without showing a key:

```sh
wg show wg0 preshared-keys | cut -f2 | pqtg-wgkey tag
```

prints the tag of the key that WireGuard holds; the two sites print the same.

### Where site B listens

Whoever can open a connection to site B's helper can give site B a key. The
relay authenticates the other site; the helper's own port does not. So it
listens on the loopback address and the relay server delivers there. The
program refuses any other address unless told `--listen-beyond-loopback`,
which is for a relay server on another machine when the path between the two
is closed to everyone else.

The same holds at site A: whoever can connect to A's relay client can send
through it.

### The log

One JSON line per event, on standard output or in the file given by `--log`.
Never a key.

```text
{"role":"initiator","event":"applied","round":1796850000123,"tag":"060a8cc0","took_ms":41,"apply_ms":7,"t":1796850000.164,"at":"2026-12-09T21:00:00Z"}
{"role":"initiator","event":"failed","round":1796850060130,"step":"commit","why":"the connection closed", …}
{"role":"initiator","event":"applied alone","round":1796850060130,"tag":"…", …}
```

`step` says where a try failed: `draw the key`, `connect`, `the key`,
`commit`, `apply here, after the other end applied` at site A; `the key`,
`commit`, `apply here` at site B.

## On OPNsense

Run with this program twice, on 2026-12-10 (on 3.1.0) and on 2026-12-15
(on 3.1.3): OPNsense 26.7, the official image, in a virtual machine on our
own computer, as site A. One virtual machine, one firewall, one peer. The
"Apply" and the restarts below were asked through OPNsense's interface for
programs and its console; the buttons of its web pages were not pressed.

The ten expectations of 2026-12-15, written before the run, all met:

1. OPNsense takes the instance and the peer with a starting key; the tunnel
   comes up; the key in OPNsense's WireGuard, in its saved configuration
   and at site B have the same tag.
2. Within 5 s of the start of A's helper a round is applied at both ends,
   with the same tag, no longer the starting key (0.23 s).
3. Ten renewals, one a minute: 10 of 10 in step, no "failed" line, at least
   4 new WireGuard handshakes, no wait over 2.5 s between two ping answers
   (5 handshakes; longest wait 1.07 s).
4. After those 11 rounds the saved configuration is unchanged (the same
   checksums, the same 12 saved copies, one key in all of them, the
   starting one), and no file on the firewall holds the key its WireGuard
   holds.
5. An "Apply" with nothing changed: the last round's key stays, the ends
   stay in step.
6. A change of the peer, then "Apply": OPNsense's WireGuard holds the saved
   key again; the next round puts the ends in step (58.9 s later; the ping
   did not see it).
7. WireGuard restarted, the instance named: it holds the saved key; the
   next round puts the ends in step, and ping is back within 15 s of that
   round (3.7 s; ping out 62.4 s in all).
8. A's path to the firewall's `ssh` cut across a round: A fails twice,
   draws no new key, then applies the same round alone; site B ahead 6.2 s;
   no wait over 2.5 s.
9. The limited key, asked to run `id` or to print the configuration: neither
   is done; an empty input leaves the key unchanged.
10. At the end, after 31 rounds: one key in all 15 saved copies, the starting
    one; the key in use is in no file on the firewall and in nothing site B
    wrote; the same search finds a key planted on purpose.

What those trials and the one of 2026-12-09 with the prototype showed,
what OPNsense's own source says, and what follows for whoever writes the
command:

- OPNsense's interface for programs saves the configuration at every change
  and keeps the one before: 22 renewals left 22 preshared keys in its
  history. Give WireGuard the key at run time (`wg set`, as above, over
  `ssh` or from a small agent on the firewall), not through the saved
  configuration. A key that stays on a disk can be found after the fact,
  and then the preshared key protects nothing of the traffic it covered
  (`formal/pqwg-wireguard-psk-psk-later-dh-later.vp`). Seen on 2026-12-15:
  after 31 rounds given at run time, the saved configuration held the
  starting key only.
- The saved configuration then holds a starting key only, and OPNsense
  brings that one back at times. Read on 2026-12-10 in the source of 26.7
  (`wg-service-control.php`, branch `stable/26.7`), then run: its
  "configure", the "Apply" of the
  WireGuard page, acts on an instance only when the configuration file it
  generates for it has changed or the interface is gone, and then runs
  `wg syncconf` with that file; its "restart" destroys the interface and
  starts it from the same file. So a key given at run time should stay
  through an "Apply" that changes nothing, and be replaced by the saved one
  when an administrator changes the instance or a peer, or when WireGuard
  or the firewall restarts. The next round, at most one period later, puts
  the two ends in step again; between the two, the ends differ. Run on
  2026-12-15: an "Apply" that changes nothing kept the key; a change of the
  peer brought the saved key back until the next round, 58.9 s, not seen
  by the ping; a restart of WireGuard brought the saved key back and the
  tunnel was out until the next round, 62.4 s with a round every 60 s and
  16.0 s with a round every 15 s. `--every` sets that price. A restart of
  the firewall itself was not tried.
- One way over `ssh` with nothing installed on the firewall, used in both
  trials: an ed25519 key pair for the helper alone, and in root's
  "Authorized keys" on the firewall one line that forces the one command,
  `command="/usr/bin/wg set wg0 peer <the other site's WireGuard public key> preshared-key /dev/stdin",restrict ssh-ed25519 <the helper's public key>`.
  The firewall needs `ssh` on and root login by key (login by password off,
  OPNsense's default), and must let the helper's machine reach its `ssh`.
  Whoever holds that private key can set or remove that peer's preshared
  key.
- A change of a peer through OPNsense's interface for programs that does
  not name the peer's instance detaches the peer (seen: 1 instance, then 0).
  A restart asked through that interface (`service/restart`) names no
  instance and, on the installed 26.7, restarts nothing: it answers "OK"
  and the interface stays (seen on 2026-12-10 and 2026-12-15). The branch
  `stable/26.7` read beforehand has a different line there. A restart that
  names the instance (`configctl wireguard restart <uuid>`) does restart
  it.
- Two firewalls kept as a pair, an upgrade of OPNsense, a change of the
  firewall's `ssh` host key: not looked at.

## Limits

- Site B cannot ask for a round. If its WireGuard restarts with an older
  key, the ends differ until site A's next round.
- If the relay is out of reach for more than 54 seconds while B is ahead of
  A, the traffic sees it: WireGuard refuses data until a round gets through.
  While the two ends are in step, the relay can be out of reach for any
  length of time: the last key stays in use, it is just not renewed.
- Round numbers come from site A's clock. If that clock goes back across a
  restart of A's helper, B refuses A's rounds until the clock has caught up,
  or until B's helper restarts.
- One peer per helper, one direction: A draws, B receives.
- The command that gives the key to WireGuard has 4 seconds. If it is
  killed after WireGuard took the key, that end says "failed" while it holds
  the key; the next round repairs it.
- If the log cannot be written, the helper goes on without it: it does not
  stop renewing because a disk is full.
- The key is cleared from this program's memory after use. It still passes
  through the relay's memory, a pipe, and the `wg` program.
