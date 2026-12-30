# Wire 4.0 handshake: Verifpal results

*2026-11-11. Verifpal 1.4.10, the same binary as the earlier runs. On that
date the handshake modelled here was designed, not built; the code of wire
4.0 came afterwards (`docs/CHANGES-IN-DETAIL-4.0.md`, 18 November).*

## What was modelled

The handshake of `docs/design/ALGORITHM-PROFILES-2026-11-09.md`, section 4.3,
and the first frame each way:

- the client signs a hash of every field of its hello, the offer of suites
  among them;
- the server's transcript covers the hello digest, the hello signature and
  every field of its own hello: the chosen suite, the key mode, and the
  parameters that go with the QKD key and the policy;
- every signature covers the algorithm identifier and a domain
  (`suite::signed_bytes`);
- key schedule `0x0401`: the ML-KEM secret followed by the QKD key, a salt
  that is a hash of the transcript, one derivation for the two direction
  keys;
- session layer v4: one AES-256-GCM key per direction, no signature inside a
  message.

The Hybrid mode is modelled: both ends hold the QKD key. A session without
QKD is the variant where the QKD key is public.

## Two families of models

**Full models**, `pqtg-v4-handshake*.vp`. The offer, the chosen suite, the
key mode and the server's parameters travel in the messages, held by their
sender and leaked, so the attacker knows them and may replace them. Each has
an authentication query, and each end acts on what it receives. These models
answer: can a value be changed on the path? They are slow, 15 to 40 minutes
each on a laptop and several gigabytes of memory, because the search grows
with every value the attacker may replace.

**Core models**, `pqtg-v4-core*.vp`. The same handshake, with those four
values as public constants that both ends hold and that are under the
signatures, but that do not travel. These models answer: what does the
attacker learn, and what happens when a key leaks? They run in seconds, so
the ones expected to hold were also run with `--saturate`.

The split came from the runs themselves. The full model with keys leaked in
a later phase ran for 72 minutes without a verdict on that phase and was
stopped; the core model answers the same question in 3 seconds.

## Queries, in the order of the result codes

`c` is a confidentiality query, `a` an authentication query, `0` holds
within the bound, `1` an attack was found.

| # | Full models | Core models |
|---|---|---|
| 1 | `c` client-to-server key, server's copy | the same |
| 2 | `c` server-to-client key, server's copy | the same |
| 3 | `c` client-to-server key, client's copy | the same |
| 4 | `c` server-to-client key, client's copy | the same |
| 5 | `c` the key delivered to the client | the same |
| 6 | `c` the client's request | the same |
| 7 | `a` the server's transcript signature | the same |
| 8 | `a` the client's hello signature | the same |
| 9 | `a` the offer | `a` the request frame |
| 10 | `a` the chosen suite | `a` the response frame |
| 11 | `a` the key mode | |
| 12 | `a` the server's parameters | |
| 13 | `a` the request frame | |
| 14 | `a` the response frame | |

## Results: core models

Two sessions per principal; "saturated" means run with `--saturate`, which
stopped at three sessions with the verdicts unchanged.

| Model | What changes | 2 sessions | Saturated |
|---|---|---|---|
| `pqtg-v4-core.vp` | nothing | `c0c0c0c0c0c0a0a1a0a0` | unchanged |
| `pqtg-v4-core-leak-qkd.vp` | the QKD key is public | `c0c0c0c0c0c0a0a1a0a0` | unchanged |
| `pqtg-v4-core-leak-kem.vp` | the ML-KEM secret leaks | `c0c0c0c0c0c0a0a1a0a0` | unchanged |
| `pqtg-v4-core-fs.vp` | afterwards, both signing keys and the QKD key leak | `c0c0c0c0c0c0a0a1a0a0` | unchanged |
| `pqtg-v4-core-leak-kem-sk.vp` | afterwards, the ephemeral ML-KEM key leaks; QKD key private | `c0c0c0c0c0c0a0a1a0a0` | unchanged |
| `pqtg-v4-core-leak-kem-sk-and-qkd.vp` | CONTROL: afterwards, the ephemeral ML-KEM key and the QKD key leak | `c1c1c1c1c1c1a0a1a1a1` | not run |
| `pqtg-v4-core-leak-c2s.vp` | the client-to-server key leaks before any frame | `c1c0c1c0c0c1a0a1a1a0` | not run |
| `pqtg-v4-core-mutant-hello-unsigned-leak-qkd.vp` | MUTANT: the server does not check the hello signature; QKD key public | `c1c1c1c1c1c0a0a1a1a1` | not run |

Every `0` in the first five rows is reported by the tool as "search
exhausted" at its bound.

## Results: full models

Two sessions per principal.

| Model | What changes | Result | Time |
|---|---|---|---|
| `pqtg-v4-handshake.vp` | nothing | `c0c0c0c0c0c0a0a1a0a0a0a0a0a0` | 19 min |
| `pqtg-v4-handshake-leak-kem.vp` | the ML-KEM secret leaks | `c0c0c0c0c0c0a0a1a0a0a0a0a0a0` | 14 min |
| `pqtg-v4-handshake-leak-kem-sk.vp` | afterwards, the ephemeral ML-KEM key leaks; QKD key private | `c0c0c0c0c0c0a0a1a0a0a0a0a0a0` | 30 min |
| `pqtg-v4-handshake-leak-c2s.vp` | the client-to-server key leaks before any frame | `c1c0c1c0c0c1a0a1a0a0a0a0a1a0` | 16 min |
| `pqtg-v4-handshake-mutant-offer-unsigned.vp` | MUTANT: the offer left out of the hello digest | `c0c0c0c0c0c0a0a1a1a0a0a0a0a0` | 2 min |
| `pqtg-v4-handshake-mutant-choice-unsigned.vp` | MUTANT: the chosen suite left out of the transcript | `c0c0c0c0c0c0a0a1a0a1a0a0a0a0` | 5 min |
| `pqtg-v4-handshake-mutant-mode-unsigned.vp` | MUTANT: the key mode left out of the transcript | `c0c0c0c0c0c0a0a1a0a0a1a0a0a0` | 2 min |
| `pqtg-v4-handshake-mutant-params-unsigned.vp` | MUTANT: the server's parameters left out of the transcript | `c0c0c0c0c0c0a0a1a0a0a0a1a0a0` | 1 min |

Times are from one laptop with several models running at once; they show
the order of magnitude, nothing more.

## Reading

**The design holds in the model.** In the base models every confidentiality
query holds, the server is authenticated to the client, both frames are
authentic, and none of the four values that travel can be replaced without
the receiving end refusing.

**Either leg carries the session.** With the QKD key public, and with the
ML-KEM secret leaked, the verdicts are those of the base model. With both
inputs in the attacker's hands (the control) everything is lost, which is
what must happen.

**Forward secrecy with respect to the signing keys.** A handshake and its
frames recorded in one phase stay confidential when both long-term signing
keys and the QKD key leak in a later phase. The secret came from the
ephemeral ML-KEM key. When that key leaks as well, the session is lost (the
control): forward secrecy rests on the client erasing it.

**Each mutant finds the attack on its own query, and only there.** Without
the offer in the hello digest the server acts on an offer the client did not
send; without the chosen suite, the key mode or the server's parameters in
the transcript, the client acts on a value the server did not send. So the
base model's `0` on those four queries is evidence that the signatures cover
them, not a property of the tool.

**One direction key leaked.** The attacker reads that direction and can put
a request of its own into that one session: the query on the request frame
fails. This is the trade section 4.3 of the design states for a session
layer without a signature inside each message. The other direction's key,
the delivered key and the response frame hold.

**The hello replay.** The query on the hello signature fails in every model,
as it does for wire 3.2: the hello is one message, the server contributes
nothing before accepting it, and a recorded hello verifies again. No secret
is at stake. The code refuses a replay with a signed time stamp and a replay
guard, which Verifpal cannot express; `lean/PQTGProofs/ReplayGuard.lean`
states what that guard guarantees and under which clock assumptions.

## One verdict that is not what it looks like

In `pqtg-v4-core-mutant-hello-unsigned-leak-qkd.vp` the tool reports the
server's two keys and the delivered key as lost. That is the real attack,
finding F1 of `VERIFICATION-RESULTS-2026-09-12.md`: the attacker presents
the client's public key with a KEM key of its own, and the server shares its
keys with the attacker. It is why the hello is signed.

The tool also reports the client's two keys as lost, at one session and at
two. That part is not a real attack. Its trace takes the encapsulation
randomness from a run in which the server encapsulated to the attacker's
key, and uses it to compute the secret of a run in which the server
encapsulated to the client's key. One encapsulation cannot be both. The tool
says of that trace: "these are the substitutions the search recorded; no
subset of them was confirmed to reproduce the violation on its own, so this
trace is not a minimized witness". It is the artefact reported on
2026-09-12 (`upstream/VERIFPAL-ISSUE-1-nonminimized-kem-reuse-trace.md`).
The mutant is kept for what it shows about the server's keys.

## Limits

- **Bounded and symbolic.** A `0` means no attack was found with two
  sessions per principal (three where saturated), with ideal primitives. It
  is not a proof, and not a computational statement.
- **No clock, no second gateway.** The time stamp and the target of the
  hello are public constants under the signature. That a hello sent to one
  gateway is refused by another, and that a stale hello is refused, are not
  modelled.
- **No version negotiation.** Both ends speak 4.0. The version is a constant
  under both signatures.
- **One suite.** The models fix ML-KEM-768 with ML-DSA-65. The suite rules
  are in `pqtg-suites*.vp` and `lean/PQTGProofs/Suites.lean`.
- **The key schedule is one `HKDF` call.** The two-step form of the design
  and its counter mode are not modelled apart; `lean/PQTGProofs/Symbolic.lean`
  has the key schedule term by term.
- **The full model was not saturated**, and two of its variants gave no
  verdict: with keys leaked in a later phase (stopped after 72 minutes), and
  with the QKD key public (stopped after 80 minutes, holding 16 GB and
  still growing; it is not among the files). The questions about leaks rest
  on the core models, which do not let the four values travel.
- **A design, not code.** Nothing here says anything about an
  implementation, since there is none.

## How to run

```
sh formal/run-v4.sh core        # seconds each, about a minute in all
sh formal/run-v4.sh full        # 15 to 40 minutes each, two at a time
```

Outputs: `formal/verifpal-output-v4*.txt`.

## What this establishes

**Established:** *"The wire 4.0 handshake was modelled before any code was written
(Verifpal 1.4.10). Within the tool's bound, the session keys and the
delivered key stay confidential when either the QKD key or the ML-KEM secret
is lost, and when both signing keys leak afterwards; the server is
authenticated; and the offer, the chosen suite, the key mode and the
server's parameters cannot be changed on the path. Four mutants confirm that
those checks can fail. The hello can be replayed as a message, which costs
no secret and which the code refuses separately."*

**Not established, and not to be claimed:** "proven secure", "formally verified" without the bound,
anything about the code of wire 4.0, which was written after this model, or anything about the relay,
which is another protocol.
