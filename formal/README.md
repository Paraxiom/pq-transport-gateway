# PQTG formal verification (B1)

**Symbolic** model of the PQTG v2 handshake, in [Verifpal](https://verifpal.com). It covers a post-quantum handshake *with* a QKD hybrid, symbolically verified under the model's assumptions (bounded sessions, ideal primitives; see "Scope of this model" below).

**Status (2026-09-12): M1 done — the model has been run, with Verifpal 1.4.10.** Base model: all three queries hold (`c0c0a0`, unchanged from 2 to 3 sessions). The hybrid property holds in the "KEM broken, QKD saves it" direction; the "QKD broken, KEM saves it" direction exposes a real gap on the server side (no client authentication in the handshake, THREAT-MODEL L2) and a Verifpal artifact on the client side. Full results, traces, change log and findings: **`VERIFICATION-RESULTS-2026-09-12.md`**. Read it before quoting any of this.

## What it models
`pqtg-handshake.vp` — the two-message handshake against an **active** (Dolev-Yao) attacker, checking:
1. **session-key confidentiality**, and
2. **server authentication** to the client (explicit, via the Falcon signature over the transcript).

## Mapping to the code
| Verifpal | PQTG (`src/crypto.rs`, `src/proxy.rs::perform_handshake`) |
|---|---|
| `kem_ek = PUBKEY(kem_sk)` | client's ephemeral ML-KEM-768 encapsulation key (`EphemeralKemKey::new`) |
| `kem_ss, kem_ct = KEM_ENCAP(kem_ek, kem_r)` | `encapsulate_to(client_ek)` → `(ciphertext, shared_secret)`; `kem_r` is ML-KEM's internal encapsulation randomness |
| `KEM_DECAP(kem_sk, kem_ct)` (unchecked) | `EphemeralKemKey::decapsulate` (ML-KEM implicit rejection: never "fails") |
| `SIGN / SIGNVERIF(...)?` | Falcon-512 `sign_transcript` / `verify_falcon`; the `?` halts the client on a bad signature |
| `HASH(client_random, server_random, kem_ek, server_pk, kem_ct)` | `transcript_hash(client_random, server_random, kem_ek, server_falcon_pk, kem_ct)` (same order; the `"pqtg-transcript-v2"` label and length prefixes are public constants, not modelled) |
| `HASH(qkd_key, kem_ss)` | `mix_keys(qkd_key, pqc_secret)` |
| `HASH(mixed, transcript)` | `derive_session_key(final_secret, transcript)` — mix first, then derive, as the code does |
| `knows private qkd_key` (both) | QKD key delivered out-of-band via ETSI-014 (`qkd_client.rs`) |
| `Server -> Client: [server_pk]` (guarded) | server identity fingerprint pinning — **an assumption**: the pin check of `docs/CLIENT-INTEGRATION.md` §2 step 5. No client in `src/` performs it yet (THREAT-MODEL L2); `pqtg-handshake-nopin.vp` is the unpinned case |

Verifpal 1.x syntax notes: public keys are `PUBKEY(sk)` (the old `G^sk` form is rejected — `G` is reserved); `KEM_ENCAP`/`KEM_DECAP` are native, so ML-KEM is no longer abstracted as PKE. The superseded PKE first cut is kept as `pqtg-handshake-pke-abstraction.vp` for comparison; it gives the same verdicts.

## How to run
Verifpal 1.x is a Rust program. `go install verifpal.com/cmd/verifpal@latest` does **not** work any more (the module is a Cargo crate). Use one of:
```
# Homebrew (macOS/Linux)
brew tap verifpal.com/source https://github.com/symbolicsoft/verifpal && brew install verifpal
# or the official release binary (no sudo): https://github.com/symbolicsoft/verifpal/releases  (darwin_arm64 / linux_amd64 ...)
#   unzip, copy `verifpal` to ~/.local/bin, chmod +x
# or from source: cargo build --release   (needs Rust >= 1.98)

verifpal verify formal/pqtg-handshake.vp                 # default: 2 concurrent sessions per principal
verifpal verify formal/pqtg-handshake.vp --saturate      # climb 2 -> 3 -> 4 sessions until verdicts stop changing
verifpal verify formal/pqtg-handshake.vp --result-code --quiet | tail -1   # compact code, e.g. c0c0a0
verifpal verify formal/pqtg-handshake.vp --format html > report.html       # self-contained report with diagrams
```
Result codes: one letter per query in order (`c` confidentiality, `a` authentication), `0` = holds, `1` = attack found. Expected for the base model: **`c0c0a0`**. Saved outputs live next to the models as `verifpal-output-*.txt`.

Verifpal is bounded and **sound but incomplete**: a PASS means "no attack found within the session bound", a reported attack is meant to be real. Both caveats bit in this run (see the results document §3.2 and §4.2): one reported attack is assessed as a false witness (the tool itself flags it as unconfirmed), and one real attack is missed in a variant where monotonicity says it must exist.

## The hybrid property ("secure if EITHER leg holds")
Verifpal can't state "secret if either input is secret" in one query, so it is demonstrated with one-line variants of the base model, each with its saved output:

| Variant | File | Result | Reading |
|---|---|---|---|
| **KEM broken, QKD saves it** (`leaks kem_ss` after `KEM_ENCAP`) | `pqtg-handshake-leak-kem.vp` | `c0c0a0` (2 sessions and saturated) | **Holds.** The QKD key in `mix_keys` protects both session keys. |
| **QKD broken, KEM saves it** (`knows public qkd_key` in both principals) | `pqtg-handshake-leak-qkd.vp` | `c1c0a0` at 1 session, `c1c1a0` at 2 | **Does not fully hold.** `session_key_s` falls to a real attack: the attacker substitutes `kem_ek` (the ClientHello is unauthenticated), so the server shares its key with the attacker — THREAT-MODEL L2, now concrete. `session_key_c` holds at 1 session; the 2-session failure is a tool artifact (randomness reused across incompatible substitutions; minimal repro in `repro/`). |

Both legs leaked at once is expected to fail and was not run.

## The pin assumption
| Variant | File | Result | Reading |
|---|---|---|---|
| No pin (`server_pk` unguarded) | `pqtg-handshake-nopin.vp` | `c0c0a1` | Server authentication is lost (identity substitution); confidentiality survives **only** because of the QKD leg. This is `src/relay.rs::client_handshake` today. |
| No pin and QKD public | `pqtg-handshake-nopin-leak-qkd.vp` | `c1c1a0` | Everything falls. The `a0` is a missed attack by the tool, not a pass. |

## Scope of this model
- **Symbolic, not computational.** Dolev-Yao, bounded sessions. The accurate description is "symbolically verified under the model's assumptions", not "proven secure".
- **Primitives are ideal.** ML-KEM-768 as Verifpal's KEM (decapsulation reveals the randomness, as FIPS 203 does), Falcon-512 as an ideal signature, SHA3-256 as an ideal hash.
- **Pinning is assumed, not implemented.** See above and THREAT-MODEL L2.
- **Client authentication is out of scope of the handshake** and the model shows the cost: PQTG authenticates the *server* explicitly (transcript_sig); the *client* is authorized by an allow-list check at ClientHello (`verify_client`) and authenticated per message once the `PqSession` is up (`decrypt_and_verify`). Possession of the KEM key is never proven in the handshake, which is what F1 in the results document exploits when the QKD leg is absent.
- **Omitted:** `falcon_vk`/`slh_dsa_vk` on the wire, `requested_key_size`, `version`, the no-QKD degrade path (`pqc_secret` alone, with no signal to the client), downgrade/version negotiation, the relay handshake (different transcript, directional keys, no QKD mix), and the gateway session layer after the handshake (record keys, nonces, sequencing), which has its own models since 2026-10-15 (see "Gateway session layer" below).

## Gateway session layer (added 2026-10-15)

The record layer the gateway runs after the handshake (`PqSession` in `src/crypto.rs`, wire `3.2` and `2.1`): two requests and two responses over one session, the handshake stood in for by a guarded ephemeral KEM as in `pqtg-relay-ratchet.vp`. Queries: confidentiality of each request and response, authentication of each frame. Codes in query order `req0 req1 resp0 resp1 q0 q1 a0 a1`; identical at 1 session, 2 sessions and `--saturate` (unchanged 2 to 3) for every file.

| File | What it is | Code |
|---|---|---|
| `pqtg-gateway-session.vp` | the fixed record layer: `k_c2s`, `k_s2c`, strict receive | `c0c0c0c0a0a0a0a0` |
| `pqtg-gateway-session-signed.vp` | the same plus the inner Falcon-512 signature (`sign_and_encrypt`) | `c0c0c0c0a0a0a0a0` |
| `pqtg-gateway-session-onekey.vp` | regression: one key for both directions (wire 2.0 / 3.1), strict receive kept | `c1c1c1c1a0a0a1a1` |
| `pqtg-gateway-session-onekey-signed.vp` | regression plus the inner signature | `c1c1c1c1a0a0a1a1` |
| `pqtg-gateway-session-leak-c2s.vp` | fixed design, `k_c2s` leaked before any frame | `c1c1c0c0a1a1a0a0` |
| `pqtg-gateway-session-leak-s2c.vp` | fixed design, `k_s2c` leaked before any frame | `c0c0c1c1a0a0a1a1` |
| `pqtg-gateway-session-signed-leak-c2s.vp` | signed frames, `k_c2s` leaked | `c1c1c0c0a1a1a0a0` |

Reading, limits, and the property tests, fuzzing, mutation testing and Kani harnesses run with them: **`GATEWAY-SESSION-RESULTS-2026-10-15.md`**. The Kani harnesses were run again on 2026-11-12, with a different outcome: **`KANI-SESSION-RESULTS-2026-11-12.md`**, and on 2026-11-13 after the record cipher went under the provider: **`KANI-SESSION-RESULTS-2026-11-13.md`**.

## Relay handshake (added 2026-09-12)

The relay (`src/relay.rs`) is a different protocol from the gateway handshake: six-input transcript including the client's Falcon vk, two directional keys, no QKD leg. Its models and results live alongside:

| File | Role |
|---|---|
| `pqtg-relay-handshake.vp` | `relay-1` (superseded): pinned server, unauthenticated client |
| `pqtg-relay-handshake-nopin.vp` | pin removed (`PinPolicy::Unpinned`) |
| `pqtg-relay-handshake-clientauth.vp` | the relay handshake from `relay-2` through `relay-6` (it did not change in `relay-3` to `relay-6`): server allow-list + client-signed hello (B10, done) |
| `pqtg-relay-handshake-version-r7.vp` | **the shipped relay handshake (`relay-7`)**: the client-authenticated handshake with both wire versions in the signed hashes (the client's in its hello signature, both in the server's transcript signature) and the client's signature in the transcript; see "Relay-7: the signed version" below |
| `pqtg-relay-handshake-version-r6.vp`, `-version-r7-no-*.vp` | the control (`relay-6`'s coverage of the versions) and three mutants of the `relay-7` model |
| `pqtg-relay-handshake-fs.vp`, `-clientauth-fs.vp` | forward secrecy: long-term keys leak in phase 1 |
| `RELAY-RESULTS-2026-09-12.md` | results, findings R1–R4, wording |
| `pqtg-relay-ratchet.vp`, `-leak-k2.vp`, `-leak-k0.vp` | the record-layer hash ratchet (`DirectionalCipher`), three epochs; current-key and early-key leaks |
| `pqtg-relay-ratchet-kem.vp`, `-leak-k0.vp`, `-leak-k2.vp` | relay-3: the same chain with an ML-KEM step at one boundary (OFFER/COMMIT inside sequenced records) |
| `pqtg-relay-ratchet-link.vp`, `-leak-kem.vp`, `-leak-link.vp`, `-leak-k0-link.vp`, `-leak-all.vp` | relay-5: a physical key `w2` beside the ML-KEM secret at one boundary |
| `pqtg-relay-ratchet-link-open.vp`, `-open-leak-kem.vp`, `-open-leak-all.vp` | relay-5 under `Required`, or `Preferred` with a key ready at the start: an opening COMMIT closes epoch 0 with `w1` before any data |
| `RATCHET-RESULTS-2026-09-12.md` | results, findings T1–T5, then relay-3: post-compromise security across a KEM boundary, wording |

Run: `verifpal verify formal/pqtg-relay-handshake.vp` (add `--sessions 1` or `--saturate`; `--result-code --quiet` for the compact verdict). Expected for `relay-1`: `c1c1c0c0a0a1` at one session (server keys fall to an attacker acting as the client, R1; the honest client's keys and server authentication hold), `c1c1c1c1a0a1` at two (the extra failures are the same tool artefact as gateway F3). Client-authenticated relay (`relay-2` to `relay-6`, `pqtg-relay-handshake-clientauth.vp`): `c0c0c0c0a0a0` at one session, only hello replay failing at two; the replay guard in `src/replay.rs` closes that operationally and is outside the symbolic model. Ratchet (hash-only): `c0c0c0a0a0a0` base; `c0c0c1a0a0a0` with the current key leaked; `c1c1c1a0a0a0` with an early key leaked. Ratchet with the relay-3 KEM step: `c0c0c0a0a0a0a0` base; early key leaked `c1c1c0a0a0a0a0` (the post-KEM epoch holds); current key leaked `c0c0c1a0a0a0a0`.

Ratchet with the relay-5 physical key (2026-11-02; identical at 2 sessions and `--saturate`; queries `m0 m1 m2 c0 c1 commit c2`): `c0c0c0a0a0a0a0` base; every ML-KEM decapsulation key leaked `c1c1c0a0a0a0a0` (m0 and m1 rest on ML-KEM alone and fall, m2 holds through `w2`); physical key leaked `c0c0c0a0a0a0a0` (ML-KEM alone holds); early epoch key and physical key leaked `c1c1c0a0a0a0a0`; ML-KEM and physical key leaked `c1c1c1a0a0a0a0`, the control that shows the model can lose. With the opening COMMIT the code seals under `Required`, or `Preferred` with a key ready at the start (2026-11-03; same at 2 sessions and `--saturate`; queries `m1 m2 opening c1 commit c2`): `c0c0a0a0a0a0` base; every ML-KEM key leaked `c0c0a0a0a0a0`, so nothing falls, because no data rides on the handshake key alone; ML-KEM and both physical keys leaked `c1c1a0a0a0a0`, the control. Limits: the models treat each physical key as a secret both ends share; how a link makes one, and how secret it really is, is outside them. Every leak in these models happens after the run (`phase[1]`), so they speak to ML-KEM broken later, not during the session. A live break was found by review on 2026-11-03, not by these models: an opening COMMIT re-sealed with data appended would have been accepted under `Required`. The code now accepts only an empty physical COMMIT in epoch 0 under `Required`, and `required_accepts_only_an_empty_physical_commit_in_epoch_zero` in `src/relay.rs` pins it; `docs/KEY-SCHEDULE.md` §6 says what a live break still allows under each policy.

### Relay-7: the signed version (added 2026-11-05)

`relay-7` puts each hello's wire version under a signature: the client's version is a part of the hello digest the client signs, and both versions are parts of the transcript the server signs, with every other field of both hellos (`docs/KEY-SCHEDULE.md` §6). `relay-2` to `relay-6` signed no version, and no model here included one.

The question each model asks: can an active attacker make an end act on a version string its peer did not send, without that end halting first? Each end acts on the peer's version only after its own signature check, and that action is an unchecked use, `_ = ASSERT(...)` with no `?`, so the honest run, in which the two version constants differ, completes. (A checked comparison that fails in the honest run stops Verifpal 1.4.10 with a sanity error before any query is analysed.) The server signs whatever client version it received, as a server of several versions would, so the query at the client tests something too.

| File | What it is | 1 session | 2 sessions | `--saturate` |
|---|---|---|---|---|
| `pqtg-relay-handshake-version-r6.vp` | control: `relay-6`'s coverage (no version in the hello digest; no version and no client signature in the transcript) | `a1a1c0c0c0c0a0a0` | `a1a1c0c0c0c0a0a1` | `a1a1c0c0c0c0a0a1` |
| `pqtg-relay-handshake-version-r7.vp` | `relay-7` | `a0a0c0c0c0c0a0a0` | `a0a0c0c0c0c0a0a1` | `a0a0c0c0c0c0a0a1` |
| `pqtg-relay-handshake-version-r7-no-vc-in-hello.vp` | mutant: the client's version left out of the hello digest | `a1a0c0c0c0c0a0a0` | `a1a0c0c0c0c0a0a1` | `a1a0c0c0c0c0a0a1` |
| `pqtg-relay-handshake-version-r7-no-vs-in-transcript.vp` | mutant: the server's version left out of both transcripts | `a0a1c0c0c0c0a0a0` | `a0a1c0c0c0c0a0a1` | `a0a1c0c0c0c0a0a1` |
| `pqtg-relay-handshake-version-r7-no-vc-in-transcript.vp` | mutant: the client's version left out of both transcripts | `a0a0c0c0c0c0a0a0` | `a0a0c0c0c0c0a0a1` | `a0a0c0c0c0c0a0a1` |

Queries, in order: `authentication? Client -> Server: v_client`, `authentication? Server -> Client: v_server`, `confidentiality? key_c2s_s`, `confidentiality? key_c2s_c`, `confidentiality? key_s2c_s`, `confidentiality? key_s2c_c`, `authentication? Server -> Client: transcript_sig`, `authentication? Client -> Server: hello_sig`. The two `key_s2c` queries were added after the review of 2026-11-05, so that the model asks about both directional keys, as `pqtg-relay-handshake-clientauth.vp` did; the design of `relay-7` listed the other six, and with the two new letters taken out every code above is the one those six gave before. Run with Verifpal 1.4.10 on 2026-11-05 at `--sessions 1`, `--sessions 2` and `--saturate`, which starts at 2 sessions; for every model here the verdicts were unchanged from 2 to 3 sessions, so it analysed at 3. Each run took under 3 seconds. Outputs: `verifpal-output-relay-handshake-version-*-1session.txt`, `verifpal-output-relay-handshake-version-*.txt` (2 sessions), `verifpal-output-relay-handshake-version-*-saturate.txt`, and the `relay-7` model's run at 1 session with `--verbose`, `verifpal-output-relay-handshake-version-r7-1session-verbose.txt`.

Reading:
- **The control finds both attacks**, at every bound: the attacker replaces either version (with `nil`) and the receiving end acts on it ("is successfully used in ASSERT(v_client, v_server) within Server's state"). That is `relay-6`: an on-path attacker could rewrite either version and the two ends still finished a handshake. It also shows that the unchecked `ASSERT` counts as a use, so a rewritten version is something these queries can see. (In small tool checks run during the build, Verifpal 1.4.10 refused an authentication query on a value its recipient never uses at all; those checks are not kept in the repository.)
- **Each binding mutant finds the attack on its own query**, at every bound: without the client's version in the hello digest, the server acts on a rewritten client version; without the server's version in the transcript, the client acts on a rewritten server version.
- **`relay-7`: no attack found on either version query**, at 1 session, at 2 sessions and saturated at 3, under the model's assumptions. A rewritten version halts the receiving end at its signature check before it acts on the version. Both directional keys stay secret at both ends (the four confidentiality queries), and the server's transcript signature stays authentic.
- **The last query fails from 2 sessions on in every model**, as in `pqtg-relay-handshake-clientauth.vp`: an honest hello replayed into a second session ("duplicate acceptance"). The replay guard in `src/replay.rs` refuses it, outside the model.
- **The mutant without the client's version in the transcript changes nothing in the model**, as predicted: the transcript still holds the client's signature over a digest of that version. The known-answer tests catch that change in the code (`kat_relay_v7_hello_transcript_keys_and_ratchet` in `tests/kdf_kat.rs`, `kat_relay_v7_through_the_hello_structs` in `src/relay.rs`).

So the version binding of `relay-7` is symbolically checked within the bound above: no attack found. That is not a proof: Verifpal is bounded, sound and incomplete.

Mapping and limits:
- `v_client` and `v_server` are the `version` fields of `RelayHello` and `RelayServerHello`. In the code both read `relay-7`; the model gives them two names so that each query asks about one sender's value. Verifpal 1.4.10 refuses to send a `knows public` constant, since every principal already holds one ("sanity error: Server already knows `v_client`", from a run of the design's model as written during the build, not kept in the repository), so each version is held by its sender (`knows private`) and leaked at once (`leaks`): the attacker holds both strings from the start, as it would public ones, and its search includes putting the receiver's own version in place of the sender's: the `relay-7` model's `--verbose` log at 1 session (`verifpal-output-relay-handshake-version-r7-1session-verbose.txt`) shows the attacker building the hello digest over the server's version, `HASH(v_server, client_random, PUBKEY(kem_sk))`. A first round during the build, with the versions private and not leaked, where the attacker could not use the server's version before it crossed the wire, and with the six queries of the design, gave the same codes on those six; it is not kept in the repository.
- `HASH(v_client, client_random, kem_ek)` stands for `relay_hello_digest`, and the nested hash of the transcript for `relay_transcript`. Left out as public values, as in the other relay models: both SLH-DSA (Stateless Hash-Based Digital Signature Algorithm) keys, the timestamp, and the client's Falcon key inside the hello digest (the hello signature is checked under that key).
- The code compares each version with its own first, then checks the signature. The model checks the signature first, then acts on the version: the question is whether a rewritten version gets past the signature check, and the code's comparison can only refuse earlier.
- Not modelled: the record layer, the offer accounting of `relay-7`'s second offer slot (`docs/KEY-SCHEDULE.md` §6, "Offer slots", and §7), and timing.

Run: `verifpal verify formal/pqtg-relay-handshake-version-r7.vp --sessions 1` (or `--sessions 2`, or `--saturate`); add `--result-code --quiet` for the compact verdict.

## Wire 4.0 handshake (added 2026-11-11)

The next wire version is designed and not built
(`docs/design/ALGORITHM-PROFILES-2026-11-09.md`, section 4.3). Its handshake
was modelled before any code, in two families:

| Files | What they ask | Cost |
|---|---|---|
| `pqtg-v4-core*.vp` (8 models) | What the attacker learns, and what happens when a key leaks: either leg lost, both signing keys leaked afterwards, the ephemeral key leaked, one direction key leaked. One control and one mutant | seconds each; the ones expected to hold are also saturated |
| `pqtg-v4-handshake*.vp` (8 models) | Whether the offer, the chosen suite, the key mode or the server's parameters can be changed on the path. Four mutants, each leaving one of them out of a signature | 15 to 40 minutes each, several gigabytes each |

The suite rules on their own are `pqtg-suites*.vp`
(`docs/SIGNATURE-SUITES-2026-11-11.md`): three models of 2026-11-11, and two
of 2026-11-15 for the default suite of that day (ML-KEM-1024 with
ML-DSA-87), `pqtg-suites-std3-broken.vp` and
`pqtg-suites-contrast-accepts-std3.vp`.

On names. The models of this section and of the next call the standard
suite's algorithm identifier `alg_mldsa65`, because ML-DSA-65 was the
standard suite when they were written. A symbolic model has no parameter
sets: the identifier is a public name inside the signed bytes. They read
the same for the default suite and were not rerun under another name.

Results, reading, the one verdict that is a tool artefact, and limits:
**`V4-HANDSHAKE-RESULTS-2026-11-11.md`**. Run with `sh formal/run-v4.sh core`
and `sh formal/run-v4.sh full`.

## Relay handshake with the suite rules (added 2026-11-12)

No relay speaks this: it is the relay-7 handshake as it would be with a
signature suite offered and chosen, the way wire 4.0 does it for the
gateway. Modelled before any code, like the wire 4.0 handshake above. The
client's offer is inside its hello and under its hello signature; the
server's choice is inside its hello and under the transcript signature;
every signature covers the algorithm id and a domain of the relay's own.
Both versions stay signed as in relay-7. The offer, the choice and the two
versions are known to the attacker, who may replace any of them on the path.

Queries, in the order of the result code: the four direction keys
(client-to-server and server-to-client, at each end), then the authenticity
of the transcript signature, the hello signature, the offer, the choice,
the client's version and the server's version.

| Model | What changes | 2 sessions | Saturated |
|---|---|---|---|
| `pqtg-relay-suites.vp` | nothing | `c0c0c0c0a0a1a0a0a0a0` | unchanged, search exhausted at 3 sessions |
| `pqtg-relay-suites-mutant-offer-unsigned.vp` | MUTANT: the offer left out of the hello digest | `c0c0c0c0a0a1a1a0a0a0` | not run |
| `pqtg-relay-suites-mutant-choice-unsigned.vp` | MUTANT: the choice left out of the transcript | `c0c0c0c0a0a1a0a1a0a0` | not run |

Reading. Within the tool's bound the four keys stay secret, the server is
authenticated, and neither the offer, the choice nor a version can be
changed on the path. Each mutant fails on its own query and only there, so
the base model's result on the offer and on the choice comes from the
signatures. The query on the hello signature fails in all three, as it does
for relay-7: a recorded hello verifies a second time, which the relay
refuses with a signed time and a replay guard that the tool cannot express.

Limits. Bounded and symbolic: no attack found with two sessions (three
where saturated), with ideal primitives; not a proof. One suite and one
algorithm id: the suite rules themselves are in `pqtg-suites*.vp` and
`lean/PQTGProofs/Suites.lean`. No ratchet, no records, no physical key, no
clock. And it is a design: it says nothing about an implementation, since
there is none.

Run: `verifpal verify formal/pqtg-relay-suites.vp --result-code` (3 s; add
`--saturate`, 19 s), and the same for the two mutants. Outputs:
`formal/verifpal-output-relay-suites*.txt`.
