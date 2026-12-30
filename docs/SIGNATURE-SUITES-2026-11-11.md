# Signature suites: ML-DSA as the standard, Falcon-512 as an option

Date: 2026-11-11, updated 2026-11-15. Status: registry, choice rule and
signing layer built and tested; **not wired into the handshake**. Wire `2.1`
and `3.2` still sign with Falcon-512 only.

> Note of 3 December 2026: wire `4.0` has carried these suites since
> 18 November (`docs/CHANGES-IN-DETAIL-4.0.md`). It is off unless a gateway's settings list it.
> Where this document says that nothing is on the wire, it describes
> 15 November.

**The default is ML-DSA-87 with ML-KEM-1024, category 5.** ML-DSA-65 with
ML-KEM-768 stays as the lighter option of the same profile, for a peer whose
policy lists it. Falcon-512 stays available for links where size matters
more than standardization.

From 11 to 15 November this document and the code said ML-DSA-65 only, and
the category 5 suite was a reserved name. The decision of the 15th was taken with a Common Criteria
evaluation in view. CNSA 2.0 (the Commercial National Security Algorithm
Suite of the United States' National Security Agency, for national security
systems) asks for ML-KEM-1024 and ML-DSA-87; the network device protection
profile lists the same pair as we read it on 9 November.
Which parameter sets the evaluation lab accepts is to be confirmed with it,
and is not settled by this code. The Canadian guidance (ITSP.40.111) and a
FIPS validation accept ML-DSA-65 as well, which is why it stays as an
option.

**What the default does not do.** It gives this handshake the parameter
sets those lists name. It does not make this handshake a channel that the
network device profile evaluates: as read on 9 November (the algorithm
profiles design, section 4.7), that profile leaves out software-only
products and takes IPsec, SSH, TLS, DTLS or HTTPS as its trusted channels,
so a product evaluated under it would be an appliance or an image whose
administration and audit export use one of those with ML-KEM-1024 and
ML-DSA-87. Whether a gateway whose data channel is a protocol of its own
can be evaluated, and under which security target, is a question for the
evaluation lab.

## Requirements this answers

| Source | Requirement | State after this work |
|---|---|---|
| PQTG upgrade requirements, R4 | ML-DSA by default, Falcon-512 kept as an option; a peer offering only Falcon is refused when policy says ML-DSA; Lean lemmas extended | Rule built and tested in `src/suite.rs`; refusal proved for every offer (`no_downgrade`). Not yet on the wire. |
| Same, R4, as decided on 2026-11-15 | ML-DSA-87 with ML-KEM-1024 by default, ML-DSA-65 with ML-KEM-768 where a peer's policy lists it | **Built on 2026-11-15**, with the identifiers the design had reserved (0x0112, 0x0212, 0x1002). The lighter suite is never chosen for a policy that does not list it (`choose_only_listed`, `no_downgrade_to_std3`). Not yet on the wire. |
| Same, R6 | Negotiation policy | The choice rule and the per-peer policy type exist. The client registry reads one key per line; a client's suites are those its lines name with `suites=`, or its profile's default suite alone, and the registry says which clients may use the lighter suite and which registered keys cannot sign in (`src/policy.rs`, since 2026-11-22). Logging of each choice and reload are not built. |
| Algorithm profiles design, 4.1 | Identifiers, suites, profiles | Implemented as specified for std-5, std-3 and compact. |
| Algorithm profiles design, 4.2 | One profile per peer | Enforced by `PeerPolicy::new` and `choose_suite`. |
| Algorithm profiles design, 4.3 | `choose_suite`; client checks the choice is in its offer | Implemented: `choose_suite`, `check_chosen`. The hellos, the transcript and the key schedule of wire 4.0 are not. |
| Algorithm profiles design, plan step 2 | Symbolic model before any wire code | Three Verifpal models, below. They model the suite rules on the v3 message flow, not the full v4 messages. |

## What `src/suite.rs` contains

- **Identifiers**, 2 bytes each, one range per kind: ML-KEM-768 0x0111 and
  ML-KEM-1024 0x0112; Falcon-512 0x0205, ML-DSA-65 0x0211 and ML-DSA-87
  0x0212; suites std-3 0x1001, std-5 0x1002 and compact 0x1101. 0x0000 is
  invalid.
- **Suites.** `std-5` is ML-KEM-1024 with ML-DSA-87 (category 5), the
  default. `std-3` is ML-KEM-768 with ML-DSA-65 (category 3), the lighter
  option. `compact` is ML-KEM-768 with Falcon-512 (category 1 for the
  signature).
- **Profiles.** `standard` (std-5 and std-3) and `compact`. A peer's policy
  holds one profile, and lists the suites of it the peer may use. The policy
  of a peer whose configuration names nothing lists std-5 alone.
- **A policy that lists both standard suites is only as strong as the
  lighter one.** Whoever can forge an ML-DSA-65 signature can answer with
  std-3 in the peer's name; the server's order of preference does not
  protect against that. Both are listed only while a peer moves from one to
  the other. The symbolic contrast model below shows the loss.
- **`choose_suite`.** Refuses an offer that contains a known suite of another
  profile. Otherwise takes the first suite of the policy, in the server's
  order, that is offered and for which a key share and a server key exist.
  Unknown identifiers are skipped.
- **`signed_bytes`.** What is signed is
  `label ‖ algorithm id ‖ len(domain) ‖ domain ‖ len(message) ‖ message`.
  A signature made with one algorithm, or for one purpose, is not a signature
  for another.
- **`SigIdentity` and `verify`.** Key generation, signing and verification
  for the three algorithms, with exact key and signature lengths checked
  before any cryptography. `verify` returns `Ok(())` or an error, never
  `Ok(false)`.
- **One place signs.** On the trunk, `SigIdentity::sign` makes its signature
  through `crate::signing::sign` (`src/signing.rs`), as site
  `SuiteSignature`. A signing fault in this layer therefore stops the process
  like any other, and `tests/fault_stop_sources.rs` still finds one signer
  call in the source tree. On the branch cut from main, which has no
  `src/signing.rs`, the module called the signer directly.

## Sizes, as this library produces them

| | ML-DSA-87 | ML-DSA-65 | Falcon-512 |
|---|---|---|---|
| Verification key | 2592 bytes | 1952 bytes | 897 bytes |
| Signature | 4627 bytes | 3309 bytes | **809 bytes** |

| | ML-KEM-1024 | ML-KEM-768 |
|---|---|---|
| Encapsulation key | 1568 bytes | 1184 bytes |
| Ciphertext | 1568 bytes | 1088 bytes |

What the default costs against the lighter suite: 640 bytes more for each
verification key, 1318 more for each signature, 384 more for a key share and
480 more for a ciphertext.

`paraxiom-pqc` encodes Falcon-512 signatures in the constant-time format,
809 bytes: a header byte, a 40-byte nonce and each coefficient on 12 bits.
The figure of 666 bytes often quoted is the size of the padded format, which
compresses the coefficients and which this library does not produce
(corrected 2026-11-11; this paragraph first called the two the fixed-length
and the variable-length form). So the saving per
signature against ML-DSA-65 is 2500 bytes, not 2643, and 3818 bytes against
ML-DSA-87. Checked by
`each_algorithm_signs_and_verifies_with_the_documented_sizes`.

## Measured on the bench boards (2026-11-15)

The algorithms of the three suites, each stage alone, through PQTG's own
provider and signing layer (`benches/suites.rs`), on the two bench boards:
both Cortex-A53, four cores at 1.33 GHz. The benchmark was built from commit
8f441b7 for aarch64 (static, in the pinned board image, rustc 1.99.1) and
run once on each board, about three minutes, as an ordinary user, with the
relay idle. Criterion's estimates:

| | Kria KR260 | Second board |
|---|---|---|
| ML-KEM-1024: key pair | 0.75 ms | 0.75 ms |
| ML-KEM-1024: encapsulation | 0.85 ms | 0.85 ms |
| ML-KEM-1024: decapsulation | 1.75 ms | 1.76 ms |
| ML-KEM-768: key pair | 0.51 ms | 0.51 ms |
| ML-KEM-768: encapsulation | 0.58 ms | 0.58 ms |
| ML-KEM-768: decapsulation | 1.22 ms | 1.21 ms |
| ML-DSA-87: key pair | 3.27 ms | 3.27 ms |
| ML-DSA-87: signature | 7.09 ms | 6.79 ms |
| ML-DSA-87: verification | 2.05 ms | 2.05 ms |
| ML-DSA-65: key pair | 2.10 ms | 2.10 ms |
| ML-DSA-65: signature | 5.55 ms | 5.45 ms |
| ML-DSA-65: verification | 1.24 ms | 1.24 ms |
| Falcon-512: key pair | 48.1 ms | 50.1 ms |
| Falcon-512: signature | 4.35 ms | 4.37 ms |
| Falcon-512: verification | 0.34 ms | 0.34 ms |

Reading, on the Kria's figures:

- **The default against the lighter suite.** A signature and its check take
  9.1 ms with ML-DSA-87 where ML-DSA-65 takes 6.8 ms. The three key
  encapsulation steps together take 3.3 ms with ML-KEM-1024 where ML-KEM-768
  takes 2.3 ms.
- **Against the budget of 2026-10-22**, 10 ms for a signature and its check
  on that board: the default is inside it on average, with little room. An
  ML-DSA signature does not take the same time twice (the signer tries
  again until a candidate passes), so some signatures are over. The
  benchmark of 2026-11-06, which gave medians and went to the library
  directly, had 7.8 ms.
- **Adding the parts up.** By the design's message flow each side of a
  handshake of the next wire version signs once and verifies once; the
  client also makes a key pair and decapsulates, and the server
  encapsulates. That is about 11.6 ms of these operations on the client and
  10.0 ms on the server with the default, 8.5 ms and 7.4 ms with the lighter
  suite, 6.4 ms and 5.3 ms with the compact one. It is a sum of measured
  parts, not a measured handshake: no code speaks that wire version.
- **Falcon-512 makes a key pair in about 48 ms** on these boards, where
  ML-DSA takes 2 to 3 ms. It matters only where a key is made for each
  session, which no suite does.
- ML-KEM-768 gives the figures of 2026-11-06 again (0.50, 0.58 and 1.22 ms
  then), on another build of the benchmark.

One run on each board, on idle boards. Nothing here is a timing of a
handshake, of a session, or of anything on the wire.

## What was checked

### Tests

`cargo test --locked --lib suite::` runs 15 tests: identifiers, the default
and its sizes, policy shape, offer shape, the choice rule, the lighter suite
chosen only where the policy lists it, every offer of one to three
identifiers against four policies, the client's check, sign and verify for
the three algorithms, the signing site, changed message, domain, algorithm
and key, malformed inputs, the encoding, the Falcon-key-against-a-standard-peer
case, and the ML-DSA-65-key-against-a-default-peer case.

`tests/provider_acvp.rs` runs NIST's ACVP cases that the library ships for
ML-KEM-1024 and ML-DSA-87 through the provider, as it does for ML-KEM-768
and ML-DSA-65: key generation from NIST's seeds, the encapsulation keys NIST
marks valid and no others, signatures NIST marks valid and no others.

### Symbolic models (Verifpal 1.4.10, active attacker)

Result codes read `c` confidentiality, `a` authentication, `0` holds, `1`
attack found, in the order: server's session key, client's session key,
server authenticated to client, client's hello authenticated to server.

| Model | Code | Reading |
|---|---|---|
| `formal/pqtg-suites.vp`: standard suite on both sides; algorithm id, domain, offer and choice inside the signatures | `c0c0a0a1` | Both session keys secret, server authenticated. |
| `formal/pqtg-suites-compact-broken.vp`: both parties' Falcon keys and the QKD key given to the attacker; each side's policy for the other is standard | `c0c0a0a1`, unchanged with `--saturate` | A broken compact suite gives nothing against a standard-only peer. |
| `formal/pqtg-suites-contrast-accepts-compact.vp`: **not the design**; a client that would also accept the compact suite, Falcon key known to the attacker | `c0c1a1a1` | The client's session key is lost and the server is not authenticated. This is why a peer has one profile. |
| `formal/pqtg-suites-std3-broken.vp` (2026-11-15): the default suite on both sides; both parties' ML-DSA-65 keys and the QKD key given to the attacker; each side's policy for the other lists the default suite alone | `c0c0a0a1`, unchanged with `--saturate` | A broken lighter suite gives nothing against a peer whose policy lists the default suite alone. |
| `formal/pqtg-suites-contrast-accepts-std3.vp` (2026-11-15): **not the default**; a client whose policy for the server also lists the lighter suite, the server's ML-DSA-65 key known to the attacker | `c0c1a1a1` | The client's session key is lost and the server is not authenticated. A policy that lists both is only as strong as the lighter suite. |

A symbolic model has no parameter sets: a signature algorithm is a name
inside the signed bytes and a key. The first three models were written when
the standard suite was ML-DSA-65 and call its identifier `alg_mldsa65`; they
read the same for the default suite, and were not rerun under another name.
The two models of 15 November are their counterparts with the second
identity read as the lighter suite's, each with its own run.

The last query fails in every model for the reason given in
`formal/CLIENTAUTH-RESULTS-2026-09-12.md`: the hello is one flight, and the
tool has no clocks or server state. The code refuses a replayed hello with a
time stamp and a replay guard. A replayed hello exposes no secret.

Verifpal is symbolic and bounded: a pass means no attack was found within the
session bound, with idealized primitives. Outputs are saved next to the
models as `verifpal-output-suites*.txt`.

### Lean 4

`cd lean && lake build` passes. No `sorry`. The new files declare no axiom;
`#print axioms` shows only Lean's own (`propext`, `Quot.sound`,
`Classical.choice`).

`lean/PQTGProofs/Suites.lean`, 23 theorems (18 on 11 November, 5 added on
15 November with the third suite), about the choice rule and the encoding:

- whatever is chosen is in the policy, was offered and is available;
- with a well-formed policy the chosen suite is in the policy's profile, so
  **for every offer** a standard policy never yields the compact suite
  (`no_downgrade`) and a compact policy never yields a standard one;
- a suite the policy does not list is never chosen (`choose_only_listed`),
  so **for every offer** a policy that lists the category 5 suite alone
  never yields the category 3 one (`no_downgrade_to_std3`);
- the first suite of the policy is the choice whenever it is offered and
  available (`prefers_first`): the server's order decides, not the peer's;
- an offer containing a known suite of another profile is refused;
- the choice does not depend on the order of the offer;
- the signed bytes determine the algorithm, the domain and the message;
- **agreement**: if a verifier accepts, and signatures under the signer's key
  are unforgeable, then the signer signed for exactly that algorithm, domain
  and message; a standard verifier never accepts on a Falcon signature; the
  signer meant the algorithm of a suite the verifier's policy lists
  (`accepted_implies_signer_meant_a_listed_suite`), so a verifier whose
  policy lists the category 5 suite alone never accepts on an ML-DSA-65
  signature (`category5_verifier_never_accepts_mldsa65_intent`).

The model says nothing of strength: categories are not in it. That a policy
which lists both standard suites can end on the lighter one is a property of
the rule, shown by the contrast model above, not an error in it.

`lean/PQTGProofs/RecordLayer.lean`, 9 theorems, about the session record
layer of wire 2.1 and 3.2 as a state machine:

- **for every sequence of frames presented**, the accepted counters are
  consecutive from the expected one: no replay, no reordering, nothing older
  than the receiver's position;
- a sender never reuses a counter;
- with one key per direction, no two frames share a (key, nonce) pair;
- with a single key for both directions, the first request and the first
  response do share one. That is the defect of the 2026-10-14 advisory, as a
  theorem.

On 2026-11-11 the repository had 138 theorems: the 111 on sizes and
structure, and these 27. Today's count is in `lean/README.md`.

## What this does not show

- **No computational proof.** Unforgeability is a hypothesis of the agreement
  theorem. Nothing here reduces the protocol's security to ML-KEM or ML-DSA in
  a game-based model.
- **The Lean models are models.** Nothing proves that the Rust code
  implements them. The link is by reading, and by the unit tests.
- **Nothing is on the wire.** No handshake carries a suite, an offer or a
  choice yet. That is step 6 of the design's plan, after the provider and the
  key store.
- **No validation.** The implementations are not validated under any scheme,
  and Falcon-512 is not a final standard. ML-DSA and ML-KEM being standards,
  and category 5 being what CNSA 2.0 asks for, does not make this code
  compliant with anything.
- **No size lemma in Lean for the category 5 sizes.** `MLKem.lean` states the
  ML-KEM-768 sizes only, and no Lean file states the ML-DSA sizes. The code's
  sizes for ML-KEM-1024 and ML-DSA-87 are checked by the suite tests against
  keys and signatures the library makes, and by NIST's cases.
- **No handshake of the next wire version is measured**, since none
  exists. The stages are (section "Measured on the bench boards"), once on
  each board.

## The hash profile: SLH-DSA as a choice (2026-11-26)

Built on 26 November. SLH-DSA (FIPS 205) is the standard made from SPHINCS+. Its security
rests on a hash function alone, where ML-DSA and Falcon both rest on
lattices: it is the signature to hold if lattices were ever to fall.

| Suite | Identifier | Key exchange | Signature | Category | Public key | Signature | Client hello |
|---|---|---|---|---|---|---|---|
| `hash-5`, the profile's default | 0x1202 | ML-KEM-1024 | SLH-DSA-SHAKE-256s (0x0204) | 5 | 64 | 29,792 | 31,540 |
| `hash-1` | 0x1201 | ML-KEM-768 | SLH-DSA-SHAKE-128f (0x0203) | 1 | 32 | 17,088 | 18,420 |
| `hash-5f` (27 November) | 0x1203 | ML-KEM-1024 | SLH-DSA-SHAKE-256f (0x0206) | 5 | 64 | 49,856 | 51,604 |

Sizes in bytes; the hello is with one suite, one key share and a 12-byte
SAE ID (8,903 under `std-5`).

- **A third profile, under the rules of the two others.** A client has one
  profile. Its line in the clients' file starts with the name of its key's
  algorithm, which fixes the profile; without `suites=` it has `hash-5`
  alone; `hash-1` is for a client whose line lists it, and a client with
  both is only as strong as `hash-1`.
- **What it does not change.** The key exchange is ML-KEM under every
  suite. A session of the hash profile still rests on a lattice for its
  secrecy; what rests on hashes alone is who is speaking. A profile whose
  key exchange is not a lattice would need another key exchange, which
  this build does not have.
- **Size.** A hello of wire 4.0 may be 64 KiB, where it was 16: one
  SLH-DSA signature does not fit in 16 KiB. That is what a peer can make a
  gateway hold before it has shown who it is. The earlier wire versions
  keep 16 KiB.
- **Time.** One SLH-DSA-SHAKE-256s signature takes about 1.2 s on the Mac
  and about 13 s on a Kria board (measured on 15 November, for the audit
  key); one SLH-DSA-SHAKE-128f signature about 0.4 s on the board (the
  figure of the design of 9 November). A handshake has two signatures, one
  on each side. So `hash-5` is for machines of a desktop's speed: between
  two boards a handshake would take about 26 s, over the ten seconds a
  tunnel's handshake is given. `hash-1` runs on the boards. No handshake
  of this profile was measured on a board.
- **Category 5 on a small machine: `hash-5f`, since 27 November.**
  SLH-DSA-SHAKE-256f is the fast form of category 5: a signature of 49,856
  bytes, under the limit of 64 KiB, made in about a tenth of the time of
  SLH-DSA-SHAKE-256s (1.34 s on a Kria board, measured on 3 November in
  the signature bench, against about 13 s). It
  came with `paraxiom-pqc` 0.3.0, published the same day. It is given like
  `hash-1`, only where a line of the clients' file lists it
  (`suites=hash-5f`), and it is of category 5 like the default, so it is
  not a lighter suite. Its identifier, 0x0206, is new: the design had
  reserved none. A key of it is tried when the key store loads it, like a
  key of SLH-DSA-SHAKE-256s, and not at every start. No handshake under it
  was run on a board.
- **The design said otherwise.** Section 4.2 of the design of 9 November
  keeps SLH-DSA out of handshakes, for the size and the time above. This
  reverses it as an option.
- **Checked:** the suite tests (sizes against keys and signatures the
  library makes), both suites end to end over sockets for key delivery and
  for a tunnel, the clients' file, the vectors of the independent
  implementation, and the Lean model with three more theorems. **Not
  checked:** no symbolic model was run with the third profile; nothing was
  run on a board.

## Next steps, in the design's order

1. Key store with roles, so a gateway can hold an ML-DSA identity next to
   its Falcon one (plan step 4). **Done**: `src/keystore.rs` holds
   `ml-dsa-87` and `ml-dsa-65` keys for the two handshake roles.
2. Per-peer policy in the configuration (step 5). **First parts done**: the
   client registry and the record of each start (`src/policy.rs`).
3. The v4 hellos, transcript and key schedule, with known-answer vectors
   (step 6). The Verifpal models of the full v4 messages exist
   (`formal/V4-HANDSHAKE-RESULTS-2026-11-11.md`).
4. A reference client (step 7).
