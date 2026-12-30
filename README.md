# PQTG — Post-Quantum Transport Gateway

**Traffic recorded today can be decrypted later.** Many links still agree their
keys with elliptic curves or RSA, which a large enough quantum computer
breaks. Someone who copies the traffic now only has to wait. For data that
must stay secret for years, the exposure has already begun.

PQTG is a gateway you put in front of a sensitive link. It carries the link
over post-quantum cryptography, so you can protect it now and migrate the
systems behind it at your own pace.

📄 **Citation**: S. Cormier, "Post-Quantum Protection of QKD Key Delivery: the
ETSI GS QKD 014 Interface," Zenodo, version 3, November 2026.
DOI: [10.5281/zenodo.24141165](https://doi.org/10.5281/zenodo.24141165).
Version 3 corrects errors in the earlier versions (September 2025, February
2026); its first page lists them. Please cite version 3.

## Why it is needed

- **The recording happens before the quantum computer exists.** Changing the
  algorithms later does not protect what was copied earlier.
- **Replacing cryptography inside every system takes years.** A gateway
  protects the link first, without changing the application behind it.
- **Quantum key distribution (QKD) has the same gap.** The keys are made by
  physics, but the standard interface that delivers them (ETSI GS QKD 014)
  runs over TLS. Where that TLS uses a classical key exchange, whoever
  records the delivery and breaks it later has the keys.

## Where it fits

| Your situation | What PQTG does |
|---|---|
| A QKD system delivers keys over classical TLS | Carries the delivery over post-quantum cryptography; the vendor's TLS stays on the local machine |
| A link between two sites carries data that must stay secret for years | Two PQTG relays carry any TCP service between them |
| You are rebuilding links after a security incident | Lets only listed keys in and protects the rebuilt link; for key delivery, it also signs a log of what it delivered |

**It is not a tool for stopping an attack in progress.** It does not find or
remove an intruder, and someone who controls a machine at either end, or holds
an authorized key, is not stopped by it. During an incident, isolate the link
and replace its credentials first.

## What has been tested

- **NIST's test server.** On 26 December 2026 the gateway's AES-256-GCM,
  SHA3-256 and HMAC-SHA3-256 passed all 569 cases of a sample session on
  NIST's ACVTS Demo server. That is a test and not a validation: PQTG has no
  NIST certificate. See `tools/acvp-symmetric`.
- **NIST's published cases** for the same three: 1,431 compared, 1,431 equal.
- **The test suite**: 1,638 tests pass on Linux with Rust 1.101.
- **Formal checks** of named properties, in models and on parts of the code.
- **A review of 3.1.0** gave seven findings. All seven are fixed.

The details, and what has not been done, are on one page:
`docs/ASSURANCE-STATUS-2026-11-12.md`.

## How it works

For key delivery, PQTG runs on the machine that hands out the keys and:

1. Listens on a post-quantum port for external clients
2. Admits only clients listed in `authorized_keys`; the client signs its hello
   to prove it holds its key
3. Agrees session keys with **ML-KEM** (FIPS 203)
4. Passes requests to the key manager's own API on the local machine
5. Can mix a key from the key manager into the session key (hybrid)

## Cryptographic stack

PQTG is written entirely in Rust. The post-quantum, AEAD and hash primitives
below go through **[paraxiom-pqc](https://github.com/Paraxiom/paraxiom-pqc)** (pure Rust):

The default gateway protocol, wire `3.2`, uses:

| Layer            | Algorithm                  | Standard       |
|------------------|----------------------------|----------------|
| Key encapsulation| ML-KEM-768                 | FIPS 203       |
| Handshake sig.   | Falcon-512                 | FIPS 206 (pending) |
| Second client key| SLH-DSA-Shake128f (allow-list match only, signs nothing) | FIPS 205 |
| Audit checkpoints| SLH-DSA-Shake128f (the gateway's own identity key) | FIPS 205 |
| AEAD             | AES-256-GCM                | NIST SP 800-38D |
| Transcript / KDF | SHA3-256                   | FIPS 202       |

Wire `4.0`, off unless you list it, lets a client choose among suites you
allow. Its default is ML-KEM-1024 with ML-DSA-87 (FIPS 203 and 204); others
sign with ML-DSA-65, Falcon-512 or SLH-DSA.

> The classical-TLS client to the vendor's KME (loopback / private VLAN) depends
> on `ring` (C + assembly) for the classical handshake. The network-exposed
> post-quantum channel above is pure Rust; removing `ring` awaits a
> production-grade pure-Rust TLS provider.

## Wire protocol (v2)

```
ClientHello { client_random, kem_ek, falcon_vk, slh_dsa_vk, requested_size }
ServerHello { server_random, falcon_vk, slh_dsa_vk, kem_ciphertext, transcript_sig }

transcript  = SHA3("pqtg-transcript-v2" || cr || sr ||
                   len(ek) || ek || len(vk) || vk || len(ct) || ct)
kem_ss      = ML-KEM-768.Decapsulate(client_dk, kem_ciphertext)        // client
            = ML-KEM-768.Encapsulate(client_ek)                        // server
session_key = SHA3("pqtg-session-v2" || kem_ss || transcript)
```

Protocol v2 is PQC-only: the gateway never mixes a QKD key into a v2 session,
because v2 cannot carry the ETSI 014 `key_ID` a client would need to fetch the
same key (`src/proxy.rs::handshake_v2`). QKD mixing (Hybrid mode) exists only
in protocol v3.

The v3 gateway protocol (`docs/PROTOCOL-V3-QKD-KEYID.md`: transcript-bound
ETSI 014 `key_ID`, signed key-mode negotiation, client-signed hello) and the
relay (`src/relay.rs`) use the domain-separated, keyed key schedule specified
in `docs/KEY-SCHEDULE.md`, with known-answer vectors under `tests/vectors/`
generated by an independent implementation. The v2 handshake schedule above is
unchanged for existing clients; its session layer changed in wire `2.1`.

Session layer (wire `2.1` and `3.2`): the session key is not used as an AES
key. Both ends expand it into one AES-256-GCM key per direction, each
direction counts its own nonces from 0, and each end accepts only the next
expected frame, so replayed, reordered and reflected frames are refused
(`docs/KEY-SCHEDULE.md` §5, `docs/CLIENT-INTEGRATION.md` §2.1). Up to wire
`2.0` and `3.1` one key served both directions with both counters at 0, which
reused AES-GCM nonces across directions; see the 2026-10-14 advisory in
`SECURITY.md`. The gateway refuses those older versions.

## Installation

```bash
# On your QKD hardware (Toshiba / IDQ / similar)
git clone https://github.com/Paraxiom/pq-transport-gateway
cd pq-transport-gateway
cargo build --release
sudo ./target/release/pq-qkd-proxy --generate-keys

# Later: check the audit log against the gateway's public bundle
./target/release/pq-qkd-proxy --verify-audit-log /var/log/pq-qkd-proxy/audit.log /etc/pq-qkd-proxy/proxy.pub
```

## Configuration

Edit `/etc/pq-qkd-proxy/config.toml`:

```toml
[proxy]
listen = "192.168.1.100:8443"

[qkd]
vendor_api  = "https://localhost:443"
vendor_cert = "/etc/qkd/vendor-cert.pem"

[security]
pq_algorithm   = "falcon512"
sig_algorithm  = "slh-dsa-shake128f"
authorized_keys = "/etc/pq-qkd-proxy/authorized_keys"
```

## Authorized keys format

```
falcon512+slh-dsa-shake128f <base64(falcon_vk(897) || slh_dsa_vk(32))> perm=read,write client@example.com
```

A key speaks wire `3.2`. Wire `2.1` is off by default, because its hello is
not signed (`docs/THREAT-MODEL.md`, L6). A client that cannot move yet needs
two things: `versions = ["3.2", "2.1"]` under `[proxy]`, and `wire=2.1` on
its line. That key is then refused on `3.2`.

```
falcon512+slh-dsa-shake128f <base64(falcon_vk(897) || slh_dsa_vk(32))> perm=read wire=2.1 legacy-client@example.com
```

A client gets a QKD key (a hybrid session) only under an SAE ID its line
lists with `sae=`. A hello that names any other SAE ID is refused, and a key
with no list gets no QKD key. Sessions without QKD need no list.

```
falcon512+slh-dsa-shake128f <base64(falcon_vk(897) || slh_dsa_vk(32))> perm=read sae=sae-102 site-102@example.com
```

## Security properties

- **No external TLS**: vendor TLS stays on `127.0.0.1`
- **PQ-only externally**: every external connection uses Falcon + ML-KEM
- **Hybrid optional (v3 only)**: in protocol v3 a QKD key, when the client and the KME
  support it, is mixed into the session key; v2 sessions are PQC-only
- **Authenticated key agreement**: server signs the full handshake transcript
- **Forward secrecy**: ephemeral ML-KEM keypair per handshake
- **Audit logging**: connections, key requests, QKD key use and refused clients are
  appended to a JSON-lines log. Each run's lines are hash-chained, and the gateway signs
  the chain with its SLH-DSA-Shake128f key every `audit_checkpoint_events` events or
  `audit_checkpoint_secs` seconds; `--verify-audit-log` checks a log. The key is a file
  on the same host, so this catches changes made without it, not by whoever controls the
  host, and events after the last checkpoint are not signed yet (`docs/THREAT-MODEL.md` T9)
- **Alarms**: when the key manager gives the gateway no QKD key, the gateway asks its
  status for that SAE and writes an `alarm` record to the audit log: `sae_drained` when
  the key manager reports no key in store, `qkd_key_unavailable` otherwise. The record
  names the SAE and the client key it was asked for. The same goes to the log as an
  `ALARM` line, at most once a minute for each kind and SAE. An alert on
  `"event_type":"alarm"` catches every one
- **Standards status**: Falcon-512 (FN-DSA, FIPS 206) is still a draft standard, and it is
  the only signature algorithm the protocol uses (server transcript, v3 client hello,
  per-frame signatures). Clients also present an SLH-DSA-Shake128f (FIPS 205) key, but it
  is only matched against `authorized_keys`; nothing is signed or verified with it, so
  authentication rests on Falcon-512 alone

## Formal verification

Lean 4 files live under [`lean/`](lean/); [`lean/README.md`](lean/README.md)
says what each one states. There are two kinds:

- *Size checks* (byte sizes, framing limits, parameter values, primality of
  moduli) against the FIPS standards. They are arithmetic on constants
  copied by hand, not security properties.
- *Model properties*: statements that hold for every input of a small model
  of one mechanism (the record layer, the suite rules, the transcript
  encoding, the hello replay guard, the key schedule against a symbolic
  attacker, agreement on the signed fields). They do not show that the Rust
  code implements the model.

Neither kind re-derives cryptographic security from lattice arithmetic.
EUF-CMA / IND-CCA properties are assumptions, inherited from the respective
standards and from the `paraxiom-pqc` crate. Where a theorem needs such an assumption, it is
a stated hypothesis of that theorem. No file declares an axiom.

```bash
sh lean/check.sh
```

## Status

This is `4.0.0`. The gateway's default wire is still `3.2`. The relay speaks
`relay-7` and refuses the `relay-4` of 3.x, so both ends of a tunnel must be
upgraded together. Wire `4.0`, where the client chooses its algorithms, is
off unless the settings list it. See "Before upgrading from 3.1.3" in
`CHANGELOG.md`.

`3.1.1` corrected seven findings of a review of `3.1.0`, and `3.1.2` brought
its dependencies up to date: **anything before `3.1.2` should be upgraded**.

`3.1.0` turned wire `2.1` off by default, bound SAE IDs to client keys and
limited each client's handshakes and key requests; **`3.0.0` should be
upgraded** (advisory of 2026-11-12 in `SECURITY.md`, and "Before upgrading
from 3.0.0" in `CHANGELOG.md`). It speaks the same wire versions as `3.0.0`.

**`2.0.0` must not be used**: its gateway session sealed
both directions under one AES-GCM key with nonces counted from 0 on each
side, so a request and the response at the same position shared a key and
nonce (advisory of 2026-10-14 in `SECURITY.md`). `3.0.0` gives each
direction its own key and accepts only the next expected frame, on wire
`2.1` and `3.2`; it refuses `2.x` peers, so gateways and clients must be
upgraded together. See `CHANGELOG.md`. **`1.0.0` is yanked**: its
signature-only "shared secret" function did not produce a shared secret.

PQTG 4.0 is ready for evaluation and pilots. The gateway's default protocol,
wire `3.2`, is unchanged since 3.0.0. A new major version means that a wire
or the library's interface changed. Known limits are listed in
`docs/THREAT-MODEL.md` (§6). Pin the version exactly (`= "4.0.0"`).


## License

**GPL-3.0-only**, or a **Paraxiom commercial licence**, at your option — see `LICENSE.md`.

Use, study, modify and redistribute freely under GPL-3.0. If you wish to embed this
software in a **proprietary** product without publishing your source, a commercial
licence is required: sylvain@paraxiom.org

Releases published before 8 August 2026 were under `MIT OR Apache-2.0`; that change is
not retroactive.
