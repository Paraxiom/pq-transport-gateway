# PQTG — Technical Specifications

Version: 4.0.0
Last updated: 2026-12-29

This is the engineering-grade reference for PQTG (Post-Quantum Transport
Gateway). It complements `README.md` (orientation), `docs/THREAT-MODEL.md`
(security assumptions), `docs/CLIENT-INTEGRATION.md` (integration guide),
and `lean/` (formal proofs).

---

## 1. Overview

PQTG is a post-quantum-authenticated proxy that sits in front of an
ETSI GS QKD 014 v1.1.1 endpoint (a QKD vendor server's KME face or a
KMS like EvolutionQ Basejump). It terminates the vendor's classical
TLS on a loopback or private VLAN and exposes only a post-quantum
channel — Falcon-512 + ML-KEM-768 — to external clients.

The product is single-binary, Rust, x86 and ARM (Zynq UltraScale+ via
Yocto). It is **not** a QKD device, **not** a KMS, **not** an HSM, and
**not** an encryptor — it is a control-plane PQ shim.

---

## 2. Architecture

### 2.1 Components

| Component        | Description                                                            |
|------------------|------------------------------------------------------------------------|
| `pqtg` (binary)  | Server: terminates PQ on the external NIC, proxies ETSI 014 to KMS    |
| `qkd_client.rs`  | Library: PQTG's own ETSI 014 client implementation (talks to the KMS) |
| `paraxiom-pqc`   | Crate dependency: FIPS 203/205/206-pending crypto primitives          |

### 2.2 Network topology — two-NIC bump pattern

```
        external network                            KMS (Basejump / vendor KME)
              │                                              │
              │  PQ channel                                  │  classical TLS
              ▼  (Falcon + ML-KEM)                           ▲  (ETSI 014)
       ┌─────────────────────────────────────────────────────┐
       │                 PQTG host                           │
       │   eth0 (external)              eth1 (private VLAN)  │
       │   PQ-only listener   ────────► classical TLS client │
       │                                                     │
       │                      Linux (x86) or Yocto (ARM)     │
       └─────────────────────────────────────────────────────┘
```

Classical TLS is **never** exposed on eth0. Verified by tcpdump per
`docs/THREAT-MODEL.md` claim H4.

### 2.3 PQ handshake protocol

1. Client → PQTG: `ClientHello` with ML-KEM-768 public key, client_random
2. PQTG → Client: `ServerHello` with Falcon-512 signature over
   `(transcript_hash, server_random)`, ML-KEM-768 ciphertext
3. Both sides derive a 32-byte session key from
   `(ml_kem_shared_secret, transcript_hash)`: SHA3-256 over flat labels
   in v2 (`derive_session_key`), an HMAC-SHA3-256 keyed chain in v3
   (`docs/KEY-SCHEDULE.md` §4). No HKDF is used.
4. The session key is expanded by an HMAC-SHA3-256 PRF into one
   AES-256-GCM key per direction, `k_c2s` and `k_s2c`
   (`docs/KEY-SCHEDULE.md` §5); these protect subsequent ETSI 014 calls

Mutual authentication: client-side Falcon identity verified against
`authorized_keys` file before any ETSI 014 forwarding.

**Wire 4.0, off by default.** The next handshake signs with ML-DSA-87 and
exchanges a key with ML-KEM-1024 by default; the suite is offered, chosen
and signed, and no message of a session carries a signature. A gateway
answers it when `proxy.versions` lists `"4.0"`; it then takes its
handshake keys and its install identifier from the key store
(`security.key_store`, section 4.1) and its clients from the lines of
section 4.2. The bytes and the keys are in `docs/KEY-SCHEDULE.md`, section
14; the code is `src/wire4.rs`, `src/handshake4.rs`, `src/session4.rs` and
`ProxyServer::handshake_v4`. A client is written with
`handshake4::ClientHandshake`, and the binary is one:
`--fetch-keys SETTINGS [--count N]` connects to a gateway, asks for keys
and prints what was agreed and the identifier of each key, never a key
(`src/client4.rs`, which describes the settings file).

### 2.4 ETSI 014 v1.1.1 proxy semantics

PQTG forwards the three spec-mandated endpoints:

| Method | Path                                       | Purpose                     |
|--------|--------------------------------------------|-----------------------------|
| GET    | `/api/v1/keys/{slave_SAE_ID}/status`       | KME status object           |
| GET/POST | `/api/v1/keys/{slave_SAE_ID}/enc_keys`   | Master fetches new keys     |
| GET/POST | `/api/v1/keys/{master_SAE_ID}/dec_keys`  | Slave fetches keys by ID    |

Status object fields (11 required, 1 optional) per spec §5.1.
Key container per spec §5.2 (UUID `key_ID`, base64 `key`).
Error responses per spec §5.3 (`400` / `401` / `503` with structured
`{message, details}` body).

### 2.5 Audit trail

Control-plane events (connection, key request, QKD key use, refused
client) are appended to a JSON-lines log. Each gateway run starts a segment
(`segment_start`, with a random `log_id`) whose lines form a hash chain over
their exact bytes. After `security.audit_checkpoint_events` events (default
1000) or `security.audit_checkpoint_secs` seconds (default 300), whichever
comes first, the gateway signs the chain head in a `checkpoint` line; an
idle gateway writes none. One key signs every checkpoint of a run, and the
run's first line names it:

- **The audit key of the key store** (section 4.1): SLH-DSA-SHAKE-256s,
  category 5. A signature is 29,792 bytes and a checkpoint line about 40 KB.
  The key is chosen when the gateway starts: the audit key made first among
  those that have not ended. If every audit key has ended, the one that
  ended last still signs, and the gateway says so at each start.
- **The identity's key**, where the configuration names no key store or the
  store holds no audit key: the SLH-DSA-Shake128f key of the persisted
  identity, category 1. A signature is 17,088 bytes and a checkpoint line
  about 23 KB. The gateway says at each start that the log is signed at
  category 1. An identity made for one run does not sign: with no audit key
  and no persisted identity the log is chained and marked unsigned.

`pq-qkd-proxy --verify-audit-log <log> [proxy.pub] [--audit-key FINGERPRINT]...`
checks a log. `proxy.pub` is for the runs an identity signed. Each
`--audit-key` gives the fingerprint of an audit key, as `--print-keys`
prints it (`slh-dsa-shake-256s:SHA3-256:...`), for the runs it signed: the
log carries the audit public key, and the verifier accepts it only when its
fingerprint is one given. A run signed by a key that was not given is a
failed check. Exit 0 when no check failed and every segment has a verified
checkpoint, 1 when a check fails, 2 when part of the log cannot be verified
(a run without a signing key, a run with no checkpoint, a file that starts
mid-run). The report says which key signed each run, and how many runs are
at category 1.
Rotate the log by renaming it, not with `copytruncate`. Construction in `src/audit.rs`, vectors in
`tests/vectors/audit-v1.json`, limits in `docs/THREAT-MODEL.md` S4, T9.
A `signing_fault` event (section 10) is chained like any other event, but no
checkpoint follows it: the verifier reports it as an event after the last
checkpoint. The format and the vectors are unchanged by it. They are
unchanged by the audit key too: a run an identity signs is written byte for
byte as before, and a verifier of an earlier version refuses a run an audit
key signs.

#### The console and the terminal display

Two commands show this log, and only read it. Neither holds a key, opens a
key store or sends the gateway anything; with `audit_enabled = false` there
is no log and both are empty. Both show the log as written and do not check
its chain or its signatures: `--verify-audit-log` does.

- `pq-qkd-proxy --console [--listen ADDRESS:PORT]` serves a page
  (`src/console.rs`, `assets/console/`): the gateway's last start, its
  clients, the suite and key mode of each one's last session (from the
  `session` events of wire 4.0), keys delivered, refusals, alarms, and a
  cryptographic inventory with a CycloneDX 1.6 export. It listens on
  127.0.0.1:8480 unless told. The data is answered only to a request that
  carries the access key printed at the start (32 random bytes, new each
  time) and whose `Host` is the console's own address. The page loads
  nothing from elsewhere and runs nothing inline. It is plain HTTP: beyond
  this machine the page and the key cross the network in clear.
- `pq-qkd-proxy --hud [--once] [--plain] [--ludicrous] [--width N]` draws
  the same in a terminal (`src/hud.rs`) and opens no port. Control
  characters in text from the log are replaced before it is written.

### 2.6 Optional QKD-key-mix (protocol v3 only)

In protocol v3 the key schedule mixes a KMS-supplied QKD key into the
session key through a keyed chain (`docs/KEY-SCHEDULE.md` §4), when the
client asks for it and the KME can supply it. The mode is negotiated per
session and signed by the server (`key_mode`). Mixing through a PRF is
computationally secure; it does not carry over the information-theoretic
security of the QKD key. Protocol v2 never mixes a QKD key.

---

## 3. Cryptographic primitives

| Use                       | Algorithm              | Standard           | Source         |
|---------------------------|------------------------|--------------------|----------------|
| Long-term identity sig    | Falcon-512             | FIPS 206 (pending) | paraxiom-pqc   |
| Ephemeral KEM             | ML-KEM-768             | FIPS 203           | paraxiom-pqc   |
| Second client key (allow-list only, signs nothing) | SLH-DSA-Shake128f | FIPS 205 | paraxiom-pqc |
| Audit-log checkpoints (gateway identity key) | SLH-DSA-Shake128f | FIPS 205 | paraxiom-pqc |
| Transcript hash           | SHA3-256               | FIPS 202           | sha3 crate     |
| Session key derivation    | SHA3-256 over labels (v2); HMAC-SHA3-256 keyed chain (v3); HMAC-SHA3-256 PRF for the per-direction keys | FIPS 202, RFC 2104 | sha3 + hmac crates; `docs/KEY-SCHEDULE.md` |
| AEAD                      | AES-256-GCM            | NIST SP 800-38D    | aes-gcm crate  |

Falcon-512 signature size: 809 bytes, always. `paraxiom-pqc` produces the
constant-time format: a header byte, a 40-byte nonce and each of the 512
coefficients on 12 bits. (666 bytes is the size of the padded format, and
752 the maximum of the compressed format; this code uses neither.)
ML-KEM-768 public key: 1184 bytes; ciphertext: 1088 bytes.
SLH-DSA-Shake128f signature: 17,088 bytes. (7,856 bytes is the size for the
128s parameter set, which this code does not use.)

---

## 4. Configuration

PQTG reads a TOML config file. Reference: `example-config.toml`.

Key parameters:

| Parameter                | Type       | Default        | Notes                                                     |
|--------------------------|------------|----------------|-----------------------------------------------------------|
| `listen.address`         | string     | `0.0.0.0:8443` | PQ listener on the external NIC                           |
| `kms.url`                | string     | —              | Upstream ETSI 014 endpoint (e.g. `https://127.0.0.1:443`) |
| `kms.client_cert`        | path       | —              | Client cert for classical mTLS to KMS                     |
| `kms.client_key`         | path       | —              | Corresponding key                                         |
| `identity.falcon_keypath`| path       | —              | Long-term Falcon-512 signing key (persistent)             |
| `identity.slh_dsa_keypath`| path      | —              | Long-term SLH-DSA-Shake128f audit signing key             |
| `authorized_keys`        | path       | —              | Allowed client Falcon public keys                         |
| `audit.log_path`         | path       | —              | Append-only audit-trail log                               |
| `security.audit_checkpoint_events` | integer | `1000` | Events between signed audit checkpoints            |
| `security.audit_checkpoint_secs`   | integer | `300`  | Longest time audit events stay unsigned            |
| `qkd_mix.enabled`        | bool       | `false`        | Enable QKD-key-mix path                                   |

Besides the configuration file's path (`PQ_QKD_PROXY_CONFIG`), the
identity's paths for `--generate-keys` and `--print-fingerprint`
(`PQTG_IDENTITY_KEY`, `PQTG_IDENTITY_PUB`) and the log filter (`RUST_LOG`),
one more setting comes from the environment: `PQTG_FAULT_RECORD`, the
absolute path of the signing fault record, which keeps the process stopped
across reboots after a signing fault (section 10). Unset, no record is
written or checked.

### 4.1 Key store (optional; the gateway takes its audit key from it)

`security.key_store` names a folder that holds one key per file, each with
its algorithm, its role and its dates (`src/keystore.rs`), and the install's
identifier: `install.id`, 64 hexadecimal characters drawn once, when the
folder is made. The identifier is not a secret. It names the install, stays
the same when its keys change, and differs on a second install.

Three commands work on the folder. For their paths they read the daemon's
configuration file and nothing else, and they parse it without the daemon's
checks, so they run while a relay holds its pad:

| Command | What it does |
|---|---|
| `--generate-keys --alg A --role R [--days N]` | Makes one key: `ml-dsa-87` (the default suite's, since 2026-11-15), `ml-dsa-65` (the lighter option) or `falcon-512` as `gateway-handshake` or `relay-handshake`, `slh-dsa-shake-256s` as `audit`, `ml-dsa-87` as `status-log-writer` or `status-log-witness` (the keys that sign and cosign the heads of a status log; nothing in the gateway or the relay runs one yet), `ml-dsa-87`, `ml-dsa-65` or `falcon-512` as `gateway-client` (a client's key for wire 4.0, in the client's own key store; the command prints the line for the gateway's `authorized_keys`), `slh-dsa-shake-256s` as `organization` (the key that signs the record of each install; it belongs in a key store of its own, not on an install). Valid 365 days unless `--days` says otherwise, 3650 at most. The folder is made if nothing is at its path. |
| `--migrate-identity` | Copies the two keys of today's identity (`security.proxy_private_key`) into the folder as its legacy pair, unchanged, so the pair has the fingerprint clients pin today. The identity file stays where it is. It can be run again: it adds what is missing and changes nothing else. |
| `--print-keys` | Lists today's identity and every key of the folder: role, algorithm, fingerprint, dates, and which key of a role is the current one (the one made first among those that have not ended). |

A key signs once when it is loaded, so these commands look for a signing
fault record first, as the daemon does (section 10). The gateway and the
relay still load `proxy_private_key` for their handshakes. The gateway opens
the folder at start, which loads and tries every key in it, and signs its
audit log with the folder's audit key when there is one (section 2.5); a
folder that is named and does not open stops the start. `--generate-keys`
with no option and `--print-fingerprint` are as they were.

### 4.1.1 The record of an install (three commands; no handshake reads a record yet)

A record is what an organization states about one of its installs, signed
with the organization's key (`src/install_record.rs`; the format is in
`docs/KEY-SCHEDULE.md`, section 11): the install's identifier and keys, a
name, the SAE IDs it serves, the key manager it stands in front of, a
serial, the record before it, and two dates. Someone who trusts the
organization's key then takes an install's keys from its record, and a new
key of the install needs a new record, not a new pin everywhere.

| Command | Where | What it does |
|---|---|---|
| `--print-install-request` | On the install | Prints the install's request: its identifier and the keys of its key store that have not ended, by fingerprint. Nothing else is printed, so the output can go to a file. |
| `--sign-install-record REQUEST --name NAME --out RECORD [--days N] [--sae ID,ID] [--key-manager NAME] [--after PREVIOUS]` | Where the organization's key is | Makes the record from the request and from what the organization says, signs it with the organization key of the key store, and writes it as a new file, never over another. Dated when it is signed; it holds 365 days unless `--days` says otherwise, 3650 at most. Without `--after` it is the install's first record. With it, the record given is checked against this organization's key, and the new one is its successor: the next serial, that record as parent. |
| `--check-install-record RECORD --organization FINGERPRINT [--after PREVIOUS]` | Anywhere | Checks that the file is a record signed by the organization key with that fingerprint, and that it holds now; with `--after`, also that it follows the record given. It reads the files it is given and nothing else, needs no configuration, and makes no signature. Exit code 0 when all of it holds, 1 otherwise, with the reason. |

The install says what only it knows, and the organization says the rest at
the moment it signs, so no field of a record has two sources. The written
record carries the organization's public key (64 bytes); it counts only
because its fingerprint is the one the record names and the one the checker
gives. `--organization` is therefore not optional: checked against the key
it carries and nothing else, a record signed by anyone at all would pass.

What these commands do not do:

- A request carries no proof that the install holds the keys it lists.
  Whoever brings it to the organization answers for that.
- The organization's memory of what it signed is the files it keeps.
  Nothing stops it from signing two first records for one install until a
  log lists record identifiers.
- A record that verifies was signed and holds by its dates. Whether it was
  revoked since is the status log's part. What a log lists is built since
  2026-11-16 (`src/statuslog/entry.rs`; `docs/KEY-SCHEDULE.md`, section
  13): a record is listed, or taken back by a statement that only the
  organization that signed it can make. No command writes either yet, and
  no handshake asks a log. Whether a record is the install's latest is not
  answered: a revocation takes back one record, and the record before it
  stays listed until it ends or is taken back too.
- A change of the organization's own key is not built: a record follows
  one signed by the same key.

The first two commands load keys, and a key signs once when it is loaded,
so they look for a signing fault record first (section 10). The
organization's key belongs in a key store of its own, on a machine that is
not an install.

### 4.2 Clients of the next wire version (read at start; no handshake uses them yet)

`authorized_keys` takes a second kind of line beside today's, one key per
line:

```text
<algorithm> <base64 public key> client=<name> [profile=<name>] [sae=<ids>] [comment]
```

`<algorithm>` is `ml-dsa-87`, `ml-dsa-65` or `falcon-512`. The gateway reads
these lines at start into a client registry (`src/policy.rs`), finds a key
by its fingerprint (`ml-dsa-87:SHA3-256:...`), and says how many clients it
registered. No code speaks the next wire version, so no handshake is checked
against the registry yet. `--print-policy` prints both kinds of line as the
gateway reads them, and makes no signature.

The rules:

- The algorithm fixes the profile: an ML-DSA-87 key and an ML-DSA-65 key
  are of the standard profile, a Falcon-512 key of the compact one.
  `profile=` may say so and must then say the same.
- ML-DSA-87 is the default (with ML-KEM-1024, category 5; decided on
  2026-11-15). An `ml-dsa-65` line is how the file lists the lighter suite
  (ML-DSA-65 with ML-KEM-768, category 3) for a client: nobody gets it
  otherwise. The gateway says, at start and in `--print-policy`, which
  clients are let in with the lighter suite.
- A client may hold keys of both ML-DSA sizes, to move from one to the
  other. It is then only as strong as the lighter key, and the gateway says
  that too.
- A client has one profile. A client whose lines hold keys of both is
  refused whole.
- A key listed on two lines is refused on both.
- SAE IDs are bound to the key, as on today's lines: a key with no `sae=`
  gets no QKD key.
- An option the line does not know refuses the line: a comment starts at
  the first word that has no `=`.

A refused line authorizes nobody. It is reported with its line number, at
start and by `--print-policy`, and the rest of the file is read.

With the audit log on, each start of the gateway writes one `policy_loaded`
line after its `startup` line: the wire versions it speaks, each of today's
keys by the fingerprint its client presents (`SHA3-256:...`) with its wire
version and its SAE IDs, each client of the next wire version with its
profile and its keys' fingerprints, and each refused line. It holds
fingerprints and no key. It is chained and signed with the rest of the log,
so whoever checks the log later sees who was let in at each start without
having the file.

---

### 4.3 Reading the clients' file again without a restart (since 2026-12-03)

The signal SIGHUP makes a running gateway read `authorized_keys` again
(`kill -HUP <pid>`; with systemd, `ExecReload=/bin/kill -HUP $MAINPID` and
`systemctl reload`). Both kinds of line are read, for key delivery and for
a tunnel under wire 4.0 (`src/reload.rs`).

- The file is put in force whole or not at all. A file that is not there,
  that cannot be read, or with one line that does not read is refused: who
  was let in stays let in, the log names the lines, and the audit log gets
  an alarm (`clients_file_reload_refused`). Check a file before the signal
  with `--print-policy`. To let nobody in, leave an empty file. Replace the
  file by writing the new one beside it and renaming it over the old one.
- A reload put in force writes a `policy_loaded` line in the audit log,
  with a `reload` part naming the wire 4.0 clients added, taken out and
  changed.
- A tunnel under wire 4.0 that is open stays open if the new file would
  still open it; if not, the gateway closes it at the reload. A session of
  key delivery that is open is not closed by a reload.
- Not read again: the configuration file (wire versions, listeners,
  limits, the clients of a `relay-7` tunnel) and the key store. Those take
  a restart.

### 4.4 An order of the root to change suites (in trunk since 2026-12-08)

A gateway that names a root (`security.suite_order_root`, with
`security.suite_order`) obeys the root's **suite orders**: "move to suite X
from the moment A; refuse the suites Y from the moment R"
(`src/suite_order.rs`, which gives the format byte for byte).

- The order is signed by the root key with HSS, the multi-tree form of LMS
  (RFC 8554, RFC 9858, NIST SP 800-208). The gateway verifies under the
  root's public key and never signs with LMS.
- The order file is read at the start and at each SIGHUP, before the
  clients' file. It holds two lines, `order = <hexadecimal>` and
  `signature = <hexadecimal>`.
- Refused, with the order in force left in force and an alarm
  (`suite_order_refused`): a signature that does not verify; bytes that do
  not read as an order; a suite this build does not know; an order for
  another gateway; a serial below the last one obeyed; another order under
  a serial already obeyed; no file, once an order was obeyed. At the start
  any of these stops the start.
- From the first moment, a hello that would get a retired suite gets the
  suite adopted if its client's line has it and the hello offers it,
  otherwise the first suite of the line that is not retired, otherwise the
  retired one. From the second moment a retired suite is refused, and a
  tunnel under wire 4.0 open on it is closed. An open session of key
  delivery is not closed.
- From the first moment (§4.5): the gateway
  asks the device of each tunnel on a retired suite to move inside its
  open tunnel, if the device's client said it answers such asks. A tunnel
  that moved is not closed at the second moment.
- An order changes no client's line and gives no device a key.

### 4.5 The switch of suite inside an open tunnel (in trunk by the merge of 2026-12-19)

Inside a tunnel opened under wire `4.0`, the gateway asks the device to
run the handshake of wire `4.0` again under another suite, carried by the
tunnel, and both directions of the tunnel then mix what that handshake gave
into their next key (`src/tunnel_switch.rs`; `docs/KEY-SCHEDULE.md` §16 and
§17 give the messages and the keys byte for byte). The tunnel stays open
throughout.

- **When.** From the first moment of an order of the root that retires
  the suite the tunnel is on (§4.4), for the suite a hello of that client
  would get under the order. The gateway asks once. If the switch does not
  take place, the tunnel runs on, on the suite it was on, with an alarm in
  the audit log (`tunnel_switch_failed`: the client, the suite asked for,
  the order's serial, the reason), and is closed at the order's second
  moment. After a reload of the clients' file the gateway asks once more.
  A tunnel whose client's line has no suite to move to is asked nothing:
  the same alarm, once.
- **The audit log** has a line `tunnel_switch` when a tunnel moved: the
  client, the suite it was on and the one it is on, what the new handshake
  exchanged keys with and was signed with, and the order's serial. A relay
  that stands alone opens no audit log: its log says the same.
- Five messages: the gateway's ask, the device's hello, the gateway's
  answer, then a confirmation each way; and a refusal with its reason,
  either way. Each is the data of one record of the tunnel, marked inside
  the encryption.
- The hello is tied to the tunnel by its target, a hash of the install
  identifier and of a binding drawn from the handshake that opened the
  tunnel: signed for one tunnel, it is refused everywhere else.
- The gateway judges the hello as the one that opens a tunnel (clients'
  file and order in force at that moment, clock, replay guard), and
  requires a key of the tunnel's own client and the suite it asked for.
  The device moves only to a suite its settings list, with a key it holds
  and a pinned key of the gateway for the new signature algorithm.
- Each confirmation is the data of the record at which its sender's
  direction changes key, at both ends at once. The step is keyed by the
  tunnel's current key and takes the new handshake's secret, so the key
  after is never weaker than the key before.
- Once both confirmations have passed the tunnel is on the new suite: the
  gateway lets it in, from then on, for that suite and for the key that
  signed the hello of the switch. A reload of the clients' file and an
  order's second moment judge those two.
- Only a client that sets `relay.answer_switch = true` (client mode,
  `relay.handshake = "4.0"`; default false) is asked. It says so by the
  target of the hello that opens its tunnel, which a server from before
  this section refuses.
- The gateway numbers its asks; an ask replaces the one before it; an end
  waits 60 seconds for the next message of an ask. The tunnel stays open
  whatever a switch does, on the suite it was on if the switch does not
  finish.
- A client has one signature family (§4.2), so a switch stays inside it.
- A tunnel that takes switches renews its keys, at each key change inside
  the tunnel, with the key encapsulation of the suite it is on: ML-KEM-768
  under std-3, compact and hash-1, ML-KEM-1024 under std-5, hash-5 and
  hash-5f, and after a switch that of the suite moved to, each direction
  from the record at which it takes the secret of the switch. Its records
  have fields of the size of ML-KEM-1024 under every suite, so a switch
  changes no size (`docs/KEY-SCHEDULE.md` §17). Every other tunnel renews
  with ML-KEM-768, as before.
- A tunnel whose client did not say it answers asks, and a session of key
  delivery, are not moved.

## 5. Hardware targets

| Target                        | Status         | Notes                                                |
|-------------------------------|----------------|------------------------------------------------------|
| x86_64 Linux (Debian/RHEL)    | Supported      | Primary dev target                                   |
| ARM Cortex-A53 (Yocto)        | Run on two boards | A Kria KR260 (Zynq UltraScale+ MPSoC) and a second board, with paraxiom-pqc 0.2.1; what was run and seen is below |
| ARM64 generic Linux           | Should work    | Untested but no platform-specific code               |
| macOS                         | Dev-only       | Builds and runs; not a deployment target             |

The relay on the Cortex-A53 (`relay-7`, both boards, 2026-11-06, one set of
runs): 1 MiB echoes, 70,000 round trips across an epoch boundary and 16
sessions opened at once all came back intact, 98 sessions in all. No
overrun on these runs on the A53 at the default 100 ms COMMIT window. With
the window lowered as a probe there was none at 25 ms, and 2 at 10 ms, the
longest step taking 22.5 ms. The timing on the wire was not captured on the
boards, so this says that the work fitted in the window on these runs, and
nothing more about timing. Not measured: the cost of ML-KEM alone on this
processor. Details in `docs/PHYSICAL-PAD.md` and `docs/CHANGES-IN-DETAIL-4.0.md`.

On 2026-11-13 both boards ran a build of commit ed544a6: all cryptography
through the provider, and the limit of one minute on a dead link. One
session of 1,500,000 round trips came back intact, with no overrun on that
run. Then a cable was pulled in mid-transfer, and each end ended the
session by itself about 60 s after its link went down, where on 2026-11-10
neither had noticed. One run of each; `docs/CHANGES-IN-DETAIL-4.0.md` has the detail and
what the run does not show.

On 2026-11-15 both boards ran a build of commit 7bf0442, in which the
relay's record position and its hello replay guard are in the form Verus
checks. The set of 2026-11-06 came back intact (22 sessions), and so did
one session of 1,500,000 round trips, across 22 epoch boundaries each way,
with no overrun warning in either journal. Before the second board was
updated the pair ran once mixed, the server on this build and the client on
the one of 2026-11-13, and its sessions came back intact too. Then the
cable was pulled with two sessions open, one idle and one with data in
flight: each end ended the idle one by itself 41 s after its link went
down, and the other after about a minute, as on 2026-11-13. An idle
session ends between about 30 and 60 s after a cut, by where the cut falls
between two probes. One run of each; `docs/CHANGES-IN-DETAIL-4.0.md` has the detail and what
the runs do not show.

On 2026-11-15 the algorithms of the suites of the next wire version were
timed on both boards, each stage alone, through the provider
(`benches/suites.rs`, built from commit 8f441b7 for aarch64 with rustc
1.99.1; one run of about three minutes on each board, relay idle). On the
Kria: ML-KEM-1024 makes a key pair in 0.75 ms, encapsulates in 0.85 ms and
decapsulates in 1.75 ms (ML-KEM-768: 0.51, 0.58 and 1.22 ms); ML-DSA-87
signs in 7.09 ms and verifies in 2.05 ms (ML-DSA-65: 5.55 and 1.24 ms;
Falcon-512: 4.35 and 0.34 ms). The second board gives the same within a few
percent. So the default suite costs, for a signature and its check, 9.1 ms
where the lighter one costs 6.8 ms. No handshake of that wire version is
timed: none exists. `docs/SIGNATURE-SUITES-2026-11-11.md` has the table and
the reading.

Resource profile (single-instance, moderate load):

- RSS: < 100 MB steady-state
- CPU: bursts to one core during handshake; idle otherwise
- Storage: < 50 MB binary. The audit log grows about 150 bytes per event
  (148 B mean on a loopback run, 2026-10-29), plus a ~23 KB checkpoint per
  1000 events or per 300 s with activity (defaults): at most ~6.6 MB a day
  from the timer, and about 15 % on top of the event lines from the event
  count
- Audit checkpoints, measured on a Kria KR260 (four Cortex-A53 cores at
  1.33 GHz), 2026-11-06: signing one takes 411 ms (SLH-DSA-SHAKE-128f, median
  of 100, `benches/audit.rs` built from commit f47646a for aarch64 with rustc
  1.99.1; one run) and verifying one 26 ms. Signing runs on the blocking
  pool, off the request path: about 0.14 % of one core at one checkpoint per
  300 s, and signing alone keeps up with about 2,400 events per second at
  1000 events per checkpoint.
- The same with an audit key of the key store (SLH-DSA-SHAKE-256s, section
  2.5), measured on both boards, 2026-11-15 (`benches/audit.rs` built from
  commit 29f5446 for aarch64 with rustc 1.99.1; one run on each, idle; the
  Kria's figures): signing a checkpoint takes 12.97 s, the verifier 18.6 ms
  for a run of one checkpoint, a key pair 1.08 s. Every opening of the key
  store takes 12.98 s more for each key of this algorithm it holds, since a
  key signs once when it is loaded: at each start of the gateway, and for
  each key command. Signing a checkpoint is about 4.3 % of one core at one
  checkpoint per 300 s. When 1000 events come in less than 13 s, about 77 a
  second, the checkpoints follow one another and each covers what was
  logged while the one before was being signed: an event then waits up to
  about 26 s for the signature that covers it. Not measured: a gateway
  under load with an audit key.
- Audit log growth, measured on the same board, 2026-11-06, one run of each
  of two synthetic loads. A load program outside the repository ran the
  gateway built from commit f47646a, with a persisted identity and the
  default checkpoint settings, listening on the board's LAN address; a
  key-management emulator and the clients ran in the same process, on the
  same four cores. `--verify-audit-log` exits 0 on both logs.
  - Low: one client, a session every 10 s with 3 key requests 3 s apart,
    for 660 s. 198 requests made a 131,896-byte log, 666 B per request. Its
    four checkpoints (at start, at 300 s and 600 s, and a final one) are
    70 % of the log.
  - Busy: 4 clients, sessions of 50 key requests 100 ms apart, for 150 s.
    4,000 requests made an 864,245-byte log, 216 B per request, of which
    the four extra checkpoints (below) make 23 B; without them, about
    193 B. The rate, 26.6 requests a second, is the load program's pacing
    on a shared board, not the gateway's capacity.
  - Lines: 155.7 B per `key_request`, 132.7 B per `connection`, 23,019.5 B
    per `checkpoint`. In the busy run every checkpoint but the final one
    was written 409 to 411 ms after the last line it covers.
- Doubled checkpoints, found in the busy run and fixed since: every event
  logged while 1000 or more are unsigned asks for a checkpoint, and the
  count of signed events moves only once the checkpoint is written. So an
  event that arrived during the 0.41 s signature of a checkpoint triggered
  by the event count woke the checkpointer again at once, and it signed a
  second checkpoint for the events logged meanwhile. In the busy run each
  of the four count-triggered checkpoints was followed 0.41 s later by one
  covering 8 to 11 events: twice the signing work, and about 30 % on top
  of the event lines instead of 15 %. Every checkpoint was valid and the
  log verifies. Since the fix, a wake-up by an event signs only once
  `security.audit_checkpoint_events` events are unsigned; the busy run was
  not repeated on the board with it.
- Network: per-handshake ~3 KB; per-request <500 B + payload

Numbers above are estimates pending a measurement run on a board, except the audit checkpoint
times and the audit log's growth under the two loads, measured on the board.

---

## 6. Standards compliance

- **ETSI GS QKD 014 v1.1.1** — Key delivery interface. Full endpoint
  coverage (status / enc_keys / dec_keys) with spec-conformant field
  names and error responses. Validated by `tests/etsi014_emulator.rs`
  (9 tests, httpmock-backed).
- **FIPS 203** — ML-KEM (Module-Lattice-based KEM). Via paraxiom-pqc.
- **FIPS 205** — SLH-DSA. Via paraxiom-pqc.
- **FIPS 206 (pending)** — Falcon-512. Via paraxiom-pqc.
- **NIST PQC Round 4** — Falcon-512 (the version implemented).
- **TLS 1.3** — Used for upstream classical TLS to the KMS (vendor-side
  control plane). PQTG does NOT speak TLS 1.3 to external clients —
  external face is PQ-only by design.

---

## 7. What PQTG is NOT

Worth stating explicitly. PQTG does **not**:

- Generate quantum keys (that's the QKD device)
- Encrypt application data (that's the SAE: an encryptor, an application, a hardware module)
- Provide key storage at rest (that's a hardware security module)
- Manage QKD-link physics (that's the QKD vendor server)
- Implement KMS-internal logic (that's the KMS product)
- Provide a QRNG (it consumes randomness from the OS; QRNG-as-source
  is a separate research item)
- Sit in the data path (application traffic flow is unaffected)
- Decrypt QKD-derived keys (those stay opaque to PQTG; PQTG only
  forwards them in the ETSI 014 key container response)

---

## 8. Versioning

Semantic versioning. Wire-format compatibility:

- **Major bump** when the PQ handshake or ETSI 014 surface changes
  (e.g. v2.0.0 broke v1.0.0 by switching to a real ML-KEM-768 KEX —
  v1.0.0 yanked).
- **Minor bump** for backward-compatible feature additions.
- **Patch bump** for bug fixes and non-protocol-breaking improvements.

Current version: `4.0.0` (see `Cargo.toml` and `CHANGELOG.md`). It changes the
relay's wire (`relay-7`, which refuses the `relay-4` of 3.x) and the library's
interface; the gateway's default wire stays `3.2`.

3.0.0 broke
2.0.0 at the wire (gateway `2.1` / `3.2`) to fix nonce reuse in the gateway
session; 2.0.0 is superseded; do not use it. 3.1.0 changes no wire format: it
adds settings, turns wire `2.1` off by default and binds SAE IDs to client
keys, so a gateway that serves a 2.1 client or a hybrid client needs one
line set before the upgrade (`CHANGELOG.md`). 3.1.1 changes no wire format
either: it corrects seven findings of a review of 3.1.0, and five behaviours
change with it ("Before upgrading from 3.1.0" in `CHANGELOG.md`).

---

## 9. Security model

See `docs/THREAT-MODEL.md` for the full treatment. Headline:

- **Trust assumptions** A1–A10 (e.g. A1: vendor TLS endpoint is on
  loopback or private VLAN; A2: Falcon long-term signing key is held by
  PQTG only).
- **In scope** S1–S6: external MitM, replay attacks, classical-TLS
  exposure, audit-trail tamper, key-zeroization, forward secrecy.
- **Out of scope** O1–O8: physical-layer QKD attacks, side-channel on
  the host, supply-chain on the binary, DoS-as-availability, management
  access to the hosts, and how secret a physical key is: no strength is
  claimed for a pad or for a link that supplies keys to the relay.
- **Threats** T1–T15 with mitigation and code references. T15 is the
  signing fault of section 10.

---

## 10. Signing faults (exit code 86)

Since `paraxiom-pqc` 0.2.1 (falcon-rs 0.3.1), each new Falcon-512 signature
is checked against the public key before it is returned. When the check
fails, falcon-rs wipes the signature and `paraxiom-pqc` reports
`PqcError::Sign("FaultDetected")`: the computation went wrong between
signing and checking, through failing hardware or a fault attack. A Falcon
signature made from a corrupted state can expose the secret key, which is
why it never leaves the signer. falcon-rs also panics when the state of its
pseudo-random number generator (PRNG) is corrupted ("PRNG corruption:
discrete Gaussian sampler failed after 1000 iterations", below 2^-1000 in
normal use). PQTG treats a panic inside a signer as the same fault.

Since 2026-11-12 the signer itself sits behind a provider
(`src/provider.rs`): the code that holds the signing keys. There is one per
process, chosen before anything is signed. Today it is the `paraxiom-pqc`
crate with keys in memory, read from the identity file; it has no
validation reference, and says so at startup. The rest of the code holds
key handles, which it can pass to the provider and cannot read. At startup
the provider makes and verifies one trial signature with each algorithm it
offers (Falcon-512, SLH-DSA-SHAKE-128f, ML-DSA-65 and, since 2026-11-15,
ML-DSA-87), and the process does not start if one fails. SLH-DSA-SHAKE-256s
is offered too and is tried when the key store loads a key of it, not at
every start: one signature of it takes about a second on a fast machine,
and 13 s on a Cortex-A53 (section 5).
The provider verifies what it offers and nothing else: asked to check a
signature of another algorithm, it answers with an error (since
2026-11-15).

Since 2026-11-13 the rest of PQTG's cryptography goes through the provider
as well:

- key encapsulation (ML-KEM-768 for today's handshakes; ML-KEM-1024 is
  offered since 2026-11-15 for the default suite of the next wire version,
  and no handshake uses it yet). The decapsulation key is a handle too;
- SHA3-256 and HMAC-SHA3-256, from which every transcript, fingerprint,
  domain constant and derived key is built. The layouts stay where they
  were (`src/kdf.rs`, `src/crypto.rs`);
- record encryption (AES-256-GCM). The provider takes a record key and
  gives back a key that seals and opens and does not give the key out.
  Nonces, counters and the order of frames stay in the session and relay
  code;
- random bytes: the handshake randoms, the audit log's identifier, the keys
  of a physical pad.

In `src/` only `src/provider.rs` names the crates that do these, and
`tests/provider_sources.rs` reads the sources for that. At startup, after
the trial signatures, the provider must also decapsulate what it
encapsulates; give the digest of "abc" from FIPS 202 and the value of
NIST's HMAC-SHA3-256 example; seal test case 15 of the GCM specification to
its published ciphertext and tag, open it again, and refuse it with one bit
changed; and fill two buffers of random bytes that are neither empty nor
the same. The process does not start if one fails. These checks show that
the provider answers as each algorithm requires on one input. They are not
a validation of the implementation, and the check on the random source is
not a test of randomness.

A test, `tests/provider_acvp.rs`, runs the provider against the subsets of
NIST's ACVP files that `paraxiom-pqc` ships, for ML-KEM-768, ML-KEM-1024,
ML-DSA-65, ML-DSA-87 and SLH-DSA-SHAKE-128f, and against the library's fixed
Falcon-512 signature.
Its header lists what goes through the provider and what cannot. It is a
few dozen cases, and it is not a validation either.

What PQTG does (`src/signing.rs`, the one place it signs, whatever the
provider):

1. It sets a process-wide latch first. From then on the process makes no
   signature of any kind, Falcon-512 or SLH-DSA: every signing call is
   refused before it reaches the signer, and a signature that another
   thread finishes afterwards is dropped.
2. When the environment variable `PQTG_FAULT_RECORD` names a file, it
   writes the fault record there (below). The record keeps the process
   stopped across restarts and reboots. It comes before the log line
   because it is the one trace of the fault that survives a reboot (a
   board's journal may live in memory only), and so that the line can say
   where it is.
3. It logs one ERROR line that starts with `SIGNING FAULT:` and names the
   cause (for a panic, its text), the role (relay client, relay server,
   gateway, audit log), the signature (hello, handshake transcript, key
   response, checkpoint), and where the record is, or why there is none.
   If the log filter drops ERROR lines there, the line goes to standard
   error instead.
4. If an audit log is running, it appends a `signing_fault` event, written,
   flushed and synced to disk, and requests no checkpoint: a checkpoint is
   itself a signature. A standalone relay starts no audit log, so there the
   record and the process output (on the boards, the systemd journal) are
   the only traces.
5. It calls `std::process::exit(86)` (`FALCON_FAULT_EXIT_CODE`).
   Connections are not drained, so no other task gets the chance to sign.

Steps 2, 3 and 4 get at most 2 seconds each (`FAULT_REPORT_LIMIT`), so a
stalled disk or journal delays the exit by at most about 6 seconds; the
record or line it blocked is then missing or cut short. The stop never
waits on the record: a record that cannot be written is reported in the
ERROR line, and the process stops all the same.

Any other signing error, such as `Sign("FormatError")` for a malformed key
or `Sign("SizeError")`, is an ordinary error: that connection fails and
nothing stops (`docs/THREAT-MODEL.md` T15 lists what that leaves out). No
configuration key, flag or cargo feature can trigger the stop or turn it
off, and no environment variable: `PQTG_FAULT_RECORD` only names where the
record goes, and cannot set the latch or stop a running process. Only a
signer that reports a fault, or panics, reaches the stop.

**The fault record.** `PQTG_FAULT_RECORD` must be an absolute path to a
file, in a folder of its own that only the service's account can write (the
board kit uses `/var/lib/pqtg-relay/fault/signing-fault`, folder mode
0700), with a file name short enough that the record's temporary name,
which adds up to 48 bytes, fits in 255. Unset or empty, nothing is written
and nothing is checked, as before the record existed. A program that links
the library and sets it gets a record too; one that serves should also call
`signing::check_fault_record_at_startup` before it signs, as the binary and
the `relay_wan` and `relay_demo` examples do.

The record is plain text. Its first line is `PQTG signing fault record`;
then one `name: value` field per line, each value on one line with control
characters escaped: `time (UTC)` (Coordinated Universal Time),
`process id`, `version`, `role`, `signature`, `algorithm`, `kind`
(`fault_detected` or `signer_panic`), `cause`, `cause (Debug)` and
`exit code`; then what happened and what to do. It is not signed: a
signature is exactly what the process must not make.

It is written durably, and never over anything (`src/fault_record.rs`): a
temporary file `<path>.tmp-<process id>-<random>` created new with mode
0600 (so a symbolic link or anything else at that name is neither followed
nor replaced), the text, a sync of the file, a hard link to the final name,
the temporary name removed, and a sync of the folder. The final name is
`<path>`; when anything already exists there, the record goes beside it as
`<path>.1` up to `<path>.99`. A hard link fails on any existing name, a
symbolic link included, and never follows it, so the record never replaces
another (a rename would). A failure to write the text or to sync is
reported, and the file is still linked: the record keeps the process
stopped by being there.

**At startup**, before it reads its configuration, and so before it makes
any signature, accepts a connection or draws a pad key, in every mode
(gateway, relay server, relay client), the binary lists the record's
folder (`signing::check_fault_record_at_startup`;
`tests/fault_record_cli.rs` runs the binary to check where `main` calls
it). While any entry there has a name that starts with the record's file
name (the record, one written beside it, a temporary file a crash left, a
symbolic link even to nowhere, a folder), it logs one ERROR line that
starts with `SIGNING FAULT RECORD:` and exits with code 86, so that a
supervisor that leaves exit 86 alone does not start it again either. The
line names up to three entries and counts the rest. It shows the first
lines of an entry only when it is a regular file that begins with
`PQTG signing fault record`; of any other entry it gives only what it is
and its size, so that a variable that names the wrong place (a prefix of a
key's or a pad's file name) cannot put a secret in the log, and it says
when no entry shown begins like a record. It never follows a link it sees,
opens only what it saw as a regular file (an entry swapped in between is
not shown: the file opened must be the one seen), and removes nothing.

With no such entry, it proves that a record could be written there: it
creates a small file in the folder, under a name that cannot start with
the record's (`.pqtg-write-check-<process id>-<random>`, or with `~` when
the record's name starts with a dot), writes a line to it and removes it.
Where that fails (the folder belongs to another account, the file system
was remounted read-only, the disk is full) or takes longer than 2 seconds,
the start stops with an ordinary error (exit code 1). So does a
`PQTG_FAULT_RECORD` that is not an absolute path or whose file name is too
long, and a folder that cannot be read: a fault in that run could not be
recorded, and nothing would keep the next start from happening. Under
`Restart=on-failure` such a start is retried, and fails each time, until
systemd's start limit stops it. The commands that make no signature
(`--generate-keys` with no option, `--print-fingerprint`,
`--verify-audit-log`, `--generate-pad`) do not check. The key commands of
the key store (`--generate-keys` with `--alg` and `--role`,
`--migrate-identity`, `--print-keys`, section 4.1) do: a key signs once when
it is loaded, so with a record they stop with exit code 86 before they load
or make one.

Exit code 86 avoids 0, 1 (an error returned by `main`), 2 (the usual code
for command-line errors, and `--verify-audit-log` when part of the log
cannot be verified), 64 to 78
(the `sysexits.h` meanings), 101 (a Rust panic) and 126 and up (the shell,
and 128 plus a signal number). It means either that this process stopped on
a signing fault or that it refused to start because a record exists.
`tests/fault_stop_sources.rs` checks that no other code path exits with it.

What an operator does:

1. **Do not just restart it.** The process stopped on purpose, and the
   supervisor must not restart it either. Under systemd, set
   `RestartPreventExitStatus=86` beside `Restart=on-failure`, set
   `PQTG_FAULT_RECORD`, and skip the unit while a record exists, as the
   board kit's relay unit does from kit version 2026-11-05.1:
   `ConditionPathExists=!<record>` and `ConditionPathExistsGlob=!<record>*`.
   The second line is needed: systemd 252 and 257 follow a symbolic link
   for the first, and take a link to nowhere for no file. The unit then
   stays `failed`, `systemctl status` shows `status=86`, and at the next
   boot, or at a `systemctl start` by hand, systemd skips it;
   `systemctl start` still exits 0 then. `systemctl status` shows the
   skip on its `Condition:` line, worded "start condition failed" by
   systemd 252 and "start condition unmet" by 257, followed by the
   condition that was not met; `systemctl show -p ConditionResult <unit>`
   says `no` either way. systemd's own automatic restarts may not test the
   conditions: 257 was seen to restart a relay killed while a record
   existed without testing them. The binary's own check holds then, and
   for supervisors without such conditions or an exception list (Docker
   restart policies, for one, which must not restart the process
   automatically): it refuses every start while a record exists, with
   exit code 86. Do not add a drop-in that clears these settings or
   `PQTG_FAULT_RECORD`; the kit's `install.sh` and `update.sh` refuse one.
   The kit's `update.sh`, `install.sh` and `uninstall.sh --purge` refuse
   while a record exists (exit code 4), whatever their flags.
2. **Read the record and the journal.** The record names the time, the
   role, the signature and the cause. Read it with something that cannot
   send control codes to the terminal, once `ls -l` shows a regular file
   (not a symbolic link, which a reader would follow): `cat -v`, for one.
   `journalctl -u <unit> -b` shows what else the host logged around that
   time: kernel messages about memory errors or machine checks,
   undervoltage, temperature. On a gateway with an audit log, the
   `signing_fault` event holds the same facts.
3. **Copy both off the host.** The record survives a reboot, but the
   journal may not (some boards keep it in memory only):
   `journalctl -u <unit> -b --no-pager > fault.txt`, and the record folder
   with a tool that copies links as links, for example
   `sudo tar -C <folder> -cf - . > records.tar`; then `scp` both away.
4. **Decide whether the host can be trusted.** The faulty signature never
   left the signer, so the fault alone does not mean the key leaked. But a
   host that faults may be failing (memory, power, heat) or under attack,
   and a fault that the check itself missed cannot be ruled out there. Do
   not put the same hardware back in service before that is understood; if
   an attack is possible, rotate the identity (`--generate-keys` once the old
   key is moved away) and update every peer's pin or `authorized_keys`.
5. **Remove the record by hand**, once satisfied: every entry of the record
   folder whose name starts with the record's name, for example
   `sudo sh -c 'rm -r <record>*'`. Nothing removes it for you: not the
   binary, not systemd, not the kit.
6. **Start it by hand**, under systemd with `systemctl reset-failed <unit>`
   and then `systemctl start <unit>`, or on the boards with the kit's
   `install.sh` or `update.sh`, adding `--after-signing-fault` while systemd
   still shows the unit failed with status 86 (no reboot since the fault).

The price of this design is in `docs/THREAT-MODEL.md` T15.

---

## 11. Known limitations and follow-on

Production-readiness gaps:

- **No hardware security module integration** yet.
- **No multi-host clustering** — single instance only. Horizontal
  scaling is a Phase 3 question.
- **Dead-code warnings** — `EphemeralKemKey` is intentional client-side
  API surface that the current server binary doesn't exercise.

---

## 12. References

| Document                                          | Purpose                                            |
|---------------------------------------------------|----------------------------------------------------|
| `README.md`                                        | Project orientation, getting started               |
| `docs/THREAT-MODEL.md`                             | Trust assumptions and threat catalog               |
| `docs/CLIENT-INTEGRATION.md`                       | How to integrate against PQTG as a client          |
| `docs/QUICK_START.md`                              | Fastest path to a running PQTG                     |
| `docs/VISUAL_GUIDE.md`                             | Visual walkthrough of the architecture             |
| `lean/PQTGProofs/`                                  | Formal proofs (parameter conformance, protocol shape) |
| `benches/handshake.rs`, `benches/audit.rs`         | Criterion benchmark suites                         |
| `tests/etsi014_emulator.rs`                        | 9 ETSI 014 integration tests against httpmock      |
