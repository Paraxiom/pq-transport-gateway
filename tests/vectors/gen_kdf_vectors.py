#!/usr/bin/env python3
"""Independent generator for the PQTG key-schedule known-answer vectors.

A second implementation of docs/KEY-SCHEDULE.md written from the document,
not ported from src/kdf.rs. Uses only the standard library (hashlib SHA3-256
and hmac). Rewrites kdf-domains.json, handshake-v3.json, relay-v7.json, relay-v8.json, relay-v9.json,
gateway-session.json, audit-v1.json and keystore-v2.json in this directory;
`cargo test --test kdf_kat` checks the Rust code against them. handshake-v2.json is only read, as a cross-check of
the v2 session key this script recomputes from the flat v2 rule.

It also rewrites statuslog-tree-v1.json, the tree of the status log
(src/statuslog/merkle.rs), written here from RFC 9162 section 2.1 with
SHA3-256 as the hash; `cargo test --test statuslog_tree_kat` checks the Rust
code against it. That tree uses no key schedule domain.

And statuslog-head-v1.json, the two messages signed over a head of that log
(src/statuslog/head.rs; docs/KEY-SCHEDULE.md, section 10) and the form a
cosigned head is written in; `cargo test --test statuslog_head_kat` checks
the Rust code against it.

And install-record-v1.json, the message an organization signs over the
record of an install, the record's identifier and its written form
(src/install_record.rs; docs/KEY-SCHEDULE.md, section 11);
`cargo test --test install_record_kat` checks the Rust code against it.

And statuslog-entry-v1.json, what a status log lists: the message an
organization signs to take a record back, and the bytes of the two kinds of
entry (src/install_record.rs, src/statuslog/entry.rs; docs/KEY-SCHEDULE.md,
section 13); `cargo test --test statuslog_entry_kat` checks the Rust code
against it.

And handshake-v4.json, wire 4.0: the bytes of the two hello messages for
each suite, what each end signs, the transcript and the two record keys
(src/wire4.rs; docs/KEY-SCHEDULE.md, section 14); `cargo test --test
wire4_kat` checks the Rust code against it.

relay-v5.json is only read too. It is frozen: relay-7 replaced the relay-5
hello and transcript labels, and this script recomputes every expected value
in that file from the relay-5 rules, with those two old labels kept below,
outside the registry, and stops if any value differs. So the file still
shows that the directional key and ratchet rules, which relay-7 kept, did
not change.

The byte-pattern inputs below are not valid keys or ciphertexts, they are only
ever hashed. Nothing here is secret.
"""

import base64
import hashlib
import hmac
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = b"PQTG-DOMAIN-TREE-v1"


def sha3(*parts):
    h = hashlib.sha3_256()
    for p in parts:
        h.update(p)
    return h.digest()


def be32(n):
    return n.to_bytes(4, "big")


def be64(n):
    return n.to_bytes(8, "big")


def domain(path):
    d = sha3(ROOT)
    for leaf in path:
        d = sha3(d, be32(len(leaf)), leaf.encode())
    return d


def H(d, parts):
    h = hashlib.sha3_256()
    h.update(d)
    for p in parts:
        h.update(be32(len(p)))
        h.update(p)
    return h.digest()


def PRF(key, d, parts):
    m = d + b"".join(be32(len(p)) + p for p in parts)
    return hmac.new(key, m, hashlib.sha3_256).digest()


def chain_start(d):
    return H(d, [])


def chain_mix(ck, d, x):
    return PRF(ck, d, [x])


def chain_finish(ck, d):
    return PRF(ck, d, [])


ALL = [
    ["gateway", "v3", "transcript"],
    ["gateway", "v3", "client-hello"],
    ["gateway", "v3", "chain"],
    ["gateway", "v3", "mix", "kem"],
    ["gateway", "v3", "mix", "qkd"],
    ["gateway", "v3", "mix", "transcript"],
    ["gateway", "v3", "session-key"],
    ["gateway", "v3", "key", "c2s"],
    ["gateway", "v3", "key", "s2c"],
    ["gateway", "v4", "client-hello"],
    ["gateway", "v4", "transcript"],
    ["gateway", "v4", "salt"],
    ["gateway", "v4", "keys"],
    ["gateway", "v2", "key", "c2s"],
    ["gateway", "v2", "key", "s2c"],
    ["relay", "v7", "hello"],
    ["relay", "v7", "transcript"],
    ["relay", "v4", "key", "c2s"],
    ["relay", "v4", "key", "s2c"],
    ["relay", "v5", "ratchet"],
    ["relay", "v8", "target"],
    ["relay", "v8", "key", "c2s"],
    ["relay", "v8", "key", "s2c"],
    ["relay", "v9", "target"],
    ["relay", "v9", "switch", "binding"],
    ["relay", "v9", "switch", "target"],
    ["relay", "v9", "switch", "key", "c2s"],
    ["relay", "v9", "switch", "key", "s2c"],
    ["relay", "v9", "switch", "ratchet"],
    ["audit", "v1", "genesis"],
    ["audit", "v1", "entry"],
    ["audit", "v1", "checkpoint"],
    ["audit", "v1", "tail"],
    ["identity", "v2", "fingerprint"],
    ["statuslog", "v1", "writer-head"],
    ["statuslog", "v1", "head"],
    ["install", "v1", "record"],
    ["install", "v1", "record-id"],
    ["install", "v1", "revocation"],
]
D = {"/".join(p): domain(p) for p in ALL}
assert len(set(D.values())) == len(D), "two paths share a constant"


def pat(n, a, b):
    return bytes(((i * a + b) & 0xFF) for i in range(n))


client_random = bytes(range(0x00, 0x20))
server_random = bytes(range(0x20, 0x40))
kem_ek = pat(1184, 7, 3)
falcon_pk = pat(897, 13, 5)  # server Falcon-512 vk
kem_ct = pat(1088, 11, 9)
kem_ss = bytes(range(0x40, 0x60))
qkd = bytes(range(0x80, 0xA0))
slh_vk = bytes(range(0xA0, 0xC0))
client_falcon_vk = pat(897, 17, 1)
physical = bytes(range(0xE0, 0x100))  # a physical key, 32 bytes
TS = 1_789_000_000

# --- gateway v3 --------------------------------------------------------------
KEY_ID = b"1e4d1e4d-aaaa-bbbb-cccc-0123456789ab"
t_hybrid = H(
    D["gateway/v3/transcript"],
    [client_random, server_random, kem_ek, falcon_pk, kem_ct, b"\x01", KEY_ID, b"sae-101", be32(32)],
)
t_pqc = H(
    D["gateway/v3/transcript"],
    [client_random, server_random, kem_ek, falcon_pk, kem_ct, b"\x00", b"", b"sae-101", be32(0)],
)
hello = H(
    D["gateway/v3/client-hello"],
    [client_random, be64(TS), kem_ek, falcon_pk, slh_vk, be64(32), b"sae-102", b"\x01"],
)


def v3_key(ss, q, t):
    ck = chain_start(D["gateway/v3/chain"])
    ck = chain_mix(ck, D["gateway/v3/mix/kem"], ss)
    if q is not None:
        ck = chain_mix(ck, D["gateway/v3/mix/qkd"], q)
    ck = chain_mix(ck, D["gateway/v3/mix/transcript"], t)
    return chain_finish(ck, D["gateway/v3/session-key"])


k_pqc = v3_key(kem_ss, None, t_pqc)
k_hyb = v3_key(kem_ss, qkd, t_hybrid)

def pat_desc(n, a, b):
    """How a pat(n, a, b) input is written in a vector file."""
    return "byte[i]=(%di+%d)&255, %d bytes" % (a, b, n)


# --- relay: the directional keys and the ratchet step ------------------------
# Unchanged since relay-5 (KEY-SCHEDULE.md section 6): each directional key is
# a PRF (pseudorandom function) keyed by the ML-KEM
# (Module-Lattice-Based Key-Encapsulation Mechanism) shared secret over the
# transcript, under relay/v4/key/*, and each ratchet step a PRF keyed by the
# epoch key over three parts, be32(n+1), fresh (ML-KEM secret or empty) and
# physical (key or empty), under relay/v5/ratchet.


def directional_keys(transcript):
    return (
        PRF(kem_ss, D["relay/v4/key/c2s"], [transcript]),
        PRF(kem_ss, D["relay/v4/key/s2c"], [transcript]),
    )


def ratchet(k, n_next, fresh, phys):
    return PRF(k, D["relay/v5/ratchet"], [be32(n_next), fresh, phys])


def ratchet_shapes(k0):
    """The four shapes of a step, chained from k0."""
    r1 = ratchet(k0, 1, b"", b"")  # hash-only
    r2 = ratchet(r1, 2, kem_ss, b"")  # ML-KEM only
    r3 = ratchet(r2, 3, kem_ss, physical)  # ML-KEM and physical
    r4 = ratchet(r3, 4, b"", physical)  # physical only
    assert len({r1, r2, r3, r4}) == 4
    # A secret in one slot never stands in for the other.
    assert ratchet(r2, 3, kem_ss, b"") != ratchet(r2, 3, b"", kem_ss)
    return r1, r2, r3, r4


# --- relay-7 -----------------------------------------------------------------
# KEY-SCHEDULE.md section 6. The hello digest takes the client hello's fields
# in wire order, all but the signature. The transcript takes the client's
# signed hello (the digest's parts, then the signature), then the server
# hello's fields in wire order, all but the server's own signature. The two
# versions are the UTF-8 (Unicode Transformation Format, 8-bit) bytes of the
# hellos' version fields.
client_version = b"relay-7"
server_version = b"relay-7"
# A second, distinct pair, so that the two versions swapped, or one version
# in both places, would show.
client_version_distinct = b"relay-7a"
server_version_distinct = b"relay-7b"
hello_sig = pat(809, 19, 7)  # the client's signature bytes, only hashed
# The server's SLH-DSA (stateless hash-based digital signature algorithm)
# verification key; slh_vk is the client's.
server_slh_vk = pat(32, 23, 11)


def relay7_hello_digest(version_c):
    return H(D["relay/v7/hello"], [version_c, client_random, be64(TS), kem_ek, client_falcon_vk, slh_vk])


def relay7_transcript(version_c, version_s):
    client_signed_hello = [version_c, client_random, be64(TS), kem_ek, client_falcon_vk, slh_vk, hello_sig]
    server_hello = [version_s, server_random, falcon_pk, server_slh_vk, kem_ct]
    return H(D["relay/v7/transcript"], client_signed_hello + server_hello)


rh7 = relay7_hello_digest(client_version)
rt7 = relay7_transcript(client_version, server_version)
rt7_distinct = relay7_transcript(client_version_distinct, server_version_distinct)
assert len({rt7, rt7_distinct, relay7_transcript(server_version_distinct, client_version_distinct)}) == 3
c2s7, s2c7 = directional_keys(rt7)
assert c2s7 != s2c7
r7 = ratchet_shapes(c2s7)

# --- relay-5, frozen ---------------------------------------------------------
# relay-v5.json is read, never written. Its hello digest and transcript used
# two labels that relay-7 replaced; they are kept here, outside the registry,
# only to recompute that file (relay-6 used the same derivations).
D_RELAY5_HELLO = domain(["relay", "v4", "hello"])
D_RELAY5_TRANSCRIPT = domain(["relay", "v4", "transcript"])
assert D_RELAY5_HELLO not in D.values() and D_RELAY5_TRANSCRIPT not in D.values()
rh5 = H(D_RELAY5_HELLO, [client_random, be64(TS), kem_ek, client_falcon_vk, slh_vk])
rt5 = H(D_RELAY5_TRANSCRIPT, [client_random, server_random, kem_ek, kem_ct, client_falcon_vk, falcon_pk])
c2s5, s2c5 = directional_keys(rt5)
r5 = ratchet_shapes(c2s5)
assert len({rh5, rt5, c2s5, s2c5} | {rh7, rt7, c2s7, s2c7}) == 8, "a relay-7 value equals a relay-5 one"
with open(os.path.join(HERE, "relay-v5.json")) as f:
    relay5_frozen = json.load(f)
relay5_recomputed = {
    "hello_digest": rh5,
    "transcript": rt5,
    "key_c2s": c2s5,
    "key_s2c": s2c5,
    "ratchet_epoch1_hash_only_from_c2s": r5[0],
    "ratchet_epoch2_kem_only_from_epoch1": r5[1],
    "ratchet_epoch3_kem_and_physical_from_epoch2": r5[2],
    "ratchet_epoch4_physical_only_from_epoch3": r5[3],
}
assert set(relay5_frozen["expected"]) == set(relay5_recomputed), "relay-v5.json holds other values"
for name, value in relay5_recomputed.items():
    assert relay5_frozen["expected"][name] == value.hex(), "relay-v5.json disagrees on " + name
# And its inputs are this script's.
for name, value in [
    ("client_random", client_random.hex()),
    ("server_random", server_random.hex()),
    ("kem_ek", pat_desc(1184, 7, 3)),
    ("kem_ct", pat_desc(1088, 11, 9)),
    ("client_falcon_vk", pat_desc(897, 17, 1)),
    ("server_falcon_vk", pat_desc(897, 13, 5)),
    ("slh_dsa_vk", slh_vk.hex()),
    ("timestamp", TS),
    ("kem_ss", kem_ss.hex()),
    ("physical_key", physical.hex()),
]:
    assert relay5_frozen["inputs"][name] == value, "relay-v5.json input " + name
assert set(relay5_frozen["inputs"]) == {
    "client_random",
    "server_random",
    "kem_ek",
    "kem_ct",
    "client_falcon_vk",
    "server_falcon_vk",
    "slh_dsa_vk",
    "timestamp",
    "kem_ss",
    "physical_key",
}

# --- gateway session keys (wire 3.2 and 2.1) ---------------------------------
# The handshake's session key is no longer an AES key: it is expanded into one
# record key per direction, k_dir = HMAC(session_key, D[gateway/vN/key/dir]).
#
# The v2 session key comes from the flat v2 rule (unchanged since 2.0), with the
# same inputs as handshake-v2.json, and is checked against that file.
t_v2 = sha3(
    b"pqtg-transcript-v2",
    client_random,
    server_random,
    be32(len(kem_ek)),
    kem_ek,
    be32(len(falcon_pk)),
    falcon_pk,
    be32(len(kem_ct)),
    kem_ct,
)
k_v2 = sha3(b"pqtg-session-v2", kem_ss, t_v2)
with open(os.path.join(HERE, "handshake-v2.json")) as f:
    v2_published = json.load(f)["expected"]
assert t_v2.hex() == v2_published["transcript_hash"], "v2 transcript disagrees with handshake-v2.json"
assert k_v2.hex() == v2_published["session_key_pqc_only"], "v2 session key disagrees with handshake-v2.json"


def direction_keys(session_key, n):
    return (
        PRF(session_key, D["gateway/v%d/key/c2s" % n], []),
        PRF(session_key, D["gateway/v%d/key/s2c" % n], []),
    )


v3_pqc_c2s, v3_pqc_s2c = direction_keys(k_pqc, 3)
v3_hyb_c2s, v3_hyb_s2c = direction_keys(k_hyb, 3)
v2_c2s, v2_s2c = direction_keys(k_v2, 2)
assert len({v3_pqc_c2s, v3_pqc_s2c, v3_hyb_c2s, v3_hyb_s2c, v2_c2s, v2_s2c}) == 6


def nonce(counter):
    return be32(0) + be64(counter)


def hx(b):
    return b.hex()


ABOUT = (
    "Generated independently (Python hashlib SHA3-256 + hmac) from docs/KEY-SCHEDULE.md. "
    "Byte-pattern inputs are NOT valid keys, only hashed. Rust: tests/kdf_kat.rs."
)


# --- a tunnel opened under wire 4.0 (relay/v8) -------------------------------
# The tunnel's hello is the hello of wire 4.0, addressed to a target that is a
# hash of the gateway's install identifier. Its two first record keys are a
# PRF keyed by each of the handshake's two keys (key derivation 0x0401 of wire
# 4.0, pinned in handshake-v4.json), under relay/v8/key/*, over the transcript
# of wire 4.0. The inputs here are arbitrary 32-byte values: the rule is what
# is pinned. The record layer after that is relay-7's, unchanged.
install_id8 = bytes(range(0x40, 0x60))
wire4_k_c2s = sha3(b"relay-v8 vector: the handshake's key, client to server")
wire4_k_s2c = sha3(b"relay-v8 vector: the handshake's key, server to client")
wire4_transcript = sha3(b"relay-v8 vector: the transcript of wire 4.0")
target8 = H(D["relay/v8/target"], [install_id8])
c2s8 = PRF(wire4_k_c2s, D["relay/v8/key/c2s"], [wire4_transcript])
s2c8 = PRF(wire4_k_s2c, D["relay/v8/key/s2c"], [wire4_transcript])
assert len({install_id8, target8, wire4_k_c2s, wire4_k_s2c, c2s8, s2c8}) == 6
# The same handshake keys under relay-7's labels would give other keys.
assert c2s8 != PRF(wire4_k_c2s, D["relay/v4/key/c2s"], [wire4_transcript])
assert s2c8 != PRF(wire4_k_s2c, D["relay/v4/key/s2c"], [wire4_transcript])


# --- the switch of suite inside an open tunnel (relay/v9), section 16 --------
# A client that answers an ask to switch opens its tunnel with a second
# target. Such a tunnel has a binding, a PRF keyed by the opening handshake's
# client-to-server key over its transcript, and the hello of a switch inside
# it is addressed to a hash of the install identifier and of that binding.
# Two openings of one device at one gateway are given here: two transcripts,
# hence two bindings and two targets. The messages are written out byte by
# byte from the layout of section 16.
install_id9 = bytes(range(0x60, 0x80))
opening9 = [
    (
        sha3(b"relay-v9 vector: the opening handshake's key, client to server, tunnel " + name),
        sha3(b"relay-v9 vector: the transcript of the opening handshake, tunnel " + name),
    )
    for name in (b"A", b"B")
]
switching_target9 = H(D["relay/v9/target"], [install_id9])
binding9 = [PRF(k, D["relay/v9/switch/binding"], [t]) for k, t in opening9]
switch_target9 = [H(D["relay/v9/switch/target"], [install_id9, b]) for b in binding9]
assert (
    len(
        {
            install_id9,
            H(D["relay/v8/target"], [install_id9]),
            switching_target9,
            *binding9,
            *switch_target9,
            *(k for k, _ in opening9),
            *(t for _, t in opening9),
        }
    )
    == 11
)
# The key alone, or the transcript alone, changes the binding.
assert PRF(opening9[0][0], D["relay/v9/switch/binding"], [opening9[1][1]]) not in binding9
assert PRF(opening9[1][0], D["relay/v9/switch/binding"], [opening9[0][1]]) not in binding9
switch_messages9 = {
    # kind, number (4 bytes, big-endian), then the body
    "ask_1_std5": bytes([0x01]) + be32(1) + bytes([0x10, 0x02]),
    "ask_7_hash5f": bytes([0x01]) + be32(7) + bytes([0x12, 0x03]),
    "hello_2": bytes([0x02]) + be32(2) + bytes(range(0xA0, 0xA8)),
    "answer_2": bytes([0x03]) + be32(2) + bytes(range(0xB0, 0xB4)),
    "cannot_16909060_too_late": bytes([0x04]) + be32(0x01020304) + bytes([6]),
    "cannot_1_no_key": bytes([0x04]) + be32(1) + bytes([2]),
    "done_3": bytes([0x05]) + be32(3),
}

# --- the keys of a switch (section 17) ---------------------------------------
# The handshake run inside the tunnel ends with two keys and a transcript.
# Each direction of the tunnel takes a PRF of that handshake's key of the
# direction over the transcript, and mixes it into its ratchet at one step,
# under a domain of its own, keyed by the tunnel's current key. The steps
# here are given with and without fresh ML-KEM material and a physical key,
# each beside the step of section 6 from the same inputs, which it must not
# equal.
switch_k_c2s9 = sha3(b"relay-v9 vector: the key of the handshake of a switch, client to server")
switch_k_s2c9 = sha3(b"relay-v9 vector: the key of the handshake of a switch, server to client")
switch_transcript9 = sha3(b"relay-v9 vector: the transcript of the handshake of a switch")
taken_c2s9 = PRF(switch_k_c2s9, D["relay/v9/switch/key/c2s"], [switch_transcript9])
taken_s2c9 = PRF(switch_k_s2c9, D["relay/v9/switch/key/s2c"], [switch_transcript9])
assert len({switch_k_c2s9, switch_k_s2c9, switch_transcript9, taken_c2s9, taken_s2c9}) == 5
# Each depends on its direction's key alone, and the same key in both
# directions still gives two values.
assert PRF(switch_k_c2s9, D["relay/v9/switch/key/s2c"], [switch_transcript9]) not in (taken_c2s9, taken_s2c9)
tunnel_key9 = sha3(b"relay-v9 vector: the tunnel's key of one direction before the step")
fresh9 = sha3(b"relay-v9 vector: fresh ML-KEM material")
physical9 = sha3(b"relay-v9 vector: a physical key")


def switch_step(key, next_epoch, fresh, physical, taken):
    return PRF(key, D["relay/v9/switch/ratchet"], [be32(next_epoch), fresh, physical, taken])


def plain_step(key, next_epoch, fresh, physical):
    return PRF(key, D["relay/v5/ratchet"], [be32(next_epoch), fresh, physical])


def switch_steps():
    # In a function: its names stay its own, and the sections above and below
    # keep theirs.
    steps = []
    for what, epoch, fresh, physical, taken in [
        ("the secret of the switch alone, client to server", 2, b"", b"", taken_c2s9),
        ("the secret of the switch alone, server to client", 2, b"", b"", taken_s2c9),
        ("with fresh ML-KEM material", 7, fresh9, b"", taken_c2s9),
        ("with a physical key", 7, b"", physical9, taken_c2s9),
        ("with both", 65537, fresh9, physical9, taken_s2c9),
    ]:
        out = switch_step(tunnel_key9, epoch, fresh, physical, taken)
        without = plain_step(tunnel_key9, epoch, fresh, physical)
        assert out != without
        # The secret in the place of the fresh material, or of the physical
        # key, under the step of section 6, is another value too.
        assert out not in (
            plain_step(tunnel_key9, epoch, taken, physical),
            plain_step(tunnel_key9, epoch, fresh, taken),
        )
        steps.append(
            {
                "what": what,
                "next_epoch": epoch,
                "fresh": hx(fresh),
                "physical": hx(physical),
                "direction": "c2s" if taken == taken_c2s9 else "s2c",
                "key_after": hx(out),
                "step_of_section_6": hx(without),
            }
        )
    return steps


switch_steps9 = switch_steps()
assert len({v["key_after"] for v in switch_steps9}) == len(switch_steps9)


def dump(name, obj):
    with open(os.path.join(HERE, name), "w") as f:
        json.dump(obj, f, indent=2)
        f.write("\n")


dump(
    "kdf-domains.json",
    {
        "_about": ABOUT,
        "root": "PQTG-DOMAIN-TREE-v1",
        "rule": "D(root)=SHA3(root); D(parent/leaf)=SHA3(D(parent)||be32(len(leaf))||leaf)",
        "domains": {k: hx(v) for k, v in D.items()},
    },
)
dump(
    "handshake-v3.json",
    {
        "_about": ABOUT,
        "inputs": {
            "client_random": hx(client_random),
            "server_random": hx(server_random),
            "client_kem_ek": "byte[i]=(7i+3)&255, 1184 bytes",
            "server_falcon_pk": "byte[i]=(13i+5)&255, 897 bytes",
            "kem_ciphertext": "byte[i]=(11i+9)&255, 1088 bytes",
            "kem_ss": hx(kem_ss),
            "qkd_key": hx(qkd),
            "slh_dsa_vk": hx(slh_vk),
            "timestamp": TS,
            "requested_key_size": 32,
            "client_sae_id": "sae-102",
            "qkd_capable": True,
            "hybrid": {
                "key_mode_byte": 1,
                "qkd_key_id": KEY_ID.decode(),
                "master_sae_id": "sae-101",
                "qkd_key_len": 32,
            },
            "pqc_only": {"key_mode_byte": 0, "qkd_key_id": "", "master_sae_id": "sae-101", "qkd_key_len": 0},
        },
        "expected": {
            "transcript_hybrid": hx(t_hybrid),
            "transcript_pqc_only": hx(t_pqc),
            "client_hello_digest": hx(hello),
            "session_key_pqc_only": hx(k_pqc),
            "session_key_hybrid": hx(k_hyb),
        },
        "chain": (
            "ck=SHA3(D[chain]); ck=HMAC(ck,D[mix/kem]||len||ss); [ck=HMAC(ck,D[mix/qkd]||len||qkd)]; "
            "ck=HMAC(ck,D[mix/transcript]||len||t); key=HMAC(ck,D[session-key])"
        ),
    },
)
dump(
    "relay-v7.json",
    {
        "_about": ABOUT,
        "inputs": {
            "client_version": client_version.decode(),
            "server_version": server_version.decode(),
            "distinct_versions": {
                "client_version": client_version_distinct.decode(),
                "server_version": server_version_distinct.decode(),
            },
            "client_random": hx(client_random),
            "timestamp": TS,
            "kem_ek": pat_desc(1184, 7, 3),
            "client_falcon_vk": pat_desc(897, 17, 1),
            "client_slh_dsa_vk": hx(slh_vk),
            "hello_sig": pat_desc(809, 19, 7),
            "server_random": hx(server_random),
            "server_falcon_vk": pat_desc(897, 13, 5),
            "server_slh_dsa_vk": hx(server_slh_vk),
            "kem_ct": pat_desc(1088, 11, 9),
            "kem_ss": hx(kem_ss),
            "physical_key": hx(physical),
        },
        "expected": {
            "hello_digest": hx(rh7),
            "transcript": hx(rt7),
            "transcript_distinct_versions": hx(rt7_distinct),
            "key_c2s": hx(c2s7),
            "key_s2c": hx(s2c7),
            "ratchet_epoch1_hash_only_from_c2s": hx(r7[0]),
            "ratchet_epoch2_kem_only_from_epoch1": hx(r7[1]),
            "ratchet_epoch3_kem_and_physical_from_epoch2": hx(r7[2]),
            "ratchet_epoch4_physical_only_from_epoch3": hx(r7[3]),
        },
        "rules": {
            "hello_digest": (
                "SHA3(D[relay/v7/hello]||len||version_c||len||cr||len||be64(timestamp)||len||ek||len||cvk"
                "||len||cslh), signed by the client"
            ),
            "transcript": (
                "SHA3(D[relay/v7/transcript]||len||version_c||len||cr||len||be64(timestamp)||len||ek||len||cvk"
                "||len||cslh||len||hello_sig||len||version_s||len||sr||len||svk||len||sslh||len||ct), signed by "
                "the server"
            ),
            "versions": (
                "version_c and version_s are the bytes of the client's and the server's version fields; "
                "expected.transcript uses inputs.client_version and inputs.server_version, "
                "expected.transcript_distinct_versions uses inputs.distinct_versions"
            ),
            "directional_key": "HMAC(kem_ss, D[relay/v4/key/dir]||len||transcript), unchanged since relay-4",
            "ratchet": (
                "HMAC(k_n, D[relay/v5/ratchet]||len(4)||be32(n+1)||len||fresh||len||physical), fresh and physical "
                "empty when absent, unchanged since relay-5"
            ),
        },
    },
)
dump(
    "relay-v8.json",
    {
        "_about": ABOUT,
        "inputs": {
            "install_id": hx(install_id8),
            "wire4_key_c2s": hx(wire4_k_c2s),
            "wire4_key_s2c": hx(wire4_k_s2c),
            "transcript": hx(wire4_transcript),
        },
        "expected": {
            "tunnel_target": hx(target8),
            "key_c2s": hx(c2s8),
            "key_s2c": hx(s2c8),
        },
        "rules": {
            "tunnel_target": (
                "SHA3(D[relay/v8/target]||len||install_id): what the hello of wire 4.0 names as its target "
                "when it opens a tunnel; for key delivery the target is install_id itself"
            ),
            "first_keys": (
                "k_dir = HMAC(K_dir, D[relay/v8/key/dir]||len||transcript), K_dir the handshake's key of that "
                "direction (key derivation 0x0401 of wire 4.0) and transcript the transcript of wire 4.0"
            ),
            "after": "the record layer and its ratchet are relay-7's, unchanged (relay-v7.json)",
        },
    },
)
dump(
    "relay-v9.json",
    {
        "_about": ABOUT,
        "inputs": {
            "install_id": hx(install_id9),
            "tunnels": [{"wire4_key_c2s": hx(k), "transcript": hx(t)} for k, t in opening9],
            "hello_2": hx(bytes(range(0xA0, 0xA8))),
            "answer_2": hx(bytes(range(0xB0, 0xB4))),
            "switch_key_c2s": hx(switch_k_c2s9),
            "switch_key_s2c": hx(switch_k_s2c9),
            "switch_transcript": hx(switch_transcript9),
            "tunnel_key_before": hx(tunnel_key9),
        },
        "expected": {
            "switching_tunnel_target": hx(switching_target9),
            "tunnels": [
                {"binding": hx(b), "switch_target": hx(t)} for b, t in zip(binding9, switch_target9)
            ],
            "messages": {name: hx(m) for name, m in switch_messages9.items()},
            "taken_c2s": hx(taken_c2s9),
            "taken_s2c": hx(taken_s2c9),
            "steps": switch_steps9,
        },
        "rules": {
            "switching_tunnel_target": (
                "SHA3(D[relay/v9/target]||len||install_id): what the hello of wire 4.0 names as its target "
                "when it opens a tunnel whose client answers asks to switch suite inside it"
            ),
            "binding": (
                "HMAC(K_c2s, D[relay/v9/switch/binding]||len||transcript), K_c2s the client-to-server key "
                "and transcript the transcript of the handshake that opened the tunnel"
            ),
            "switch_target": (
                "SHA3(D[relay/v9/switch/target]||len||install_id||len||binding): what the hello of a switch "
                "inside that tunnel names as its target"
            ),
            "messages": (
                "kind (1 byte: 01 ask, 02 hello, 03 answer, 04 cannot, 05 done) || number of the ask (4 "
                "bytes, big-endian) || suite identifier (2 bytes), or a hello or an answer of wire 4.0, or "
                "a reason (1 byte), or nothing; the hello and the answer here are byte patterns"
            ),
            "taken": (
                "taken_dir = HMAC(k_dir, D[relay/v9/switch/key/dir]||len||transcript), k_dir the key of "
                "that direction and transcript the transcript of the handshake run inside the tunnel"
            ),
            "steps": (
                "key_after = HMAC(tunnel_key_before, D[relay/v9/switch/ratchet]||len||next_epoch(4, "
                "big-endian)||len||fresh||len||physical||len||taken_dir); step_of_section_6 is the "
                "ordinary step from the same key, epoch, fresh and physical, which it never equals"
            ),
        },
    },
)
dump(
    "gateway-session.json",
    {
        "_about": ABOUT,
        "inputs": {
            "v3_session_key_pqc_only": hx(k_pqc),
            "v3_session_key_hybrid": hx(k_hyb),
            "v2_session_key": hx(k_v2),
            "nonce_counters": [0, 1, 0x0102030405060708],
        },
        "expected": {
            "v3_pqc_only_key_c2s": hx(v3_pqc_c2s),
            "v3_pqc_only_key_s2c": hx(v3_pqc_s2c),
            "v3_hybrid_key_c2s": hx(v3_hyb_c2s),
            "v3_hybrid_key_s2c": hx(v3_hyb_s2c),
            "v2_key_c2s": hx(v2_c2s),
            "v2_key_s2c": hx(v2_s2c),
            "nonces": [hx(nonce(0)), hx(nonce(1)), hx(nonce(0x0102030405060708))],
        },
        "rules": {
            "direction_key": "k_dir = HMAC(session_key, D[gateway/vN/key/dir]), no further parts; N=3 for wire 3.2, N=2 for wire 2.1",
            "roles": "the client seals with k_c2s and opens with k_s2c; the server seals with k_s2c and opens with k_c2s",
            "nonce": "be32(0) || be64(counter), one counter per direction, each from 0",
            "receive": "accept a frame only if its nonce is the next expected one, then advance",
            "sources": "v3 session keys = handshake-v3.json session keys; v2 session key = handshake-v2.json session_key_pqc_only",
        },
    },
)
# --- audit log v1 (src/audit.rs) ----------------------------------------------
# The chain runs over the exact bytes of each JSON line as written, without
# its newline, so any byte string serves as a line here.
log_id = bytes(range(0xC0, 0xE0))
line0 = b'{"seq":0,"event_type":"segment_start"}'
line1 = b'{"seq":1,"event_type":"connection"}'
genesis = H(D["audit/v1/genesis"], [log_id])
head0 = H(D["audit/v1/entry"], [genesis, line0])
head1 = H(D["audit/v1/entry"], [head0, line1])
checkpoint_msg = H(D["audit/v1/checkpoint"], [log_id, be64(1), head1])
tail1 = H(D["audit/v1/tail"], [line1])

dump(
    "audit-v1.json",
    {
        "_about": ABOUT,
        "inputs": {
            "log_id": hx(log_id),
            "line0": line0.decode(),
            "line1": line1.decode(),
            "through_seq": 1,
        },
        "expected": {
            "genesis": hx(genesis),
            "head0": hx(head0),
            "head1": hx(head1),
            "checkpoint_message": hx(checkpoint_msg),
            "tail_of_line1": hx(tail1),
        },
        "rules": {
            "genesis": "h_start = H(D[audit/v1/genesis], [log_id])",
            "entry": "h_seq = H(D[audit/v1/entry], [h_prev, line_bytes]); line_bytes is the line as written, without its newline",
            "checkpoint": "the gateway signs H(D[audit/v1/checkpoint], [log_id, be64(through_seq), h_through_seq]) with SLH-DSA-Shake128f",
            "tail": "a segment_start records H(D[audit/v1/tail], [last line of the file before it]) as prev_tail",
        },
    },
)
# The key store's fingerprint, version 2 (docs/KEY-SCHEDULE.md, section 9).
# One vector per algorithm a stored key can be for: its identifier, a public
# key of its length (a byte pattern, not a key), the fingerprint, and the
# form it is printed in.
KEY_ALGS = [
    ("slh-dsa-shake-128f", 0x0203, 32, 3, 11),
    ("slh-dsa-shake-256s", 0x0204, 64, 5, 17),
    ("falcon-512", 0x0205, 897, 13, 5),
    ("slh-dsa-shake-256f", 0x0206, 64, 7, 19),
    ("ml-dsa-65", 0x0211, 1952, 29, 7),
    ("ml-dsa-87", 0x0212, 2592, 31, 9),
]
fingerprints = []
for name, alg_id, public_len, a, b in KEY_ALGS:
    public = pat(public_len, a, b)
    fp = H(D["identity/v2/fingerprint"], [alg_id.to_bytes(2, "big"), public])
    printed = name + ":SHA3-256:" + base64.b64encode(fp).decode().rstrip("=")
    fingerprints.append(
        {
            "algorithm": name,
            "algorithm_id": "%04x" % alg_id,
            "public_len": public_len,
            "public_pattern": [a, b],
            "fingerprint": hx(fp),
            "printed": printed,
        }
    )
assert len({f["fingerprint"] for f in fingerprints}) == len(fingerprints)
dump(
    "keystore-v2.json",
    {
        "_about": (
            "Generated independently (Python hashlib SHA3-256) from docs/KEY-SCHEDULE.md, section 9. "
            "The public keys are byte patterns, pattern(len, a, b)[i] = (i*a + b) mod 256, not keys. "
            "Rust: tests/kdf_kat.rs."
        ),
        "rules": {
            "fingerprint": "H(D[identity/v2/fingerprint], [be16(algorithm id), public key])",
            "printed": "<algorithm name>:SHA3-256:<base64 of the fingerprint, standard alphabet, no padding>",
        },
        "fingerprints": fingerprints,
    },
)

# --- the status log's tree (src/statuslog/merkle.rs) -------------------------
# RFC 9162 section 2.1 with SHA3-256 as HASH. Leaf and node hashes carry no
# domain constant, so the tree is exactly the RFC's:
#   MTH({})    = HASH()
#   MTH({d0})  = HASH(0x00 || d0)
#   MTH(D[n])  = HASH(0x01 || MTH(D[0:k]) || MTH(D[k:n])),  k < n <= 2k, k a power of 2


def largest_power_of_two_below(n):
    k = 1
    while k * 2 < n:
        k *= 2
    return k


def mth(ds):
    n = len(ds)
    if n == 0:
        return sha3(b"")
    if n == 1:
        return sha3(b"\x00", ds[0])
    k = largest_power_of_two_below(n)
    return sha3(b"\x01", mth(ds[:k]), mth(ds[k:]))


def path(m, ds):
    # RFC 9162 2.1.3.1: PATH(m, D[n]).
    n = len(ds)
    if n == 1:
        return []
    k = largest_power_of_two_below(n)
    if m < k:
        return path(m, ds[:k]) + [mth(ds[k:])]
    return path(m - k, ds[k:]) + [mth(ds[:k])]


def subproof(m, ds, b):
    # RFC 9162 2.1.4.1: SUBPROOF(m, D[n], b).
    n = len(ds)
    if m == n:
        return [] if b else [mth(ds)]
    k = largest_power_of_two_below(n)
    if m <= k:
        return subproof(m, ds[:k], b) + [mth(ds[k:])]
    return subproof(m - k, ds[k:], False) + [mth(ds[:k])]


def proof(m, ds):
    return subproof(m, ds, True)


# Seven leaves of different lengths, 0 to 127 bytes, as opaque bytes: the tree
# does not look inside a leaf.
tree_leaves = [pat(n, 7, 11 + n) for n in (0, 1, 31, 32, 33, 64, 127)]
tree_sizes = len(tree_leaves)
dump(
    "statuslog-tree-v1.json",
    {
        "_about": (
            "Generated independently (Python hashlib SHA3-256) from RFC 9162 section 2.1. "
            "The leaves are byte patterns, pattern(len, a, b)[i] = (i*a + b) mod 256. "
            "Rust: tests/statuslog_tree_kat.rs."
        ),
        "rules": {
            "hash": "SHA3-256; leaf = HASH(0x00 || entry), node = HASH(0x01 || left || right), "
            "empty tree = HASH(); split at the largest power of two below n (RFC 9162 2.1.1)",
            "inclusion": "PATH(m, D[n]) of RFC 9162 2.1.3.1",
            "consistency": "PROOF(m, D[n]) = SUBPROOF(m, D[n], true) of RFC 9162 2.1.4.1",
        },
        "leaves": [hx(d) for d in tree_leaves],
        "leaf_hashes": [hx(sha3(b"\x00", d)) for d in tree_leaves],
        # roots[n] is the root of the first n leaves, n from 0 to 7.
        "roots": [hx(mth(tree_leaves[:n])) for n in range(tree_sizes + 1)],
        # Every inclusion path: of leaf m in the tree of the first n leaves.
        "inclusion": [
            {"index": m, "size": n, "path": [hx(h) for h in path(m, tree_leaves[:n])]}
            for n in range(1, tree_sizes + 1)
            for m in range(n)
        ],
        # Every consistency proof: from the first m leaves to the first n.
        "consistency": [
            {"old": m, "new": n, "proof": [hx(h) for h in proof(m, tree_leaves[:n])]}
            for n in range(1, tree_sizes + 1)
            for m in range(1, n + 1)
        ],
    },
)
# --- the status log's signed heads (src/statuslog/head.rs) -------------------
# docs/KEY-SCHEDULE.md, section 10. The writer signs writer_message. A witness
# signs cosign_message, which covers the writer's signature too, and is named
# by the fingerprint of its key (section 9). The "signatures" and the "key"
# below are byte patterns of an ML-DSA-87 signature's and public key's
# lengths: they are only ever hashed and written out here, never verified.
ML_DSA_87_ID = 0x0212
ML_DSA_87_PUBLIC_LEN = 2592
ML_DSA_87_SIGNATURE_LEN = 4627


def be64(n):
    return n.to_bytes(8, "big")


def writer_message(log_id, size, root, ts):
    return H(D["statuslog/v1/writer-head"], [log_id, be64(size), root, be64(ts)])


def cosign_message(log_id, size, root, ts, writer_signature):
    return H(D["statuslog/v1/head"], [log_id, be64(size), root, be64(ts), writer_signature])


def b64(b):
    return base64.b64encode(b).decode()


witness_public = pat(ML_DSA_87_PUBLIC_LEN, 29, 7)
witness_print = H(D["identity/v2/fingerprint"], [ML_DSA_87_ID.to_bytes(2, "big"), witness_public])
head_cases = [
    # (what, tree size, root, time in ms, pattern of the log's identifier,
    #  pattern of the writer's signature, pattern of the witness's)
    ("an empty log at time zero", 0, mth([]), 0, (3, 1), (5, 2), (7, 3)),
    ("the first three leaves of statuslog-tree-v1.json", 3, mth(tree_leaves[:3]), 1_789_000_000_000, (11, 4), (13, 5), (17, 6)),
    ("all seven leaves of statuslog-tree-v1.json", 7, mth(tree_leaves), 1_794_700_000_000, (19, 8), (23, 9), (29, 10)),
    ("the largest size and time", 2**64 - 1, pat(32, 31, 12), 2**64 - 1, (37, 13), (41, 14), (43, 15)),
]
head_vectors = []
for what, size, root, ts, id_pat, w_pat, c_pat in head_cases:
    log_id = pat(32, *id_pat)
    w_sig = pat(ML_DSA_87_SIGNATURE_LEN, *w_pat)
    c_sig = pat(ML_DSA_87_SIGNATURE_LEN, *c_pat)
    head = {"log_id": hx(log_id), "tree_size": size, "root": hx(root), "timestamp_ms": ts}
    head_vectors.append(
        {
            "what": what,
            "head": head,
            "writer_message": hx(writer_message(log_id, size, root, ts)),
            "writer_signature_pattern": list(w_pat),
            "cosign_message": hx(cosign_message(log_id, size, root, ts, w_sig)),
            "cosign_message_with_an_empty_writer_signature": hx(cosign_message(log_id, size, root, ts, b"")),
            "cosigned": {
                "head": head,
                "writer_signature": b64(w_sig),
                "cosignatures": [{"witness": hx(witness_print), "signature": b64(c_sig)}],
            },
        }
    )
messages = [v["writer_message"] for v in head_vectors] + [v["cosign_message"] for v in head_vectors]
assert len(set(messages)) == len(messages)
dump(
    "statuslog-head-v1.json",
    {
        "_about": (
            "Generated independently (Python hashlib SHA3-256) from docs/KEY-SCHEDULE.md, section 10. "
            "The signatures and the witness's public key are byte patterns, "
            "pattern(len, a, b)[i] = (i*a + b) mod 256, of the lengths of ML-DSA-87's: not signatures, not a key. "
            "Rust: tests/statuslog_head_kat.rs."
        ),
        "rules": {
            "writer_message": "H(D[statuslog/v1/writer-head], [log_id, be64(tree_size), root, be64(timestamp_ms)])",
            "cosign_message": "H(D[statuslog/v1/head], [log_id, be64(tree_size), root, be64(timestamp_ms), writer_signature])",
            "witness": "the fingerprint of the witness's public key: H(D[identity/v2/fingerprint], [be16(algorithm id), public key])",
            "written": "32-byte values as 64 lowercase hex digits, signatures as base64 (standard alphabet, padded), "
            "tree_size and timestamp_ms as numbers",
        },
        "signature_len": ML_DSA_87_SIGNATURE_LEN,
        "witness_public_pattern": [ML_DSA_87_PUBLIC_LEN, 29, 7],
        "witness": hx(witness_print),
        "heads": head_vectors,
    },
)
# --- the record of an install (src/install_record.rs) ------------------------
# docs/KEY-SCHEDULE.md, section 11. The organization signs record_message; a
# record is named by record_id. Both hash the same ten parts under two
# domains. The fingerprints below are byte patterns (the organization's is the
# fingerprint of a pattern key), and so is the "signature": nothing here is
# verified.
SLH_DSA_SHAKE_256S_ID = 0x0204
SLH_DSA_SHAKE_256S_PUBLIC_LEN = 64
SLH_DSA_SHAKE_256S_SIGNATURE_LEN = 29792
ROLE_IDS = {
    "gateway-handshake": 1,
    "relay-handshake": 2,
    "audit": 3,
    "legacy": 4,
    "status-log-writer": 5,
    "status-log-witness": 6,
    "organization": 7,
    "gateway-client": 8,
}
ALG_IDS = {
    "slh-dsa-shake-128f": 0x0203,
    "slh-dsa-shake-256s": 0x0204,
    "falcon-512": 0x0205,
    "slh-dsa-shake-256f": 0x0206,
    "ml-dsa-65": 0x0211,
    "ml-dsa-87": 0x0212,
}


def be16(n):
    return n.to_bytes(2, "big")


def printed(alg, fp):
    return alg + ":SHA3-256:" + base64.b64encode(fp).decode().rstrip("=")


def record_parts(r):
    keys = be16(len(r["keys"]))
    for role, alg, fp, end in r["keys"]:
        keys += bytes([ROLE_IDS[role]]) + be16(ALG_IDS[alg]) + fp + be64(end)
    saes = be16(len(r["sae_ids"]))
    for sae in r["sae_ids"]:
        saes += be16(len(sae.encode())) + sae.encode()
    return [
        be16(1),
        be16(SLH_DSA_SHAKE_256S_ID) + r["organization"],
        r["install_id"],
        be64(r["serial"]),
        r["parent"] if r["parent"] is not None else b"",
        be64(r["issued_at"]) + be64(r["not_after"]),
        r["name"].encode(),
        keys,
        saes,
        r["key_manager"].encode() if r["key_manager"] is not None else b"",
    ]


def record_message(r):
    return H(D["install/v1/record"], record_parts(r))


def record_id(r):
    return H(D["install/v1/record-id"], record_parts(r))


org_public = pat(SLH_DSA_SHAKE_256S_PUBLIC_LEN, 5, 17)
org_print = H(D["identity/v2/fingerprint"], [be16(SLH_DSA_SHAKE_256S_ID), org_public])
install_id = pat(32, 3, 21)
first_record = {
    "organization": org_print,
    "install_id": install_id,
    "serial": 1,
    "parent": None,
    "issued_at": 1_794_700_000,
    "not_after": 1_826_236_000,
    "name": "site-a-gateway",
    "keys": [
        ("gateway-handshake", "ml-dsa-65", pat(32, 7, 1), 1_826_236_000),
        ("relay-handshake", "falcon-512", pat(32, 11, 2), 1_810_000_000),
    ],
    "sae_ids": ["sae-a", "sae-b"],
    "key_manager": "kme-site-a",
}
second_record = {
    "organization": org_print,
    "install_id": install_id,
    "serial": 2,
    "parent": record_id(first_record),
    "issued_at": 1_800_000_000,
    "not_after": 1_831_536_000,
    "name": "site-a-gateway",
    "keys": [
        ("gateway-handshake", "ml-dsa-87", pat(32, 13, 3), 1_831_536_000),
        ("relay-handshake", "falcon-512", pat(32, 11, 2), 1_810_000_000),
        ("audit", "slh-dsa-shake-256s", pat(32, 17, 4), 1_831_536_000),
        ("legacy", "slh-dsa-shake-128f", pat(32, 19, 5), 1_831_536_000),
        ("legacy", "falcon-512", pat(32, 23, 6), 1_831_536_000),
        ("status-log-witness", "ml-dsa-87", pat(32, 29, 7), 1_831_536_000),
    ],
    "sae_ids": [],
    "key_manager": None,
}
largest_record = {
    "organization": org_print,
    "install_id": pat(32, 31, 8),
    "serial": 2**64 - 1,
    "parent": pat(32, 37, 9),
    "issued_at": 2**64 - 1,
    "not_after": 2**64 - 1,
    "name": "x" * 64,
    "keys": [("status-log-writer", "ml-dsa-87", pat(32, 41, 10), 2**64 - 1)],
    "sae_ids": ["site1:app2"],
    "key_manager": "https://kme.example:443/api/v1",
}
record_signature = pat(SLH_DSA_SHAKE_256S_SIGNATURE_LEN, 43, 11)
record_vectors = []
for what, r in [
    ("the first record of an install", first_record),
    ("the record that follows it: a new gateway key of the default algorithm, more keys, no SAE ID and no key manager", second_record),
    ("the largest numbers and the longest name", largest_record),
]:
    record_vectors.append(
        {
            "what": what,
            "message": hx(record_message(r)),
            "id": hx(record_id(r)),
            "written": {
                "kind": "pqtg-install-record-v1",
                "record": {
                    "organization": printed("slh-dsa-shake-256s", r["organization"]),
                    "install_id": hx(r["install_id"]),
                    "serial": r["serial"],
                    "parent": hx(r["parent"]) if r["parent"] is not None else None,
                    "issued_at": r["issued_at"],
                    "not_after": r["not_after"],
                    "name": r["name"],
                    "keys": [
                        {"role": role, "key": printed(alg, fp), "not_after": end} for role, alg, fp, end in r["keys"]
                    ],
                    "sae_ids": r["sae_ids"],
                    "key_manager": r["key_manager"],
                },
                "organization_key": {"alg": "slh-dsa-shake-256s", "public": hx(org_public)},
                "signature": b64(record_signature),
            },
        }
    )
record_hashes = [v["message"] for v in record_vectors] + [v["id"] for v in record_vectors]
assert len(set(record_hashes)) == len(record_hashes)
dump(
    "install-record-v1.json",
    {
        "_about": (
            "Generated independently (Python hashlib SHA3-256) from docs/KEY-SCHEDULE.md, section 11. "
            "The organization's public key, every key fingerprint and the signature are byte patterns, "
            "pattern(len, a, b)[i] = (i*a + b) mod 256: not keys, not a signature. "
            "Rust: tests/install_record_kat.rs."
        ),
        "rules": {
            "parts": "be16(1); be16(0x0204) || organization fingerprint; install_id; be64(serial); parent or nothing; "
            "be64(issued_at) || be64(not_after); name; be16(count) || per key: role id || be16(algorithm id) || "
            "fingerprint || be64(not_after); be16(count) || per SAE ID: be16(length) || bytes; key manager or nothing",
            "message": "H(D[install/v1/record], parts)",
            "id": "H(D[install/v1/record-id], parts)",
            "order": "keys by (role id, algorithm id, fingerprint), SAE IDs by their bytes, nothing twice",
            "written": "fingerprints as <algorithm>:SHA3-256:<base64 without padding>, 32-byte values as 64 lowercase "
            "hex digits, the organization's public key as lowercase hex beside the record and outside what is "
            "signed, the signature as base64 (standard alphabet, padded)",
            "carried_key": "organization_key.public is the key whose fingerprint the record names: "
            "H(D[identity/v2/fingerprint], [be16(0x0204), public]) = the organization fingerprint of part 1",
        },
        "organization_public_pattern": [SLH_DSA_SHAKE_256S_PUBLIC_LEN, 5, 17],
        "organization": printed("slh-dsa-shake-256s", org_print),
        "signature_len": SLH_DSA_SHAKE_256S_SIGNATURE_LEN,
        "records": record_vectors,
    },
)

# --- what a status log lists (src/statuslog/entry.rs) ------------------------
# docs/KEY-SCHEDULE.md, section 13. An organization takes a record back by
# signing revocation_message; an entry of the log lists a record or carries
# that signed statement. The organization's key and the signatures are the
# byte patterns of the section above: nothing here is verified.
ENTRY_VERSION = 1
KIND_LIST = 1
KIND_REVOKE = 2


def revocation_parts(v):
    return [
        be16(1),
        be16(SLH_DSA_SHAKE_256S_ID) + v["organization"],
        v["record_id"],
        be64(v["revoked_at"]),
        v["reason"].encode(),
    ]


def revocation_message(v):
    return H(D["install/v1/revocation"], revocation_parts(v))


def entry_head(kind, organization, rid):
    return bytes([ENTRY_VERSION, kind]) + be16(SLH_DSA_SHAKE_256S_ID) + organization + rid


def list_entry(r):
    return entry_head(KIND_LIST, r["organization"], record_id(r))


def revoke_entry(v, public, signature):
    reason = v["reason"].encode()
    return (
        entry_head(KIND_REVOKE, v["organization"], v["record_id"])
        + be64(v["revoked_at"])
        + be16(len(reason))
        + reason
        + public
        + signature
    )


revocation_cases = [
    (
        "the first record of install-record-v1.json, taken back with a reason",
        {"organization": org_print, "record_id": record_id(first_record), "revoked_at": 1_795_000_000, "reason": "key lost at site A"},
        (47, 12),
    ),
    (
        "the record that follows it, with no reason",
        {"organization": org_print, "record_id": record_id(second_record), "revoked_at": 1_800_000_001, "reason": ""},
        (53, 13),
    ),
    (
        "the largest date and the longest reason",
        {"organization": org_print, "record_id": record_id(largest_record), "revoked_at": 2**64 - 1, "reason": "r" * 256},
        (59, 14),
    ),
]
revocation_vectors = []
revoke_entries = []
for what, v, (sa, sb) in revocation_cases:
    signature = pat(SLH_DSA_SHAKE_256S_SIGNATURE_LEN, sa, sb)
    entry = revoke_entry(v, org_public, signature)
    assert len(entry) == 68 + 8 + 2 + len(v["reason"]) + 64 + SLH_DSA_SHAKE_256S_SIGNATURE_LEN
    assert len(entry) <= 65536
    revoke_entries.append(entry)
    revocation_vectors.append(
        {
            "what": what,
            "record_id": hx(v["record_id"]),
            "revoked_at": v["revoked_at"],
            "reason": v["reason"],
            "message": hx(revocation_message(v)),
            "signature_pattern": [SLH_DSA_SHAKE_256S_SIGNATURE_LEN, sa, sb],
            "entry_len": len(entry),
            "entry_start": hx(entry[: len(entry) - SLH_DSA_SHAKE_256S_SIGNATURE_LEN - SLH_DSA_SHAKE_256S_PUBLIC_LEN]),
            "entry_sha3_256": hx(sha3(entry)),
            "leaf_hash": hx(sha3(b"\x00", entry)),
        }
    )
list_vectors = []
list_entries = []
for what, r in [
    ("the first record of install-record-v1.json", first_record),
    ("the record that follows it", second_record),
    ("the third record of that file", largest_record),
]:
    entry = list_entry(r)
    assert len(entry) == 68
    list_entries.append(entry)
    list_vectors.append({"what": what, "record_id": hx(record_id(r)), "entry": hx(entry), "leaf_hash": hx(sha3(b"\x00", entry))})
# A log of four entries: the first two records listed, the first taken back,
# the third listed. Its root is the tree's (statuslog-tree-v1.json's rules).
small_log = [list_entries[0], list_entries[1], revoke_entries[0], list_entries[2]]
entry_hashes = [v["message"] for v in revocation_vectors] + [v["leaf_hash"] for v in revocation_vectors + list_vectors]
entry_hashes += record_hashes
assert len(set(entry_hashes)) == len(entry_hashes)
dump(
    "statuslog-entry-v1.json",
    {
        "_about": (
            "Generated independently (Python hashlib SHA3-256) from docs/KEY-SCHEDULE.md, section 13. "
            "The organization's public key and the signatures are byte patterns, "
            "pattern(len, a, b)[i] = (i*a + b) mod 256: not keys, not signatures. The records are those of "
            "install-record-v1.json. Rust: tests/statuslog_entry_kat.rs."
        ),
        "rules": {
            "revocation_parts": "be16(1); be16(0x0204) || organization fingerprint; record_id; be64(revoked_at); reason or nothing",
            "revocation_message": "H(D[install/v1/revocation], revocation_parts)",
            "list_entry": "0x01 || 0x01 || be16(0x0204) || organization fingerprint || record_id",
            "revoke_entry": "0x01 || 0x02 || be16(0x0204) || organization fingerprint || record_id || be64(revoked_at) || "
            "be16(length of the reason) || reason || organization public key (64) || signature (29792)",
            "leaf_hash": "SHA3-256(0x00 || entry), the leaf of statuslog-tree-v1.json's tree",
            "entry_start": "a revoke entry up to and without the organization's public key",
        },
        "organization_public_pattern": [SLH_DSA_SHAKE_256S_PUBLIC_LEN, 5, 17],
        "organization": printed("slh-dsa-shake-256s", org_print),
        "signature_len": SLH_DSA_SHAKE_256S_SIGNATURE_LEN,
        "list_entries": list_vectors,
        "revocations": revocation_vectors,
        "log": {
            "what": "four entries in order: list_entries[0], list_entries[1], the revoke entry of revocations[0], list_entries[2]",
            "tree_size": len(small_log),
            "root": hx(mth(small_log)),
            "status": ["revoked by entry 2", "listed by entry 1", "listed by entry 3"],
        },
    },
)
# ---------------------------------------------------------------------------
# Wire 4.0 (docs/KEY-SCHEDULE.md, section 14). Written from that section:
# the bytes of the two hellos, what each end signs, the transcript and the
# key schedule 0x0401. Keys, ciphertexts and signatures are byte patterns:
# laid out and hashed, never verified.
V4_PREFIX = (3).to_bytes(8, "little") + b"4.0"
assert V4_PREFIX == bytes([3, 0, 0, 0, 0, 0, 0, 0, 0x34, 0x2E, 0x30])
SIGNING_LABEL = b"pqtg-sig-v4"
# identifier: (name, public key length, signature length)
V4_SIG = {
    0x0212: ("ML-DSA-87", 2592, 4627),
    0x0211: ("ML-DSA-65", 1952, 3309),
    0x0205: ("Falcon-512", 897, 809),
    # FIPS 205, table 2: the hash profile.
    0x0204: ("SLH-DSA-SHAKE-256s", 64, 29792),
    0x0203: ("SLH-DSA-SHAKE-128f", 32, 17088),
    0x0206: ("SLH-DSA-SHAKE-256f", 64, 49856),
}
# identifier: (name, encapsulation key length, ciphertext length)
V4_KEM = {0x0112: ("ML-KEM-1024", 1568, 1568), 0x0111: ("ML-KEM-768", 1184, 1088)}
# identifier: (name, key encapsulation, signature)
V4_SUITE = {
    0x1002: ("std-5", 0x0112, 0x0212),
    0x1001: ("std-3", 0x0111, 0x0211),
    0x1101: ("compact", 0x0111, 0x0205),
    0x1202: ("hash-5", 0x0112, 0x0204),
    0x1201: ("hash-1", 0x0111, 0x0203),
    0x1203: ("hash-5f", 0x0112, 0x0206),
}


def var16(b):
    return be16(len(b)) + b


def signed_bytes(alg, dom, message):
    d = dom.encode()
    return SIGNING_LABEL + be16(alg) + bytes([len(d)]) + d + be64(len(message)) + message


def v4_client_unsigned(c):
    out = V4_PREFIX + c["client_random"] + be64(c["timestamp"]) + c["target"]
    out += bytes([len(c["offer"])]) + b"".join(be16(i) for i in c["offer"])
    out += bytes([len(c["shares"])]) + b"".join(be16(k) + var16(ek) for k, ek in c["shares"])
    out += be16(c["client_sig_alg"]) + var16(c["client_vk"])
    out += be32(c["requested_key_size"]) + var16(c["client_sae_id"].encode())
    out += bytes([1 if c["qkd_capable"] else 0])
    return out


def v4_server_unsigned(c):
    out = V4_PREFIX + c["server_random"] + be16(c["chosen"]) + var16(c["server_vk"]) + var16(c["kem_ct"])
    out += bytes([1 if c["hybrid"] else 0])
    out += var16(c["qkd_key_id"].encode()) + var16(c["master_sae_id"].encode())
    out += be32(c["qkd_key_len"]) + be64(c["policy_serial"])
    return out


def v4_keys(transcript, kem_ss, qkd_key):
    salt = H(D["gateway/v4/salt"], [transcript])
    k = hmac.new(salt, kem_ss + qkd_key, hashlib.sha3_256).digest()
    block = lambda i: hmac.new(
        k, be32(i) + D["gateway/v4/keys"] + b"\x00" + transcript + be32(512), hashlib.sha3_256
    ).digest()
    return salt, block(1), block(2)


def v4_case(what, offer, shares, client_alg, chosen, hybrid, n):
    """One handshake. `n` varies the patterns, so no two cases share a value."""
    _, kem, sig = V4_SUITE[chosen]
    qkd_key = pat(32, 11, 40 + n) if hybrid else b""
    return what, {
        "client_random": pat(32, 1, n),
        "timestamp": 1_795_000_000 + n,
        "target": pat(32, 3, 100 + n),
        "offer": offer,
        "shares": [(k, pat(length, 7 + j, 3 + n)) for j, (k, length) in enumerate(shares)],
        "client_sig_alg": client_alg,
        "client_vk": pat(V4_SIG[client_alg][1], 13, 5 + n),
        "requested_key_size": 32,
        "client_sae_id": "sae-client-%d" % n if hybrid else "",
        "qkd_capable": hybrid,
        "hello_sig": pat(V4_SIG[client_alg][2], 17, 7 + n),
        "server_random": pat(32, 5, 200 + n),
        "chosen": chosen,
        "server_vk": pat(V4_SIG[sig][1], 19, 9 + n),
        "kem_ct": pat(V4_KEM[kem][2], 23, 11 + n),
        "hybrid": hybrid,
        "qkd_key_id": "8f4b2c1e-0000-4000-8000-00000000000%d" % n if hybrid else "",
        "master_sae_id": "sae-gateway-1",
        "qkd_key_len": len(qkd_key),
        "policy_serial": n,
        "transcript_sig": pat(V4_SIG[sig][2], 29, 13 + n),
        "kem_ss": pat(32, 31, 60 + n),
        "qkd_key": qkd_key,
    }


v4_cases = [
    v4_case("std-5, the default suite, with a QKD key", [0x1002], [(0x0112, 1568)], 0x0212, 0x1002, True, 1),
    v4_case("std-5 with no QKD key", [0x1002], [(0x0112, 1568)], 0x0212, 0x1002, False, 2),
    v4_case("std-3 with a QKD key", [0x1001], [(0x0111, 1184)], 0x0211, 0x1001, True, 3),
    v4_case("compact with a QKD key", [0x1101], [(0x0111, 1184)], 0x0205, 0x1101, True, 4),
    v4_case("compact with no QKD key", [0x1101], [(0x0111, 1184)], 0x0205, 0x1101, False, 5),
    v4_case(
        "an offer of both standard suites and one unknown, three shares, std-5 chosen",
        [0x1001, 0x10FF, 0x1002],
        [(0x0111, 1184), (0x01FF, 100), (0x0112, 1568)],
        0x0212,
        0x1002,
        True,
        6,
    ),
    # The hash profile: the signatures are 29,792 and 17,088 bytes, so these
    # two hellos are the ones over the 16 KiB of the earlier wire versions.
    v4_case("hash-5 with a QKD key", [0x1202], [(0x0112, 1568)], 0x0204, 0x1202, True, 7),
    v4_case("hash-1 with no QKD key", [0x1201], [(0x0111, 1184)], 0x0203, 0x1201, False, 8),
    # The fast form of category 5: the largest hello of this version.
    v4_case("hash-5f with no QKD key", [0x1203], [(0x0112, 1568)], 0x0206, 0x1203, False, 9),
]
v4_vectors = []
v4_seen = []
for what, c in v4_cases:
    unsigned = v4_client_unsigned(c)
    hello = unsigned + var16(c["hello_sig"])
    hello_digest = H(D["gateway/v4/client-hello"], [unsigned])
    server_unsigned = v4_server_unsigned(c)
    server_hello = server_unsigned + var16(c["transcript_sig"])
    transcript = H(D["gateway/v4/transcript"], [hello_digest, c["hello_sig"], server_unsigned])
    salt, k_c2s, k_s2c = v4_keys(transcript, c["kem_ss"], c["qkd_key"])
    # A hello of wire 4.0 is at most 64 KiB (16 KiB in the earlier versions, and here
    # too until the hash profile). Only the hash profile's hellos are over 16 KiB.
    assert len(hello) <= 64 * 1024 and len(server_hello) <= 64 * 1024
    assert (len(hello) > 16 * 1024) == (c["client_sig_alg"] in (0x0203, 0x0204, 0x0206))
    v4_seen += [hello_digest, transcript, salt, k_c2s, k_s2c]
    first_share = len(V4_PREFIX) + 32 + 8 + 32 + 1 + 2 * len(c["offer"]) + 1
    v4_vectors.append(
        {
            "what": what,
            "client_random": hx(c["client_random"]),
            "timestamp": c["timestamp"],
            "target": hx(c["target"]),
            "offer": c["offer"],
            "share_patterns": [[k, [len(ek), 7 + j, ek[0]]] for j, (k, ek) in enumerate(c["shares"])],
            "client_sig_alg": c["client_sig_alg"],
            "client_vk_pattern": [len(c["client_vk"]), 13, c["client_vk"][0]],
            "requested_key_size": c["requested_key_size"],
            "client_sae_id": c["client_sae_id"],
            "qkd_capable": c["qkd_capable"],
            "hello_sig_pattern": [len(c["hello_sig"]), 17, c["hello_sig"][0]],
            "server_random": hx(c["server_random"]),
            "chosen_suite": c["chosen"],
            "server_vk_pattern": [len(c["server_vk"]), 19, c["server_vk"][0]],
            "kem_ct_pattern": [len(c["kem_ct"]), 23, c["kem_ct"][0]],
            "hybrid": c["hybrid"],
            "qkd_key_id": c["qkd_key_id"],
            "master_sae_id": c["master_sae_id"],
            "qkd_key_len": c["qkd_key_len"],
            "policy_serial": c["policy_serial"],
            "transcript_sig_pattern": [len(c["transcript_sig"]), 29, c["transcript_sig"][0]],
            "kem_ss": hx(c["kem_ss"]),
            "qkd_key": hx(c["qkd_key"]),
            "client_hello_len": len(hello),
            "client_hello_start": hx(hello[:first_share]),
            "client_hello_sha3_256": hx(sha3(hello)),
            "hello_digest": hx(hello_digest),
            "hello_signed_bytes": hx(signed_bytes(c["client_sig_alg"], "gateway/v4/client-hello", hello_digest)),
            "server_hello_len": len(server_hello),
            "server_hello_sha3_256": hx(sha3(server_hello)),
            "transcript": hx(transcript),
            "transcript_signed_bytes": hx(
                signed_bytes(V4_SUITE[c["chosen"]][2], "gateway/v4/server-transcript", transcript)
            ),
            "salt": hx(salt),
            "k_c2s": hx(k_c2s),
            "k_s2c": hx(k_s2c),
        }
    )
assert len(set(v4_seen)) == len(v4_seen)
# The sizes of a hello with one suite, one share and a 12-byte SAE ID, which
# the Rust unit tests pin too.
assert [len(v4_client_unsigned(c)) + 2 + len(c["hello_sig"]) for _, c in v4_cases[:1]] == [8903]
# The same for the hash profile's two, with their SAE IDs as the cases give
# them (12 bytes, and none): 31,540, 18,420 - 12 and 51,604 - 12.
assert [len(v4_client_unsigned(c)) + 2 + len(c["hello_sig"]) for _, c in v4_cases[6:]] == [31540, 18408, 51592]
dump(
    "handshake-v4.json",
    {
        "_about": (
            "Generated independently (Python hashlib SHA3-256 + hmac) from docs/KEY-SCHEDULE.md, section 14. "
            "Keys, key shares, ciphertexts and signatures are byte patterns, "
            "pattern(len, a, b)[i] = (i*a + b) mod 256: not keys, not signatures, only laid out and hashed. "
            "Rust: tests/wire4_kat.rs."
        ),
        "rules": {
            "prefix": "8 bytes 03 00 00 00 00 00 00 00, then '4.0': what a gateway of today reads as the version string",
            "var16(x)": "be16(length of x) || x",
            "client_hello_unsigned": "prefix || client_random(32) || be64(timestamp) || target(32) || "
            "count(1) || be16(suite) each || count(1) || (be16(kem) || var16(key share)) each || "
            "be16(client_sig_alg) || var16(client_vk) || be32(requested_key_size) || var16(client_sae_id) || "
            "qkd_capable(1: 0x00 or 0x01)",
            "client_hello": "client_hello_unsigned || var16(hello_sig)",
            "hello_digest": "H(D[gateway/v4/client-hello], client_hello_unsigned)",
            "signed_bytes(alg, domain, m)": "'pqtg-sig-v4' || be16(alg) || length of domain (1) || domain || be64(length of m) || m",
            "hello_signed_bytes": "signed_bytes(client_sig_alg, 'gateway/v4/client-hello', hello_digest)",
            "server_hello_unsigned": "prefix || server_random(32) || be16(chosen_suite) || var16(server_vk) || "
            "var16(kem_ciphertext) || key_mode(1: 0x00 PqcOnly, 0x01 Hybrid) || var16(qkd_key_id) || "
            "var16(master_sae_id) || be32(qkd_key_len) || be64(policy_serial)",
            "server_hello": "server_hello_unsigned || var16(transcript_sig)",
            "transcript": "H(D[gateway/v4/transcript], hello_digest, hello_sig, server_hello_unsigned)",
            "transcript_signed_bytes": "signed_bytes(the suite's signature algorithm, 'gateway/v4/server-transcript', transcript)",
            "salt": "H(D[gateway/v4/salt], transcript)",
            "K": "HMAC-SHA3-256(key = salt, message = kem_ss || qkd_key), qkd_key empty in PqcOnly",
            "B(i)": "HMAC-SHA3-256(K, be32(i) || D[gateway/v4/keys] || 0x00 || transcript || be32(512))",
            "k_c2s": "B(1)",
            "k_s2c": "B(2)",
            "client_hello_start": "the hello up to the count of key shares, included",
        },
        "signature_algorithms": {"0x%04x" % k: list(v) for k, v in V4_SIG.items()},
        "kem_algorithms": {"0x%04x" % k: list(v) for k, v in V4_KEM.items()},
        "suites": {"0x%04x" % k: [v[0], "0x%04x" % v[1], "0x%04x" % v[2]] for k, v in V4_SUITE.items()},
        "handshakes": v4_vectors,
    },
)
print(
    "wrote kdf-domains.json, handshake-v3.json, relay-v7.json, relay-v8.json, relay-v9.json, "
    "gateway-session.json, audit-v1.json, "
    "keystore-v2.json, statuslog-tree-v1.json, statuslog-head-v1.json, install-record-v1.json, "
    "statuslog-entry-v1.json, handshake-v4.json; checked the "
    "frozen handshake-v2.json and relay-v5.json"
)
