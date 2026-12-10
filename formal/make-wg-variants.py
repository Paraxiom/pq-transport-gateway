#!/usr/bin/env python3
"""Writes the variants of the three base models of the "pqwg" family (pqwg-*.vp). Each variant is its base with a few lines
changed, named in a comment at its top, so that a variant can never drift from its base.
  python3 -I formal/make-wg-variants.py
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def variant(base, name, title, edits=(), before_queries=""):
    s = open(os.path.join(HERE, base + ".vp")).read()
    head, body = s.split("attacker[active]", 1)
    for old, new in edits:
        assert body.count(old) == 1, (base, name, body.count(old), old)
        body = body.replace(old, new)
    if before_queries:
        assert body.count("queries[") == 1
        body = body.replace("queries[", before_queries.strip("\n") + "\n\nqueries[")
    first = s.splitlines()[0]
    top = (f"// VARIANT of {base}.vp, written by make-wg-variants.py: do not edit by hand.\n"
           f"// {title}\n"
           f"// Base model: {first.lstrip('/ ').strip()}\n\n")
    open(os.path.join(HERE, f"{base}-{name}.vp"), "w").write(top + "attacker[active]" + body)


DH_LATER = """
phase[1]

principal A[
    leaks s_a
    leaks e_a
]

principal B[
    leaks s_b
    leaks e_b
]
"""
DH_NOW = [("    pk_a = PUBKEY(s_a)\n", "    pk_a = PUBKEY(s_a)\n    leaks s_a\n"),
          ("    pk_b = PUBKEY(s_b)\n", "    pk_b = PUBKEY(s_b)\n    leaks s_b\n"),
          ("    generates e_a, ts, m\n", "    generates e_a, ts, m\n    leaks e_a\n"),
          ("    generates e_b, nothing\n", "    generates e_b, nothing\n    leaks e_b\n")]
PSK_PUBLIC = [("    knows public c0, n0\n    knows private psk\n    knows private s_a", "    knows public c0, n0, psk\n    knows private s_a"),
              ("    knows public c0, n0\n    knows private psk\n    knows private s_b", "    knows public c0, n0, psk\n    knows private s_b")]

W = "pqwg-wireguard-psk"
variant(W, "dh-later", "Every Curve25519 private key (static and ephemeral, both ends) leaks AFTER the run (phase 1): "
        "the attacker who records the tunnel today and breaks Curve25519 later. The preshared key stays secret.",
        before_queries=DH_LATER)
variant(W, "dh-now", "The four Curve25519 private keys are the attacker's DURING the run. The preshared key stays secret.", edits=DH_NOW)
variant(W, "nopsk-dh-later", "CONTROL, expected to fall: no preshared key (the value is public, as the all-zero string WireGuard "
        "uses when none is set) and every Curve25519 private key leaks after the run. This is WireGuard alone against the attacker who records.",
        edits=PSK_PUBLIC, before_queries=DH_LATER)
variant(W, "psk-known", "The preshared key is public and Curve25519 holds: WireGuard alone, today.", edits=PSK_PUBLIC)
# The same question as psk-known, asked the other way: Verifpal 1.4.10 has missed an attack when a value
# was "knows public" and found it when the value was private and leaked (issue 30 upstream, filed from
# this folder's models on 12 September 2026, upstream/VERIFPAL-ISSUE-2-*.md). A "holds" must not rest on the public form alone.
variant(W, "psk-leaked-now", "The preshared key is held privately and leaks at once, Curve25519 holds: WireGuard alone, today, "
        "asked without \"knows public\" (see the note in make-wg-variants.py).",
        edits=[("    knows public c0, n0\n    knows private psk\n    knows private s_a\n    pk_a = PUBKEY(s_a)\n",
                "    knows public c0, n0\n    knows private psk\n    leaks psk\n    knows private s_a\n    pk_a = PUBKEY(s_a)\n")])
variant(W, "nopsk-leaked-dh-later", "CONTROL, expected to fall: the preshared key leaks at once (private, then leaked) and every "
        "Curve25519 private key leaks after the run.",
        edits=[("    knows public c0, n0\n    knows private psk\n    knows private s_a\n    pk_a = PUBKEY(s_a)\n",
                "    knows public c0, n0\n    knows private psk\n    leaks psk\n    knows private s_a\n    pk_a = PUBKEY(s_a)\n")],
        before_queries=DH_LATER)
variant(W, "psk-later", "The preshared key leaks AFTER the run (a firewall's stored key read later) and Curve25519 holds.",
        before_queries="\nphase[1]\n\nprincipal A[\n    leaks psk\n]\n")
variant(W, "psk-later-dh-later", "CONTROL, expected to fall: the preshared key AND every Curve25519 private key leak after the run.",
        before_queries=DH_LATER.rstrip("\n") + "\n\nprincipal A[\n    leaks psk\n]\n")

H = "pqwg-handoff"
IDS_LATER = "\nphase[1]\n\nprincipal B[\n    leaks server_sk\n]\n\nprincipal A[\n    leaks client_sk\n]\n"
variant(H, "ids-later", "Both gateways' long-term signature keys leak AFTER the run (phase 1). Does the key that travelled stay secret?",
        before_queries=IDS_LATER)
variant(H, "kem-broken", "CONTROL, expected to fall: the relay's ML-KEM secret is the attacker's during the run.",
        edits=[("    kem_ek = PUBKEY(kem_sk)\n", "    kem_ek = PUBKEY(kem_sk)\n    leaks kem_sk\n")])
variant(H, "nopin", "CONTROL, expected to fall: neither gateway holds the other's key beforehand (no --pin at A, no --client at B). "
        "The whole result rests on those two settings.",
        edits=[("B -> A: [server_pk]\nA -> B: [client_pk]\n", "B -> A: server_pk\nA -> B: client_pk\n")])
variant(H, "tag-public", "The tag that the helper writes in its log (a hash of the key) is the attacker's.",
        edits=[("    tag_b = HASH(lbl_tag, psk_b)\n", "    tag_b = HASH(lbl_tag, psk_b)\n    leaks tag_b\n")])

J = "pqwg-joined"
KEM_NOW = [("    kem_ek = PUBKEY(kem_sk)\n", "    kem_ek = PUBKEY(kem_sk)\n    leaks kem_sk\n")]
variant(J, "harvest", "THE QUESTION: every Curve25519 private key and both gateways' long-term signature keys leak AFTER the run (phase 1).",
        before_queries=DH_LATER.rstrip("\n") + "\n\nprincipal B[\n    leaks server_sk\n]\n\nprincipal A[\n    leaks client_sk\n]\n")
variant(J, "dh-now", "The four Curve25519 private keys are the attacker's DURING the run; the relay is untouched.", edits=DH_NOW)
variant(J, "kem-broken", "The relay's ML-KEM secret is the attacker's during the run; Curve25519 holds. Is the tunnel as good as WireGuard alone?",
        edits=KEM_NOW)
variant(J, "kem-broken-dh-later", "CONTROL, expected to fall: the relay's ML-KEM secret during the run AND every Curve25519 private key after it.",
        edits=KEM_NOW, before_queries=DH_LATER)
print("variants written:", len([f for f in os.listdir(HERE) if f.startswith("pqwg-") and f.endswith(".vp")]) - 3)
