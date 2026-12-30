//! Domain-separated hashing and a keyed key schedule (backlog B2 and B3).
//!
//! # Tree of labels (B2)
//!
//! Every hash and PRF use in the v3 gateway handshake, in the gateway session
//! layer (wire `3.2` and `2.1`) and in the relay gets a 32-byte domain constant
//! derived from a *path* in one tree, in the manner of Rosenpass's
//! `hash_domain_ns!`:
//!
//! ```text
//! D(root)          = SHA3-256("PQTG-DOMAIN-TREE-v1")
//! D(parent / leaf) = SHA3-256(D(parent) ‖ len32(leaf) ‖ leaf)
//! ```
//!
//! Two different paths cannot share a constant without a SHA3-256 collision,
//! and every path in use is listed in [`ALL_DOMAINS`], which a test checks for
//! distinctness and whose constants are published as known-answer vectors.
//! The v2 gateway handshake schedule (flat `pqtg-*-v2` labels) and the identity
//! fingerprint (`pqtg-identity-fingerprint-v1`) are deliberately NOT moved:
//! the existing clients speak v2, and pins must keep their values. Only
//! the step added on top of the v2 session key in wire `2.1`, its expansion
//! into one record key per direction, uses the tree (`gateway/v2/key/*`).
//!
//! # Keyed schedule (B3)
//!
//! Secrets never go through a bare hash. [`prf`] is HMAC-SHA3-256 keyed by
//! the secret, with the domain constant and length-prefixed inputs as the
//! message. [`Chain`] is a Noise-style running chaining key: start it from a
//! domain, `mix` each secret or public context in a fixed order, `finish`
//! under an output domain. Each step is a PRF of the previous key, so the
//! order of inputs is bound, and the running key is zeroized when dropped.

use crate::provider;
use std::sync::LazyLock;
use zeroize::{Zeroize, ZeroizeOnDrop};

/// A 32-byte domain constant, see the module docs.
pub type Domain = [u8; 32];

const ROOT: &[u8] = b"PQTG-DOMAIN-TREE-v1";

/// Derive the domain constant for a path. Public so tooling (and the KAT
/// generator in another language) can reproduce every constant.
pub fn domain(path: &[&str]) -> Domain {
    let provider = provider::current();
    let mut d = provider.sha3_256(&[ROOT]);
    for leaf in path {
        d = provider.sha3_256(&[&d, &(leaf.len() as u32).to_be_bytes(), leaf.as_bytes()]);
    }
    d
}

/// Every path in use. Add here when adding a domain; the distinctness test
/// and the published vectors are driven by this list.
// The binary compiles this module privately and only the tests read the
// registry; the library exports it.
#[allow(dead_code)]
pub const ALL_DOMAINS: &[&[&str]] = &[
    &["gateway", "v3", "transcript"],
    &["gateway", "v3", "client-hello"],
    &["gateway", "v3", "chain"],
    &["gateway", "v3", "mix", "kem"],
    &["gateway", "v3", "mix", "qkd"],
    &["gateway", "v3", "mix", "transcript"],
    &["gateway", "v3", "session-key"],
    &["gateway", "v3", "key", "c2s"],
    &["gateway", "v3", "key", "s2c"],
    &["gateway", "v4", "client-hello"],
    &["gateway", "v4", "transcript"],
    &["gateway", "v4", "salt"],
    &["gateway", "v4", "keys"],
    &["gateway", "v2", "key", "c2s"],
    &["gateway", "v2", "key", "s2c"],
    &["relay", "v7", "hello"],
    &["relay", "v7", "transcript"],
    &["relay", "v4", "key", "c2s"],
    &["relay", "v4", "key", "s2c"],
    &["relay", "v5", "ratchet"],
    &["relay", "v8", "target"],
    &["relay", "v8", "key", "c2s"],
    &["relay", "v8", "key", "s2c"],
    &["relay", "v9", "target"],
    &["relay", "v9", "switch", "binding"],
    &["relay", "v9", "switch", "target"],
    &["relay", "v9", "switch", "key", "c2s"],
    &["relay", "v9", "switch", "key", "s2c"],
    &["relay", "v9", "switch", "ratchet"],
    &["audit", "v1", "genesis"],
    &["audit", "v1", "entry"],
    &["audit", "v1", "checkpoint"],
    &["audit", "v1", "tail"],
    &["identity", "v2", "fingerprint"],
    &["statuslog", "v1", "writer-head"],
    &["statuslog", "v1", "head"],
    &["install", "v1", "record"],
    &["install", "v1", "record-id"],
    &["install", "v1", "revocation"],
];

macro_rules! domains {
    ($($name:ident = [$($seg:literal),+];)+) => {
        $(pub static $name: LazyLock<Domain> = LazyLock::new(|| domain(&[$($seg),+]));)+
    };
}

domains! {
    GATEWAY_V3_TRANSCRIPT     = ["gateway", "v3", "transcript"];
    GATEWAY_V3_CLIENT_HELLO   = ["gateway", "v3", "client-hello"];
    GATEWAY_V3_CHAIN          = ["gateway", "v3", "chain"];
    GATEWAY_V3_MIX_KEM        = ["gateway", "v3", "mix", "kem"];
    GATEWAY_V3_MIX_QKD        = ["gateway", "v3", "mix", "qkd"];
    GATEWAY_V3_MIX_TRANSCRIPT = ["gateway", "v3", "mix", "transcript"];
    GATEWAY_V3_SESSION_KEY    = ["gateway", "v3", "session-key"];
    GATEWAY_V3_KEY_C2S        = ["gateway", "v3", "key", "c2s"];
    GATEWAY_V3_KEY_S2C        = ["gateway", "v3", "key", "s2c"];
    GATEWAY_V2_KEY_C2S        = ["gateway", "v2", "key", "c2s"];
    GATEWAY_V2_KEY_S2C        = ["gateway", "v2", "key", "s2c"];
    RELAY_HELLO               = ["relay", "v7", "hello"];
    RELAY_TRANSCRIPT          = ["relay", "v7", "transcript"];
    RELAY_KEY_C2S             = ["relay", "v4", "key", "c2s"];
    RELAY_KEY_S2C             = ["relay", "v4", "key", "s2c"];
    RELAY_RATCHET             = ["relay", "v5", "ratchet"];
    AUDIT_V1_GENESIS          = ["audit", "v1", "genesis"];
    AUDIT_V1_ENTRY            = ["audit", "v1", "entry"];
    AUDIT_V1_CHECKPOINT       = ["audit", "v1", "checkpoint"];
    AUDIT_V1_TAIL             = ["audit", "v1", "tail"];
}

/// Wire 4.0 (`src/wire4.rs`): the digest of the client's hello, the
/// transcript, the salt of the key schedule and the label of its one
/// derivation. Apart from the others because the binary speaks no wire 4.0
/// yet, hence the allows.
#[allow(dead_code)]
pub static GATEWAY_V4_CLIENT_HELLO: LazyLock<Domain> =
    LazyLock::new(|| domain(&["gateway", "v4", "client-hello"]));
#[allow(dead_code)]
pub static GATEWAY_V4_TRANSCRIPT: LazyLock<Domain> =
    LazyLock::new(|| domain(&["gateway", "v4", "transcript"]));
#[allow(dead_code)]
pub static GATEWAY_V4_SALT: LazyLock<Domain> = LazyLock::new(|| domain(&["gateway", "v4", "salt"]));
#[allow(dead_code)]
pub static GATEWAY_V4_KEYS: LazyLock<Domain> = LazyLock::new(|| domain(&["gateway", "v4", "keys"]));

/// A tunnel opened under wire 4.0 (`relay::RelaySession::from_wire4`): the
/// target its hello is addressed to, a hash of the gateway's install
/// identifier, so that a hello signed for a tunnel serves no key delivery
/// and the reverse; and the labels under which the tunnel's two first
/// record keys are drawn from the handshake's two keys. The record layer
/// itself, ratchet included, keeps its labels: its rules did not change.
#[allow(dead_code)]
pub static RELAY_V8_TARGET: LazyLock<Domain> = LazyLock::new(|| domain(&["relay", "v8", "target"]));
#[allow(dead_code)]
pub static RELAY_V8_KEY_C2S: LazyLock<Domain> =
    LazyLock::new(|| domain(&["relay", "v8", "key", "c2s"]));
#[allow(dead_code)]
pub static RELAY_V8_KEY_S2C: LazyLock<Domain> =
    LazyLock::new(|| domain(&["relay", "v8", "key", "s2c"]));

/// The switch of suite inside an open tunnel (`src/tunnel_switch.rs`). A
/// client that answers a gateway's ask to move addresses the hello that
/// opens its tunnel to a second target, so that the gateway knows it from
/// a field under the client's signature. Such a tunnel has a binding, drawn
/// from the opening handshake's key and transcript, and the hello of a
/// switch inside it is addressed to a hash of the install identifier and of
/// that binding: signed for one tunnel, it is refused by every other one,
/// by the opening of a tunnel and by key delivery.
pub static RELAY_V9_TARGET: LazyLock<Domain> = LazyLock::new(|| domain(&["relay", "v9", "target"]));
pub static RELAY_V9_SWITCH_BINDING: LazyLock<Domain> =
    LazyLock::new(|| domain(&["relay", "v9", "switch", "binding"]));
pub static RELAY_V9_SWITCH_TARGET: LazyLock<Domain> =
    LazyLock::new(|| domain(&["relay", "v9", "switch", "target"]));

/// The switch of suite inside an open tunnel, second step: what each
/// direction of the tunnel takes from the handshake run inside it, drawn
/// from that handshake's key of the direction and its transcript, and the
/// step of the record layer's ratchet that absorbs it. The step has a
/// domain of its own, so that a step that took the secret of a switch is
/// never the step that took none (`relay/v5/ratchet`).
pub static RELAY_V9_SWITCH_KEY_C2S: LazyLock<Domain> =
    LazyLock::new(|| domain(&["relay", "v9", "switch", "key", "c2s"]));
pub static RELAY_V9_SWITCH_KEY_S2C: LazyLock<Domain> =
    LazyLock::new(|| domain(&["relay", "v9", "switch", "key", "s2c"]));
pub static RELAY_V9_SWITCH_RATCHET: LazyLock<Domain> =
    LazyLock::new(|| domain(&["relay", "v9", "switch", "ratchet"]));

/// The fingerprint of a stored key, version 2 (`src/keystore.rs`). Apart
/// from the others because the binary has no key store yet, hence the allow.
#[allow(dead_code)]
pub static IDENTITY_V2_FINGERPRINT: LazyLock<Domain> =
    LazyLock::new(|| domain(&["identity", "v2", "fingerprint"]));

/// The status log's signed heads (`src/statuslog/head.rs`): what the log's
/// writer signs, and what a witness signs. Apart from the others because the
/// binary has no status log yet, hence the allows.
#[allow(dead_code)]
pub static STATUSLOG_V1_WRITER_HEAD: LazyLock<Domain> =
    LazyLock::new(|| domain(&["statuslog", "v1", "writer-head"]));
#[allow(dead_code)]
pub static STATUSLOG_V1_HEAD: LazyLock<Domain> =
    LazyLock::new(|| domain(&["statuslog", "v1", "head"]));

/// The record of an install (`src/install_record.rs`): what the organization
/// signs, and the identifier of a record. Apart from the others for the same
/// reason: the binary has no such module yet.
#[allow(dead_code)]
pub static INSTALL_V1_RECORD: LazyLock<Domain> =
    LazyLock::new(|| domain(&["install", "v1", "record"]));
#[allow(dead_code)]
pub static INSTALL_V1_RECORD_ID: LazyLock<Domain> =
    LazyLock::new(|| domain(&["install", "v1", "record-id"]));

/// What the organization signs to take a record back
/// (`install_record::revoke`).
#[allow(dead_code)]
pub static INSTALL_V1_REVOCATION: LazyLock<Domain> =
    LazyLock::new(|| domain(&["install", "v1", "revocation"]));

/// Domain-separated hash of public data: `SHA3-256(D ‖ len32(p1) ‖ p1 ‖ …)`.
/// Every part is length-prefixed, fixed-size ones included, so the layout is
/// uniform and unambiguous.
pub fn hash(d: &Domain, parts: &[&[u8]]) -> [u8; 32] {
    let lengths = lengths_of(parts);
    provider::current().sha3_256(&framed(d, parts, &lengths))
}

/// Keyed derivation: `HMAC-SHA3-256(key, D ‖ len32(p1) ‖ p1 ‖ …)`.
pub fn prf(key: &[u8; 32], d: &Domain, parts: &[&[u8]]) -> [u8; 32] {
    let lengths = lengths_of(parts);
    provider::current().hmac_sha3_256(key, &framed(d, parts, &lengths))
}

/// The length field of each part: its length as a big-endian `u32`.
fn lengths_of(parts: &[&[u8]]) -> Vec<[u8; 4]> {
    parts
        .iter()
        .map(|p| (p.len() as u32).to_be_bytes())
        .collect()
}

/// The message [`hash`] and [`prf`] are computed over, as the list of pieces
/// the provider takes: the domain, then each part behind its length field.
/// No part is copied, so a secret among them stays where it is.
fn framed<'a>(d: &'a Domain, parts: &[&'a [u8]], lengths: &'a [[u8; 4]]) -> Vec<&'a [u8]> {
    let mut message: Vec<&[u8]> = Vec::with_capacity(1 + 2 * parts.len());
    message.push(d);
    for (length, part) in lengths.iter().zip(parts) {
        message.push(length);
        message.push(part);
    }
    message
}

/// A running chaining key. Consumed by each step so a chain cannot be forked
/// or reused by accident; zeroized on drop.
#[derive(ZeroizeOnDrop)]
pub struct Chain([u8; 32]);

impl Chain {
    /// `ck0 = SHA3-256(D)`: the chain's starting point is the domain itself.
    pub fn start(d: &Domain) -> Self {
        Self(hash(d, &[]))
    }

    /// `ck' = PRF(ck, D_step ‖ len32(input) ‖ input)`. Order matters: mixing
    /// the same inputs in another order yields another key.
    pub fn mix(self, d: &Domain, input: &[u8]) -> Self {
        let next = prf(&self.0, d, &[input]);
        drop(self);
        Self(next)
    }

    /// `out = PRF(ck, D_out)`. Consumes the chain.
    pub fn finish(self, d: &Domain) -> [u8; 32] {
        let mut out = prf(&self.0, d, &[]);
        drop(self);
        let result = out;
        out.zeroize();
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn every_listed_domain_is_distinct_and_stable() {
        let set: HashSet<Domain> = ALL_DOMAINS.iter().map(|p| domain(p)).collect();
        assert_eq!(set.len(), ALL_DOMAINS.len(), "two paths share a constant");
        // The statics agree with the registry.
        assert_eq!(
            *GATEWAY_V3_TRANSCRIPT,
            domain(&["gateway", "v3", "transcript"])
        );
        assert_eq!(*RELAY_RATCHET, domain(&["relay", "v5", "ratchet"]));
        // Since relay-7 the relay hello and transcript are under v7 labels;
        // the relay-4 ones are out of the registry.
        assert_eq!(*RELAY_HELLO, domain(&["relay", "v7", "hello"]));
        assert_eq!(*RELAY_TRANSCRIPT, domain(&["relay", "v7", "transcript"]));
        for old in [["relay", "v4", "hello"], ["relay", "v4", "transcript"]] {
            assert!(!set.contains(&domain(&old)), "{old:?} is still registered");
        }
        // Deterministic.
        assert_eq!(domain(&["a", "b"]), domain(&["a", "b"]));
    }

    #[test]
    fn the_tree_is_a_tree_not_a_concatenation() {
        // Boundaries between path segments are bound by the length prefix, so
        // "ab" and "a","b" and "a/b" are three different leaves.
        assert_ne!(domain(&["ab"]), domain(&["a", "b"]));
        assert_ne!(domain(&["a/b"]), domain(&["a", "b"]));
        assert_ne!(domain(&["a", "b"]), domain(&["b", "a"]));
        assert_ne!(domain(&[]), domain(&[""]));
    }

    #[test]
    fn hash_and_prf_bind_domain_key_and_part_boundaries() {
        let d1 = domain(&["x"]);
        let d2 = domain(&["y"]);
        assert_ne!(hash(&d1, &[b"m"]), hash(&d2, &[b"m"]));
        assert_ne!(hash(&d1, &[b"ab", b""]), hash(&d1, &[b"a", b"b"]));
        let k1 = [1u8; 32];
        let k2 = [2u8; 32];
        assert_ne!(prf(&k1, &d1, &[b"m"]), prf(&k2, &d1, &[b"m"]));
        assert_ne!(prf(&k1, &d1, &[b"m"]), prf(&k1, &d2, &[b"m"]));
        assert_ne!(prf(&k1, &d1, &[b"ab", b""]), prf(&k1, &d1, &[b"a", b"b"]));
        assert_ne!(
            prf(&k1, &d1, &[b"m"]),
            hash(&d1, &[b"m"]),
            "keyed and unkeyed never coincide"
        );
    }

    #[test]
    fn a_chain_binds_the_order_and_the_count_of_its_inputs() {
        let d = domain(&["t"]);
        let s1 = [3u8; 32];
        let s2 = [4u8; 32];
        let ab = Chain::start(&d).mix(&d, &s1).mix(&d, &s2).finish(&d);
        let ba = Chain::start(&d).mix(&d, &s2).mix(&d, &s1).finish(&d);
        let a = Chain::start(&d).mix(&d, &s1).finish(&d);
        assert_ne!(ab, ba);
        assert_ne!(ab, a);
        assert_eq!(
            ab,
            Chain::start(&d).mix(&d, &s1).mix(&d, &s2).finish(&d),
            "deterministic"
        );
    }
}
