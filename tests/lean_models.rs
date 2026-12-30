//! Three Lean models against the code they describe.
//!
//! A Lean theorem is about a model. These tests tie the models to the code
//! by running both: a transcription of the Lean definitions on one side,
//! the real functions on the other, on random inputs.
//!
//! - `lean/PQTGProofs/Suites.lean`: the choice rule and the signed bytes,
//!   against `src/suite.rs`;
//! - `lean/PQTGProofs/Transcript.lean`: the two layouts of hash inputs,
//!   against `kdf::hash` and `crypto::transcript_hash`;
//! - `lean/PQTGProofs/Symbolic.lean`: the key schedule as nested keyed
//!   hashes, against `crypto::derive_v3_session_key` and
//!   `crypto::derive_direction_keys`.
//!
//! The hello replay guard has its own file, `tests/replay_model.rs`, and
//! the record layer `tests/session_model.rs`. PROPTEST_CASES overrides the
//! number of cases.

use hmac::{Hmac, Mac};
use pq_qkd_proxy::crypto::{
    derive_direction_keys, derive_v3_session_key, transcript_hash, HandshakeVersion,
};
use pq_qkd_proxy::kdf;
use pq_qkd_proxy::suite::{
    check_chosen, choose_suite, signed_bytes, KemAlg, PeerPolicy, Profile, SigAlg, Suite,
    MAX_OFFER, SIGNING_LABEL,
};
use proptest::prelude::*;
use sha3::{Digest, Sha3_256};

fn cases(default: u32) -> ProptestConfig {
    let cases = std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default);
    ProptestConfig {
        cases,
        failure_persistence: None,
        ..ProptestConfig::default()
    }
}

// ── Suites.lean ─────────────────────────────────────────────────────────────

/// `foreign`: the offer contains a known suite of a profile other than `p`.
fn foreign(p: Profile, offer: &[u16]) -> bool {
    Suite::ALL
        .iter()
        .any(|s| s.profile() != p && offer.contains(&s.id()))
}

/// `choose`: refuse an offer that reaches into another profile; otherwise
/// the first suite of the policy that is offered and available.
fn choose(
    p: Profile,
    allowed: &[Suite],
    avail: impl Fn(Suite) -> bool,
    offer: &[u16],
) -> Option<Suite> {
    if foreign(p, offer) {
        None
    } else {
        allowed
            .iter()
            .copied()
            .find(|s| offer.contains(&s.id()) && avail(*s))
    }
}

/// What `check_offer` asks of the shape of an offer, which the Lean model
/// leaves out: 1 to `MAX_OFFER` identifiers, none zero, none repeated.
fn well_shaped(offer: &[u16]) -> bool {
    !offer.is_empty()
        && offer.len() <= MAX_OFFER
        && !offer.contains(&0)
        && offer
            .iter()
            .enumerate()
            .all(|(i, id)| !offer[..i].contains(id))
}

/// `signedBytes`, with each one-symbol field of the model written in the
/// bytes the code uses: the algorithm identifier on 2 bytes, the length of
/// the domain on 1, the length of the message on 8.
fn signed_bytes_model(label: &[u8], alg_id: u16, dom: &[u8], m: &[u8]) -> Vec<u8> {
    let mut out = label.to_vec();
    out.extend_from_slice(&alg_id.to_be_bytes());
    out.push(dom.len() as u8);
    out.extend_from_slice(dom);
    out.extend_from_slice(&(m.len() as u64).to_be_bytes());
    out.extend_from_slice(m);
    out
}

/// A suite identifier as an attacker might put it in an offer: a known one,
/// zero, or anything else.
fn offered_id() -> impl Strategy<Value = u16> {
    prop_oneof![
        4 => prop::sample::select(Suite::ALL.to_vec()).prop_map(|s| s.id()),
        1 => Just(0u16),
        2 => any::<u16>(),
        // Identifiers this build does not know as suites: one the design
        // leaves free, and three that name algorithms, not suites.
        1 => prop::sample::select(vec![0x1102u16, 0x0211, 0x0212, 0x0205]),
    ]
}

/// An offer as an attacker might write it. Two in five are anything at all:
/// zeros, repeats, any identifier. Two in five are well shaped, of known
/// suites and unknown identifiers in some order. One in five holds the two
/// standard suites, in either order, with or without an unknown identifier:
/// the offers on which the server's order of preference decides. Without the
/// last two kinds a random search reaches those offers too rarely to notice
/// a choice rule that follows the peer's order (seen on 2026-11-15, with a
/// rule changed on purpose).
fn any_offer() -> impl Strategy<Value = Vec<u16>> {
    prop_oneof![
        2 => prop::collection::vec(offered_id(), 0..=10),
        2 => prop::sample::subsequence(
            vec![0x1002u16, 0x1001, 0x1101, 0x1202, 0x1201, 0x1203, 0x1fff, 0x2abc],
            1..=8,
        )
            .prop_shuffle(),
        1 => prop::sample::subsequence(vec![0x1fffu16], 0..=1)
            .prop_map(|unknown| [vec![0x1002u16, 0x1001], unknown].concat())
            .prop_shuffle(),
    ]
}

/// Whether a key share or a server key is there: more often than not, so
/// that the cases where everything is available are reached often.
fn available() -> impl Strategy<Value = bool> {
    prop::bool::weighted(0.85)
}

/// A policy the code accepts: one profile, its suites in some order.
fn policy() -> impl Strategy<Value = (Profile, Vec<Suite>)> {
    prop::sample::select(vec![Profile::Standard, Profile::Compact, Profile::Hash]).prop_flat_map(
        |p| {
            let of_profile: Vec<Suite> = Suite::ALL
                .iter()
                .copied()
                .filter(|s| s.profile() == p)
                .collect();
            let n = of_profile.len();
            (Just(p), Just(of_profile).prop_shuffle(), 1..=n).prop_map(|(p, mut suites, keep)| {
                suites.truncate(keep);
                (p, suites)
            })
        },
    )
}

proptest! {
    #![proptest_config(cases(2048))]

    /// `choose_suite` against `choose`. Whatever the code chooses, the model
    /// chooses too, so the Lean theorems about `choose` hold for the code's
    /// choice. On a well-shaped offer the two agree exactly; the code also
    /// refuses badly shaped offers, which the model does not look at.
    #[test]
    fn the_choice_rule_matches_the_model(
        (profile, suites) in policy(),
        offer in any_offer(),
        share_768 in available(),
        share_1024 in available(),
        key_mldsa87 in available(),
        key_mldsa65 in available(),
        key_falcon in available(),
        key_slh256s in available(),
        key_slh128f in available(),
        key_slh256f in available(),
    ) {
        let has_share = |k: KemAlg| match k {
            KemAlg::MlKem768 => share_768,
            KemAlg::MlKem1024 => share_1024,
        };
        let has_key = |a: SigAlg| match a {
            SigAlg::MlDsa87 => key_mldsa87,
            SigAlg::MlDsa65 => key_mldsa65,
            SigAlg::Falcon512 => key_falcon,
            SigAlg::SlhDsaShake256s => key_slh256s,
            SigAlg::SlhDsaShake128f => key_slh128f,
            SigAlg::SlhDsaShake256f => key_slh256f,
        };
        let avail = |s: Suite| has_share(s.kem()) && has_key(s.sig());

        let policy = PeerPolicy::new(profile, &suites).unwrap();
        let real = choose_suite(&policy, &offer, has_share, has_key).ok();
        let model = choose(profile, &suites, avail, &offer);

        if let Some(s) = real {
            prop_assert_eq!(model, Some(s), "the code chose what the model does not");
        }
        if well_shaped(&offer) {
            prop_assert_eq!(real, model, "offer {:04x?}", &offer);
        } else {
            prop_assert_eq!(real, None, "a badly shaped offer was accepted: {:04x?}", &offer);
        }

        // The conclusions of the Lean theorems, on the code's own answer.
        if let Some(s) = real {
            prop_assert!(suites.contains(&s), "choose_mem_allowed");
            prop_assert!(offer.contains(&s.id()), "choose_offered");
            prop_assert!(avail(s), "choose_available");
            prop_assert_eq!(s.profile(), profile, "choose_profile, no_downgrade");
            // honest_choice_passes_client_check
            prop_assert_eq!(check_chosen(&offer, s.id()).ok(), Some(s));
        }
        // foreign_offer_refused
        if foreign(profile, &offer) {
            prop_assert_eq!(real, None);
        }
        // choose_only_listed, no_downgrade_to_std3: a suite the policy does
        // not list is never the answer, the lighter standard suite included.
        for t in Suite::ALL {
            if !suites.contains(&t) {
                prop_assert_ne!(real, Some(t), "choose_only_listed");
            }
        }
        if suites == [Suite::Std5] {
            prop_assert_ne!(real, Some(Suite::Std3), "no_downgrade_to_std3");
        }
        if suites == [Suite::Hash5] {
            prop_assert_ne!(real, Some(Suite::Hash1), "no_downgrade_to_hash1");
        }
        // no_suite_of_another_profile
        for t in Suite::ALL {
            if t.profile() != profile {
                prop_assert_ne!(real, Some(t), "no_suite_of_another_profile");
            }
        }
        // prefers_first: the first suite of the policy is the answer
        // whenever it is offered and available and the offer reaches into
        // no other profile (and is well shaped, which the model leaves out).
        let first = suites[0];
        if well_shaped(&offer)
            && !foreign(profile, &offer)
            && offer.contains(&first.id())
            && avail(first)
        {
            prop_assert_eq!(real, Some(first), "prefers_first");
        }
    }

    /// The client's check accepts only an identifier it offered
    /// (`clientAccepts`).
    #[test]
    fn the_clients_check_matches_the_model(
        offer in prop::collection::vec(offered_id(), 0..=10),
        chosen in offered_id(),
    ) {
        let real = check_chosen(&offer, chosen).ok();
        if real.is_some() {
            prop_assert!(offer.contains(&chosen));
        }
        if offer.contains(&chosen) {
            prop_assert_eq!(real, Suite::from_id(chosen));
        }
    }

    /// `signed_bytes` is the layout of `signedBytes`, and its conclusion
    /// holds on the code: different (algorithm, domain, message) triples
    /// never give the same bytes.
    #[test]
    fn the_signed_bytes_match_the_model(
        a in prop::sample::select(SigAlg::ALL.to_vec()),
        b in prop::sample::select(SigAlg::ALL.to_vec()),
        dom_a in "[a-z/0-9-]{1,24}",
        dom_b in "[a-z/0-9-]{1,24}",
        m_a in prop::collection::vec(any::<u8>(), 0..64),
        m_b in prop::collection::vec(any::<u8>(), 0..64),
    ) {
        let bytes_a = signed_bytes(a, &dom_a, &m_a).unwrap();
        let bytes_b = signed_bytes(b, &dom_b, &m_b).unwrap();
        prop_assert_eq!(
            &bytes_a,
            &signed_bytes_model(SIGNING_LABEL, a.id(), dom_a.as_bytes(), &m_a)
        );
        // signedBytes_injective
        let same_triple = a == b && dom_a == dom_b && m_a == m_b;
        prop_assert_eq!(bytes_a == bytes_b, same_triple);
    }
}

/// A byte moved between the domain and the message changes the signed
/// bytes: the example the Lean file gives for why the domain carries its
/// length.
#[test]
fn a_byte_moved_between_domain_and_message_changes_the_signed_bytes() {
    let one = signed_bytes(SigAlg::MlDsa65, "ab", b"c").unwrap();
    let other = signed_bytes(SigAlg::MlDsa65, "a", b"bc").unwrap();
    assert_ne!(one, other);
}

// ── Transcript.lean ─────────────────────────────────────────────────────────

/// `encode`: each field written as its length (4 bytes in the code), then
/// its bytes.
fn encode(fields: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    for f in fields {
        out.extend_from_slice(&(f.len() as u32).to_be_bytes());
        out.extend_from_slice(f);
    }
    out
}

/// `domainEncode`: a domain constant, then every part with its length.
fn domain_encode(dom: &[u8], parts: &[&[u8]]) -> Vec<u8> {
    let mut out = dom.to_vec();
    out.extend_from_slice(&encode(parts));
    out
}

/// `transcript`: a label, the two randoms without a length, then the
/// fields with theirs.
fn transcript_layout(label: &[u8], cr: &[u8], sr: &[u8], fields: &[&[u8]]) -> Vec<u8> {
    let mut out = label.to_vec();
    out.extend_from_slice(cr);
    out.extend_from_slice(sr);
    out.extend_from_slice(&encode(fields));
    out
}

fn sha3(bytes: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&Sha3_256::digest(bytes));
    out
}

proptest! {
    #![proptest_config(cases(512))]

    /// `kdf::hash` hashes exactly the bytes of `domainEncode`.
    #[test]
    fn kdf_hash_hashes_the_domain_encoding(
        path in prop::sample::select(kdf::ALL_DOMAINS.to_vec()),
        parts in prop::collection::vec(prop::collection::vec(any::<u8>(), 0..40), 0..6),
    ) {
        let d = kdf::domain(path);
        let parts: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        prop_assert_eq!(kdf::hash(&d, &parts), sha3(&domain_encode(&d, &parts)));
    }

    /// The wire 2.1 transcript hashes exactly the bytes of `transcript`.
    #[test]
    fn the_v2_transcript_hashes_the_transcript_layout(
        cr in any::<[u8; 32]>(),
        sr in any::<[u8; 32]>(),
        ek in prop::collection::vec(any::<u8>(), 0..64),
        vk in prop::collection::vec(any::<u8>(), 0..64),
        ct in prop::collection::vec(any::<u8>(), 0..64),
    ) {
        let layout = transcript_layout(b"pqtg-transcript-v2", &cr, &sr, &[&ek, &vk, &ct]);
        prop_assert_eq!(transcript_hash(&cr, &sr, &ek, &vk, &ct), sha3(&layout));
    }

    /// The conclusion of `domainEncode_injective` and of
    /// `different_domains_give_different_inputs`, on the real domain
    /// constants: the encoded bytes are equal only for the same domain and
    /// the same parts.
    #[test]
    fn the_domain_encoding_is_unambiguous_on_the_real_constants(
        path_a in prop::sample::select(kdf::ALL_DOMAINS.to_vec()),
        path_b in prop::sample::select(kdf::ALL_DOMAINS.to_vec()),
        parts_a in prop::collection::vec(prop::collection::vec(any::<u8>(), 0..6), 0..4),
        parts_b in prop::collection::vec(prop::collection::vec(any::<u8>(), 0..6), 0..4),
    ) {
        let (da, db) = (kdf::domain(path_a), kdf::domain(path_b));
        let pa: Vec<&[u8]> = parts_a.iter().map(Vec::as_slice).collect();
        let pb: Vec<&[u8]> = parts_b.iter().map(Vec::as_slice).collect();
        let same_input = path_a == path_b && parts_a == parts_b;
        prop_assert_eq!(domain_encode(&da, &pa) == domain_encode(&db, &pb), same_input);
    }
}

/// The hypothesis the Lean theorems on domains need and cannot check: the
/// domain constants in use all have the same length and are all different.
#[test]
fn the_domain_constants_in_use_are_different() {
    let all: Vec<kdf::Domain> = kdf::ALL_DOMAINS.iter().map(|p| kdf::domain(p)).collect();
    for (i, a) in all.iter().enumerate() {
        for b in &all[..i] {
            assert_ne!(a, b);
        }
    }
}

// ── Symbolic.lean ───────────────────────────────────────────────────────────

/// `mac key message`: HMAC-SHA3-256.
fn mac(key: &[u8], message: &[u8]) -> [u8; 32] {
    let mut m = Hmac::<Sha3_256>::new_from_slice(key).unwrap();
    m.update(message);
    let mut out = [0u8; 32];
    out.copy_from_slice(&m.finalize().into_bytes());
    out
}

/// The message of one chain step: the step's domain constant, then the
/// input with its length (`pair (atom D.step) input` in the Lean file).
fn step(domain: &kdf::Domain, input: &[u8]) -> Vec<u8> {
    domain_encode(domain, &[input])
}

proptest! {
    #![proptest_config(cases(256))]

    /// The session keys the code derives are the nested keyed hashes of
    /// `sessionKeyHybrid` and `sessionKeyPqc`, and the record keys are
    /// `keyC2S` and `keyS2C`.
    #[test]
    fn the_key_schedule_has_the_shape_of_the_symbolic_model(
        kem_ss in any::<[u8; 32]>(),
        qkd in prop::collection::vec(any::<u8>(), 1..64),
        transcript in any::<[u8; 32]>(),
    ) {
        let ck0 = sha3(&kdf::domain(&["gateway", "v3", "chain"]));
        let ck1 = mac(&ck0, &step(&kdf::domain(&["gateway", "v3", "mix", "kem"]), &kem_ss));
        let ck2 = mac(&ck1, &step(&kdf::domain(&["gateway", "v3", "mix", "qkd"]), &qkd));
        let mix_tr = kdf::domain(&["gateway", "v3", "mix", "transcript"]);
        let d_sess = kdf::domain(&["gateway", "v3", "session-key"]);

        // sessionKeyHybrid D ss qkd tr
        let hybrid = mac(&mac(&ck2, &step(&mix_tr, &transcript)), &d_sess);
        prop_assert_eq!(derive_v3_session_key(&kem_ss, Some(&qkd), &transcript), hybrid);

        // sessionKeyPqc D ss tr
        let pqc = mac(&mac(&ck1, &step(&mix_tr, &transcript)), &d_sess);
        prop_assert_eq!(derive_v3_session_key(&kem_ss, None, &transcript), pqc);

        // pqc_and_hybrid_session_keys_differ
        prop_assert_ne!(hybrid, pqc);

        // keyC2S D sk, keyS2C D sk
        let keys = derive_direction_keys(&hybrid, HandshakeVersion::V3);
        prop_assert_eq!(keys.c2s, mac(&hybrid, &kdf::domain(&["gateway", "v3", "key", "c2s"])));
        prop_assert_eq!(keys.s2c, mac(&hybrid, &kdf::domain(&["gateway", "v3", "key", "s2c"])));
        // record_keys_differ, a_record_key_is_not_its_session_key
        prop_assert_ne!(keys.c2s, keys.s2c);
        prop_assert_ne!(keys.c2s, hybrid);
        prop_assert_ne!(keys.s2c, hybrid);
    }
}
