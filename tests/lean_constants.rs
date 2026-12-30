//! The constants of the Lean size checks, against the code.
//!
//! `lean/PQTGProofs/*.lean` checks arithmetic on sizes that were copied by
//! hand from the standards and from this code. A copy can be wrong: until
//! 2026-11-11 three Lean files said a Falcon-512 signature was 666 bytes,
//! while the library produces 809. This test reads the constants out of the
//! Lean files and compares each with what the code and the crypto library
//! really produce: a key generated, a ciphertext made, a signature made, a
//! frame sealed. A size that is wrong in Lean, or that changes in the
//! library, fails here.
//!
//! It also compares the suite and algorithm identifiers of
//! `lean/PQTGProofs/Suites.lean` with `src/suite.rs`.
//!
//! Not tied, because nothing in the public API gives the value: the
//! constants of `ETSI014.lean`, the label lengths, the limits on hello and
//! request sizes, and the parameters of the standards themselves (moduli,
//! dimensions, private key sizes).

use pq_qkd_proxy::crypto::{
    encapsulate_to, EphemeralKemKey, HandshakeVersion, PqKeyExchange, PqSession, Role,
    FALCON_512_VK_LEN, MIN_SESSION_FRAME_BYTES, ML_KEM_768_CT_LEN, ML_KEM_768_EK_LEN,
    ML_KEM_768_SS_LEN, SLH_DSA_SHAKE128F_VK_LEN,
};
use pq_qkd_proxy::suite::{KemAlg, SigAlg, Suite};
use std::collections::HashMap;
use std::path::PathBuf;

/// The text of `lean/PQTGProofs/<name>.lean`.
fn lean_file(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("lean/PQTGProofs")
        .join(format!("{name}.lean"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// Every `def <name> : ℕ := <number>` of a Lean file.
fn constants(name: &str) -> HashMap<String, usize> {
    let mut out = HashMap::new();
    for line in lean_file(name).lines() {
        let Some(rest) = line.strip_prefix("def ") else {
            continue;
        };
        let Some((ident, value)) = rest.split_once(" : ℕ := ") else {
            continue;
        };
        let value = value.trim();
        if let Ok(v) = value.parse::<usize>() {
            let earlier = out.insert(ident.trim().to_string(), v);
            assert!(earlier.is_none(), "{name}.lean declares {ident} twice");
        }
    }
    assert!(!out.is_empty(), "no constant found in {name}.lean");
    out
}

/// A constant of a Lean file; the test fails if the file has no such name,
/// so a renamed constant does not drop out of the comparison unseen.
fn lean(file: &str, name: &str) -> usize {
    *constants(file)
        .get(name)
        .unwrap_or_else(|| panic!("{file}.lean has no constant `{name}`"))
}

/// The number a Lean function gives for one case, written as
/// `  | .<case> => 0x....` under `def <function> : ...`.
fn lean_case(file: &str, function: &str, case: &str) -> usize {
    let text = lean_file(file);
    let start = text
        .find(&format!("def {function} "))
        .unwrap_or_else(|| panic!("{file}.lean has no `def {function}`"));
    let body = &text[start..];
    let end = body.find("\n\n").unwrap_or(body.len());
    let prefix = format!("| .{case} => ");
    let line = body[..end]
        .lines()
        .map(str::trim)
        .find_map(|l| l.strip_prefix(prefix.as_str()))
        .unwrap_or_else(|| panic!("{file}.lean, {function}: no case `.{case}`"));
    let hex = line
        .strip_prefix("0x")
        .unwrap_or_else(|| panic!("{function} .{case}: expected a 0x number, found {line}"));
    usize::from_str_radix(hex, 16).unwrap()
}

#[test]
fn ml_kem_sizes_in_lean_are_the_sizes_the_library_produces() {
    let key = EphemeralKemKey::new().unwrap();
    let (ciphertext, shared_secret) = encapsulate_to(&key.ek_bytes).unwrap();
    let ek = key.ek_bytes.len();

    assert_eq!(lean("MLKem", "pk_size"), ek);
    assert_eq!(lean("Handshake", "kem_ek_size"), ek);
    assert_eq!(ML_KEM_768_EK_LEN, ek);

    assert_eq!(lean("MLKem", "ct_size"), ciphertext.len());
    assert_eq!(lean("Handshake", "kem_ct_size"), ciphertext.len());
    assert_eq!(ML_KEM_768_CT_LEN, ciphertext.len());

    assert_eq!(lean("MLKem", "ss_size"), shared_secret.len());
    assert_eq!(lean("Handshake", "shared_secret_size"), shared_secret.len());
    assert_eq!(lean("KeyMixing", "pqc_key_size"), shared_secret.len());
    assert_eq!(ML_KEM_768_SS_LEN, shared_secret.len());

    // The registry is where these three numbers are written.
    assert_eq!(KemAlg::MlKem768.ek_len(), ek);
    assert_eq!(KemAlg::MlKem768.ct_len(), ciphertext.len());
    assert_eq!(KemAlg::MlKem768.ss_len(), shared_secret.len());
}

#[test]
fn falcon_sizes_in_lean_are_the_sizes_the_library_produces() {
    let identity = PqKeyExchange::new().unwrap();
    let vk = identity.falcon_pk_bytes().len();

    assert_eq!(lean("Falcon", "pk_size"), vk);
    assert_eq!(lean("Auth", "falcon_pk_size"), vk);
    assert_eq!(lean("Handshake", "falcon_vk_size"), vk);
    assert_eq!(FALCON_512_VK_LEN, vk);
    assert_eq!(SigAlg::Falcon512.vk_len(), vk);

    // The signature has one length whatever is signed: the constant-time
    // format. Short and long messages, several signatures of each.
    for message in [&b""[..], &[0u8; 32], &[0xA5u8; 1500]] {
        for _ in 0..8 {
            let signature = identity.sign_transcript(message).unwrap().len();
            assert_eq!(lean("Falcon", "sig_len"), signature);
            assert_eq!(lean("Session", "falcon_sig_len"), signature);
            assert_eq!(lean("Handshake", "falcon_sig_len"), signature);
            assert_eq!(SigAlg::Falcon512.sig_len(), signature);
        }
    }
    // The figure the Lean files had before, 666, is the size of the padded
    // format; it stays in Falcon.lean under its own name. The 809 bytes are
    // a header byte, a 40-byte nonce and 512 coefficients on 12 bits.
    assert!(lean("Falcon", "sig_padded") < lean("Falcon", "sig_len"));
    assert_eq!(
        lean("Falcon", "sig_header")
            + lean("Falcon", "sig_nonce")
            + lean("Falcon", "n") * lean("Falcon", "sig_ct_bits_per_coeff") / 8,
        identity.sign_transcript(b"layout").unwrap().len()
    );
}

#[test]
fn slh_dsa_sizes_in_lean_are_the_sizes_the_library_produces() {
    let identity = PqKeyExchange::new().unwrap();
    let vk = identity.slh_dsa_pk_bytes().len();

    assert_eq!(lean("Sphincs", "pk_size"), vk);
    assert_eq!(lean("Auth", "sphincs_pk_size"), vk);
    assert_eq!(lean("Handshake", "slh_dsa_vk_size"), vk);
    assert_eq!(SLH_DSA_SHAKE128F_VK_LEN, vk);

    let signature = identity.sign_hash_based(b"checkpoint").unwrap().len();
    assert_eq!(lean("Sphincs", "sig_size"), signature);

    assert_eq!(
        lean("Auth", "combined_pk_size"),
        identity.falcon_pk_bytes().len() + vk
    );
}

#[test]
fn session_sizes_in_lean_are_the_sizes_of_a_real_frame() {
    let client_id = PqKeyExchange::new().unwrap();
    let server_id = PqKeyExchange::new().unwrap();
    let session_key = [7u8; 32];
    let mut client = PqSession::new(
        &session_key,
        HandshakeVersion::V3,
        Role::Client,
        [1u8; 32],
        server_id.falcon_pk_bytes().to_vec(),
    )
    .unwrap();

    let nonce_size = lean("Session", "gcm_nonce_size");
    let tag_size = lean("Session", "gcm_tag_size");
    let prefix_size = lean("Session", "length_prefix_size");
    let sig_len = lean("Session", "falcon_sig_len");

    // A sealed record: the nonce travels beside it, the tag is its only
    // growth.
    let plaintext = [0x5Au8; 100];
    let (ciphertext, nonce) = client.encrypt(&plaintext).unwrap();
    assert_eq!(nonce_size, nonce.len());
    assert_eq!(tag_size, ciphertext.len() - plaintext.len());
    assert_eq!(
        lean("Session", "nonce_prefix_bytes") + lean("Session", "nonce_counter_bytes"),
        nonce.len()
    );

    // A signed frame: nonce, length prefix, data, signature, tag.
    let data = [0x3Cu8; 200];
    let frame = client
        .sign_and_encrypt(&data, client_id.falcon_signing_key())
        .unwrap();
    assert_eq!(
        nonce_size + prefix_size + sig_len + tag_size,
        frame.len() - data.len(),
        "Session.lean, sign_encrypt_overhead"
    );
    assert_eq!(841, frame.len() - data.len());

    // The smallest frame the code accepts has no data and no signature.
    assert_eq!(nonce_size + prefix_size + tag_size, MIN_SESSION_FRAME_BYTES);

    assert_eq!(lean("Session", "aes_key_size"), session_key.len());
}

#[test]
fn suite_identifiers_in_lean_are_those_of_the_code() {
    assert_eq!(
        lean_case("Suites", "Alg.id", "mldsa87"),
        usize::from(SigAlg::MlDsa87.id())
    );
    assert_eq!(
        lean_case("Suites", "Alg.id", "mldsa65"),
        usize::from(SigAlg::MlDsa65.id())
    );
    assert_eq!(
        lean_case("Suites", "Alg.id", "falcon512"),
        usize::from(SigAlg::Falcon512.id())
    );
    assert_eq!(
        lean_case("Suites", "Suite.id", "std5"),
        usize::from(Suite::Std5.id())
    );
    assert_eq!(
        lean_case("Suites", "Suite.id", "std3"),
        usize::from(Suite::Std3.id())
    );
    assert_eq!(
        lean_case("Suites", "Suite.id", "compact"),
        usize::from(Suite::Compact.id())
    );
    // The hash profile.
    assert_eq!(
        lean_case("Suites", "Alg.id", "slhdsa256s"),
        usize::from(SigAlg::SlhDsaShake256s.id())
    );
    assert_eq!(
        lean_case("Suites", "Alg.id", "slhdsa128f"),
        usize::from(SigAlg::SlhDsaShake128f.id())
    );
    assert_eq!(
        lean_case("Suites", "Suite.id", "hash5"),
        usize::from(Suite::Hash5.id())
    );
    assert_eq!(
        lean_case("Suites", "Suite.id", "hash1"),
        usize::from(Suite::Hash1.id())
    );
    assert_eq!(
        lean_case("Suites", "Alg.id", "slhdsa256f"),
        usize::from(SigAlg::SlhDsaShake256f.id())
    );
    assert_eq!(
        lean_case("Suites", "Suite.id", "hash5f"),
        usize::from(Suite::Hash5f.id())
    );
}

/// The reader itself: it finds what is there and refuses what is not.
#[test]
fn the_reader_reads_lean_constants() {
    let falcon = constants("Falcon");
    assert_eq!(falcon.get("q"), Some(&12289));
    assert_eq!(falcon.get("n"), Some(&512));
    assert!(std::panic::catch_unwind(|| lean("Falcon", "no_such_constant")).is_err());
    assert!(std::panic::catch_unwind(|| lean_case("Suites", "Alg.id", "no_such_case")).is_err());
}
