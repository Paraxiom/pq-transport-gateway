//! Known answers for wire 4.0 (`src/wire4.rs`), against
//! `tests/vectors/handshake-v4.json`.
//!
//! The vectors come from `tests/vectors/gen_kdf_vectors.py`, a second
//! implementation written from `docs/KEY-SCHEDULE.md` (section 14) with
//! Python's own SHA3-256 and HMAC. The keys, key shares, ciphertexts and
//! signatures in the file are byte patterns: they are laid out and hashed,
//! and the last test checks that a pattern is accepted as no signature.

use pq_qkd_proxy::provider;
use pq_qkd_proxy::proxy::KeyMode;
use pq_qkd_proxy::suite::{
    self, KemAlg, SigAlg, Suite, DOMAIN_CLIENT_HELLO, DOMAIN_SERVER_TRANSCRIPT,
};
use pq_qkd_proxy::wire4::{self, ClientHelloV4, KemShare, ServerHelloV4, PREFIX};
use serde_json::Value;

const VECTORS: &str = include_str!("vectors/handshake-v4.json");

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap();
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

fn array32(v: &Value) -> [u8; 32] {
    let mut a = [0u8; 32];
    a.copy_from_slice(&unhex(v));
    a
}

/// `pattern(len, a, b)[i] = (i*a + b) mod 256`, as the generator writes it.
fn pattern(v: &Value) -> Vec<u8> {
    let p: Vec<usize> = v
        .as_array()
        .unwrap()
        .iter()
        .map(|n| n.as_u64().unwrap() as usize)
        .collect();
    (0..p[0]).map(|i| ((i * p[1] + p[2]) % 256) as u8).collect()
}

fn id(v: &Value) -> u16 {
    v.as_u64().unwrap() as u16
}

fn sha3(bytes: &[u8]) -> String {
    hex(&provider::current().sha3_256(&[bytes]))
}

/// The two hellos of one case, built from its fields and its patterns.
fn hellos(case: &Value) -> (ClientHelloV4, ServerHelloV4) {
    let hybrid = case["hybrid"].as_bool().unwrap();
    let client = ClientHelloV4 {
        client_random: array32(&case["client_random"]),
        timestamp: case["timestamp"].as_u64().unwrap(),
        target: array32(&case["target"]),
        offered_suites: case["offer"].as_array().unwrap().iter().map(id).collect(),
        kem_shares: case["share_patterns"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| KemShare {
                kem_id: id(&s[0]),
                ek: pattern(&s[1]),
            })
            .collect(),
        client_sig_alg: SigAlg::from_id(id(&case["client_sig_alg"])).unwrap(),
        client_vk: pattern(&case["client_vk_pattern"]),
        requested_key_size: case["requested_key_size"].as_u64().unwrap() as u32,
        client_sae_id: case["client_sae_id"].as_str().unwrap().to_owned(),
        qkd_capable: case["qkd_capable"].as_bool().unwrap(),
        hello_sig: pattern(&case["hello_sig_pattern"]),
    };
    let server = ServerHelloV4 {
        server_random: array32(&case["server_random"]),
        chosen_suite: Suite::from_id(id(&case["chosen_suite"])).unwrap(),
        server_vk: pattern(&case["server_vk_pattern"]),
        kem_ciphertext: pattern(&case["kem_ct_pattern"]),
        key_mode: if hybrid {
            KeyMode::Hybrid
        } else {
            KeyMode::PqcOnly
        },
        qkd_key_id: case["qkd_key_id"].as_str().unwrap().to_owned(),
        master_sae_id: case["master_sae_id"].as_str().unwrap().to_owned(),
        qkd_key_len: case["qkd_key_len"].as_u64().unwrap() as u32,
        policy_serial: case["policy_serial"].as_u64().unwrap(),
        transcript_sig: pattern(&case["transcript_sig_pattern"]),
    };
    (client, server)
}

fn cases() -> Vec<Value> {
    let v: Value = serde_json::from_str(VECTORS).unwrap();
    let cases = v["handshakes"].as_array().unwrap().clone();
    assert_eq!(cases.len(), 9);
    cases
}

#[test]
fn the_registry_in_the_file_is_the_one_of_the_code() {
    let v: Value = serde_json::from_str(VECTORS).unwrap();
    let key = |n: u16| format!("0x{n:04x}");
    for alg in SigAlg::ALL {
        let row = &v["signature_algorithms"][key(alg.id())];
        assert_eq!(row[0], alg.name());
        assert_eq!(row[1], alg.vk_len());
        assert_eq!(row[2], alg.sig_len());
    }
    assert_eq!(
        v["signature_algorithms"].as_object().unwrap().len(),
        SigAlg::ALL.len()
    );
    for kem in KemAlg::ALL {
        let row = &v["kem_algorithms"][key(kem.id())];
        assert_eq!(row[0], kem.name());
        assert_eq!(row[1], kem.ek_len());
        assert_eq!(row[2], kem.ct_len());
    }
    assert_eq!(
        v["kem_algorithms"].as_object().unwrap().len(),
        KemAlg::ALL.len()
    );
    for s in Suite::ALL {
        let row = &v["suites"][key(s.id())];
        assert_eq!(row[0], s.name());
        assert_eq!(row[1], key(s.kem().id()));
        assert_eq!(row[2], key(s.sig().id()));
    }
    assert_eq!(v["suites"].as_object().unwrap().len(), Suite::ALL.len());
}

#[test]
fn the_client_hello_has_the_bytes_of_the_file() {
    for case in cases() {
        let what = case["what"].as_str().unwrap();
        let (client, _) = hellos(&case);
        let wire = client.encode().unwrap();
        assert_eq!(wire.len() as u64, case["client_hello_len"], "{what}");
        assert_eq!(wire.len(), client.encoded_len(), "{what}");
        let start = unhex(&case["client_hello_start"]);
        assert_eq!(&wire[..PREFIX.len()], &PREFIX, "{what}");
        assert_eq!(hex(&wire[..start.len()]), hex(&start), "{what}");
        assert_eq!(sha3(&wire), case["client_hello_sha3_256"], "{what}");
        // Read back field by field.
        assert_eq!(ClientHelloV4::decode(&wire).unwrap(), client, "{what}");
        assert_eq!(
            hex(&client.digest().unwrap()),
            case["hello_digest"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(
            hex(&suite::signed_bytes(
                client.client_sig_alg,
                DOMAIN_CLIENT_HELLO,
                &client.digest().unwrap()
            )
            .unwrap()),
            case["hello_signed_bytes"].as_str().unwrap(),
            "{what}"
        );
    }
}

#[test]
fn the_server_hello_and_the_transcript_are_those_of_the_file() {
    for case in cases() {
        let what = case["what"].as_str().unwrap();
        let (client, server) = hellos(&case);
        let wire = server.encode().unwrap();
        assert_eq!(wire.len() as u64, case["server_hello_len"], "{what}");
        assert_eq!(wire.len(), server.encoded_len(), "{what}");
        assert_eq!(sha3(&wire), case["server_hello_sha3_256"], "{what}");
        assert_eq!(ServerHelloV4::decode(&wire).unwrap(), server, "{what}");
        let transcript = server.transcript(&client).unwrap();
        assert_eq!(
            hex(&transcript),
            case["transcript"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(
            hex(&suite::signed_bytes(
                server.chosen_suite.sig(),
                DOMAIN_SERVER_TRANSCRIPT,
                &transcript
            )
            .unwrap()),
            case["transcript_signed_bytes"].as_str().unwrap(),
            "{what}"
        );
    }
}

#[test]
fn the_keys_are_those_of_the_file() {
    let mut hybrid = 0;
    for case in cases() {
        let what = case["what"].as_str().unwrap();
        let (client, server) = hellos(&case);
        let transcript = server.transcript(&client).unwrap();
        assert_eq!(
            hex(&wire4::salt(&transcript)),
            case["salt"].as_str().unwrap(),
            "{what}"
        );
        let kem_ss = array32(&case["kem_ss"]);
        let qkd_key = unhex(&case["qkd_key"]);
        let qkd = (!qkd_key.is_empty()).then_some(qkd_key.as_slice());
        hybrid += qkd.is_some() as usize;
        let keys = server.derive_keys(&transcript, &kem_ss, qkd).unwrap();
        assert_eq!(hex(&keys.c2s), case["k_c2s"].as_str().unwrap(), "{what}");
        assert_eq!(hex(&keys.s2c), case["k_s2c"].as_str().unwrap(), "{what}");
        let direct = wire4::key_schedule(&transcript, &kem_ss, &qkd_key);
        assert_eq!(direct.c2s, keys.c2s, "{what}");
        assert_eq!(direct.s2c, keys.s2c, "{what}");
    }
    assert_eq!(hybrid, 5, "the file has cases with and without a QKD key");
}

#[test]
fn a_pattern_is_accepted_as_no_signature() {
    for case in cases() {
        let (client, server) = hellos(&case);
        assert!(client.verify_sig().is_err());
        assert!(server.verify_sig(&client).is_err());
    }
}
