//! Known answers for the status log's signed heads (`src/statuslog/head.rs`):
//! the message the writer signs, the message a witness signs, the fingerprint
//! a witness is named by, and the form a cosigned head is written in,
//! against `tests/vectors/statuslog-head-v1.json`.
//!
//! The vectors come from `tests/vectors/gen_kdf_vectors.py`, a second
//! implementation written from `docs/KEY-SCHEDULE.md` (section 10) with
//! Python's own SHA3-256. The signatures and the key in the file are byte
//! patterns of the right lengths: they are hashed and written, and the last
//! test checks that they verify nothing.

use pq_qkd_proxy::keystore::{self, KeyAlg};
use pq_qkd_proxy::statuslog::head::{
    CosignedHead, HeadError, TreeHead, WitnessPolicy, WitnessPublicKey, WriterPublicKey,
    HEAD_ALGORITHM, HEAD_SIGNATURE_LEN,
};
use serde_json::Value;

const VECTORS: &str = include_str!("vectors/statuslog-head-v1.json");

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// `pattern(len, a, b)[i] = (i*a + b) mod 256`, as the generator writes it.
fn pattern(len: usize, a: usize, b: usize) -> Vec<u8> {
    (0..len).map(|i| ((i * a + b) % 256) as u8).collect()
}

fn numbers(value: &Value) -> Vec<usize> {
    value
        .as_array()
        .unwrap()
        .iter()
        .map(|n| n.as_u64().unwrap() as usize)
        .collect()
}

fn vectors() -> Value {
    serde_json::from_str(VECTORS).unwrap()
}

fn witness_public(v: &Value) -> Vec<u8> {
    let p = numbers(&v["witness_public_pattern"]);
    pattern(p[0], p[1], p[2])
}

#[test]
fn the_two_messages_and_the_written_form_are_the_published_ones() {
    let v = vectors();
    assert_eq!(v["signature_len"], HEAD_SIGNATURE_LEN);
    assert_eq!(HEAD_ALGORITHM, KeyAlg::MlDsa87);

    // A witness is named by the key store's fingerprint of its key.
    let public = witness_public(&v);
    assert_eq!(public.len(), HEAD_ALGORITHM.public_len());
    let witness = keystore::fingerprint(HEAD_ALGORITHM, &public).unwrap();
    assert_eq!(hex(&witness), v["witness"].as_str().unwrap());
    assert_eq!(
        WitnessPublicKey::new("w", public).unwrap().fingerprint,
        witness
    );

    let heads = v["heads"].as_array().unwrap();
    assert_eq!(heads.len(), 4);
    let mut sizes = Vec::new();
    for case in heads {
        let what = case["what"].as_str().unwrap();
        let head: TreeHead = serde_json::from_value(case["head"].clone()).unwrap();
        sizes.push(head.tree_size);
        assert_eq!(
            hex(&head.writer_message()),
            case["writer_message"].as_str().unwrap(),
            "{what}"
        );
        let p = numbers(&case["writer_signature_pattern"]);
        let writer_signature = pattern(HEAD_SIGNATURE_LEN, p[0], p[1]);
        assert_eq!(
            hex(&head.cosign_message(&writer_signature)),
            case["cosign_message"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(
            hex(&head.cosign_message(&[])),
            case["cosign_message_with_an_empty_writer_signature"]
                .as_str()
                .unwrap(),
            "{what}"
        );

        // The written form: read it, find the same head and the same
        // message in it, and write it back as it was published.
        let cosigned: CosignedHead = serde_json::from_value(case["cosigned"].clone()).unwrap();
        assert_eq!(cosigned.head, head, "{what}");
        assert_eq!(cosigned.writer_signature, writer_signature, "{what}");
        assert_eq!(
            hex(&cosigned.cosign_message()),
            case["cosign_message"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(cosigned.cosignatures.len(), 1);
        assert_eq!(cosigned.cosignatures[0].witness, witness, "{what}");
        assert_eq!(cosigned.cosignatures[0].signature.len(), HEAD_SIGNATURE_LEN);
        assert_eq!(
            serde_json::to_value(&cosigned).unwrap(),
            case["cosigned"],
            "{what}"
        );
        assert_eq!(
            serde_json::to_value(cosigned.signed()).unwrap()["head"],
            case["head"],
            "{what}"
        );
    }
    // The cases the file says it covers: an empty log, and the largest
    // numbers a head can hold.
    assert_eq!(sizes, [0, 3, 7, u64::MAX]);
}

#[test]
fn the_patterns_of_the_file_are_not_signatures() {
    let v = vectors();
    let witness = WitnessPublicKey::new("w", witness_public(&v)).unwrap();
    // Any other bytes of a key's length stand in for the writer's key.
    let writer = WriterPublicKey::new(pattern(HEAD_ALGORITHM.public_len(), 3, 9)).unwrap();
    let policy = WitnessPolicy::new(writer.clone(), vec![witness], 1).unwrap();
    for case in v["heads"].as_array().unwrap() {
        let cosigned: CosignedHead = serde_json::from_value(case["cosigned"].clone()).unwrap();
        assert!(!writer.verify(&cosigned.head, &cosigned.writer_signature));
        assert_eq!(policy.valid_signers(&cosigned), Vec::<usize>::new());
        assert_eq!(policy.check(&cosigned), Err(HeadError::WriterSignature));
    }
}
