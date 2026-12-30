//! Known answers for the record of an install (`src/install_record.rs`):
//! the message the organization signs, the record's identifier, and the
//! form a record is written in, against
//! `tests/vectors/install-record-v1.json`.
//!
//! The vectors come from `tests/vectors/gen_kdf_vectors.py`, a second
//! implementation written from `docs/KEY-SCHEDULE.md` (section 11) with
//! Python's own SHA3-256. The organization's key, the fingerprints and the
//! signature in the file are byte patterns: they are hashed and written,
//! and the last test checks that the signature verifies nothing. Each
//! written record carries the organization's pattern key, as a record
//! carries its organization's key.

use pq_qkd_proxy::install_record::{
    RecordError, SignedRecord, ORGANIZATION_ALGORITHM, ORGANIZATION_SIGNATURE_LEN, RECORD_KIND,
};
use pq_qkd_proxy::keystore::{self, KeyAlg, Role};
use serde_json::Value;

const VECTORS: &str = include_str!("vectors/install-record-v1.json");

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// `pattern(len, a, b)[i] = (i*a + b) mod 256`, as the generator writes it.
fn pattern(len: usize, a: usize, b: usize) -> Vec<u8> {
    (0..len).map(|i| ((i * a + b) % 256) as u8).collect()
}

fn vectors() -> Value {
    serde_json::from_str(VECTORS).unwrap()
}

fn organization_public(v: &Value) -> Vec<u8> {
    let p: Vec<usize> = v["organization_public_pattern"]
        .as_array()
        .unwrap()
        .iter()
        .map(|n| n.as_u64().unwrap() as usize)
        .collect();
    pattern(p[0], p[1], p[2])
}

fn records(v: &Value) -> Vec<(String, SignedRecord, Value)> {
    v["records"]
        .as_array()
        .unwrap()
        .iter()
        .map(|case| {
            let what = case["what"].as_str().unwrap().to_owned();
            let text = serde_json::to_string(&case["written"]).unwrap();
            let read = SignedRecord::from_json(&text).unwrap_or_else(|e| panic!("{what}: {e}"));
            (what, read, case.clone())
        })
        .collect()
}

#[test]
fn the_message_the_identifier_and_the_written_form_are_the_published_ones() {
    let v = vectors();
    assert_eq!(v["signature_len"], ORGANIZATION_SIGNATURE_LEN);
    assert_eq!(ORGANIZATION_ALGORITHM, KeyAlg::SlhDsaShake256s);

    // The organization is named by the key store's fingerprint of its key.
    let public = organization_public(&v);
    let organization = keystore::fingerprint(ORGANIZATION_ALGORITHM, &public).unwrap();
    assert_eq!(
        keystore::format_fingerprint(ORGANIZATION_ALGORITHM, &organization),
        v["organization"].as_str().unwrap()
    );

    let all = records(&v);
    assert_eq!(all.len(), 3);
    for (what, read, case) in &all {
        assert_eq!(case["written"]["kind"], RECORD_KIND, "{what}");
        assert_eq!(read.record.organization, organization, "{what}");
        assert_eq!(
            hex(&read.record.message()),
            case["message"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(
            hex(&read.record.id()),
            case["id"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(read.signature.len(), ORGANIZATION_SIGNATURE_LEN, "{what}");
        // It carries the key it names, in lowercase hex.
        assert_eq!(read.organization_public, public, "{what}");
        assert_eq!(
            case["written"]["organization_key"]["public"],
            hex(&public).as_str(),
            "{what}"
        );
        // Written back, it is the published form, value for value.
        let again: Value = serde_json::from_str(&read.to_json()).unwrap();
        assert_eq!(&again, &case["written"], "{what}");
    }

    // The cases the file says it covers.
    let (first, second, largest) = (&all[0].1.record, &all[1].1.record, &all[2].1.record);
    assert_eq!((first.serial, first.parent), (1, None));
    assert_eq!(second.parent, Some(first.id()));
    assert_eq!(second.follows(first), Ok(()));
    assert!(largest.follows(second).is_err());
    assert_eq!(second.keys.len(), 6);
    let roles: Vec<Role> = second.keys.iter().map(|k| k.role).collect();
    assert_eq!(
        roles,
        [
            Role::GatewayHandshake,
            Role::RelayHandshake,
            Role::Audit,
            Role::Legacy,
            Role::Legacy,
            Role::StatusLogWitness
        ]
    );
    assert!(second.sae_ids.is_empty() && second.key_manager.is_none());
    assert_eq!(
        (largest.serial, largest.issued_at, largest.not_after),
        (u64::MAX, u64::MAX, u64::MAX)
    );
    assert_eq!(largest.name.len(), 64);
}

#[test]
fn the_pattern_in_the_file_is_not_a_signature() {
    let v = vectors();
    let public = organization_public(&v);
    for (what, read, _) in records(&v) {
        // The record names this key, carries it, and is written as a
        // record is: what fails is the signature, with the key or with its
        // fingerprint alone.
        assert_eq!(read.verify(&public), Err(RecordError::Signature), "{what}");
        assert_eq!(
            read.verify_pinned(&read.record.organization),
            Err(RecordError::Signature),
            "{what}"
        );
        assert_eq!(
            read.verify_pinned(&[0x11; 32]),
            Err(RecordError::WrongOrganization),
            "{what}"
        );
        // And with any other key it is not even that organization's.
        let other = pattern(public.len(), 7, 3);
        assert_eq!(
            read.verify(&other),
            Err(RecordError::WrongOrganization),
            "{what}"
        );
    }
}
