//! Known answers for what a status log lists (`src/statuslog/entry.rs`) and
//! for the statement that takes a record back (`src/install_record.rs`),
//! against `tests/vectors/statuslog-entry-v1.json`.
//!
//! The vectors come from `tests/vectors/gen_kdf_vectors.py`, a second
//! implementation written from `docs/KEY-SCHEDULE.md` (section 13) with
//! Python's own SHA3-256. The organization's key and the signatures in the
//! file are byte patterns: they are hashed and laid out, and the last test
//! checks that a pattern takes no record back.

use pq_qkd_proxy::install_record::{
    Revocation, RevocationError, SignedRecord, SignedRevocation, ORGANIZATION_ALGORITHM,
    ORGANIZATION_SIGNATURE_LEN,
};
use pq_qkd_proxy::keystore;
use pq_qkd_proxy::statuslog::entry::{Entry, Listing, RecordStatus, Refusal, LIST_ENTRY_BYTES};
use pq_qkd_proxy::statuslog::merkle::{leaf_hash, MerkleLog};
use serde_json::Value;

const VECTORS: &str = include_str!("vectors/statuslog-entry-v1.json");
const RECORDS: &str = include_str!("vectors/install-record-v1.json");

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect()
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

fn vectors() -> Value {
    serde_json::from_str(VECTORS).unwrap()
}

/// The three records of `install-record-v1.json`, which the entries are
/// about.
fn records() -> Vec<SignedRecord> {
    let v: Value = serde_json::from_str(RECORDS).unwrap();
    v["records"]
        .as_array()
        .unwrap()
        .iter()
        .map(|case| {
            SignedRecord::from_json(&serde_json::to_string(&case["written"]).unwrap()).unwrap()
        })
        .collect()
}

/// The revocations of the file, each built from its fields and the
/// patterns.
fn revocations(v: &Value) -> Vec<(String, SignedRevocation, Value)> {
    let public = pattern(&v["organization_public_pattern"]);
    let organization = keystore::fingerprint(ORGANIZATION_ALGORITHM, &public).unwrap();
    v["revocations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|case| {
            let what = case["what"].as_str().unwrap().to_owned();
            let mut record_id = [0u8; 32];
            record_id.copy_from_slice(&unhex(case["record_id"].as_str().unwrap()));
            let signed = SignedRevocation {
                revocation: Revocation {
                    organization,
                    record_id,
                    revoked_at: case["revoked_at"].as_u64().unwrap(),
                    reason: case["reason"].as_str().unwrap().to_owned(),
                },
                organization_public: public.clone(),
                signature: pattern(&case["signature_pattern"]),
            };
            (what, signed, case.clone())
        })
        .collect()
}

#[test]
fn the_entries_and_the_revocation_message_are_the_published_ones() {
    let v = vectors();
    assert_eq!(v["signature_len"], ORGANIZATION_SIGNATURE_LEN);
    let public = pattern(&v["organization_public_pattern"]);
    let organization = keystore::fingerprint(ORGANIZATION_ALGORITHM, &public).unwrap();
    assert_eq!(
        keystore::format_fingerprint(ORGANIZATION_ALGORITHM, &organization),
        v["organization"].as_str().unwrap()
    );
    let records = records();

    let lists = v["list_entries"].as_array().unwrap();
    assert_eq!(lists.len(), 3);
    for (case, record) in lists.iter().zip(&records) {
        let what = case["what"].as_str().unwrap();
        let entry = Entry::list(&record.record);
        let bytes = entry.encode();
        assert_eq!(bytes.len(), LIST_ENTRY_BYTES, "{what}");
        assert_eq!(hex(&bytes), case["entry"].as_str().unwrap(), "{what}");
        assert_eq!(
            hex(&record.record.id()),
            case["record_id"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(
            hex(&leaf_hash(&bytes)),
            case["leaf_hash"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(Entry::decode(&bytes).unwrap(), entry, "{what}");
    }

    let all = revocations(&v);
    assert_eq!(all.len(), 3);
    for ((what, signed, case), record) in all.iter().zip(&records) {
        // Each is the statement about the record of the same place.
        assert!(signed.revokes(&record.record), "{what}");
        assert_eq!(
            signed.revocation,
            Revocation::of(
                &record.record,
                signed.revocation.revoked_at,
                &signed.revocation.reason
            ),
            "{what}"
        );
        assert_eq!(
            hex(&signed.revocation.message()),
            case["message"].as_str().unwrap(),
            "{what}"
        );
        let entry = Entry::Revoke(signed.clone());
        let bytes = entry.encode();
        assert_eq!(
            bytes.len() as u64,
            case["entry_len"].as_u64().unwrap(),
            "{what}"
        );
        let start = case["entry_start"].as_str().unwrap();
        assert_eq!(hex(&bytes[..start.len() / 2]), start, "{what}");
        assert_eq!(
            bytes.len(),
            start.len() / 2 + public.len() + ORGANIZATION_SIGNATURE_LEN,
            "{what}"
        );
        assert_eq!(
            hex(&pq_qkd_proxy::provider::current().sha3_256(&[&bytes])),
            case["entry_sha3_256"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(
            hex(&leaf_hash(&bytes)),
            case["leaf_hash"].as_str().unwrap(),
            "{what}"
        );
        assert_eq!(Entry::decode(&bytes).unwrap(), entry, "{what}");
    }
    // The cases the file says it covers.
    assert_eq!(all[1].1.revocation.reason, "");
    assert_eq!(all[2].1.revocation.reason.len(), 256);
    assert_eq!(all[2].1.revocation.revoked_at, u64::MAX);

    // The small log of the file: its root is the tree's root over the
    // entries' bytes.
    let log = [
        Entry::list(&records[0].record).encode(),
        Entry::list(&records[1].record).encode(),
        Entry::Revoke(all[0].1.clone()).encode(),
        Entry::list(&records[2].record).encode(),
    ];
    assert_eq!(v["log"]["tree_size"], log.len());
    let mut tree = MerkleLog::new();
    for entry in &log {
        tree.push(entry);
    }
    assert_eq!(hex(&tree.root()), v["log"]["root"].as_str().unwrap());
}

#[test]
fn a_pattern_takes_no_record_back() {
    let v = vectors();
    let records = records();
    let all = revocations(&v);
    for (what, signed, _) in &all {
        assert_eq!(signed.verify(), Err(RevocationError::Signature), "{what}");
        assert_eq!(
            signed.verify_pinned(&[0x11; 32]),
            Err(RevocationError::WrongOrganization),
            "{what}"
        );
    }
    // The file's log reads as bytes, and is not a log: its third entry is a
    // revocation nobody signed. The listings before it stand.
    let mut listing = Listing::new();
    listing
        .apply(&Entry::list(&records[0].record).encode())
        .unwrap();
    listing
        .apply(&Entry::list(&records[1].record).encode())
        .unwrap();
    assert_eq!(
        listing.apply(&Entry::Revoke(all[0].1.clone()).encode()),
        Err(Refusal::NotSigned(RevocationError::Signature))
    );
    assert_eq!(
        listing.status(&records[0].record),
        RecordStatus::Listed { index: 0 }
    );
    assert_eq!(
        listing.status(&records[1].record),
        RecordStatus::Listed { index: 1 }
    );
    assert_eq!(listing.status(&records[2].record), RecordStatus::Unknown);
    assert_eq!(listing.size(), 2);
}
