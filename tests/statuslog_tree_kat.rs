//! Known answers for the status log's tree (`src/statuslog/merkle.rs`):
//! leaf hashes, the root of every size, every inclusion path and every
//! consistency proof of a seven-leaf log, against
//! `tests/vectors/statuslog-tree-v1.json`.
//!
//! The vectors come from `tests/vectors/gen_kdf_vectors.py`, a second
//! implementation written from RFC 9162 section 2.1 with Python's own
//! SHA3-256. The Rust code keeps the root of every complete subtree as leaves
//! arrive; the Python code is the plain recursion of the RFC. They share
//! nothing but the text of the RFC.

use pq_qkd_proxy::statuslog::merkle::{
    empty_root, leaf_hash, verify_consistency, verify_inclusion, MerkleLog,
};
use serde_json::Value;

const VECTORS: &str = include_str!("vectors/statuslog-tree-v1.json");

fn unhex(text: &str) -> Vec<u8> {
    assert!(text.len().is_multiple_of(2), "{text}");
    (0..text.len() / 2)
        .map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn hash(text: &str) -> [u8; 32] {
    unhex(text).try_into().expect("32 bytes")
}

fn strings(value: &Value) -> Vec<String> {
    value
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s.as_str().unwrap().to_owned())
        .collect()
}

#[test]
fn the_tree_gives_the_published_leaf_hashes_roots_and_proofs() {
    let v: Value = serde_json::from_str(VECTORS).unwrap();
    let leaves: Vec<Vec<u8>> = strings(&v["leaves"]).iter().map(|s| unhex(s)).collect();
    let leaf_hashes = strings(&v["leaf_hashes"]);
    let roots = strings(&v["roots"]);
    assert_eq!((leaves.len(), roots.len()), (7, 8));
    // The leaves are of the lengths the file says it covers, the empty one
    // included.
    let lengths: Vec<usize> = leaves.iter().map(Vec::len).collect();
    assert_eq!(lengths, [0, 1, 31, 32, 33, 64, 127]);

    let mut log = MerkleLog::new();
    assert_eq!(hex(&empty_root()), roots[0]);
    assert_eq!(hex(&log.root()), roots[0]);
    for (i, leaf) in leaves.iter().enumerate() {
        assert_eq!(hex(&leaf_hash(leaf)), leaf_hashes[i], "leaf {i}");
        assert_eq!(log.push(leaf), i as u64, "the index of leaf {i}");
        assert_eq!(
            hex(&log.root()),
            roots[i + 1],
            "root after {} leaves",
            i + 1
        );
    }
    // The root of every earlier size is still answered.
    for (n, want) in roots.iter().enumerate() {
        assert_eq!(
            hex(&log.root_at(n as u64).unwrap()),
            *want,
            "root of size {n}"
        );
    }
    assert!(log.root_at(8).is_none());

    // Every inclusion path: the same hashes, and the path verifies under the
    // root of its size and under no other published root.
    let inclusion = v["inclusion"].as_array().unwrap();
    assert_eq!(inclusion.len(), 28);
    for case in inclusion {
        let (index, size) = (
            case["index"].as_u64().unwrap(),
            case["size"].as_u64().unwrap(),
        );
        let want = strings(&case["path"]);
        let path = log.inclusion_proof(index, size).unwrap();
        let got: Vec<String> = path.iter().map(|h| hex(h)).collect();
        assert_eq!(got, want, "path of leaf {index} in size {size}");
        let leaf = hash(&leaf_hashes[index as usize]);
        for (n, root) in roots.iter().enumerate() {
            assert_eq!(
                verify_inclusion(&leaf, index, size, &path, &hash(root)),
                n as u64 == size,
                "leaf {index} in size {size}, under the root of size {n}"
            );
        }
    }

    // Every consistency proof: the same hashes, and it verifies between its
    // two roots and not with the two exchanged.
    let consistency = v["consistency"].as_array().unwrap();
    assert_eq!(consistency.len(), 28);
    for case in consistency {
        let (old, new) = (case["old"].as_u64().unwrap(), case["new"].as_u64().unwrap());
        let want = strings(&case["proof"]);
        let proof = log.consistency_proof(old, new).unwrap();
        let got: Vec<String> = proof.iter().map(|h| hex(h)).collect();
        assert_eq!(got, want, "proof from {old} to {new}");
        let (old_root, new_root) = (hash(&roots[old as usize]), hash(&roots[new as usize]));
        assert!(
            verify_consistency(old, new, &old_root, &new_root, &proof),
            "from {old} to {new}"
        );
        if old != new {
            assert!(
                !verify_consistency(old, new, &new_root, &old_root, &proof),
                "from {old} to {new}, with the two roots exchanged"
            );
        }
    }
}
