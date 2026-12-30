//! Merkle tree of RFC 9162 section 2.1, with SHA3-256 as the hash.
//!
//! This file came from the status log demo of 9 November 2026 (branch
//! `feat/status-log-2026-11-09`). It is here as it was, with one change:
//! SHA3-256 is asked of the cryptographic provider (`src/provider.rs`), like
//! every hash on this line, where the demo called the hash crate itself. The
//! bytes hashed are the same, and so are the roots and the proofs
//! (`tests/vectors/statuslog-tree-v1.json`).
//!
//! ```text
//! MTH({})    = H()                                      empty tree
//! leaf       = H(0x00 || entry)
//! node       = H(0x01 || left || right)
//! MTH(D[n])  = node(MTH(D[0:k]), MTH(D[k:n]))           k = largest power of 2 below n
//! ```
//!
//! Inclusion paths (PATH, 2.1.3.1), consistency proofs (PROOF and SUBPROOF,
//! 2.1.4.1) and both verification algorithms (2.1.3.2 and 2.1.4.2) follow the
//! RFC text. Leaf and node hashes carry no domain constant, so the structure
//! stays exactly RFC 9162; only the hash differs. Roots and proofs are
//! therefore not interchangeable with SHA-256 logs: a verifier hard-wired to
//! SHA-256 cannot check them, one whose hash can be swapped for SHA3-256 (same
//! 0x00 and 0x01 prefixes) can. Vectors from an independent Python
//! implementation: `tests/vectors/statuslog-tree-v1.json`.
//!
//! The verifiers are bounded: a proof longer than [`MAX_PROOF_LEN`] fails, an
//! index at or past the size fails, an old size above the new one fails, and
//! all arithmetic is on u64 with no subtraction or shift that can overflow.
//!
//! [`MerkleLog`] keeps the root of every complete, aligned subtree as leaves
//! are appended. Every left child in an RFC 9162 tree is such a subtree, so a
//! root, an inclusion path or a consistency proof costs O(log^2 n) lookups and
//! hashes rather than O(n): a writer answering proof requests never rehashes
//! the whole log.

use super::Hash;
use crate::provider;

/// Longest proof either verifier accepts. A tree of 2^63 leaves needs at most
/// 64 elements, so this refuses nothing a real log can produce.
pub const MAX_PROOF_LEN: usize = 64;

/// SHA3-256 over the parts, one after the other, from the provider.
fn sha3(parts: &[&[u8]]) -> Hash {
    provider::current().sha3_256(parts)
}

/// `H(0x00 || entry)`.
pub fn leaf_hash(entry: &[u8]) -> Hash {
    sha3(&[&[0x00u8], entry])
}

/// `H(0x01 || left || right)`.
pub fn node_hash(left: &Hash, right: &Hash) -> Hash {
    sha3(&[&[0x01u8], left, right])
}

/// The root of the empty tree: SHA3-256 of nothing.
pub fn empty_root() -> Hash {
    sha3(&[])
}

/// Largest power of two strictly below `n`, for `n >= 2`.
fn split(n: usize) -> usize {
    debug_assert!(n >= 2);
    1usize << (usize::BITS - 1 - (n - 1).leading_zeros())
}

/// MTH over leaf hashes (RFC 9162 2.1.1).
pub fn root_of(leaves: &[Hash]) -> Hash {
    match leaves.len() {
        0 => empty_root(),
        1 => leaves[0],
        n => {
            let k = split(n);
            node_hash(&root_of(&leaves[..k]), &root_of(&leaves[k..]))
        }
    }
}

/// PATH(m, D[n]) of RFC 9162 2.1.3.1, from the leaf up. Kept as the uncached
/// reference for the tests; [`MerkleLog`] computes the same path from its
/// cache.
#[cfg(test)]
fn path(m: usize, leaves: &[Hash], out: &mut Vec<Hash>) {
    let n = leaves.len();
    if n <= 1 {
        return;
    }
    let k = split(n);
    if m < k {
        path(m, &leaves[..k], out);
        out.push(root_of(&leaves[k..]));
    } else {
        path(m - k, &leaves[k..], out);
        out.push(root_of(&leaves[..k]));
    }
}

/// SUBPROOF(m, D[n], b) of RFC 9162 2.1.4.1. Kept as the uncached reference
/// for the tests; [`MerkleLog`] computes the same proof from its cache.
#[cfg(test)]
fn subproof(m: usize, leaves: &[Hash], b: bool, out: &mut Vec<Hash>) {
    let n = leaves.len();
    if m == n {
        if !b {
            out.push(root_of(leaves));
        }
        return;
    }
    let k = split(n);
    if m <= k {
        subproof(m, &leaves[..k], b, out);
        out.push(root_of(&leaves[k..]));
    } else {
        subproof(m - k, &leaves[k..], false, out);
        out.push(root_of(&leaves[..k]));
    }
}

/// An append-only list of leaf hashes with RFC 9162 roots and proofs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MerkleLog {
    leaves: Vec<Hash>,
    /// `complete[h - 1][i]` is the root of the complete subtree of `2^h`
    /// leaves that starts at leaf `i * 2^h`, for every such subtree the log
    /// already holds in full (h >= 1; level 0 is `leaves`).
    complete: Vec<Vec<Hash>>,
}

impl MerkleLog {
    pub fn new() -> Self {
        Self::default()
    }

    /// A log over leaf hashes already computed.
    pub fn from_leaves(leaves: Vec<Hash>) -> Self {
        let mut log = Self::new();
        for leaf in leaves {
            log.push_leaf(leaf);
        }
        log
    }

    /// Append one entry (its bytes, hashed here as a leaf); returns its index.
    pub fn push(&mut self, entry: &[u8]) -> u64 {
        self.push_leaf(leaf_hash(entry))
    }

    /// Append a leaf hash, completing every subtree it closes.
    fn push_leaf(&mut self, leaf: Hash) -> u64 {
        self.leaves.push(leaf);
        let index = self.leaves.len() - 1;
        let mut i = index;
        let mut node = leaf;
        let mut level = 0usize;
        while i % 2 == 1 {
            let left = if level == 0 {
                self.leaves[i - 1]
            } else {
                self.complete[level - 1][i - 1]
            };
            node = node_hash(&left, &node);
            i /= 2;
            level += 1;
            if self.complete.len() < level {
                self.complete.push(Vec::new());
            }
            self.complete[level - 1].push(node);
        }
        index as u64
    }

    /// MTH of the `len` leaves starting at `start`, which the caller keeps
    /// inside the log.
    fn mth(&self, start: usize, len: usize) -> Hash {
        match len {
            0 => empty_root(),
            1 => self.leaves[start],
            _ if len.is_power_of_two() && start.is_multiple_of(len) => {
                self.complete[len.trailing_zeros() as usize - 1][start / len]
            }
            _ => {
                let k = split(len);
                node_hash(&self.mth(start, k), &self.mth(start + k, len - k))
            }
        }
    }

    /// PATH(m, D[start..start + n]) of RFC 9162 2.1.3.1, from the leaf up.
    fn path(&self, m: usize, start: usize, n: usize, out: &mut Vec<Hash>) {
        if n <= 1 {
            return;
        }
        let k = split(n);
        if m < k {
            self.path(m, start, k, out);
            out.push(self.mth(start + k, n - k));
        } else {
            self.path(m - k, start + k, n - k, out);
            out.push(self.mth(start, k));
        }
    }

    /// SUBPROOF(m, D[start..start + n], b) of RFC 9162 2.1.4.1.
    fn subproof(&self, m: usize, start: usize, n: usize, b: bool, out: &mut Vec<Hash>) {
        if m == n {
            if !b {
                out.push(self.mth(start, n));
            }
            return;
        }
        let k = split(n);
        if m <= k {
            self.subproof(m, start, k, b, out);
            out.push(self.mth(start + k, n - k));
        } else {
            self.subproof(m - k, start + k, n - k, false, out);
            out.push(self.mth(start, k));
        }
    }

    pub fn size(&self) -> u64 {
        self.leaves.len() as u64
    }

    pub fn leaves(&self) -> &[Hash] {
        &self.leaves
    }

    pub fn root(&self) -> Hash {
        self.mth(0, self.leaves.len())
    }

    /// The root of the first `size` leaves, if the log is that long.
    pub fn root_at(&self, size: u64) -> Option<Hash> {
        if size > self.size() {
            return None;
        }
        Some(self.mth(0, size as usize))
    }

    /// Inclusion path of leaf `index` in the tree of the first `size` leaves.
    /// Some only when `index < size <= self.size()`.
    pub fn inclusion_proof(&self, index: u64, size: u64) -> Option<Vec<Hash>> {
        if index >= size || size > self.size() {
            return None;
        }
        let mut out = Vec::new();
        self.path(index as usize, 0, size as usize, &mut out);
        Some(out)
    }

    /// Consistency proof from the tree of the first `old` leaves to the tree
    /// of the first `new`. Some only when `0 < old <= new <= self.size()`; for
    /// `old == new` the proof is empty.
    pub fn consistency_proof(&self, old: u64, new: u64) -> Option<Vec<Hash>> {
        if old == 0 || old > new || new > self.size() {
            return None;
        }
        let mut out = Vec::new();
        self.subproof(old as usize, 0, new as usize, true, &mut out);
        Some(out)
    }
}

/// RFC 9162 2.1.3.2: is `leaf` (a leaf hash) at `index` in the tree of `size`
/// leaves whose root is `root`?
pub fn verify_inclusion(leaf: &Hash, index: u64, size: u64, proof: &[Hash], root: &Hash) -> bool {
    if index >= size || proof.len() > MAX_PROOF_LEN {
        return false;
    }
    let mut fnn = index;
    let mut sn = size - 1;
    let mut r = *leaf;
    for p in proof {
        if sn == 0 {
            return false;
        }
        if fnn & 1 == 1 || fnn == sn {
            r = node_hash(p, &r);
            if fnn & 1 == 0 {
                while fnn & 1 == 0 && fnn != 0 {
                    fnn >>= 1;
                    sn >>= 1;
                }
            }
        } else {
            r = node_hash(&r, p);
        }
        fnn >>= 1;
        sn >>= 1;
    }
    sn == 0 && r == *root
}

/// RFC 9162 2.1.4.2: is the tree of `new_size` leaves with root `new_root` an
/// append-only extension of the tree of `old_size` leaves with root
/// `old_root`?
///
/// The RFC algorithm is written for `0 < old_size < new_size`. The two edge
/// cases are decided here first: equal sizes need an empty proof and equal
/// roots, and an old size of 0 needs an empty proof and the empty root (every
/// tree extends the empty one).
pub fn verify_consistency(
    old_size: u64,
    new_size: u64,
    old_root: &Hash,
    new_root: &Hash,
    proof: &[Hash],
) -> bool {
    if proof.len() > MAX_PROOF_LEN || old_size > new_size {
        return false;
    }
    if old_size == new_size {
        return proof.is_empty() && old_root == new_root;
    }
    if old_size == 0 {
        return proof.is_empty() && *old_root == empty_root();
    }
    // 1. An empty proof cannot link two different sizes.
    if proof.is_empty() {
        return false;
    }
    // 2. If old_size is an exact power of 2, the old root starts the path.
    let mut path: Vec<Hash> = Vec::with_capacity(proof.len() + 1);
    if old_size.is_power_of_two() {
        path.push(*old_root);
    }
    path.extend_from_slice(proof);
    // 3. and 4.
    let mut fnn = old_size - 1;
    let mut sn = new_size - 1;
    while fnn & 1 == 1 {
        fnn >>= 1;
        sn >>= 1;
    }
    // 5.
    let mut fr = path[0];
    let mut sr = path[0];
    // 6.
    for c in &path[1..] {
        if sn == 0 {
            return false;
        }
        if fnn & 1 == 1 || fnn == sn {
            fr = node_hash(c, &fr);
            sr = node_hash(c, &sr);
            if fnn & 1 == 0 {
                while fnn & 1 == 0 && fnn != 0 {
                    fnn >>= 1;
                    sn >>= 1;
                }
            }
        } else {
            sr = node_hash(&sr, c);
        }
        fnn >>= 1;
        sn >>= 1;
    }
    // 7.
    fr == *old_root && sr == *new_root && sn == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    /// An independent MTH over raw leaf data, written from the RFC text with
    /// its own split rule, used as the reference for every root below.
    fn reference_mth(data: &[Vec<u8>]) -> Hash {
        let n = data.len();
        if n == 0 {
            return sha3(&[]);
        }
        if n == 1 {
            return sha3(&[&[0u8], &data[0]]);
        }
        let mut k = 1;
        while k * 2 < n {
            k *= 2;
        }
        sha3(&[
            &[1u8],
            &reference_mth(&data[..k]),
            &reference_mth(&data[k..]),
        ])
    }

    fn data(n: usize) -> Vec<Vec<u8>> {
        (0..n)
            .map(|i| format!("entry number {i}").into_bytes())
            .collect()
    }

    fn log_of(data: &[Vec<u8>]) -> MerkleLog {
        let mut log = MerkleLog::new();
        for d in data {
            log.push(d);
        }
        log
    }

    fn flip(h: &Hash) -> Hash {
        let mut x = *h;
        x[0] ^= 1;
        x
    }

    #[test]
    fn empty_root_is_sha3_of_nothing_and_leaf_and_node_prefixes_differ() {
        assert_eq!(
            hex::encode_for_test(&empty_root()),
            "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
        );
        assert_eq!(MerkleLog::new().root(), empty_root());
        let l = [1u8; 32];
        let r = [2u8; 32];
        let mut both = l.to_vec();
        both.extend_from_slice(&r);
        assert_ne!(leaf_hash(&both), node_hash(&l, &r), "0x00 and 0x01 differ");
        assert_ne!(
            leaf_hash(&both),
            sha3(&[&both]),
            "a leaf is not a bare hash"
        );
        // A one-leaf tree's root is the leaf hash.
        assert_eq!(log_of(&data(1)).root(), leaf_hash(&data(1)[0]));
    }

    #[test]
    fn inclusion_proofs_verify_for_every_index_of_every_size_1_to_64() {
        let d = data(64);
        for n in 1..=64usize {
            let log = log_of(&d[..n]);
            let root = reference_mth(&d[..n]);
            assert_eq!(log.root(), root, "root of size {n}");
            for m in 0..n {
                let proof = log.inclusion_proof(m as u64, n as u64).unwrap();
                assert!(
                    verify_inclusion(&log.leaves()[m], m as u64, n as u64, &proof, &root),
                    "index {m} of size {n}"
                );
            }
        }
    }

    #[test]
    fn inclusion_proofs_for_older_sizes_verify() {
        // A log of 64 entries proves inclusion in every earlier tree too.
        let d = data(64);
        let log = log_of(&d);
        for n in 1..=64usize {
            let root = reference_mth(&d[..n]);
            assert_eq!(log.root_at(n as u64), Some(root), "root_at({n})");
            for m in 0..n {
                let proof = log.inclusion_proof(m as u64, n as u64).unwrap();
                assert!(verify_inclusion(
                    &log.leaves()[m],
                    m as u64,
                    n as u64,
                    &proof,
                    &root
                ));
            }
        }
        assert_eq!(log.root_at(65), None);
        assert_eq!(log.inclusion_proof(0, 65), None);
        assert_eq!(log.inclusion_proof(5, 5), None);
    }

    #[test]
    fn tampered_inclusion_proofs_fail() {
        let d = data(21);
        let log = log_of(&d);
        let roots: Vec<Hash> = (0..=21).map(|n| reference_mth(&d[..n])).collect();
        for n in 2..=21u64 {
            let root = roots[n as usize];
            for m in 0..n {
                let leaf = log.leaves()[m as usize];
                let proof = log.inclusion_proof(m, n).unwrap();
                for i in 0..proof.len() {
                    let mut bad = proof.clone();
                    bad[i] = flip(&bad[i]);
                    assert!(!verify_inclusion(&leaf, m, n, &bad, &root), "flip {i}");
                }
                for other in 0..n {
                    if other != m {
                        assert!(
                            !verify_inclusion(&leaf, other, n, &proof, &root),
                            "wrong index {other} for {m} in {n}"
                        );
                    }
                }
                // A wrong size is checked against that size's root, which is
                // what a verifier holds: size and root come together in a
                // signed head.
                for other in [n - 1, n + 1] {
                    if other > m && other as usize <= 21 && other != n {
                        assert!(
                            !verify_inclusion(&leaf, m, other, &proof, &roots[other as usize]),
                            "wrong size {other} for {m} in {n}"
                        );
                    }
                }
                let mut longer = proof.clone();
                longer.push(root);
                assert!(!verify_inclusion(&leaf, m, n, &longer, &root), "extra");
                if !proof.is_empty() {
                    let shorter = &proof[..proof.len() - 1];
                    assert!(!verify_inclusion(&leaf, m, n, shorter, &root), "short");
                }
                assert!(!verify_inclusion(&flip(&leaf), m, n, &proof, &root), "leaf");
                assert!(!verify_inclusion(&leaf, m, n, &proof, &flip(&root)), "root");
            }
        }
    }

    #[test]
    fn consistency_proofs_verify_for_every_pair_1_le_m_le_n_le_64() {
        let d = data(64);
        let log = log_of(&d);
        let roots: Vec<Hash> = (0..=64).map(|n| reference_mth(&d[..n])).collect();
        for n in 1..=64u64 {
            for m in 1..=n {
                let proof = log.consistency_proof(m, n).unwrap();
                assert!(
                    verify_consistency(m, n, &roots[m as usize], &roots[n as usize], &proof),
                    "{m} -> {n}"
                );
                if m == n {
                    assert!(proof.is_empty());
                }
            }
        }
    }

    #[test]
    fn tampered_consistency_proofs_fail() {
        let d = data(24);
        let log = log_of(&d);
        let roots: Vec<Hash> = (0..=24).map(|n| reference_mth(&d[..n])).collect();
        for n in 2..=24u64 {
            for m in 1..n {
                let (ro, rn) = (roots[m as usize], roots[n as usize]);
                let proof = log.consistency_proof(m, n).unwrap();
                assert!(verify_consistency(m, n, &ro, &rn, &proof));
                for i in 0..proof.len() {
                    let mut bad = proof.clone();
                    bad[i] = flip(&bad[i]);
                    assert!(
                        !verify_consistency(m, n, &ro, &rn, &bad),
                        "{m}->{n} flip {i}"
                    );
                }
                assert!(!verify_consistency(m, n, &rn, &ro, &proof), "roots swapped");
                assert!(
                    !verify_consistency(m, n, &flip(&ro), &rn, &proof),
                    "old root"
                );
                assert!(
                    !verify_consistency(m, n, &ro, &flip(&rn), &proof),
                    "new root"
                );
                assert!(!verify_consistency(m, n, &ro, &rn, &[]), "empty proof");
                // Sizes off by one, each with the root a verifier would hold
                // for that size.
                if m + 1 < n {
                    let r = roots[m as usize + 1];
                    assert!(!verify_consistency(m + 1, n, &r, &rn, &proof), "old+1");
                }
                if m > 1 {
                    let r = roots[m as usize - 1];
                    assert!(!verify_consistency(m - 1, n, &r, &rn, &proof), "old-1");
                }
                if n < 24 {
                    let r = roots[n as usize + 1];
                    assert!(!verify_consistency(m, n + 1, &ro, &r, &proof), "new+1");
                }
                if n - 1 > m {
                    let r = roots[n as usize - 1];
                    assert!(!verify_consistency(m, n - 1, &ro, &r, &proof), "new-1");
                }
                let mut longer = proof.clone();
                longer.push(rn);
                assert!(!verify_consistency(m, n, &ro, &rn, &longer), "extra");
            }
        }
    }

    #[test]
    fn the_cached_log_gives_the_same_roots_and_proofs_as_the_plain_rfc_recursion() {
        let d = data(100);
        let log = log_of(&d);
        let leaves = log.leaves().to_vec();
        assert_eq!(MerkleLog::from_leaves(leaves.clone()), log);
        for n in 0..=100usize {
            assert_eq!(
                log.root_at(n as u64),
                Some(root_of(&leaves[..n])),
                "root {n}"
            );
            for m in 0..n {
                let mut want = Vec::new();
                path(m, &leaves[..n], &mut want);
                assert_eq!(
                    log.inclusion_proof(m as u64, n as u64),
                    Some(want),
                    "path {m} in {n}"
                );
                if m > 0 {
                    let mut want = Vec::new();
                    subproof(m, &leaves[..n], true, &mut want);
                    assert_eq!(
                        log.consistency_proof(m as u64, n as u64),
                        Some(want),
                        "proof {m} to {n}"
                    );
                }
            }
        }
    }

    #[test]
    fn consistency_edge_cases() {
        let d = data(5);
        let log = log_of(&d);
        let r5 = log.root();
        let r3 = log.root_at(3).unwrap();
        // m = n: empty proof and equal roots.
        assert!(verify_consistency(5, 5, &r5, &r5, &[]));
        assert!(!verify_consistency(5, 5, &r5, &r5, &[r5]));
        assert!(!verify_consistency(5, 5, &r3, &r5, &[]));
        // m = 0: every tree extends the empty one, and only the empty one.
        assert!(verify_consistency(0, 5, &empty_root(), &r5, &[]));
        assert!(verify_consistency(0, 0, &empty_root(), &empty_root(), &[]));
        assert!(!verify_consistency(0, 5, &r3, &r5, &[]));
        assert!(!verify_consistency(0, 5, &empty_root(), &r5, &[r3]));
        // Generation refuses what the RFC does not define.
        assert_eq!(log.consistency_proof(0, 5), None);
        assert_eq!(log.consistency_proof(4, 3), None);
        assert_eq!(log.consistency_proof(3, 6), None);
        assert_eq!(log.consistency_proof(5, 5), Some(vec![]));
    }

    #[test]
    fn verifiers_never_panic_on_extreme_inputs() {
        let h = [7u8; 32];
        let long = vec![h; MAX_PROOF_LEN + 1];
        let max = vec![h; MAX_PROOF_LEN];
        for size in [0u64, 1, 2, u64::MAX - 1, u64::MAX] {
            for index in [0u64, 1, size.saturating_sub(1), size, u64::MAX] {
                for proof in [&[][..], &max[..], &long[..], &[h][..]] {
                    let _ = verify_inclusion(&h, index, size, proof, &h);
                }
            }
            for old in [0u64, 1, 2, size.saturating_sub(1), size, u64::MAX] {
                for proof in [&[][..], &max[..], &long[..], &[h][..]] {
                    let _ = verify_consistency(old, size, &h, &h, proof);
                }
            }
        }
        assert!(!verify_inclusion(&h, 0, 0, &[], &h), "index >= size");
        assert!(!verify_inclusion(&h, 5, 5, &[], &h), "index == size");
        assert!(!verify_inclusion(&h, 0, 2, &long, &h), "65 elements");
        assert!(!verify_consistency(3, 2, &h, &h, &[h]), "old > new");
        assert!(!verify_consistency(1, 2, &h, &h, &long), "65 elements");
        assert!(!verify_consistency(1, u64::MAX, &h, &h, &max));
        // Equal sizes at the top of the range are still just a root compare.
        assert!(verify_consistency(u64::MAX, u64::MAX, &h, &h, &[]));
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(24))]
        #[test]
        fn proptest_random_logs_up_to_300_entries(
            n in 1usize..=300,
            a in 0usize..300,
            b in 0usize..300,
            seed in any::<u8>(),
        ) {
            let d: Vec<Vec<u8>> = (0..n).map(|i| vec![seed, (i >> 8) as u8, i as u8]).collect();
            let log = log_of(&d);
            let root = reference_mth(&d);
            prop_assert_eq!(log.root(), root);
            let m = 1 + a % n;
            let rm = reference_mth(&d[..m]);
            let proof = log.consistency_proof(m as u64, n as u64).unwrap();
            prop_assert!(verify_consistency(m as u64, n as u64, &rm, &root, &proof));
            let i = b % n;
            let incl = log.inclusion_proof(i as u64, n as u64).unwrap();
            prop_assert!(verify_inclusion(&log.leaves()[i], i as u64, n as u64, &incl, &root));
            if !proof.is_empty() {
                let mut bad = proof.clone();
                bad[0] = flip(&bad[0]);
                prop_assert!(!verify_consistency(m as u64, n as u64, &rm, &root, &bad));
            }
        }
    }

    /// Test-only hex, so the module under test is not used to check itself.
    mod hex {
        pub fn encode_for_test(b: &[u8]) -> String {
            b.iter().map(|x| format!("{x:02x}")).collect()
        }
    }
}
