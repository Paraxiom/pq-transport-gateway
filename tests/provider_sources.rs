//! Checks on the source tree for the provider layer (`src/provider.rs`):
//! in `src/`, only that file names the crates that do PQTG's cryptography or
//! draw its random bytes. Everything else asks the provider of the process,
//! so that a provider put in its place is asked for all of it.
//!
//! What is read for:
//!
//! - the record cipher (`aes-gcm`), the hash and the keyed hash (`sha3`,
//!   `hmac`) and the random source (`rand`, `getrandom`): named in no other
//!   file, in its tests either;
//! - key encapsulation: from `paraxiom_pqc::kem`, any other file may take
//!   the name of an algorithm and nothing else;
//! - signature verification: the verifier of `paraxiom_pqc::sign` is named
//!   in no other file, in its tests either, and no other file takes that
//!   module whole, which would bring the verifier with it.
//!
//! Making a signature has its own rule, which is narrower (one call to a
//! signer in the whole tree, under the stop on a signing fault):
//! `tests/fault_stop_sources.rs`.
//!
//! A grep over the sources, so it reads code, not behaviour. It errs on the
//! side of refusing: only whole comment lines are left out, so a forbidden
//! name in a string or in a comment after code fails it too (reword the
//! text). It does not see a crate reached under another name, through a
//! re-export of a third crate for instance; the list below holds the one
//! such path there was.

use std::path::{Path, PathBuf};

/// The code of a source file without its whole-line comments (doc comments
/// included), so that prose about a cipher is not taken for code.
fn strip_comment_lines(text: &str) -> String {
    text.lines()
        .map(|l| {
            if l.trim_start().starts_with("//") {
                ""
            } else {
                l
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// Every `.rs` file under `src/`, folders included, through
/// [`strip_comment_lines`]. A file in a folder is named by its path below
/// `src/` (`statuslog/merkle.rs`). So a rule that names `provider.rs` or
/// `signing.rs` means the file at the top, and every other file, at any
/// depth, is held to the rules for the rest.
fn sources() -> Vec<(String, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut out = Vec::new();
    for (name, path) in rust_files_under(&dir) {
        let text = std::fs::read_to_string(&path).unwrap();
        out.push((name, strip_comment_lines(&text)));
    }
    assert!(out.len() >= 10, "src/ looks wrong: {out:?}");
    out
}

/// The `.rs` files under `dir`, at any depth, each with its path below
/// `dir`, in a fixed order.
fn rust_files_under(dir: &Path) -> Vec<(String, PathBuf)> {
    fn walk(dir: &Path, below: &str, out: &mut Vec<(String, PathBuf)>) {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect();
        entries.sort();
        for path in entries {
            let name = path.file_name().unwrap().to_str().unwrap().to_owned();
            let shown = if below.is_empty() {
                name
            } else {
                format!("{below}/{name}")
            };
            if path.is_dir() {
                walk(&path, &shown, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                out.push((shown, path));
            }
        }
    }
    let mut out = Vec::new();
    walk(dir, "", &mut out);
    out
}

/// The walk reads folders, names a nested file by its path, and leaves out
/// what is not a Rust file.
#[test]
fn the_walk_of_the_source_tree_reads_folders() {
    let dir = std::env::temp_dir().join(format!("pqtg-walk-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("inner/deeper")).unwrap();
    for file in [
        "top.rs",
        "note.md",
        "inner/a.rs",
        "inner/deeper/b.rs",
        "inner/deeper/c.txt",
    ] {
        std::fs::write(dir.join(file), "").unwrap();
    }
    let names: Vec<String> = rust_files_under(&dir).into_iter().map(|(n, _)| n).collect();
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(names, ["inner/a.rs", "inner/deeper/b.rs", "top.rs"]);
}

/// Text that reaches a cipher, a hash, a keyed hash or a random source
/// without the provider. `aead::` is there because the `aes-gcm` crate
/// re-exports a random source under it, and the gateway once took it there.
const FORBIDDEN: &[&str] = &[
    "aes_gcm",
    "Aes256Gcm",
    "aead::",
    "sha3::",
    "Sha3_",
    "hmac::",
    "Hmac<",
    "Hmac::",
    "rand::",
    "rand_core",
    "OsRng",
    "thread_rng",
    "getrandom",
    "paraxiom_pqc::kem as",
    "paraxiom_pqc::kem;",
    "paraxiom_pqc::{",
    "paraxiom_pqc::*",
];

/// What a file other than `src/provider.rs` may take from
/// `paraxiom_pqc::kem`: the name of an algorithm.
const ALLOWED_FROM_KEM: &[&str] = &["KemAlgorithm"];

/// The names `code` takes from `paraxiom_pqc::kem`, in a `use` or in a path
/// (`*` for a glob import).
fn names_used_from_kem(code: &str) -> Vec<String> {
    names_used_from(code, "paraxiom_pqc::kem::")
}

/// The names `code` takes from the module `prefix` names, in a `use` or in a
/// path (`*` for a glob import).
fn names_used_from(code: &str, prefix: &str) -> Vec<String> {
    let mut names = Vec::new();
    let mut rest = code;
    while let Some(i) = rest.find(prefix) {
        rest = &rest[i + prefix.len()..];
        if let Some(list) = rest.strip_prefix('{') {
            let end = list.find('}').expect("closed import list");
            names.extend(
                list[..end]
                    .split(',')
                    .map(|n| n.trim().to_owned())
                    .filter(|n| !n.is_empty()),
            );
        } else if rest.starts_with('*') {
            names.push("*".to_owned());
        } else {
            let end = rest
                .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            names.push(rest[..end].to_owned());
        }
    }
    names
}

/// Does `code` hold `text` at the start of a name? A longer name that only
/// ends with it does not count: `operand::` is not `rand::`.
fn names(code: &str, text: &str) -> bool {
    code.match_indices(text).any(|(i, _)| {
        !code[..i]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_alphanumeric() || c == '_')
    })
}

/// Every way the code of one file, other than `src/provider.rs`, reaches
/// cryptography or a random source without the provider.
fn violations(name: &str, code: &str) -> Vec<String> {
    let mut found = Vec::new();
    for forbidden in FORBIDDEN {
        if names(code, forbidden) {
            found.push(format!("src/{name} contains {forbidden:?}"));
        }
    }
    for taken in names_used_from_kem(code) {
        if !ALLOWED_FROM_KEM.contains(&taken.as_str()) {
            found.push(format!("src/{name} takes {taken:?} from paraxiom_pqc::kem"));
        }
    }
    found
}

#[test]
fn only_the_provider_names_a_cipher_a_hash_or_a_random_source() {
    let mut checked = 0;
    let mut found = Vec::new();
    let mut provider = None;
    for (name, code) in sources() {
        if name == "provider.rs" {
            provider = Some(code);
            continue;
        }
        found.extend(violations(&name, &code));
        checked += 1;
    }
    assert!(
        found.is_empty(),
        "cryptography and random bytes go through the provider (src/provider.rs):\n{}",
        found.join("\n")
    );
    assert!(checked >= 10, "only {checked} files checked");

    // And the scan sees what it looks for: the one file that may name them
    // does, each of them.
    let provider = provider.expect("src/provider.rs");
    for named in [
        "aes_gcm::",
        "sha3::",
        "hmac::",
        "rand::",
        "paraxiom_pqc::kem::",
    ] {
        assert!(
            provider.contains(named),
            "src/provider.rs does not name {named}: has the provider moved?"
        );
    }
    assert!(
        !violations("provider.rs", &provider).is_empty(),
        "the scan finds nothing in the one file that holds all of it"
    );
}

/// Every way the code of one file, other than `src/provider.rs`, reaches the
/// signature verifier of `paraxiom-pqc` without the provider: its path, its
/// name in an import, or the module taken whole (`self`, a glob, a second
/// name for the module), through which `sign::verify` could be written.
fn verifier_violations(name: &str, code: &str) -> Vec<String> {
    let mut found = Vec::new();
    if names(code, "sign::verify") {
        found.push(format!("src/{name} names the verifier, sign::verify"));
    }
    for taken in names_used_from(code, "paraxiom_pqc::sign::") {
        // `verify as check` is still the verifier.
        let first = taken.split_whitespace().next().unwrap_or("");
        if ["verify", "self", "*"].contains(&first) {
            found.push(format!(
                "src/{name} takes {taken:?} from paraxiom_pqc::sign"
            ));
        }
    }
    for whole in ["paraxiom_pqc::sign as", "paraxiom_pqc::sign;"] {
        if names(code, whole) {
            found.push(format!("src/{name} contains {whole:?}"));
        }
    }
    found
}

#[test]
fn only_the_provider_names_the_signature_verifier() {
    let mut checked = 0;
    let mut found = Vec::new();
    let mut provider = None;
    for (name, code) in sources() {
        if name == "provider.rs" {
            provider = Some(code);
            continue;
        }
        found.extend(verifier_violations(&name, &code));
        checked += 1;
    }
    assert!(
        found.is_empty(),
        "a signature is verified through the provider (src/provider.rs), in tests too:\n{}",
        found.join("\n")
    );
    assert!(checked >= 10, "only {checked} files checked");
    // And the scan sees what it looks for, in the one file that may hold it.
    let provider = provider.expect("src/provider.rs");
    assert!(
        !verifier_violations("provider.rs", &provider).is_empty(),
        "src/provider.rs does not name the verifier: has the provider moved?"
    );
}

/// The verifier scan catches the ways to the verifier, and lets the
/// provider's own call, the types and other things named `verify` through.
#[test]
fn the_scan_catches_a_direct_call_to_the_signature_verifier() {
    for bad in [
        "let ok = paraxiom_pqc::sign::verify(&vk, msg, &sig)?;",
        "matches!(sign::verify(vk, message, &sig), Ok(true))",
        "use paraxiom_pqc::sign::{self, SignAlgorithm, Signature, VerificationKey};",
        "use paraxiom_pqc::sign::{verify, Signature};",
        "use paraxiom_pqc::sign::{Signature, verify as check};",
        "use paraxiom_pqc::sign::verify;",
        "use paraxiom_pqc::sign::*;",
        "use paraxiom_pqc::sign as s;",
        "use paraxiom_pqc::sign;",
        "let check = paraxiom_pqc::sign::verify;",
        "let ok = sign::verify(&vk, m, &s); // a comment after the code",
    ] {
        let code = strip_comment_lines(bad);
        assert!(
            !verifier_violations("example.rs", &code).is_empty(),
            "the scan misses: {bad}"
        );
    }
    let fine = "use crate::provider::{self, KeyHandle};\n\
                use paraxiom_pqc::sign::{SignAlgorithm, Signature, SigningKey, VerificationKey};\n\
                use paraxiom_pqc::sign::SignAlgorithm;\n\
                // the verifier is paraxiom_pqc::sign::verify, reached through the provider\n\
                let ok = provider::current().verify(algorithm, &vk, msg, &sig)?;\n\
                let ok = self.writer.verify(&ch.head, &ch.writer_signature);\n\
                let ok = policy.verify_writer(&signed);\n\
                let ok = merkle::verify_inclusion(&leaf, index, size, &path, &root);\n\
                let ok = design::verify(plan);\n\
                let kp = paraxiom_pqc::sign::keypair(SignAlgorithm::Falcon512)?;";
    assert_eq!(
        verifier_violations("example.rs", &strip_comment_lines(fine)),
        Vec::<String>::new()
    );
}

/// The scan catches the ways around the provider it is there to catch, and
/// lets the name of an algorithm and the provider's own calls through.
#[test]
fn the_scan_catches_a_direct_call_to_a_crypto_crate() {
    for bad in [
        "use aes_gcm::{Aes256Gcm, KeyInit};",
        "let c = aes_gcm::Aes256Gcm::new(key.into());",
        "use aes_gcm::aead::OsRng;",
        "let c: Aes256Gcm = make();",
        "use sha3::{Digest, Sha3_256};",
        "let d = Sha3_256::digest(b\"x\");",
        "let d = sha3::Sha3_512::digest(b\"x\");",
        "use hmac::{Hmac, Mac};",
        "type H = Hmac<S>;",
        "use rand::RngCore;",
        "rand::rngs::OsRng.fill_bytes(&mut id);",
        "OsRng.try_fill_bytes(&mut id)?;",
        "let n: u8 = rand::thread_rng().gen();",
        "getrandom::getrandom(&mut id)?;",
        "use paraxiom_pqc::kem::{self, KemAlgorithm};",
        "use paraxiom_pqc::kem::*;",
        "use paraxiom_pqc::kem as k;",
        "use paraxiom_pqc::kem;",
        "use paraxiom_pqc::{kem, sign};",
        "let kp = paraxiom_pqc::kem::keypair(alg)?;",
        "let (ct, ss) = paraxiom_pqc::kem::encapsulate(&ek)?;",
        "dk: paraxiom_pqc::kem::DecapsulationKey,",
        "let d = f(\"https://kme.example\", sha3::Sha3_256::digest(b\"x\"));",
        "let d = Sha3_256::digest(b\"x\"); // a comment after the code",
    ] {
        let code = strip_comment_lines(bad);
        assert!(
            !violations("example.rs", &code).is_empty(),
            "the scan misses: {bad}"
        );
    }
    let fine = "use crate::provider::{self, AeadKey, KemKeyHandle};\n\
                use paraxiom_pqc::kem::KemAlgorithm;\n\
                // the cipher is aes_gcm::Aes256Gcm, reached through the provider\n\
                const KEM_ALG: KemAlgorithm = KemAlgorithm::MlKem768;\n\
                let digest = provider::current().sha3_256(&[b\"x\"]);\n\
                let cipher = provider::current().aead_key(&key);\n\
                let frame = cipher.seal(&nonce, plaintext)?;\n\
                let label = format!(\"SHA3-256:{}\", fingerprint);\n\
                let alg = SignAlgorithm::SlhDsaShake128f;\n\
                let sum = operand::add(a, b);\n\
                provider::current().fill_random(&mut id)?;";
    assert_eq!(
        violations("example.rs", &strip_comment_lines(fine)),
        Vec::<String>::new()
    );
}
