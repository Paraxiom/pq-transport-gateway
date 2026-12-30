//! Conformance of the provider (`src/provider.rs`) with NIST's known-answer
//! files, asked through the provider's own interface and not through the
//! crates behind it.
//!
//! The files are the ones `paraxiom-pqc` ships in its `tests/acvp/` folder:
//! subsets of the files of NIST's ACVP-Server (ACVP is NIST's Automated
//! Cryptographic Validation Protocol). The README in that folder gives the
//! source commit, the checksums and what was kept. They are read from the copy
//! of the crate cargo resolved for this build, so they are the files of the
//! version the provider says it runs on.
//!
//! What goes through the provider, for the algorithms it offers:
//!
//! - **ML-KEM-768 and ML-KEM-1024.** A decapsulation key taken from NIST's
//!   seed opens what is encapsulated to NIST's encapsulation key for that
//!   seed, and a changed ciphertext decapsulates to the value FIPS 203 gives
//!   for a rejection, computed here from NIST's `z`. The provider accepts
//!   exactly the encapsulation keys NIST marks valid.
//! - **ML-DSA-65 and ML-DSA-87.** The provider signs and verifies with an
//!   empty context and offers no other. Among NIST's cases with an empty
//!   context it says yes to exactly those NIST marks valid; it says no to
//!   every case made with another context. A signing key taken from NIST's
//!   seed signs for NIST's public key.
//! - **SLH-DSA-SHAKE-128f.** The same two, and since this algorithm signs
//!   without randomness, the provider's signature under NIST's key is NIST's
//!   signature, byte for byte.
//!
//!   Most of NIST's signature cases use a context, so few of them are a
//!   known answer for this interface. In the files of the library's 0.2.1:
//!   for ML-DSA-65, two valid signatures and one invalid one with an empty
//!   context, and thirteen cases with another context; for ML-DSA-87,
//!   three, one and twelve; for SLH-DSA-SHAKE-128f, one, one and eight. The
//!   cases with another context show that such a signature is refused, not
//!   why NIST built each of them.
//! - **Falcon-512** has no file at NIST: its standard is not final. The
//!   provider verifies the fixed signature the library keeps, and refuses it
//!   changed.
//!
//! What cannot go through the provider, and stays with the library's own
//! tests (`tests/acvp.rs` there):
//!
//! - ML-KEM encapsulation with NIST's randomness, and decapsulation under
//!   NIST's expanded keys: the provider draws its own randomness and takes a
//!   key as a seed;
//! - ML-DSA signing byte for byte: the provider signs with fresh randomness,
//!   and offers no signer without it;
//! - key generation byte for byte, for every algorithm: the provider draws
//!   the seed.
//!
//! This is not a validation. It runs a few dozen cases, on one build.

use paraxiom_pqc::kem::KemAlgorithm;
use paraxiom_pqc::sign::SignAlgorithm;
use pq_qkd_proxy::provider::{CryptoProvider, ParaxiomPqc};
use serde_json::Value;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

/// The provider under test: the one a gateway runs on when nothing else was
/// installed.
fn provider() -> &'static dyn CryptoProvider {
    &ParaxiomPqc
}

/// The folder of the `paraxiom-pqc` crate this build resolved, asked of
/// cargo. Its version is the one the provider states.
fn library_dir() -> &'static Path {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| {
        let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned());
        let manifest = concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml");
        let ask = |offline: bool| {
            let mut command = Command::new(&cargo);
            command.args([
                "metadata",
                "--format-version",
                "1",
                "--manifest-path",
                manifest,
            ]);
            if offline {
                command.arg("--offline");
            }
            command.output().expect("run cargo metadata")
        };
        // Without the network first: everything this build needs is already
        // on disk.
        let mut output = ask(true);
        if !output.status.success() {
            output = ask(false);
        }
        assert!(
            output.status.success(),
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let metadata: Value = serde_json::from_slice(&output.stdout).expect("cargo metadata");
        let packages: Vec<&Value> = metadata["packages"]
            .as_array()
            .expect("packages")
            .iter()
            .filter(|p| p["name"] == "paraxiom-pqc")
            .collect();
        assert_eq!(packages.len(), 1, "one paraxiom-pqc in the build");
        assert_eq!(
            packages[0]["version"].as_str(),
            Some(provider().info().version),
            "the files read here are those of the version the provider states"
        );
        let manifest = packages[0]["manifest_path"]
            .as_str()
            .expect("manifest path");
        Path::new(manifest)
            .parent()
            .expect("the crate's folder")
            .to_path_buf()
    })
}

/// One of the library's ACVP files.
fn acvp(name: &str) -> Value {
    let path = library_dir().join("tests").join("acvp").join(name);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| {
        panic!(
            "{}: {e}. The library no longer ships this file, or ships it elsewhere.",
            path.display()
        )
    });
    serde_json::from_str(&text).expect("an ACVP file is JSON")
}

fn unhex(text: &str) -> Vec<u8> {
    text.as_bytes()
        .chunks(2)
        .map(|pair| {
            let pair = std::str::from_utf8(pair).expect("hex digits are ASCII");
            assert_eq!(pair.len(), 2, "an odd number of hex digits");
            u8::from_str_radix(pair, 16).expect("hex digits")
        })
        .collect()
}

fn bytes(test: &Value, field: &str) -> Vec<u8> {
    unhex(
        test[field]
            .as_str()
            .unwrap_or_else(|| panic!("a test case without {field}: {test}")),
    )
}

/// The test cases of `file` for one parameter set, from the groups `keep`
/// accepts. Each comes with its group, where the function under test and
/// the signing mode are written.
fn cases<'a>(
    file: &'a Value,
    parameter_set: &str,
    keep: impl Fn(&Value) -> bool,
) -> Vec<(&'a Value, &'a Value)> {
    let mut out = Vec::new();
    for group in file["testGroups"].as_array().expect("testGroups") {
        if group["parameterSet"] != parameter_set || !keep(group) {
            continue;
        }
        for test in group["tests"].as_array().expect("tests") {
            out.push((group, test));
        }
    }
    out
}

/// Does `signature` verify, where a malformed key or signature counts as
/// "no"?
fn verifies(algorithm: SignAlgorithm, vk: &[u8], message: &[u8], signature: &[u8]) -> bool {
    provider()
        .verify(algorithm, vk, message, signature)
        .unwrap_or(false)
}

// ── ML-KEM-768 and ML-KEM-1024 ──────────────────────────────────────────────

/// For each of NIST's key generation cases: the decapsulation key the
/// provider takes from NIST's seed opens what the provider encapsulates to
/// NIST's encapsulation key, so the seed and the encapsulation key are one
/// pair for the provider as they are for NIST. And a ciphertext with one bit
/// changed decapsulates to `J(z || c)`, the rejection value of FIPS 203,
/// computed here with SHAKE256 from NIST's `z`.
fn kem_keys_from_nists_seeds_open_what_goes_to_nists_keys(
    algorithm: KemAlgorithm,
    parameter_set: &str,
) {
    let file = acvp("ML-KEM-keyGen-FIPS203.json");
    let all = cases(&file, parameter_set, |_| true);
    assert_eq!(all.len(), 10, "the library ships ten cases for this set");
    for (_, test) in all {
        let tc = &test["tcId"];
        let (d, z, ek) = (bytes(test, "d"), bytes(test, "z"), bytes(test, "ek"));
        let seed = [d.as_slice(), z.as_slice()].concat();
        let key = provider().import_kem_key(algorithm, &seed).unwrap();

        let (ciphertext, sent) = provider().encapsulate(algorithm, &ek).unwrap();
        let received = provider().decapsulate(&key, &ciphertext).unwrap();
        assert_eq!(*sent, *received, "tc {tc}: NIST's seed and key are a pair");

        let mut changed = ciphertext.clone();
        changed[0] ^= 1;
        let mut rejection = [0u8; 32];
        let mut xof = sha3::Shake256::default();
        xof.update(&z);
        xof.update(&changed);
        xof.finalize_xof().read(&mut rejection);
        let rejected = provider().decapsulate(&key, &changed).unwrap();
        assert_eq!(*rejected, rejection, "tc {tc}: the rejection value");
        assert_ne!(*rejected, *sent, "tc {tc}");
    }
}

#[test]
fn ml_kem_768_keys_from_nists_seeds_open_what_goes_to_nists_keys() {
    kem_keys_from_nists_seeds_open_what_goes_to_nists_keys(KemAlgorithm::MlKem768, "ML-KEM-768");
}

/// The same for the parameter set of the default suite of the next wire
/// version.
#[test]
fn ml_kem_1024_keys_from_nists_seeds_open_what_goes_to_nists_keys() {
    kem_keys_from_nists_seeds_open_what_goes_to_nists_keys(KemAlgorithm::MlKem1024, "ML-KEM-1024");
}

/// The provider encapsulates to exactly the encapsulation keys NIST marks
/// valid, and refuses the others (FIPS 203's check on the key's
/// coefficients).
fn kem_accepts_exactly_the_encapsulation_keys_nist_marks_valid(
    algorithm: KemAlgorithm,
    parameter_set: &str,
) {
    let file = acvp("ML-KEM-encapDecap-FIPS203.json");
    let all = cases(&file, parameter_set, |g| {
        g["function"] == "encapsulationKeyCheck"
    });
    assert_eq!(all.len(), 10, "the library ships ten cases for this set");
    let (mut valid, mut invalid) = (0, 0);
    for (_, test) in all {
        let expected = test["testPassed"].as_bool().expect("testPassed");
        let accepted = provider()
            .encapsulate(algorithm, &bytes(test, "ek"))
            .is_ok();
        assert_eq!(accepted, expected, "tc {}", test["tcId"]);
        if expected {
            valid += 1;
        } else {
            invalid += 1;
        }
    }
    assert!(
        valid > 0 && invalid > 0,
        "both kinds are among the cases: {valid} valid, {invalid} not"
    );
}

#[test]
fn ml_kem_768_accepts_exactly_the_encapsulation_keys_nist_marks_valid() {
    kem_accepts_exactly_the_encapsulation_keys_nist_marks_valid(
        KemAlgorithm::MlKem768,
        "ML-KEM-768",
    );
}

#[test]
fn ml_kem_1024_accepts_exactly_the_encapsulation_keys_nist_marks_valid() {
    kem_accepts_exactly_the_encapsulation_keys_nist_marks_valid(
        KemAlgorithm::MlKem1024,
        "ML-KEM-1024",
    );
}

// ── signatures ──────────────────────────────────────────────────────────────

/// How the provider answered NIST's signature cases for one algorithm.
#[derive(Debug, PartialEq, Eq)]
struct Answers {
    /// Empty context, valid for NIST: verified.
    yes: usize,
    /// Empty context, invalid for NIST: refused.
    no_with_an_empty_context: usize,
    /// Another context, valid for NIST or not: refused.
    no_for_another_context: usize,
}

/// The verification cases of one algorithm, from NIST's verification file
/// and from its signing file (whose signatures are all valid). The provider
/// signs and verifies with an empty context and offers no other, so it must
/// say yes to exactly the cases NIST marks valid among those with an empty
/// context, and no to every case made with another context, valid or not.
/// Each of the three kinds must be among the cases.
fn verification_follows_nist(
    algorithm: SignAlgorithm,
    parameter_set: &str,
    verification_file: &str,
    signing_file: &str,
) -> Answers {
    let mut answers = Answers {
        yes: 0,
        no_with_an_empty_context: 0,
        no_for_another_context: 0,
    };

    let file = acvp(verification_file);
    let verification = cases(&file, parameter_set, |_| true);
    assert!(!verification.is_empty(), "{verification_file}: no case");
    for (_, test) in verification {
        let valid = test["testPassed"].as_bool().expect("testPassed");
        let empty_context = bytes(test, "context").is_empty();
        let yes = verifies(
            algorithm,
            &bytes(test, "pk"),
            &bytes(test, "message"),
            &bytes(test, "signature"),
        );
        assert_eq!(
            yes,
            valid && empty_context,
            "{verification_file} tc {} (valid for NIST: {valid}, empty context: {empty_context}, \
             reason: {})",
            test["tcId"],
            test["reason"]
        );
        if yes {
            answers.yes += 1;
        } else if empty_context {
            answers.no_with_an_empty_context += 1;
        } else {
            answers.no_for_another_context += 1;
        }
    }

    let file = acvp(signing_file);
    let signing = cases(&file, parameter_set, |_| true);
    assert!(!signing.is_empty(), "{signing_file}: no case");
    for (_, test) in signing {
        let empty_context = bytes(test, "context").is_empty();
        let yes = verifies(
            algorithm,
            &bytes(test, "pk"),
            &bytes(test, "message"),
            &bytes(test, "signature"),
        );
        assert_eq!(
            yes, empty_context,
            "{signing_file} tc {} (empty context: {empty_context})",
            test["tcId"]
        );
        if yes {
            answers.yes += 1;
        } else {
            answers.no_for_another_context += 1;
        }
    }
    assert!(
        answers.yes > 0
            && answers.no_with_an_empty_context > 0
            && answers.no_for_another_context > 0,
        "{parameter_set}: one of the three kinds of case is missing: {answers:?}"
    );
    answers
}

/// A signing key the provider takes from each of NIST's key generation cases
/// signs for NIST's public key of that case, and for no other case's.
fn keys_from_nist_sign_for_nists_public_keys(
    algorithm: SignAlgorithm,
    parameter_set: &str,
    file: &str,
    secret_field: &str,
) {
    let file_name = file;
    let file = acvp(file_name);
    let all = cases(&file, parameter_set, |_| true);
    assert_eq!(all.len(), 10, "{file_name}: ten cases for this set");
    let message = b"signed under a key taken from NIST's file";
    let mut previous_pk: Option<Vec<u8>> = None;
    for (_, test) in all {
        let tc = &test["tcId"];
        let pk = bytes(test, "pk");
        let key = provider()
            .import_signing_key(algorithm, &bytes(test, secret_field))
            .unwrap();
        let signature = provider().raw_sign(&key, message).unwrap();
        assert!(
            verifies(algorithm, &pk, message, &signature.bytes),
            "{file_name} tc {tc}: NIST's secret and public key are a pair"
        );
        if let Some(other) = &previous_pk {
            assert!(
                !verifies(algorithm, other, message, &signature.bytes),
                "{file_name} tc {tc}: verified under another case's key"
            );
        }
        previous_pk = Some(pk);
    }
}

/// With the files of the library's 0.2.1 the answers are two, one and
/// thirteen. The numbers are not asserted, so that a later selection of
/// cases in the library does not fail this test; each kind must be there.
#[test]
fn ml_dsa_65_verifies_exactly_what_nist_marks_valid() {
    verification_follows_nist(
        SignAlgorithm::MlDsa65,
        "ML-DSA-65",
        "ML-DSA-sigVer-FIPS204.json",
        "ML-DSA-sigGen-FIPS204.json",
    );
}

/// ML-DSA keeps its secret key as the 32-byte seed, which is what NIST's key
/// generation cases give.
#[test]
fn ml_dsa_65_keys_from_nists_seeds_sign_for_nists_public_keys() {
    keys_from_nist_sign_for_nists_public_keys(
        SignAlgorithm::MlDsa65,
        "ML-DSA-65",
        "ML-DSA-keyGen-FIPS204.json",
        "seed",
    );
}

/// The same two for ML-DSA-87, the signature of the default suite of the
/// next wire version. With the files of the library's 0.2.1 the answers are
/// three, one and twelve.
#[test]
fn ml_dsa_87_verifies_exactly_what_nist_marks_valid() {
    verification_follows_nist(
        SignAlgorithm::MlDsa87,
        "ML-DSA-87",
        "ML-DSA-sigVer-FIPS204.json",
        "ML-DSA-sigGen-FIPS204.json",
    );
}

#[test]
fn ml_dsa_87_keys_from_nists_seeds_sign_for_nists_public_keys() {
    keys_from_nist_sign_for_nists_public_keys(
        SignAlgorithm::MlDsa87,
        "ML-DSA-87",
        "ML-DSA-keyGen-FIPS204.json",
        "seed",
    );
}

/// With the files of the library's 0.2.1 the answers are one, one and eight.
#[test]
fn slh_dsa_shake_128f_verifies_exactly_what_nist_marks_valid() {
    verification_follows_nist(
        SignAlgorithm::SlhDsaShake128f,
        "SLH-DSA-SHAKE-128f",
        "SLH-DSA-sigVer-FIPS205.json",
        "SLH-DSA-sigGen-FIPS205.json",
    );
}

#[test]
fn slh_dsa_shake_128f_keys_from_nists_files_sign_for_nists_public_keys() {
    keys_from_nist_sign_for_nists_public_keys(
        SignAlgorithm::SlhDsaShake128f,
        "SLH-DSA-SHAKE-128f",
        "SLH-DSA-keyGen-FIPS205.json",
        "sk",
    );
}

/// SLH-DSA signs without randomness, so the provider's signature under
/// NIST's key over NIST's message is NIST's signature, byte for byte, where
/// NIST signed with an empty context.
#[test]
fn slh_dsa_shake_128f_signs_nists_signature_byte_for_byte() {
    let file = acvp("SLH-DSA-sigGen-FIPS205.json");
    let all = cases(&file, "SLH-DSA-SHAKE-128f", |g| g["deterministic"] == true);
    assert!(!all.is_empty(), "no deterministic case for this set");
    let mut compared = 0;
    for (_, test) in all {
        if !bytes(test, "context").is_empty() {
            continue;
        }
        let key = provider()
            .import_signing_key(SignAlgorithm::SlhDsaShake128f, &bytes(test, "sk"))
            .unwrap();
        let signature = provider().raw_sign(&key, &bytes(test, "message")).unwrap();
        assert_eq!(
            signature.bytes,
            bytes(test, "signature"),
            "tc {}",
            test["tcId"]
        );
        compared += 1;
    }
    assert!(compared >= 1, "no case with an empty context was compared");
}

// ── Falcon-512 ──────────────────────────────────────────────────────────────

/// The hex digits of the string constant `name` in a Rust source text, where
/// the constant is written `const NAME: &str = concat!("..", "..", ..);`.
fn hex_constant(source: &str, name: &str) -> Vec<u8> {
    let start = format!("const {name}: &str = concat!(");
    let at = source
        .find(&start)
        .unwrap_or_else(|| panic!("no {name} in the library's Falcon vector file"));
    let rest = &source[at + start.len()..];
    let body = &rest[..rest.find(");").expect("the end of the constant")];
    let digits: String = body.split('"').skip(1).step_by(2).collect();
    unhex(&digits)
}

/// Falcon-512 has no known-answer file at NIST. The library keeps one fixed
/// signature (`tests/falcon_verify.rs` there, made with falcon-rs from fixed
/// seeds). The provider verifies it, and refuses it over another message,
/// with one bit of the signature changed, and under a changed key.
#[test]
fn falcon_512_verifies_the_librarys_fixed_signature_and_no_changed_one() {
    let path = library_dir().join("tests").join("falcon_verify.rs");
    let source =
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let message: &[u8] = b"paraxiom-pqc falcon verification vector";
    assert!(
        source.contains("const MSG: &[u8] = b\"paraxiom-pqc falcon verification vector\";"),
        "the library's vector is no longer over the message this test uses"
    );
    let vk = hex_constant(&source, "PUBLIC_KEY");
    let signature = hex_constant(&source, "SIGNATURE");
    assert_eq!((vk.len(), signature.len()), (897, 809));

    let alg = SignAlgorithm::Falcon512;
    assert!(verifies(alg, &vk, message, &signature));
    assert!(!verifies(alg, &vk, b"another message", &signature));
    let mut changed = signature.clone();
    changed[400] ^= 1;
    assert!(!verifies(alg, &vk, message, &changed));
    let mut changed_vk = vk.clone();
    changed_vk[500] ^= 1;
    assert!(!verifies(alg, &changed_vk, message, &signature));
    assert!(
        !verifies(SignAlgorithm::MlDsa65, &vk, message, &signature),
        "read as another algorithm"
    );
}
