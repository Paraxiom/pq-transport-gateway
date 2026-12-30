// Wraps the gateway's src/crypto.rs, unmodified, in `pub mod crypto { ... }`
// and appends the proofs as a child module, so they can read the session's
// private counters exactly as the in-file unit tests do. Nothing is edited:
// the text of src/crypto.rs is read at build time and inserted as it is, so
// the harnesses always see the current file. There is no separate check that
// compares the copy with the file; the insertion itself does not alter it.
//
// src/provider.rs is wrapped the same way, in `pub mod provider { ... }`,
// with one small child module after it, `proof_access`. Since the record
// cipher went under the provider, the session's two record keys are handles
// of the provider, and only a child of that module can say which key is
// behind a handle.

use std::env;
use std::fs;
use std::path::PathBuf;

fn main() {
    let manifest = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("manifest dir"));
    let crypto = manifest.join("../src/crypto.rs");
    let proofs = manifest.join("src/session_proofs.rs");
    println!("cargo:rerun-if-changed={}", crypto.display());
    println!("cargo:rerun-if-changed={}", proofs.display());

    let source = fs::read_to_string(&crypto).expect("read src/crypto.rs");
    let proofs = proofs.canonicalize().expect("proofs path");
    let wrapped = format!(
        "pub mod crypto {{\n{source}\n#[cfg(kani)]\nmod session_proofs {{\ninclude!({:?});\n}}\n}}\n",
        proofs.display().to_string()
    );

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("out dir"));
    fs::write(out_dir.join("crypto_under_proof.rs"), wrapped).expect("write wrapped crypto.rs");

    let provider = manifest.join("../src/provider.rs");
    println!("cargo:rerun-if-changed={}", provider.display());
    let source = fs::read_to_string(&provider).expect("read src/provider.rs");
    let wrapped = format!(
        "pub mod provider {{\n{source}\n{PROOF_ACCESS}}}\n",
        PROOF_ACCESS = PROOF_ACCESS
    );
    fs::write(out_dir.join("provider_under_proof.rs"), wrapped).expect("write wrapped provider.rs");
}

/// Appended to the unmodified src/provider.rs, as its child module. In this
/// crate the cipher behind a record key is the model of `aead-model/`, which
/// keeps the key it was made with; this reads it, for the proof of which end
/// seals and opens with which key.
const PROOF_ACCESS: &str = r#"
#[cfg(kani)]
pub mod proof_access {
    /// The key the model behind `key` was made with.
    pub fn model_key(key: &super::AeadKey) -> [u8; 32] {
        match &key.held {
            super::HeldAead::InMemory(cipher) => cipher.key,
        }
    }
}
"#;
