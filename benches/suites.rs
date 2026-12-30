//! The algorithms of the suites of the next wire version, one stage at a
//! time, through the cryptographic provider and the signing layer PQTG
//! itself uses (`src/provider.rs`, `src/suite.rs`).
//!
//! Run with `cargo bench --bench suites`. No code speaks the next wire
//! version yet, so what one of its handshakes costs is not measured here.
//! These are its ingredients, for the three suites:
//!
//! ```text
//! std-5    ML-KEM-1024 with ML-DSA-87   the default
//! std-3    ML-KEM-768 with ML-DSA-65    the lighter option
//! compact  ML-KEM-768 with Falcon-512
//! ```
//!
//! For each key encapsulation algorithm: a key pair, an encapsulation and a
//! decapsulation. For each signature algorithm: a key pair, a signature on a
//! 32-byte transcript hash under the server's domain, and its verification.
//! The signature goes through `suite::SigIdentity::sign`, so it is timed
//! with what PQTG puts around the signer: the algorithm and the domain
//! inside the signed bytes, and the one place that signs (`src/signing.rs`).

use criterion::{black_box, criterion_group, criterion_main, Criterion};
use paraxiom_pqc::kem::KemAlgorithm;
use pq_qkd_proxy::provider;
use pq_qkd_proxy::suite::{self, KemAlg, SigAlg, SigIdentity, DOMAIN_SERVER_TRANSCRIPT};

/// The provider's name for a key encapsulation algorithm of the registry.
fn backend(alg: KemAlg) -> KemAlgorithm {
    match alg {
        KemAlg::MlKem1024 => KemAlgorithm::MlKem1024,
        KemAlg::MlKem768 => KemAlgorithm::MlKem768,
    }
}

fn bench_kems(c: &mut Criterion) {
    let provider = provider::current();
    for alg in KemAlg::ALL {
        let algorithm = backend(alg);
        let name = alg.name();

        c.bench_function(&format!("kem_keygen ({name})"), |b| {
            b.iter(|| black_box(provider.generate_kem_key(algorithm).unwrap()))
        });

        let (key, encapsulation_key) = provider.generate_kem_key(algorithm).unwrap();
        assert_eq!(encapsulation_key.len(), alg.ek_len());
        c.bench_function(&format!("encapsulate ({name})"), |b| {
            b.iter(|| black_box(provider.encapsulate(algorithm, &encapsulation_key).unwrap()))
        });

        let (ciphertext, sent) = provider.encapsulate(algorithm, &encapsulation_key).unwrap();
        assert_eq!(ciphertext.len(), alg.ct_len());
        // What is timed is a real decapsulation: the two ends agree.
        assert_eq!(*sent, *provider.decapsulate(&key, &ciphertext).unwrap());
        c.bench_function(&format!("decapsulate ({name})"), |b| {
            b.iter(|| black_box(provider.decapsulate(&key, &ciphertext).unwrap()))
        });
    }
}

fn bench_signatures(c: &mut Criterion) {
    // What a handshake signs: a 32-byte transcript hash.
    let transcript: [u8; 32] = std::array::from_fn(|i| (i as u8).wrapping_mul(7).wrapping_add(3));
    for alg in SigAlg::ALL {
        let name = alg.name();

        c.bench_function(&format!("sig_keygen ({name})"), |b| {
            b.iter(|| black_box(SigIdentity::generate(alg).unwrap()))
        });

        let identity = SigIdentity::generate(alg).unwrap();
        c.bench_function(&format!("sign ({name})"), |b| {
            b.iter(|| {
                black_box(
                    identity
                        .sign(DOMAIN_SERVER_TRANSCRIPT, &transcript)
                        .unwrap(),
                )
            })
        });

        let signature = identity
            .sign(DOMAIN_SERVER_TRANSCRIPT, &transcript)
            .unwrap();
        assert_eq!(signature.len(), alg.sig_len());
        c.bench_function(&format!("verify ({name})"), |b| {
            b.iter(|| {
                suite::verify(
                    alg,
                    DOMAIN_SERVER_TRANSCRIPT,
                    identity.vk(),
                    black_box(&transcript),
                    &signature,
                )
                .unwrap()
            })
        });
    }
}

criterion_group!(benches, bench_kems, bench_signatures);
criterion_main!(benches);
