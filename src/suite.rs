//! Algorithm suites for wire 4.0: ML-DSA as the standard, Falcon-512 and
//! SLH-DSA as options.
//!
//! This module is the registry, the choice rule and the signing layer that
//! `docs/design/ALGORITHM-PROFILES-2026-11-09.md` (sections 4.1 to 4.3)
//! specifies for the next wire version, and it answers requirement R4 of the
//! PQTG upgrade requirements (ML-DSA as the standard, Falcon-512 kept for
//! links where size matters).
//!
//! **The default is the category 5 suite, ML-KEM-1024 with ML-DSA-87**
//! (identifiers 0x0112, 0x0212 and 0x1002, as the design reserved them).
//! This was decided on 15 November 2026, with a Common Criteria
//! evaluation in view: CNSA 2.0 (the United States' algorithm suite for
//! national security systems) asks for that pair, and so does the network
//! device profile as we read it on 9 November (which parameter sets the
//! evaluation lab accepts is still to be confirmed with it). The default
//! gives this handshake the parameter sets those lists name; it does not
//! make it a channel that profile evaluates, which are IPsec, SSH, TLS,
//! DTLS and HTTPS (`docs/SIGNATURE-SUITES-2026-11-11.md`). Until then this
//! module built ML-DSA-65 only, as decided on 11 November, and the design
//! left category 5 as an open question. ML-KEM-768 with ML-DSA-65 stays, as
//! the lighter option of the standard profile: a peer gets it only where
//! its policy lists it, and a policy that lists both is only as strong as
//! the lighter one.
//!
//! **The handshake of wire 4.0 is built on it** (`src/wire4.rs`,
//! `src/handshake4.rs`), and a gateway speaks 4.0 when its `proxy.versions`
//! lists it. Wire `2.1` and `3.2` still sign with Falcon-512 only
//! (`crypto.rs`) and do not come through this module.
//!
//! **The hash profile** (26 November 2026:
//! SLH-DSA, the standard made from SPHINCS+, offered as a choice). Two
//! suites sign with SLH-DSA (FIPS 205), whose security rests on a hash
//! function alone where ML-DSA and Falcon both rest on lattices: `hash-5`,
//! ML-KEM-1024 with SLH-DSA-SHAKE-256s (0x1202, category 5, the profile's
//! default), and `hash-1`, ML-KEM-768 with SLH-DSA-SHAKE-128f (0x1201,
//! category 1). The key exchange stays ML-KEM, so a session of this profile
//! still rests on a lattice for its secrecy; only who is speaking is shown
//! by hashes alone. The cost is size and time: a signature of 29,792 or
//! 17,088 bytes (4,627 for ML-DSA-87), which is why a hello of wire 4.0 may
//! now be 64 KiB (`wire4::MAX_HELLO_BYTES`), and one SLH-DSA-SHAKE-256s
//! signature takes about a second on a desktop processor and about thirteen
//! on a Kria board, twice per handshake, once on each side. The design of
//! 9 November kept SLH-DSA out of handshakes for those reasons
//! (`docs/design/ALGORITHM-PROFILES-2026-11-09.md`, section 4.2); this
//! reverses it, as an option nobody gets unless a line of the clients' file
//! names an SLH-DSA key.
//!
//! A third suite of the profile came the day after, with `paraxiom-pqc`
//! 0.3.0: `hash-5f`, ML-KEM-1024 with SLH-DSA-SHAKE-256f (0x1203, signature
//! 0x0206), category 5 like `hash-5`. The signature is larger, 49,856
//! bytes, and made about ten times faster: 1.34 s on a Kria board, which is
//! what lets category 5 of this profile run there. Like `hash-1` it is
//! given only where a line lists it.
//!
//! The rules:
//!
//! 1. **Identifiers.** Every algorithm and suite has a 2-byte identifier in
//!    its own range, so no number means two things. `0x0000` is invalid.
//! 2. **One profile per peer.** A peer's policy names one profile, standard
//!    or compact, and the suites of it the peer may use. An offer that
//!    contains a known suite of the other profile is refused: a peer that
//!    accepts both is only as strong as the weaker.
//! 3. **The server chooses, in its own order.** [`choose_suite`] takes the
//!    first suite of the policy, in the server's order, that is in the offer
//!    and for which a key share and a server key exist. Unknown identifiers
//!    in an offer are skipped. The offer and the choice are part of what both
//!    sides sign, so neither can be changed in transit.
//! 4. **The algorithm and the purpose are inside what is signed.**
//!    [`signed_bytes`] prefixes the message with a fixed label, the signature
//!    algorithm's identifier and a domain string. A signature made with one
//!    algorithm or for one purpose is not a signature for another.
//! 5. **Keys and signatures have exact lengths**, checked before any
//!    cryptography.
//! 6. **One place signs.** Signatures are made through `crate::signing`, so
//!    the response to a signing fault covers this layer too.
//!
//! Symbolic models of the rule set: `formal/pqtg-suites*.vp`.
//! Machine-checked properties of the choice rule: `lean/PQTGProofs/Suites.lean`.

use crate::provider::{self, KeyHandle};
use crate::signing::{self, SignSite};
use anyhow::{anyhow, bail, Result};
use paraxiom_pqc::sign::SignAlgorithm;

/// Label that starts every byte string signed through this module.
pub const SIGNING_LABEL: &[u8] = b"pqtg-sig-v4";

/// Domain of the client's signature on its hello.
pub const DOMAIN_CLIENT_HELLO: &str = "gateway/v4/client-hello";
/// Domain of the server's signature on the transcript.
pub const DOMAIN_SERVER_TRANSCRIPT: &str = "gateway/v4/server-transcript";

/// Largest number of suite identifiers in an offer.
pub const MAX_OFFER: usize = 8;

/// Key encapsulation mechanisms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KemAlg {
    /// ML-KEM-1024 (FIPS 203), category 5. The default suite's.
    MlKem1024,
    /// ML-KEM-768 (FIPS 203), category 3.
    MlKem768,
}

impl KemAlg {
    pub const ALL: [KemAlg; 2] = [KemAlg::MlKem1024, KemAlg::MlKem768];

    pub const fn id(self) -> u16 {
        match self {
            KemAlg::MlKem768 => 0x0111,
            KemAlg::MlKem1024 => 0x0112,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            KemAlg::MlKem768 => "ML-KEM-768",
            KemAlg::MlKem1024 => "ML-KEM-1024",
        }
    }

    /// NIST security category.
    pub const fn category(self) -> u8 {
        match self {
            KemAlg::MlKem768 => 3,
            KemAlg::MlKem1024 => 5,
        }
    }

    /// The same algorithm, as the cryptographic provider names it.
    pub(crate) const fn backend(self) -> paraxiom_pqc::kem::KemAlgorithm {
        match self {
            KemAlg::MlKem768 => paraxiom_pqc::kem::KemAlgorithm::MlKem768,
            KemAlg::MlKem1024 => paraxiom_pqc::kem::KemAlgorithm::MlKem1024,
        }
    }

    /// The algorithm with this identifier, or `None` for one this build does
    /// not know.
    pub const fn from_id(id: u16) -> Option<KemAlg> {
        match id {
            0x0111 => Some(KemAlg::MlKem768),
            0x0112 => Some(KemAlg::MlKem1024),
            _ => None,
        }
    }

    /// Encapsulation key length (FIPS 203, table 3).
    pub const fn ek_len(self) -> usize {
        match self {
            KemAlg::MlKem768 => 1184,
            KemAlg::MlKem1024 => 1568,
        }
    }

    /// Ciphertext length (FIPS 203, table 3).
    pub const fn ct_len(self) -> usize {
        match self {
            KemAlg::MlKem768 => 1088,
            KemAlg::MlKem1024 => 1568,
        }
    }

    /// Shared secret length (FIPS 203: 32 bytes for every parameter set).
    pub const fn ss_len(self) -> usize {
        match self {
            KemAlg::MlKem768 | KemAlg::MlKem1024 => 32,
        }
    }
}

/// Signature algorithms usable in a handshake.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SigAlg {
    /// ML-DSA-87 (FIPS 204), category 5. The default.
    MlDsa87,
    /// ML-DSA-65 (FIPS 204), category 3. The lighter option.
    MlDsa65,
    /// Falcon-512, round 3 form, category 1. Not FN-DSA: FIPS 206 is not
    /// final, and FN-DSA-512 will get its own identifier.
    Falcon512,
    /// SLH-DSA-SHAKE-256s (FIPS 205), category 5. Hash-based: its security
    /// rests on SHAKE alone, where ML-DSA and Falcon both rest on lattices.
    /// The small and slow form: a signature is 29,792 bytes and takes about
    /// a second on a desktop processor, about thirteen on a Kria board.
    SlhDsaShake256s,
    /// SLH-DSA-SHAKE-128f (FIPS 205), category 1. Hash-based. The fast
    /// form: a signature is 17,088 bytes.
    SlhDsaShake128f,
    /// SLH-DSA-SHAKE-256f (FIPS 205), category 5. Hash-based. The fast form
    /// of category 5: a signature is 49,856 bytes, and is made in about a
    /// tenth of the time of SLH-DSA-SHAKE-256s.
    SlhDsaShake256f,
}

impl SigAlg {
    pub const ALL: [SigAlg; 6] = [
        SigAlg::MlDsa87,
        SigAlg::MlDsa65,
        SigAlg::Falcon512,
        SigAlg::SlhDsaShake256s,
        SigAlg::SlhDsaShake128f,
        SigAlg::SlhDsaShake256f,
    ];

    pub const fn id(self) -> u16 {
        match self {
            SigAlg::SlhDsaShake128f => 0x0203,
            SigAlg::SlhDsaShake256s => 0x0204,
            SigAlg::Falcon512 => 0x0205,
            SigAlg::SlhDsaShake256f => 0x0206,
            SigAlg::MlDsa65 => 0x0211,
            SigAlg::MlDsa87 => 0x0212,
        }
    }

    pub fn from_id(id: u16) -> Result<SigAlg> {
        match id {
            0x0203 => Ok(SigAlg::SlhDsaShake128f),
            0x0204 => Ok(SigAlg::SlhDsaShake256s),
            0x0205 => Ok(SigAlg::Falcon512),
            0x0206 => Ok(SigAlg::SlhDsaShake256f),
            0x0211 => Ok(SigAlg::MlDsa65),
            0x0212 => Ok(SigAlg::MlDsa87),
            other => bail!("unknown signature algorithm id 0x{other:04x}"),
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            SigAlg::MlDsa87 => "ML-DSA-87",
            SigAlg::MlDsa65 => "ML-DSA-65",
            SigAlg::Falcon512 => "Falcon-512",
            SigAlg::SlhDsaShake256s => "SLH-DSA-SHAKE-256s",
            SigAlg::SlhDsaShake128f => "SLH-DSA-SHAKE-128f",
            SigAlg::SlhDsaShake256f => "SLH-DSA-SHAKE-256f",
        }
    }

    /// NIST security category.
    pub const fn category(self) -> u8 {
        match self {
            SigAlg::MlDsa87 | SigAlg::SlhDsaShake256s | SigAlg::SlhDsaShake256f => 5,
            SigAlg::MlDsa65 => 3,
            SigAlg::Falcon512 | SigAlg::SlhDsaShake128f => 1,
        }
    }

    /// Whether the algorithm is a final NIST standard today.
    pub const fn is_final_standard(self) -> bool {
        !matches!(self, SigAlg::Falcon512)
    }

    pub const fn profile(self) -> Profile {
        match self {
            SigAlg::MlDsa87 | SigAlg::MlDsa65 => Profile::Standard,
            SigAlg::Falcon512 => Profile::Compact,
            SigAlg::SlhDsaShake256s | SigAlg::SlhDsaShake128f | SigAlg::SlhDsaShake256f => {
                Profile::Hash
            }
        }
    }

    const fn backend(self) -> SignAlgorithm {
        match self {
            SigAlg::MlDsa87 => SignAlgorithm::MlDsa87,
            SigAlg::MlDsa65 => SignAlgorithm::MlDsa65,
            SigAlg::Falcon512 => SignAlgorithm::Falcon512,
            SigAlg::SlhDsaShake256s => SignAlgorithm::SlhDsaShake256s,
            SigAlg::SlhDsaShake128f => SignAlgorithm::SlhDsaShake128f,
            SigAlg::SlhDsaShake256f => SignAlgorithm::SlhDsaShake256f,
        }
    }

    /// Exact verification key length (FIPS 204, table 2; Falcon-512: 897;
    /// FIPS 205, table 2).
    pub const fn vk_len(self) -> usize {
        match self {
            SigAlg::MlDsa87 => 2592,
            SigAlg::MlDsa65 => 1952,
            SigAlg::Falcon512 => 897,
            SigAlg::SlhDsaShake256s | SigAlg::SlhDsaShake256f => 64,
            SigAlg::SlhDsaShake128f => 32,
        }
    }

    /// Exact signature length. For Falcon-512 this is the constant-time
    /// format `paraxiom-pqc` produces, 809 bytes (a header byte, a 40-byte
    /// nonce, 512 coefficients on 12 bits). The padded format (666 bytes)
    /// and the compressed format (at most 752) are neither produced nor
    /// accepted here. SLH-DSA: FIPS 205, table 2.
    pub const fn sig_len(self) -> usize {
        match self {
            SigAlg::MlDsa87 => 4627,
            SigAlg::MlDsa65 => 3309,
            SigAlg::Falcon512 => 809,
            SigAlg::SlhDsaShake256s => 29_792,
            SigAlg::SlhDsaShake128f => 17_088,
            SigAlg::SlhDsaShake256f => 49_856,
        }
    }
}

/// A profile groups suites a peer may mix. A peer has exactly one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Profile {
    /// ML-KEM with ML-DSA: the algorithms of FIPS 203 and 204.
    Standard,
    /// ML-KEM with Falcon-512: smaller, and not a final standard.
    Compact,
    /// ML-KEM with SLH-DSA: the algorithms of FIPS 203 and 205. The
    /// signature rests on a hash function alone; it is much larger, and
    /// slower to make.
    Hash,
}

impl Profile {
    /// The profile used when a configuration names none.
    pub const DEFAULT: Profile = Profile::Standard;

    pub const fn name(self) -> &'static str {
        match self {
            Profile::Standard => "standard",
            Profile::Compact => "compact",
            Profile::Hash => "hash",
        }
    }

    pub fn from_name(name: &str) -> Result<Profile> {
        match name {
            "standard" => Ok(Profile::Standard),
            "compact" => Ok(Profile::Compact),
            "hash" => Ok(Profile::Hash),
            other => {
                bail!("unknown profile {other:?}; expected \"standard\", \"compact\" or \"hash\"")
            }
        }
    }
}

/// A suite: one KEM and one signature algorithm. All suites use AES-256-GCM.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Suite {
    /// ML-KEM-1024 with ML-DSA-87, category 5. The default.
    Std5,
    /// ML-KEM-768 with ML-DSA-65, category 3. The lighter option of the
    /// standard profile.
    Std3,
    /// ML-KEM-768 with Falcon-512.
    Compact,
    /// ML-KEM-1024 with SLH-DSA-SHAKE-256s, category 5. The hash profile's
    /// first suite.
    Hash5,
    /// ML-KEM-768 with SLH-DSA-SHAKE-128f, category 1. The hash profile's
    /// fast suite.
    Hash1,
    /// ML-KEM-1024 with SLH-DSA-SHAKE-256f, category 5: the hash profile's
    /// suite for a machine on which SLH-DSA-SHAKE-256s is too slow. The
    /// signature is larger (49,856 bytes) and made about ten times faster.
    Hash5f,
}

impl Suite {
    pub const ALL: [Suite; 6] = [
        Suite::Std5,
        Suite::Std3,
        Suite::Compact,
        Suite::Hash5,
        Suite::Hash1,
        Suite::Hash5f,
    ];

    /// The suite used when a configuration names none.
    pub const DEFAULT: Suite = Suite::Std5;

    pub const fn id(self) -> u16 {
        match self {
            Suite::Std3 => 0x1001,
            Suite::Std5 => 0x1002,
            Suite::Compact => 0x1101,
            Suite::Hash1 => 0x1201,
            Suite::Hash5 => 0x1202,
            Suite::Hash5f => 0x1203,
        }
    }

    /// The suite for an identifier, or `None` for an identifier this build
    /// does not know. Unknown identifiers are not an error in an offer: a
    /// newer peer may list suites an older one has never heard of.
    pub const fn from_id(id: u16) -> Option<Suite> {
        match id {
            0x1001 => Some(Suite::Std3),
            0x1002 => Some(Suite::Std5),
            0x1101 => Some(Suite::Compact),
            0x1201 => Some(Suite::Hash1),
            0x1202 => Some(Suite::Hash5),
            0x1203 => Some(Suite::Hash5f),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Suite::Std5 => "std-5",
            Suite::Std3 => "std-3",
            Suite::Compact => "compact",
            Suite::Hash5 => "hash-5",
            Suite::Hash1 => "hash-1",
            Suite::Hash5f => "hash-5f",
        }
    }

    pub fn from_name(name: &str) -> Result<Suite> {
        match name {
            "std-5" => Ok(Suite::Std5),
            "std-3" => Ok(Suite::Std3),
            "compact" => Ok(Suite::Compact),
            "hash-5" => Ok(Suite::Hash5),
            "hash-1" => Ok(Suite::Hash1),
            "hash-5f" => Ok(Suite::Hash5f),
            other => bail!(
                "unknown suite {other:?}; expected \"std-5\", \"std-3\", \"compact\", \"hash-5\", \
                 \"hash-5f\" or \"hash-1\""
            ),
        }
    }

    pub const fn kem(self) -> KemAlg {
        match self {
            Suite::Std5 | Suite::Hash5 | Suite::Hash5f => KemAlg::MlKem1024,
            Suite::Std3 | Suite::Compact | Suite::Hash1 => KemAlg::MlKem768,
        }
    }

    pub const fn sig(self) -> SigAlg {
        match self {
            Suite::Std5 => SigAlg::MlDsa87,
            Suite::Std3 => SigAlg::MlDsa65,
            Suite::Compact => SigAlg::Falcon512,
            Suite::Hash5 => SigAlg::SlhDsaShake256s,
            Suite::Hash1 => SigAlg::SlhDsaShake128f,
            Suite::Hash5f => SigAlg::SlhDsaShake256f,
        }
    }

    pub const fn profile(self) -> Profile {
        self.sig().profile()
    }

    /// The suite's strength is that of its weaker part.
    pub const fn category(self) -> u8 {
        let k = self.kem().category();
        let s = self.sig().category();
        if k < s {
            k
        } else {
            s
        }
    }
}

/// What one peer may use: one profile, and the suites of it in the server's
/// order of preference.
///
/// A policy that lists the two standard suites is only as strong as the
/// lighter one: whoever can forge an ML-DSA-65 signature can answer with the
/// lighter suite in the peer's name. The order protects against a peer's own
/// preference, not against that. List both only while a peer moves from one
/// to the other; the default lists the category 5 suite alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PeerPolicy {
    profile: Profile,
    suites: Vec<Suite>,
}

impl PeerPolicy {
    /// Build a policy. Every suite must belong to `profile`, the list must
    /// not be empty and must not repeat a suite.
    pub fn new(profile: Profile, suites: &[Suite]) -> Result<PeerPolicy> {
        if suites.is_empty() {
            bail!("a peer policy needs at least one suite");
        }
        for (i, s) in suites.iter().enumerate() {
            if s.profile() != profile {
                bail!(
                    "suite {} is not in the {} profile; a peer has one profile",
                    s.name(),
                    profile.name()
                );
            }
            if suites[..i].contains(s) {
                bail!("suite {} is listed twice", s.name());
            }
        }
        Ok(PeerPolicy {
            profile,
            suites: suites.to_vec(),
        })
    }

    pub fn profile(&self) -> Profile {
        self.profile
    }

    pub fn suites(&self) -> &[Suite] {
        &self.suites
    }
}

impl Default for PeerPolicy {
    /// The standard profile with the default suite only: ML-KEM-1024 with
    /// ML-DSA-87. The lighter suite is for a peer whose policy lists it.
    fn default() -> Self {
        PeerPolicy {
            profile: Profile::DEFAULT,
            suites: vec![Suite::DEFAULT],
        }
    }
}

/// Check the shape of an offer: 1 to [`MAX_OFFER`] identifiers, none zero,
/// none repeated, and every identifier this build knows from one profile.
/// Returns that profile, or `None` when no identifier is known.
pub fn check_offer(offer: &[u16]) -> Result<Option<Profile>> {
    if offer.is_empty() || offer.len() > MAX_OFFER {
        bail!("an offer has 1 to {MAX_OFFER} suites, got {}", offer.len());
    }
    let mut profile = None;
    for (i, id) in offer.iter().enumerate() {
        if *id == 0 {
            bail!("suite id 0x0000 is invalid");
        }
        if offer[..i].contains(id) {
            bail!("suite id 0x{id:04x} is offered twice");
        }
        if let Some(s) = Suite::from_id(*id) {
            match profile {
                None => profile = Some(s.profile()),
                Some(p) if p == s.profile() => {}
                Some(_) => bail!("the offer mixes profiles; a peer has one profile"),
            }
        }
    }
    Ok(profile)
}

/// The server's choice.
///
/// Walks the policy's suites in the server's order and takes the first that
/// is in the offer, has a key share for its KEM, and has a loaded server key
/// for its signature algorithm. Does no cryptography.
///
/// The result is always a suite of the policy. Nothing in the offer can make
/// it a suite of another profile, and an offer that contains a known suite
/// of another profile is refused outright.
pub fn choose_suite(
    policy: &PeerPolicy,
    offer: &[u16],
    has_share: impl Fn(KemAlg) -> bool,
    has_server_key: impl Fn(SigAlg) -> bool,
) -> Result<Suite> {
    match check_offer(offer)? {
        Some(p) if p != policy.profile => bail!(
            "peer offered the {} profile; its policy is {}",
            p.name(),
            policy.profile.name()
        ),
        _ => {}
    }
    policy
        .suites
        .iter()
        .copied()
        .find(|s| offer.contains(&s.id()) && has_share(s.kem()) && has_server_key(s.sig()))
        .ok_or_else(|| anyhow!("no suite in common with the peer's policy"))
}

/// The client's check on the server's answer: the chosen suite must be one
/// the client offered. Returns the suite.
pub fn check_chosen(offer: &[u16], chosen_id: u16) -> Result<Suite> {
    if !offer.contains(&chosen_id) {
        bail!("the server chose suite 0x{chosen_id:04x}, which was not offered");
    }
    Suite::from_id(chosen_id).ok_or_else(|| anyhow!("unknown suite id 0x{chosen_id:04x}"))
}

/// The byte string that is actually signed:
/// `label || algorithm id (2 bytes) || len(domain) (1 byte) || domain ||
/// len(message) (8 bytes) || message`.
///
/// Every variable-length field is length-prefixed, so two different
/// `(algorithm, domain, message)` triples never produce the same bytes.
pub fn signed_bytes(alg: SigAlg, domain: &str, message: &[u8]) -> Result<Vec<u8>> {
    if domain.is_empty() || domain.len() > u8::MAX as usize {
        bail!("signing domain must be 1 to 255 bytes");
    }
    let mut out =
        Vec::with_capacity(SIGNING_LABEL.len() + 2 + 1 + domain.len() + 8 + message.len());
    out.extend_from_slice(SIGNING_LABEL);
    out.extend_from_slice(&alg.id().to_be_bytes());
    out.push(domain.len() as u8);
    out.extend_from_slice(domain.as_bytes());
    out.extend_from_slice(&(message.len() as u64).to_be_bytes());
    out.extend_from_slice(message);
    Ok(out)
}

/// A signing identity for one algorithm.
pub struct SigIdentity {
    alg: SigAlg,
    /// A handle: the provider holds the key (`src/provider.rs`).
    sk: KeyHandle,
    vk: Vec<u8>,
}

impl SigIdentity {
    /// Generate a fresh identity.
    ///
    /// A key of an algorithm the check at startup leaves out
    /// (SLH-DSA-SHAKE-256s: one signature takes about a second, far more on
    /// a small board) signs nothing before its own trial signature has
    /// verified (`signing::sign`). A key of the key store makes that trial
    /// when it is loaded; an identity made here makes it here, the same
    /// way, so it costs one signature more.
    pub fn generate(alg: SigAlg) -> Result<SigIdentity> {
        let provider = provider::current();
        let (sk, vk) = provider
            .generate_signing_key(alg.backend())
            .map_err(|e| anyhow!("{} keygen: {e:#}", alg.name()))?;
        if vk.len() != alg.vk_len() {
            bail!(
                "{} keygen returned a {}-byte verification key, expected {}",
                alg.name(),
                vk.len(),
                alg.vk_len()
            );
        }
        if provider
            .signature_algorithms_tried_with_the_key()
            .contains(&alg.backend())
        {
            const TRIAL: &[u8] = b"pqtg suite identity: a fresh key signs this once";
            let trial = signing::sign(&sk, TRIAL, SignSite::KeyFileCheck)
                .map_err(|e| anyhow!("{} trial signature: {e:#}", alg.name()))?;
            let verified = provider
                .verify(alg.backend(), &vk, TRIAL, &trial)
                .map_err(|e| anyhow!("{} trial signature: {e:#}", alg.name()))?;
            if !verified {
                bail!(
                    "{}: a fresh key's trial signature does not verify",
                    alg.name()
                );
            }
            // The key has signed and its signature has verified: the same
            // condition as for a key the key store loads.
            sk.mark_tried();
        }
        Ok(SigIdentity { alg, vk, sk })
    }

    pub fn alg(&self) -> SigAlg {
        self.alg
    }

    /// The verification key bytes.
    pub fn vk(&self) -> &[u8] {
        &self.vk
    }

    /// Sign `message` for `domain`. The algorithm and the domain are inside
    /// the signed bytes.
    ///
    /// The signature is made through `crate::signing::sign`, the one place
    /// PQTG signs, so a signing fault here stops the process like any other
    /// (see `src/signing.rs`).
    pub fn sign(&self, domain: &str, message: &[u8]) -> Result<Vec<u8>> {
        self.sign_at(domain, message, SignSite::SuiteSignature)
    }

    /// [`Self::sign`], for a caller inside the crate whose signature has a
    /// site of its own (`src/wire4.rs`).
    pub(crate) fn sign_at(&self, domain: &str, message: &[u8], site: SignSite) -> Result<Vec<u8>> {
        sign_with(&self.sk, self.alg, domain, message, site)
    }
}

/// Sign `message` for `domain` with `key`, a key of `alg` the provider
/// holds. The one function of this layer that signs: an identity made here
/// and a key of the key store both come through it.
///
/// Refused, with no signature made: a key of another algorithm than `alg`.
/// The signature must have the exact length of `alg`.
pub(crate) fn sign_with(
    key: &KeyHandle,
    alg: SigAlg,
    domain: &str,
    message: &[u8],
    site: SignSite,
) -> Result<Vec<u8>> {
    if key.algorithm() != alg.backend() {
        bail!("this key is not a {} key", alg.name());
    }
    let sig = signing::sign(key, &signed_bytes(alg, domain, message)?, site)?;
    if sig.len() != alg.sig_len() {
        bail!(
            "{} produced a {}-byte signature, expected {}",
            alg.name(),
            sig.len(),
            alg.sig_len()
        );
    }
    Ok(sig)
}

/// Verify `signature` on `message` for `domain`, made with `alg` under the
/// key `vk`. Returns `Ok(())` only for a valid signature; every other outcome
/// is an error, so a caller cannot mistake `Ok(false)` for success.
pub fn verify(
    alg: SigAlg,
    domain: &str,
    vk: &[u8],
    message: &[u8],
    signature: &[u8],
) -> Result<()> {
    if vk.len() != alg.vk_len() {
        bail!(
            "{} verification key is {} bytes, expected {}",
            alg.name(),
            vk.len(),
            alg.vk_len()
        );
    }
    if signature.len() != alg.sig_len() {
        bail!(
            "{} signature is {} bytes, expected {}",
            alg.name(),
            signature.len(),
            alg.sig_len()
        );
    }
    match provider::current().verify(
        alg.backend(),
        vk,
        &signed_bytes(alg, domain, message)?,
        signature,
    ) {
        Ok(true) => Ok(()),
        Ok(false) => bail!("{} signature does not verify", alg.name()),
        Err(e) => bail!("{} verify: {e:#}", alg.name()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn yes<T>(_: T) -> bool {
        true
    }

    #[test]
    fn identifiers_are_distinct_and_match_the_design() {
        assert_eq!(KemAlg::MlKem768.id(), 0x0111);
        assert_eq!(KemAlg::MlKem1024.id(), 0x0112);
        assert_eq!(SigAlg::Falcon512.id(), 0x0205);
        assert_eq!(SigAlg::MlDsa65.id(), 0x0211);
        assert_eq!(SigAlg::MlDsa87.id(), 0x0212);
        assert_eq!(Suite::Std3.id(), 0x1001);
        assert_eq!(Suite::Std5.id(), 0x1002);
        assert_eq!(Suite::Compact.id(), 0x1101);
        for s in Suite::ALL {
            assert_eq!(Suite::from_id(s.id()), Some(s));
            assert_eq!(Suite::from_name(s.name()).unwrap(), s);
        }
        for a in SigAlg::ALL {
            assert_eq!(SigAlg::from_id(a.id()).unwrap(), a);
        }
        // No number means two things, across the three kinds.
        let mut ids: Vec<u16> = Suite::ALL.iter().map(|s| s.id()).collect();
        ids.extend(SigAlg::ALL.iter().map(|a| a.id()));
        ids.extend(KemAlg::ALL.iter().map(|k| k.id()));
        let distinct: std::collections::BTreeSet<u16> = ids.iter().copied().collect();
        assert_eq!(distinct.len(), ids.len());
        for bad in [0x0000u16, 0x1003, 0x1100, 0x0211, 0x0212, 0x0112, 0xffff] {
            assert_eq!(Suite::from_id(bad), None, "{bad:#06x}");
        }
        for bad in [0x0000u16, 0x0111, 0x0112, 0x0213, 0x1001, 0x1002] {
            assert!(SigAlg::from_id(bad).is_err(), "{bad:#06x}");
        }
        assert!(
            SigAlg::from_id(0x0220).is_err(),
            "0x0220 is reserved for FN-DSA-512"
        );
        for bad in ["", "std-4", "std5", "STD-5", "standard"] {
            assert!(Suite::from_name(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn the_default_is_ml_dsa_87_with_ml_kem_1024_at_category_five() {
        assert_eq!(Suite::DEFAULT, Suite::Std5);
        assert_eq!(Suite::Std5.sig(), SigAlg::MlDsa87);
        assert_eq!(Suite::Std5.kem(), KemAlg::MlKem1024);
        assert_eq!(Suite::Std5.category(), 5);
        assert_eq!(Suite::Std5.profile(), Profile::Standard);
        // The lighter option of the same profile.
        assert_eq!(Suite::Std3.sig(), SigAlg::MlDsa65);
        assert_eq!(Suite::Std3.kem(), KemAlg::MlKem768);
        assert_eq!(Suite::Std3.category(), 3);
        assert_eq!(Suite::Std3.profile(), Profile::Standard);
        assert_eq!(
            Suite::Compact.category(),
            1,
            "Falcon-512 is the weaker part"
        );
        assert!(SigAlg::MlDsa87.is_final_standard());
        assert!(SigAlg::MlDsa65.is_final_standard());
        assert!(!SigAlg::Falcon512.is_final_standard());
        // A peer whose configuration names nothing gets the default suite
        // and no other: the lighter one has to be asked for.
        let p = PeerPolicy::default();
        assert_eq!(p.profile(), Profile::Standard);
        assert_eq!(p.suites(), &[Suite::Std5]);
        // The sizes of FIPS 203 and 204 for the default suite.
        assert_eq!(
            (KemAlg::MlKem1024.ek_len(), KemAlg::MlKem1024.ct_len()),
            (1568, 1568)
        );
        assert_eq!(KemAlg::MlKem1024.ss_len(), 32);
        assert_eq!(
            (SigAlg::MlDsa87.vk_len(), SigAlg::MlDsa87.sig_len()),
            (2592, 4627)
        );
    }

    #[test]
    fn a_policy_holds_one_profile_and_no_repeats() {
        PeerPolicy::new(Profile::Standard, &[Suite::Std5]).unwrap();
        PeerPolicy::new(Profile::Standard, &[Suite::Std3]).unwrap();
        PeerPolicy::new(Profile::Compact, &[Suite::Compact]).unwrap();
        // The two standard suites go together, in the order given.
        let both = PeerPolicy::new(Profile::Standard, &[Suite::Std5, Suite::Std3]).unwrap();
        assert_eq!(both.suites(), &[Suite::Std5, Suite::Std3]);
        let lighter_first =
            PeerPolicy::new(Profile::Standard, &[Suite::Std3, Suite::Std5]).unwrap();
        assert_eq!(lighter_first.suites(), &[Suite::Std3, Suite::Std5]);
        assert!(PeerPolicy::new(Profile::Standard, &[]).is_err());
        assert!(PeerPolicy::new(Profile::Standard, &[Suite::Std3, Suite::Compact]).is_err());
        assert!(PeerPolicy::new(Profile::Standard, &[Suite::Std5, Suite::Compact]).is_err());
        assert!(PeerPolicy::new(Profile::Compact, &[Suite::Std3]).is_err());
        assert!(PeerPolicy::new(Profile::Compact, &[Suite::Std5]).is_err());
        assert!(PeerPolicy::new(Profile::Standard, &[Suite::Std3, Suite::Std3]).is_err());
        assert!(PeerPolicy::new(Profile::Standard, &[Suite::Std5, Suite::Std5]).is_err());
    }

    #[test]
    fn offers_are_checked_for_shape() {
        assert_eq!(check_offer(&[0x1002]).unwrap(), Some(Profile::Standard));
        assert_eq!(check_offer(&[0x1001]).unwrap(), Some(Profile::Standard));
        assert_eq!(check_offer(&[0x1101]).unwrap(), Some(Profile::Compact));
        // unknown ids are skipped, not refused
        assert_eq!(
            check_offer(&[0x1fff, 0x1001]).unwrap(),
            Some(Profile::Standard)
        );
        // the two standard suites are one profile
        assert_eq!(
            check_offer(&[0x1002, 0x1001]).unwrap(),
            Some(Profile::Standard)
        );
        assert_eq!(check_offer(&[0x1fff]).unwrap(), None);
        assert!(check_offer(&[]).is_err());
        assert!(check_offer(&[0x1001; 2]).is_err(), "duplicate");
        assert!(check_offer(&[0x0000]).is_err(), "zero");
        assert!(check_offer(&[0x1001, 0x1101]).is_err(), "mixed profiles");
        assert!(check_offer(&[0x1002, 0x1101]).is_err(), "mixed profiles");
        let nine: Vec<u16> = (0x2001..0x200a).collect();
        assert!(check_offer(&nine).is_err(), "too long");
    }

    #[test]
    fn the_server_chooses_only_what_is_offered_and_available() {
        let standard = PeerPolicy::default();
        assert_eq!(
            choose_suite(&standard, &[0x1002], yes, yes).unwrap(),
            Suite::Std5
        );
        // extra unknown ids, in any position, change nothing
        for offer in [[0x1fffu16, 0x1002], [0x1002, 0x1fff]] {
            assert_eq!(
                choose_suite(&standard, &offer, yes, yes).unwrap(),
                Suite::Std5
            );
        }
        // a suite without a key share or without a server key is not chosen
        assert!(choose_suite(&standard, &[0x1002], |_| false, yes).is_err());
        assert!(choose_suite(&standard, &[0x1002], yes, |_| false).is_err());
        // nothing in common: only unknown ids, or only the lighter suite,
        // which the default policy does not list
        assert!(choose_suite(&standard, &[0x1fff], yes, yes).is_err());
        assert!(choose_suite(&standard, &[0x1001], yes, yes).is_err());
        assert!(choose_suite(&standard, &[0x1001, 0x1fff], yes, yes).is_err());
    }

    #[test]
    fn the_lighter_suite_is_chosen_only_where_the_policy_lists_it() {
        let only_5 = PeerPolicy::default();
        let both = PeerPolicy::new(Profile::Standard, &[Suite::Std5, Suite::Std3]).unwrap();
        let only_3 = PeerPolicy::new(Profile::Standard, &[Suite::Std3]).unwrap();
        // The server's order decides, never the order of the offer: a peer
        // that lists the lighter suite first still gets the stronger one.
        for offer in [[0x1002u16, 0x1001], [0x1001, 0x1002]] {
            assert_eq!(choose_suite(&both, &offer, yes, yes).unwrap(), Suite::Std5);
            assert_eq!(
                choose_suite(&only_5, &offer, yes, yes).unwrap(),
                Suite::Std5
            );
            assert_eq!(
                choose_suite(&only_3, &offer, yes, yes).unwrap(),
                Suite::Std3
            );
        }
        // A peer that offers the lighter suite alone gets it where the
        // policy lists it, and nothing where it does not.
        assert_eq!(
            choose_suite(&both, &[0x1001], yes, yes).unwrap(),
            Suite::Std3
        );
        assert!(choose_suite(&only_5, &[0x1001], yes, yes).is_err());
        assert!(choose_suite(&only_3, &[0x1002], yes, yes).is_err());
        // With both listed, the lighter suite is what is left when the
        // stronger one has no key share or no server key.
        let no_1024 = |k: KemAlg| k != KemAlg::MlKem1024;
        let no_87 = |a: SigAlg| a != SigAlg::MlDsa87;
        assert_eq!(
            choose_suite(&both, &[0x1002, 0x1001], no_1024, yes).unwrap(),
            Suite::Std3
        );
        assert_eq!(
            choose_suite(&both, &[0x1002, 0x1001], yes, no_87).unwrap(),
            Suite::Std3
        );
        // And where only the stronger one is listed, nothing is left.
        assert!(choose_suite(&only_5, &[0x1002, 0x1001], no_1024, yes).is_err());
        assert!(choose_suite(&only_5, &[0x1002, 0x1001], yes, no_87).is_err());
    }

    #[test]
    fn no_offer_moves_a_peer_out_of_its_profile_or_its_policy() {
        let only_5 = PeerPolicy::default();
        let both = PeerPolicy::new(Profile::Standard, &[Suite::Std5, Suite::Std3]).unwrap();
        let only_3 = PeerPolicy::new(Profile::Standard, &[Suite::Std3]).unwrap();
        let compact = PeerPolicy::new(Profile::Compact, &[Suite::Compact]).unwrap();
        // Every offer of one, two or three identifiers drawn from the known
        // suites and one unknown id.
        let ids = [0x1001u16, 0x1002, 0x1101, 0x1fff];
        let mut offers: Vec<Vec<u16>> = ids.iter().map(|i| vec![*i]).collect();
        for a in ids {
            for b in ids {
                if a != b {
                    offers.push(vec![a, b]);
                    for c in ids {
                        if c != a && c != b {
                            offers.push(vec![a, b, c]);
                        }
                    }
                }
            }
        }
        assert_eq!(offers.len(), 4 + 12 + 24);
        for offer in &offers {
            for policy in [&only_5, &both, &only_3, &compact] {
                if let Ok(s) = choose_suite(policy, offer, yes, yes) {
                    assert!(policy.suites().contains(&s), "{offer:04x?}");
                    assert_eq!(s.profile(), policy.profile(), "{offer:04x?}");
                    assert!(offer.contains(&s.id()), "{offer:04x?}");
                    // The first of the policy's suites that is offered.
                    let first = policy
                        .suites()
                        .iter()
                        .find(|p| offer.contains(&p.id()))
                        .unwrap();
                    assert_eq!(s, *first, "{offer:04x?}");
                }
            }
        }
        // The downgrade attempts themselves are refused.
        assert!(choose_suite(&only_5, &[0x1101], yes, yes).is_err());
        assert!(choose_suite(&only_5, &[0x1101, 0x1002], yes, yes).is_err());
        assert!(choose_suite(&both, &[0x1101, 0x1001], yes, yes).is_err());
        assert!(choose_suite(&compact, &[0x1001], yes, yes).is_err());
        assert!(choose_suite(&compact, &[0x1002], yes, yes).is_err());
    }

    #[test]
    fn the_client_accepts_only_a_suite_it_offered() {
        assert_eq!(
            check_chosen(&[0x1002, 0x1fff], 0x1002).unwrap(),
            Suite::Std5
        );
        assert_eq!(
            check_chosen(&[0x1001, 0x1fff], 0x1001).unwrap(),
            Suite::Std3
        );
        assert!(check_chosen(&[0x1001], 0x1101).is_err());
        assert!(check_chosen(&[0x1101], 0x1001).is_err());
        // The lighter suite is not accepted by a client that offered only
        // the stronger one, nor the other way round.
        assert!(check_chosen(&[0x1002], 0x1001).is_err());
        assert!(check_chosen(&[0x1001], 0x1002).is_err());
        assert!(
            check_chosen(&[0x1fff], 0x1fff).is_err(),
            "offered but unknown"
        );
    }

    #[test]
    fn each_algorithm_signs_and_verifies_with_the_documented_sizes() {
        for alg in SigAlg::ALL {
            let id = SigIdentity::generate(alg).unwrap();
            assert_eq!(id.vk().len(), alg.vk_len());
            // Several messages: the signature length must not vary.
            for n in 0u8..8 {
                let msg = [b"transcript".as_slice(), &[n]].concat();
                let sig = id.sign(DOMAIN_SERVER_TRANSCRIPT, &msg).unwrap();
                assert_eq!(sig.len(), alg.sig_len());
                verify(alg, DOMAIN_SERVER_TRANSCRIPT, id.vk(), &msg, &sig).unwrap();
            }
        }
    }

    #[test]
    fn a_key_signs_only_as_its_own_algorithm() {
        use crate::signing::sites;
        let id = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
        for claimed in [SigAlg::MlDsa87, SigAlg::Falcon512] {
            let (refused, signed) = sites::during(|| {
                sign_with(
                    &id.sk,
                    claimed,
                    DOMAIN_CLIENT_HELLO,
                    b"m",
                    SignSite::SuiteSignature,
                )
            });
            assert!(refused.is_err(), "signed as {}", claimed.name());
            assert!(signed.is_empty(), "a signature was made");
        }
        sign_with(
            &id.sk,
            SigAlg::MlDsa65,
            DOMAIN_CLIENT_HELLO,
            b"m",
            SignSite::SuiteSignature,
        )
        .unwrap();
    }

    #[test]
    fn signing_goes_through_the_chokepoint_and_names_its_site() {
        use crate::signing::sites;
        for alg in SigAlg::ALL {
            let id = SigIdentity::generate(alg).unwrap();
            let (sig, s) = sites::during(|| id.sign(DOMAIN_CLIENT_HELLO, b"m"));
            sig.unwrap();
            assert_eq!(s, vec![SignSite::SuiteSignature]);
        }
    }

    #[test]
    fn a_changed_message_domain_algorithm_or_key_does_not_verify() {
        for alg in SigAlg::ALL {
            let id = SigIdentity::generate(alg).unwrap();
            let other_key = SigIdentity::generate(alg).unwrap();
            let sig = id.sign(DOMAIN_CLIENT_HELLO, b"hello").unwrap();
            verify(alg, DOMAIN_CLIENT_HELLO, id.vk(), b"hello", &sig).unwrap();
            assert!(verify(alg, DOMAIN_CLIENT_HELLO, id.vk(), b"hellp", &sig).is_err());
            assert!(verify(alg, DOMAIN_SERVER_TRANSCRIPT, id.vk(), b"hello", &sig).is_err());
            assert!(verify(alg, DOMAIN_CLIENT_HELLO, other_key.vk(), b"hello", &sig).is_err());
            for other in SigAlg::ALL {
                if other != alg {
                    assert!(verify(other, DOMAIN_CLIENT_HELLO, id.vk(), b"hello", &sig).is_err());
                }
            }
        }
    }

    #[test]
    fn malformed_keys_and_signatures_are_refused_before_any_cryptography() {
        for alg in SigAlg::ALL {
            let id = SigIdentity::generate(alg).unwrap();
            let sig = id.sign(DOMAIN_CLIENT_HELLO, b"m").unwrap();
            let mut short_vk = id.vk().to_vec();
            short_vk.pop();
            assert!(verify(alg, DOMAIN_CLIENT_HELLO, &short_vk, b"m", &sig).is_err());
            assert!(verify(alg, DOMAIN_CLIENT_HELLO, id.vk(), b"m", &[]).is_err());
            let mut long_sig = sig.clone();
            long_sig.push(0);
            assert!(verify(alg, DOMAIN_CLIENT_HELLO, id.vk(), b"m", &long_sig).is_err());
            let mut flipped = sig.clone();
            let mid = flipped.len() / 2;
            flipped[mid] ^= 0x01;
            assert!(verify(alg, DOMAIN_CLIENT_HELLO, id.vk(), b"m", &flipped).is_err());
        }
    }

    #[test]
    fn signed_bytes_separate_algorithm_domain_and_message() {
        let a = signed_bytes(SigAlg::MlDsa65, "d", b"m").unwrap();
        assert!(a.starts_with(SIGNING_LABEL));
        assert_ne!(a, signed_bytes(SigAlg::Falcon512, "d", b"m").unwrap());
        assert_ne!(a, signed_bytes(SigAlg::MlDsa87, "d", b"m").unwrap());
        assert_ne!(a, signed_bytes(SigAlg::MlDsa65, "e", b"m").unwrap());
        assert_ne!(a, signed_bytes(SigAlg::MlDsa65, "d", b"n").unwrap());
        // length prefixes: moving a byte between domain and message changes the bytes
        assert_ne!(
            signed_bytes(SigAlg::MlDsa65, "ab", b"c").unwrap(),
            signed_bytes(SigAlg::MlDsa65, "a", b"bc").unwrap()
        );
        assert!(signed_bytes(SigAlg::MlDsa65, "", b"m").is_err());
        assert!(signed_bytes(SigAlg::MlDsa65, &"x".repeat(256), b"m").is_err());
    }

    #[test]
    fn a_standard_peer_is_not_reachable_with_a_falcon_key() {
        // The attacker holds a valid Falcon identity and presents it to a
        // peer whose policy is standard.
        let policy = PeerPolicy::default();
        let attacker = SigIdentity::generate(SigAlg::Falcon512).unwrap();
        // Offering the compact suite is refused by the choice rule.
        assert!(choose_suite(&policy, &[Suite::Compact.id()], yes, yes).is_err());
        // Offering the default suite and signing with Falcon fails at
        // verification: the suite's algorithm is ML-DSA-87, and the key has
        // the wrong length.
        let suite = choose_suite(&policy, &[Suite::DEFAULT.id()], yes, yes).unwrap();
        assert_eq!(suite.sig(), SigAlg::MlDsa87);
        let sig = attacker.sign(DOMAIN_CLIENT_HELLO, b"hello").unwrap();
        assert!(verify(
            suite.sig(),
            DOMAIN_CLIENT_HELLO,
            attacker.vk(),
            b"hello",
            &sig
        )
        .is_err());
    }

    /// The same inside the standard profile: a peer whose policy lists the
    /// default suite alone is not reachable with an ML-DSA-65 key, by either
    /// way in.
    #[test]
    fn a_peer_of_the_default_suite_is_not_reachable_with_an_ml_dsa_65_key() {
        let policy = PeerPolicy::default();
        let attacker = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
        // Offering the lighter suite, alone or with unknown identifiers, is
        // refused by the choice rule: the policy does not list it.
        assert!(choose_suite(&policy, &[Suite::Std3.id()], yes, yes).is_err());
        assert!(choose_suite(&policy, &[0x1fff, Suite::Std3.id()], yes, yes).is_err());
        // Offering both gets the default suite, whatever the order.
        for offer in [[0x1001u16, 0x1002], [0x1002, 0x1001]] {
            let suite = choose_suite(&policy, &offer, yes, yes).unwrap();
            assert_eq!(suite, Suite::Std5);
        }
        // And signing with the ML-DSA-65 key fails at verification under
        // the default suite's algorithm: the key has the wrong length, and
        // so has the signature.
        let suite = choose_suite(&policy, &[Suite::DEFAULT.id()], yes, yes).unwrap();
        let sig = attacker.sign(DOMAIN_CLIENT_HELLO, b"hello").unwrap();
        let refused = verify(
            suite.sig(),
            DOMAIN_CLIENT_HELLO,
            attacker.vk(),
            b"hello",
            &sig,
        )
        .unwrap_err();
        assert!(
            refused
                .to_string()
                .contains("ML-DSA-87 verification key is 1952 bytes, expected 2592"),
            "{refused}"
        );
        // A signature of the right algorithm made for the other suite's
        // algorithm identifier does not verify either: the identifier is
        // inside the signed bytes.
        let own = SigIdentity::generate(SigAlg::MlDsa87).unwrap();
        let as_65 = signed_bytes(SigAlg::MlDsa65, DOMAIN_CLIENT_HELLO, b"hello").unwrap();
        let as_87 = signed_bytes(SigAlg::MlDsa87, DOMAIN_CLIENT_HELLO, b"hello").unwrap();
        assert_ne!(as_65, as_87);
        let sig = own.sign(DOMAIN_CLIENT_HELLO, b"hello").unwrap();
        verify(
            SigAlg::MlDsa87,
            DOMAIN_CLIENT_HELLO,
            own.vk(),
            b"hello",
            &sig,
        )
        .unwrap();
        assert!(verify(
            SigAlg::MlDsa65,
            DOMAIN_CLIENT_HELLO,
            own.vk(),
            b"hello",
            &sig
        )
        .is_err());
    }
}
