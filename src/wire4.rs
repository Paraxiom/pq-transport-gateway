//! Wire 4.0, first part: the two hello messages, what each end signs, and
//! the key schedule.
//!
//! This is the handshake of `docs/design/ALGORITHM-PROFILES-2026-11-09.md`
//! (section 4.3), in which the suite is offered, chosen and signed: the
//! client offers suites of one profile, the server picks one
//! (`suite::choose_suite`), and both signatures cover the offer and the
//! choice. With the default suite the client and the server sign with
//! ML-DSA-87 and exchange a key with ML-KEM-1024.
//!
//! **A gateway speaks it when its `proxy.versions` lists `"4.0"`**
//! (`ProxyServer::handshake_v4`, since 18 November 2026); it is off unless
//! listed. This module itself has no socket, no clock and no registry of
//! clients. It gives the bytes of each message, the digests, the signatures
//! and the keys, all of it matched against a second implementation
//! (`tests/vectors/gen_kdf_vectors.py`, `tests/wire4_kat.rs`). The order of
//! each end's checks is in `src/handshake4.rs`, the session in
//! `src/session4.rs`, and a client as a command in `src/client4.rs`.
//!
//! # Bytes
//!
//! A hello travels as one frame, like the hellos of today. Inside it every
//! integer is big-endian and every field of variable length is behind its
//! length on 2 bytes (`docs/KEY-SCHEDULE.md`, section 14, has the tables).
//! The messages are not written with `bincode`, so a client in another
//! language needs only the tables.
//!
//! The first 11 bytes are fixed: [`PREFIX`]. They are what a gateway of
//! today reads as the version string `"4.0"`, so the version check that
//! tells 2.1 from 3.2 also tells 4.0 apart, and an older gateway refuses a
//! 4.0 hello at that check and nowhere later.
//!
//! An encoding is unique: [`ClientHelloV4::decode`] and
//! [`ServerHelloV4::decode`] refuse anything that would not encode back to
//! the same bytes (a length that is not the algorithm's, a byte after the
//! end, a flag that is neither 0 nor 1). That is what lets each end sign the
//! bytes as they travel.
//!
//! # What is signed
//!
//! ```text
//! hello_digest = H(D[gateway/v4/client-hello], hello bytes without hello_sig)
//! hello_sig    = Sign(client key, signed_bytes(client alg,
//!                     "gateway/v4/client-hello", hello_digest))
//! transcript   = H(D[gateway/v4/transcript], hello_digest, hello_sig,
//!                  server hello bytes without transcript_sig)
//! transcript_sig = Sign(server key, signed_bytes(suite's alg,
//!                     "gateway/v4/server-transcript", transcript))
//! ```
//!
//! Both sets of bytes start with the version, so both versions are under
//! the server's signature. `suite::signed_bytes` puts the algorithm and the
//! purpose inside what is signed.
//!
//! # Keys (key derivation `0x0401`)
//!
//! ```text
//! salt  = H(D[gateway/v4/salt], transcript)
//! Z     = kem_ss                     in PqcOnly
//!       = kem_ss || QKD key bytes    in Hybrid
//! K     = HMAC-SHA3-256(key = salt, message = Z)
//! B(i)  = HMAC-SHA3-256(K, be32(i) || D[gateway/v4/keys] || 0x00
//!                           || transcript || be32(512))      i = 1, 2
//! k_c2s = B(1)        k_s2c = B(2)
//! ```
//!
//! The shape is the two-step method of SP 800-56C Rev. 2 with the counter
//! mode of SP 800-108. Whether an evaluation lab accepts this exact form is
//! not known (open question 7 of the design). No message of a session
//! carries a signature: a frame is authentic because only the two ends of
//! the signed handshake hold these keys.

use crate::crypto::DirectionKeys;
use crate::kdf;
use crate::keystore::{KeyAlg, Role, StoredKey};
use crate::provider::{self, KemKeyHandle, KeyHandle, SharedSecret};
use crate::proxy::KeyMode;
use crate::qkd_client::MAX_SAE_ID_BYTES;
use crate::signing::SignSite;
use crate::suite::{
    self, KemAlg, SigAlg, SigIdentity, Suite, DOMAIN_CLIENT_HELLO, DOMAIN_SERVER_TRANSCRIPT,
    MAX_OFFER,
};
use anyhow::{anyhow, bail, Result};
use zeroize::Zeroize;

/// The version this module speaks.
pub const WIRE_4_0: &str = "4.0";

/// The first 11 bytes of both hellos: the length 3 on 8 bytes, least
/// significant first, then `"4.0"`. A gateway of today reads its hellos with
/// `bincode`, which writes a string that way, so its version check reads
/// these bytes as the version `"4.0"`.
pub const PREFIX: [u8; 11] = [3, 0, 0, 0, 0, 0, 0, 0, b'4', b'.', b'0'];

/// The identifier of this key schedule (design, section 4.1).
pub const KDF_ID: u16 = 0x0401;

/// The largest hello of wire 4.0, in bytes: 64 KiB.
///
/// The earlier wire versions hold a hello to 16 KiB, and so did this one
/// until the hash profile: one SLH-DSA-SHAKE-128f signature is 17,088
/// bytes and one SLH-DSA-SHAKE-256s signature 29,792, so a hello signed
/// with either does not fit in 16 KiB. The largest hello a suite of this
/// build makes is 51,604 bytes, signed with SLH-DSA-SHAKE-256f
/// (`the_hellos_have_the_sizes_the_tables_give`).
///
/// The cost: this is what a peer can make a gateway hold before it has
/// shown who it is, four times what it could before. A gateway that does
/// not speak wire 4.0 keeps the limit of 16 KiB.
pub const MAX_HELLO_BYTES: usize = 64 * 1024;

/// The longest QKD key identifier, in bytes. ETSI GS QKD 014 key
/// identifiers are UUIDs, 36 characters as text.
pub const MAX_KEY_ID_BYTES: usize = 64;

/// The longest key share of a key encapsulation algorithm this build does
/// not know. Such a share is carried, signed and not used.
pub const MAX_UNKNOWN_SHARE_BYTES: usize = 4096;

/// Why a message is refused, or cannot be written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WireError {
    /// The bytes do not start with [`PREFIX`].
    NotWire4,
    /// The bytes end inside the field named.
    Truncated(&'static str),
    /// Bytes follow the last field.
    TrailingBytes(usize),
    /// A field's length is not the one its algorithm sets, or is over its
    /// limit.
    Length {
        field: &'static str,
        got: usize,
        expected: usize,
    },
    /// The offer has no suite or more than [`MAX_OFFER`].
    OfferSize(usize),
    /// There is no key share, or more than [`MAX_OFFER`].
    ShareCount(usize),
    /// Two key shares are for the same algorithm.
    DuplicateShare(u16),
    /// An identifier that is zero.
    ZeroIdentifier(&'static str),
    /// The client's signature algorithm is not one this build knows.
    UnknownSignatureAlgorithm(u16),
    /// The server's suite is not one this build knows. A client offers only
    /// suites it knows, so it never has to accept one it does not.
    UnknownSuite(u16),
    /// A byte that must be 0 or 1 is neither.
    Flag { field: &'static str, got: u8 },
    /// A text field is not UTF-8.
    NotText(&'static str),
    /// The key mode and the QKD fields disagree: PqcOnly goes with an empty
    /// key identifier and a key length of 0, Hybrid with neither.
    ModeFields,
}

impl std::fmt::Display for WireError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WireError::NotWire4 => write!(f, "not a wire 4.0 message"),
            WireError::Truncated(field) => write!(f, "the message ends inside {field}"),
            WireError::TrailingBytes(n) => write!(f, "{n} bytes follow the last field"),
            WireError::Length {
                field,
                got,
                expected,
            } => write!(f, "{field} is {got} bytes, expected {expected}"),
            WireError::OfferSize(n) => {
                write!(f, "an offer has 1 to {MAX_OFFER} suites, got {n}")
            }
            WireError::ShareCount(n) => {
                write!(f, "a hello has 1 to {MAX_OFFER} key shares, got {n}")
            }
            WireError::DuplicateShare(id) => {
                write!(f, "two key shares for algorithm 0x{id:04x}")
            }
            WireError::ZeroIdentifier(field) => write!(f, "{field} is 0x0000"),
            WireError::UnknownSignatureAlgorithm(id) => {
                write!(f, "unknown signature algorithm 0x{id:04x}")
            }
            WireError::UnknownSuite(id) => write!(f, "unknown suite 0x{id:04x}"),
            WireError::Flag { field, got } => {
                write!(f, "{field} is 0x{got:02x}, expected 0x00 or 0x01")
            }
            WireError::NotText(field) => write!(f, "{field} is not UTF-8"),
            WireError::ModeFields => write!(f, "the key mode and the QKD key fields disagree"),
        }
    }
}

impl std::error::Error for WireError {}

/// The key store's name for a handshake signature algorithm.
pub(crate) const fn key_alg(algorithm: SigAlg) -> KeyAlg {
    match algorithm {
        SigAlg::MlDsa87 => KeyAlg::MlDsa87,
        SigAlg::MlDsa65 => KeyAlg::MlDsa65,
        SigAlg::Falcon512 => KeyAlg::Falcon512,
        SigAlg::SlhDsaShake256s => KeyAlg::SlhDsaShake256s,
        SigAlg::SlhDsaShake128f => KeyAlg::SlhDsaShake128f,
        SigAlg::SlhDsaShake256f => KeyAlg::SlhDsaShake256f,
    }
}

/// The handshake signature algorithm a key of the key store is of, when it
/// is one.
pub(crate) const fn sig_alg(algorithm: KeyAlg) -> Option<SigAlg> {
    match algorithm {
        KeyAlg::MlDsa87 => Some(SigAlg::MlDsa87),
        KeyAlg::MlDsa65 => Some(SigAlg::MlDsa65),
        KeyAlg::Falcon512 => Some(SigAlg::Falcon512),
        KeyAlg::SlhDsaShake256s => Some(SigAlg::SlhDsaShake256s),
        KeyAlg::SlhDsaShake128f => Some(SigAlg::SlhDsaShake128f),
        KeyAlg::SlhDsaShake256f => Some(SigAlg::SlhDsaShake256f),
    }
}

// ── Reading and writing ────────────────────────────────────────────────────

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    /// A reader placed after the prefix, which must be there.
    fn after_prefix(bytes: &'a [u8]) -> Result<Reader<'a>, WireError> {
        if bytes.len() < PREFIX.len() || bytes[..PREFIX.len()] != PREFIX {
            return Err(WireError::NotWire4);
        }
        Ok(Reader {
            bytes,
            at: PREFIX.len(),
        })
    }

    fn take(&mut self, n: usize, field: &'static str) -> Result<&'a [u8], WireError> {
        let end = self
            .at
            .checked_add(n)
            .filter(|end| *end <= self.bytes.len())
            .ok_or(WireError::Truncated(field))?;
        let out = &self.bytes[self.at..end];
        self.at = end;
        Ok(out)
    }

    fn u8(&mut self, field: &'static str) -> Result<u8, WireError> {
        Ok(self.take(1, field)?[0])
    }

    fn be16(&mut self, field: &'static str) -> Result<u16, WireError> {
        let b = self.take(2, field)?;
        Ok(u16::from_be_bytes([b[0], b[1]]))
    }

    fn be32(&mut self, field: &'static str) -> Result<u32, WireError> {
        let b = self.take(4, field)?;
        Ok(u32::from_be_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn be64(&mut self, field: &'static str) -> Result<u64, WireError> {
        let b = self.take(8, field)?;
        let mut a = [0u8; 8];
        a.copy_from_slice(b);
        Ok(u64::from_be_bytes(a))
    }

    fn array32(&mut self, field: &'static str) -> Result<[u8; 32], WireError> {
        let mut a = [0u8; 32];
        a.copy_from_slice(self.take(32, field)?);
        Ok(a)
    }

    /// A field behind its 2-byte length.
    fn var(&mut self, field: &'static str) -> Result<&'a [u8], WireError> {
        let n = self.be16(field)? as usize;
        self.take(n, field)
    }

    fn text(&mut self, field: &'static str) -> Result<String, WireError> {
        String::from_utf8(self.var(field)?.to_vec()).map_err(|_| WireError::NotText(field))
    }

    fn flag(&mut self, field: &'static str) -> Result<bool, WireError> {
        match self.u8(field)? {
            0 => Ok(false),
            1 => Ok(true),
            got => Err(WireError::Flag { field, got }),
        }
    }

    fn finish(self) -> Result<(), WireError> {
        match self.bytes.len() - self.at {
            0 => Ok(()),
            n => Err(WireError::TrailingBytes(n)),
        }
    }
}

/// Write a field behind its 2-byte length. The caller has checked that it
/// fits.
fn put_var(out: &mut Vec<u8>, field: &[u8]) {
    out.extend_from_slice(&(field.len() as u16).to_be_bytes());
    out.extend_from_slice(field);
}

fn exact(field: &'static str, got: usize, expected: usize) -> Result<(), WireError> {
    if got == expected {
        Ok(())
    } else {
        Err(WireError::Length {
            field,
            got,
            expected,
        })
    }
}

/// `got` is at most `limit`. The error names the limit as what was expected.
fn at_most(field: &'static str, got: usize, limit: usize) -> Result<(), WireError> {
    if got <= limit {
        Ok(())
    } else {
        Err(WireError::Length {
            field,
            got,
            expected: limit,
        })
    }
}

// ── The client's hello ─────────────────────────────────────────────────────

/// One key share of a hello: an encapsulation key, and the algorithm it is
/// for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KemShare {
    pub kem_id: u16,
    pub ek: Vec<u8>,
}

/// The client's hello.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClientHelloV4 {
    pub client_random: [u8; 32],
    /// The client's clock, in seconds since 1970-01-01 00:00:00 UTC.
    pub timestamp: u64,
    /// The install identifier of the gateway the client means to reach
    /// (`keystore::KeyStore::install_id`). A hello recorded on its way to
    /// one gateway is refused by every other.
    pub target: [u8; 32],
    /// The suites the client offers, in its order: 1 to [`MAX_OFFER`]
    /// identifiers. An identifier this build does not know is carried and
    /// signed like the others.
    pub offered_suites: Vec<u16>,
    /// One key share for each key encapsulation algorithm of the offer.
    pub kem_shares: Vec<KemShare>,
    pub client_sig_alg: SigAlg,
    pub client_vk: Vec<u8>,
    /// The size of the key the client will ask for, in bytes.
    pub requested_key_size: u32,
    /// The SAE ID the client is registered as at its key manager. Empty: it
    /// has none, and gets no QKD key.
    pub client_sae_id: String,
    /// Whether the client can fetch a QKD key from a key manager that
    /// shares keys with the gateway's.
    pub qkd_capable: bool,
    /// The client's signature ([`Self::sign`]). Empty until then.
    pub hello_sig: Vec<u8>,
}

impl ClientHelloV4 {
    /// What every field must satisfy, the signature apart.
    fn check_unsigned(&self) -> Result<(), WireError> {
        let n = self.offered_suites.len();
        if n == 0 || n > MAX_OFFER {
            return Err(WireError::OfferSize(n));
        }
        let n = self.kem_shares.len();
        if n == 0 || n > MAX_OFFER {
            return Err(WireError::ShareCount(n));
        }
        for (i, share) in self.kem_shares.iter().enumerate() {
            if share.kem_id == 0 {
                return Err(WireError::ZeroIdentifier("a key share's algorithm"));
            }
            if self.kem_shares[..i]
                .iter()
                .any(|s| s.kem_id == share.kem_id)
            {
                return Err(WireError::DuplicateShare(share.kem_id));
            }
            match KemAlg::from_id(share.kem_id) {
                Some(kem) => exact("a key share", share.ek.len(), kem.ek_len())?,
                None => {
                    if share.ek.is_empty() {
                        return Err(WireError::Length {
                            field: "a key share",
                            got: 0,
                            expected: 1,
                        });
                    }
                    at_most("a key share", share.ek.len(), MAX_UNKNOWN_SHARE_BYTES)?;
                }
            }
        }
        exact(
            "client_vk",
            self.client_vk.len(),
            self.client_sig_alg.vk_len(),
        )?;
        at_most("client_sae_id", self.client_sae_id.len(), MAX_SAE_ID_BYTES)
    }

    /// The hello without its signature: the bytes the client signs.
    pub fn unsigned_bytes(&self) -> Result<Vec<u8>, WireError> {
        self.check_unsigned()?;
        let mut out = Vec::with_capacity(self.encoded_len());
        out.extend_from_slice(&PREFIX);
        out.extend_from_slice(&self.client_random);
        out.extend_from_slice(&self.timestamp.to_be_bytes());
        out.extend_from_slice(&self.target);
        out.push(self.offered_suites.len() as u8);
        for id in &self.offered_suites {
            out.extend_from_slice(&id.to_be_bytes());
        }
        out.push(self.kem_shares.len() as u8);
        for share in &self.kem_shares {
            out.extend_from_slice(&share.kem_id.to_be_bytes());
            put_var(&mut out, &share.ek);
        }
        out.extend_from_slice(&self.client_sig_alg.id().to_be_bytes());
        put_var(&mut out, &self.client_vk);
        out.extend_from_slice(&self.requested_key_size.to_be_bytes());
        put_var(&mut out, self.client_sae_id.as_bytes());
        out.push(self.qkd_capable as u8);
        Ok(out)
    }

    /// The length of [`Self::encode`], for a hello that is signed.
    pub fn encoded_len(&self) -> usize {
        PREFIX.len()
            + 32
            + 8
            + 32
            + 1
            + 2 * self.offered_suites.len()
            + 1
            + self
                .kem_shares
                .iter()
                .map(|s| 2 + 2 + s.ek.len())
                .sum::<usize>()
            + 2
            + 2
            + self.client_vk.len()
            + 4
            + 2
            + self.client_sae_id.len()
            + 1
            + 2
            + self.client_sig_alg.sig_len()
    }

    /// The hello as it travels. Refuses a hello that is not signed.
    pub fn encode(&self) -> Result<Vec<u8>, WireError> {
        let mut out = self.unsigned_bytes()?;
        exact(
            "hello_sig",
            self.hello_sig.len(),
            self.client_sig_alg.sig_len(),
        )?;
        put_var(&mut out, &self.hello_sig);
        Ok(out)
    }

    /// Read a hello. Refused: anything [`Self::encode`] would not have
    /// written.
    pub fn decode(bytes: &[u8]) -> Result<ClientHelloV4, WireError> {
        let mut r = Reader::after_prefix(bytes)?;
        let client_random = r.array32("client_random")?;
        let timestamp = r.be64("timestamp")?;
        let target = r.array32("target")?;
        let n = r.u8("the offer")? as usize;
        if n == 0 || n > MAX_OFFER {
            return Err(WireError::OfferSize(n));
        }
        let mut offered_suites = Vec::with_capacity(n);
        for _ in 0..n {
            offered_suites.push(r.be16("the offer")?);
        }
        let n = r.u8("the key shares")? as usize;
        if n == 0 || n > MAX_OFFER {
            return Err(WireError::ShareCount(n));
        }
        let mut kem_shares = Vec::with_capacity(n);
        for _ in 0..n {
            let kem_id = r.be16("a key share")?;
            let ek = r.var("a key share")?.to_vec();
            kem_shares.push(KemShare { kem_id, ek });
        }
        let alg_id = r.be16("client_sig_alg")?;
        let client_sig_alg =
            SigAlg::from_id(alg_id).map_err(|_| WireError::UnknownSignatureAlgorithm(alg_id))?;
        let client_vk = r.var("client_vk")?.to_vec();
        let requested_key_size = r.be32("requested_key_size")?;
        let client_sae_id = r.text("client_sae_id")?;
        let qkd_capable = r.flag("qkd_capable")?;
        let hello_sig = r.var("hello_sig")?.to_vec();
        r.finish()?;
        let hello = ClientHelloV4 {
            client_random,
            timestamp,
            target,
            offered_suites,
            kem_shares,
            client_sig_alg,
            client_vk,
            requested_key_size,
            client_sae_id,
            qkd_capable,
            hello_sig,
        };
        hello.check_unsigned()?;
        exact(
            "hello_sig",
            hello.hello_sig.len(),
            hello.client_sig_alg.sig_len(),
        )?;
        Ok(hello)
    }

    /// The digest the client signs: every field except the signature.
    pub fn digest(&self) -> Result<[u8; 32], WireError> {
        Ok(kdf::hash(
            &kdf::GATEWAY_V4_CLIENT_HELLO,
            &[&self.unsigned_bytes()?],
        ))
    }

    /// The key share for `kem`, when the hello carries one.
    pub fn share_for(&self, kem: KemAlg) -> Option<&[u8]> {
        self.kem_shares
            .iter()
            .find(|s| s.kem_id == kem.id())
            .map(|s| s.ek.as_slice())
    }

    /// Client side: sign the hello with the identity whose key it carries.
    /// Refused: an identity of another algorithm or with another key than
    /// the hello names.
    pub fn sign(&mut self, identity: &SigIdentity) -> Result<()> {
        if identity.alg() != self.client_sig_alg || identity.vk() != self.client_vk.as_slice() {
            bail!("the hello does not carry the key of the identity that signs it");
        }
        let digest = self.digest()?;
        self.hello_sig =
            identity.sign_at(DOMAIN_CLIENT_HELLO, &digest, SignSite::GatewayV4ClientHello)?;
        Ok(())
    }

    /// Client side: sign the hello with a `gateway-client` key of the key
    /// store. Refused, with no signature made: a key of another role, of
    /// another algorithm, or another key than the hello carries.
    pub fn sign_with_key(&mut self, key: &StoredKey) -> Result<()> {
        if key.role != Role::GatewayClient {
            bail!(
                "a {} key does not sign a client's hello: a key has one role (key {})",
                key.role.name(),
                key.printed_fingerprint()
            );
        }
        if key.algorithm != key_alg(self.client_sig_alg) || key.public != self.client_vk {
            bail!("the hello does not carry the key of the key that signs it");
        }
        let digest = self.digest()?;
        self.hello_sig = suite::sign_with(
            key.handle(),
            self.client_sig_alg,
            DOMAIN_CLIENT_HELLO,
            &digest,
            SignSite::GatewayV4ClientHello,
        )?;
        Ok(())
    }

    /// Server side: the hello's signature verifies under the hello's own
    /// key. That the key is one the gateway lets in is for the caller to
    /// have checked first.
    pub fn verify_sig(&self) -> Result<()> {
        suite::verify(
            self.client_sig_alg,
            DOMAIN_CLIENT_HELLO,
            &self.client_vk,
            &self.digest()?,
            &self.hello_sig,
        )
    }
}

// ── The server's hello ─────────────────────────────────────────────────────

/// The server's hello.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServerHelloV4 {
    pub server_random: [u8; 32],
    /// The suite the server chose from the client's offer.
    pub chosen_suite: Suite,
    /// The server's key of the suite's signature algorithm.
    pub server_vk: Vec<u8>,
    /// The ciphertext to the client's key share of the suite's algorithm.
    pub kem_ciphertext: Vec<u8>,
    /// On the wire one byte, 0x00 PqcOnly or 0x01 Hybrid, and the same byte
    /// under the signature.
    pub key_mode: KeyMode,
    /// The identifier of the QKD key the client fetches from its key
    /// manager. Empty in PqcOnly.
    pub qkd_key_id: String,
    /// The gateway's SAE ID, for the client's request to its key manager.
    pub master_sae_id: String,
    /// The length of the QKD key, in bytes. 0 in PqcOnly.
    pub qkd_key_len: u32,
    /// The serial number of the policy the server runs. It never goes down:
    /// a client that sees a lower one than before raises an alarm. 0 until
    /// the gateway has signed policy changes.
    pub policy_serial: u64,
    /// The server's signature ([`Self::sign`]). Empty until then.
    pub transcript_sig: Vec<u8>,
}

impl ServerHelloV4 {
    fn check_unsigned(&self) -> Result<(), WireError> {
        exact(
            "server_vk",
            self.server_vk.len(),
            self.chosen_suite.sig().vk_len(),
        )?;
        exact(
            "kem_ciphertext",
            self.kem_ciphertext.len(),
            self.chosen_suite.kem().ct_len(),
        )?;
        at_most("qkd_key_id", self.qkd_key_id.len(), MAX_KEY_ID_BYTES)?;
        at_most("master_sae_id", self.master_sae_id.len(), MAX_SAE_ID_BYTES)?;
        let hybrid = !self.qkd_key_id.is_empty() && self.qkd_key_len != 0;
        let pqc_only = self.qkd_key_id.is_empty() && self.qkd_key_len == 0;
        match self.key_mode {
            KeyMode::Hybrid if hybrid => Ok(()),
            KeyMode::PqcOnly if pqc_only => Ok(()),
            _ => Err(WireError::ModeFields),
        }
    }

    /// The hello without its signature: the bytes the transcript covers.
    pub fn unsigned_bytes(&self) -> Result<Vec<u8>, WireError> {
        self.check_unsigned()?;
        let mut out = Vec::with_capacity(self.encoded_len());
        out.extend_from_slice(&PREFIX);
        out.extend_from_slice(&self.server_random);
        out.extend_from_slice(&self.chosen_suite.id().to_be_bytes());
        put_var(&mut out, &self.server_vk);
        put_var(&mut out, &self.kem_ciphertext);
        out.push(self.key_mode.wire_byte());
        put_var(&mut out, self.qkd_key_id.as_bytes());
        put_var(&mut out, self.master_sae_id.as_bytes());
        out.extend_from_slice(&self.qkd_key_len.to_be_bytes());
        out.extend_from_slice(&self.policy_serial.to_be_bytes());
        Ok(out)
    }

    /// The length of [`Self::encode`], for a hello that is signed.
    pub fn encoded_len(&self) -> usize {
        PREFIX.len()
            + 32
            + 2
            + 2
            + self.server_vk.len()
            + 2
            + self.kem_ciphertext.len()
            + 1
            + 2
            + self.qkd_key_id.len()
            + 2
            + self.master_sae_id.len()
            + 4
            + 8
            + 2
            + self.chosen_suite.sig().sig_len()
    }

    /// The hello as it travels. Refuses a hello that is not signed.
    pub fn encode(&self) -> Result<Vec<u8>, WireError> {
        let mut out = self.unsigned_bytes()?;
        exact(
            "transcript_sig",
            self.transcript_sig.len(),
            self.chosen_suite.sig().sig_len(),
        )?;
        put_var(&mut out, &self.transcript_sig);
        Ok(out)
    }

    /// Read a hello. Refused: anything [`Self::encode`] would not have
    /// written, and a suite this build does not know.
    pub fn decode(bytes: &[u8]) -> Result<ServerHelloV4, WireError> {
        let mut r = Reader::after_prefix(bytes)?;
        let server_random = r.array32("server_random")?;
        let suite_id = r.be16("chosen_suite")?;
        let chosen_suite = Suite::from_id(suite_id).ok_or(WireError::UnknownSuite(suite_id))?;
        let server_vk = r.var("server_vk")?.to_vec();
        let kem_ciphertext = r.var("kem_ciphertext")?.to_vec();
        let key_mode = if r.flag("key_mode")? {
            KeyMode::Hybrid
        } else {
            KeyMode::PqcOnly
        };
        let qkd_key_id = r.text("qkd_key_id")?;
        let master_sae_id = r.text("master_sae_id")?;
        let qkd_key_len = r.be32("qkd_key_len")?;
        let policy_serial = r.be64("policy_serial")?;
        let transcript_sig = r.var("transcript_sig")?.to_vec();
        r.finish()?;
        let hello = ServerHelloV4 {
            server_random,
            chosen_suite,
            server_vk,
            kem_ciphertext,
            key_mode,
            qkd_key_id,
            master_sae_id,
            qkd_key_len,
            policy_serial,
            transcript_sig,
        };
        hello.check_unsigned()?;
        exact(
            "transcript_sig",
            hello.transcript_sig.len(),
            hello.chosen_suite.sig().sig_len(),
        )?;
        Ok(hello)
    }

    /// The transcript both ends compute: the client's hello by its digest
    /// and its signature, then every field of this hello except the
    /// signature. `client_hello` must be signed.
    pub fn transcript(&self, client_hello: &ClientHelloV4) -> Result<[u8; 32], WireError> {
        exact(
            "hello_sig",
            client_hello.hello_sig.len(),
            client_hello.client_sig_alg.sig_len(),
        )?;
        Ok(kdf::hash(
            &kdf::GATEWAY_V4_TRANSCRIPT,
            &[
                &client_hello.digest()?,
                &client_hello.hello_sig,
                &self.unsigned_bytes()?,
            ],
        ))
    }

    /// Server side: sign the transcript with a `gateway-handshake` key of
    /// the key store. Refused, with no signature made: a key of another
    /// role, of another algorithm than the suite's, or another key than
    /// the hello carries.
    pub fn sign(&mut self, key: &StoredKey, client_hello: &ClientHelloV4) -> Result<()> {
        if key.role != Role::GatewayHandshake {
            bail!(
                "a {} key does not sign a gateway handshake: a key has one role (key {})",
                key.role.name(),
                key.printed_fingerprint()
            );
        }
        if key.algorithm != key_alg(self.chosen_suite.sig()) {
            bail!(
                "suite {} is signed with {}, and key {} is not of that algorithm",
                self.chosen_suite.name(),
                self.chosen_suite.sig().name(),
                key.printed_fingerprint()
            );
        }
        self.sign_with(key.handle(), &key.public, client_hello)
    }

    /// [`Self::sign`] with an identity made in memory, which has no role.
    /// For tests and for a caller that keeps no key store.
    pub fn sign_with_identity(
        &mut self,
        identity: &SigIdentity,
        client_hello: &ClientHelloV4,
    ) -> Result<()> {
        if identity.alg() != self.chosen_suite.sig() {
            bail!(
                "suite {} is signed with {}",
                self.chosen_suite.name(),
                self.chosen_suite.sig().name()
            );
        }
        if identity.vk() != self.server_vk.as_slice() {
            bail!("the hello does not carry the key that signs it");
        }
        let transcript = self.transcript(client_hello)?;
        self.transcript_sig = identity.sign_at(
            DOMAIN_SERVER_TRANSCRIPT,
            &transcript,
            SignSite::GatewayV4Transcript,
        )?;
        Ok(())
    }

    fn sign_with(
        &mut self,
        key: &KeyHandle,
        public: &[u8],
        client_hello: &ClientHelloV4,
    ) -> Result<()> {
        if public != self.server_vk.as_slice() {
            bail!("the hello does not carry the key that signs it");
        }
        let transcript = self.transcript(client_hello)?;
        self.transcript_sig = suite::sign_with(
            key,
            self.chosen_suite.sig(),
            DOMAIN_SERVER_TRANSCRIPT,
            &transcript,
            SignSite::GatewayV4Transcript,
        )?;
        Ok(())
    }

    /// Client side: the server's signature verifies under this hello's
    /// `server_vk`, for the transcript made with the client's own hello.
    /// Returns the transcript. That `server_vk` is the key the client pins
    /// for this server is for the caller to have checked first.
    pub fn verify_sig(&self, client_hello: &ClientHelloV4) -> Result<[u8; 32]> {
        let transcript = self.transcript(client_hello)?;
        suite::verify(
            self.chosen_suite.sig(),
            DOMAIN_SERVER_TRANSCRIPT,
            &self.server_vk,
            &transcript,
            &self.transcript_sig,
        )?;
        Ok(transcript)
    }

    /// The two record keys of the session this hello opens, from the
    /// transcript, the shared secret of the key encapsulation, and in
    /// Hybrid the QKD key. Refused: a QKD key in PqcOnly, none in Hybrid,
    /// and one whose length is not `qkd_key_len`.
    pub fn derive_keys(
        &self,
        transcript: &[u8; 32],
        kem_ss: &[u8; 32],
        qkd_key: Option<&[u8]>,
    ) -> Result<DirectionKeys> {
        match (self.key_mode, qkd_key) {
            (KeyMode::PqcOnly, None) => {}
            (KeyMode::Hybrid, Some(key)) if key.len() == self.qkd_key_len as usize => {}
            (KeyMode::PqcOnly, Some(_)) => bail!("a QKD key was given for a PqcOnly session"),
            (KeyMode::Hybrid, None) => bail!("a Hybrid session needs its QKD key"),
            (KeyMode::Hybrid, Some(key)) => bail!(
                "the QKD key is {} bytes, and the server's hello says {}",
                key.len(),
                self.qkd_key_len
            ),
        }
        Ok(key_schedule(transcript, kem_ss, qkd_key.unwrap_or(&[])))
    }
}

// ── The key schedule ───────────────────────────────────────────────────────

/// The salt of the key schedule: `H(D[gateway/v4/salt], transcript)`.
pub fn salt(transcript: &[u8; 32]) -> [u8; 32] {
    kdf::hash(&kdf::GATEWAY_V4_SALT, &[transcript])
}

/// Key derivation `0x0401` (see the module's documentation): the two record
/// keys from the transcript and `Z = kem_ss || qkd_key`, where `qkd_key` is
/// empty in PqcOnly. [`ServerHelloV4::derive_keys`] holds the QKD key to the
/// key mode; this function is public so that the published vectors can pin
/// it.
pub fn key_schedule(transcript: &[u8; 32], kem_ss: &[u8; 32], qkd_key: &[u8]) -> DirectionKeys {
    let provider = provider::current();
    let mut k = provider.hmac_sha3_256(&salt(transcript), &[kem_ss, qkd_key]);
    let label: &[u8; 32] = &kdf::GATEWAY_V4_KEYS;
    let block = |i: u32| {
        provider.hmac_sha3_256(
            &k,
            &[
                &i.to_be_bytes(),
                label,
                &[0u8],
                transcript,
                &512u32.to_be_bytes(),
            ],
        )
    };
    let keys = DirectionKeys {
        c2s: block(1),
        s2c: block(2),
    };
    k.zeroize();
    keys
}

// ── The key encapsulation of a suite ───────────────────────────────────────

/// A key pair for one handshake, made by the client for one key
/// encapsulation algorithm of its offer. Used once: [`Self::decapsulate`]
/// takes it, and the provider wipes the key when it is dropped.
pub struct EphemeralKem {
    alg: KemAlg,
    ek: Vec<u8>,
    dk: KemKeyHandle,
}

impl EphemeralKem {
    pub fn generate(alg: KemAlg) -> Result<EphemeralKem> {
        let (dk, ek) = provider::current()
            .generate_kem_key(alg.backend())
            .map_err(|e| anyhow!("{} key generation: {e:#}", alg.name()))?;
        if ek.len() != alg.ek_len() {
            bail!(
                "{} key generation returned a {}-byte key, expected {}",
                alg.name(),
                ek.len(),
                alg.ek_len()
            );
        }
        Ok(EphemeralKem { alg, ek, dk })
    }

    pub fn alg(&self) -> KemAlg {
        self.alg
    }

    /// The share to put in the hello.
    pub fn share(&self) -> KemShare {
        KemShare {
            kem_id: self.alg.id(),
            ek: self.ek.clone(),
        }
    }

    /// The shared secret behind the server's ciphertext. Takes the key: it
    /// serves one handshake.
    pub fn decapsulate(self, ciphertext: &[u8]) -> Result<SharedSecret> {
        if ciphertext.len() != self.alg.ct_len() {
            bail!(
                "{} ciphertext is {} bytes, expected {}",
                self.alg.name(),
                ciphertext.len(),
                self.alg.ct_len()
            );
        }
        provider::current()
            .decapsulate(&self.dk, ciphertext)
            .map_err(|e| anyhow!("{} decapsulation: {e:#}", self.alg.name()))
    }
}

/// Server side: encapsulate to the client's share for `alg`. Returns the
/// ciphertext and the shared secret.
pub fn encapsulate(alg: KemAlg, ek: &[u8]) -> Result<(Vec<u8>, SharedSecret)> {
    if ek.len() != alg.ek_len() {
        bail!(
            "{} key share is {} bytes, expected {}",
            alg.name(),
            ek.len(),
            alg.ek_len()
        );
    }
    let (ct, ss) = provider::current()
        .encapsulate(alg.backend(), ek)
        .map_err(|e| anyhow!("{} encapsulation: {e:#}", alg.name()))?;
    if ct.len() != alg.ct_len() {
        bail!(
            "{} encapsulation returned a {}-byte ciphertext, expected {}",
            alg.name(),
            ct.len(),
            alg.ct_len()
        );
    }
    Ok((ct, ss))
}

#[cfg(test)]
mod tests {
    use super::*;

    const TARGET: [u8; 32] = [0x7a; 32];

    /// One handshake's worth of keys and messages for `suite`, as the two
    /// ends would build them.
    struct Run {
        client: SigIdentity,
        server: SigIdentity,
        kem: Option<EphemeralKem>,
        hello: ClientHelloV4,
    }

    fn signed_hello(suite: Suite) -> Run {
        let client = SigIdentity::generate(suite.sig()).unwrap();
        let server = SigIdentity::generate(suite.sig()).unwrap();
        let kem = EphemeralKem::generate(suite.kem()).unwrap();
        let mut hello = ClientHelloV4 {
            client_random: [0x11; 32],
            timestamp: 1_795_000_000,
            target: TARGET,
            offered_suites: vec![suite.id()],
            kem_shares: vec![kem.share()],
            client_sig_alg: suite.sig(),
            client_vk: client.vk().to_vec(),
            requested_key_size: 32,
            client_sae_id: "sae-client-1".to_owned(),
            qkd_capable: true,
            hello_sig: Vec::new(),
        };
        hello.sign(&client).unwrap();
        Run {
            client,
            server,
            kem: Some(kem),
            hello,
        }
    }

    fn server_hello(run: &Run, suite: Suite, mode: KeyMode) -> (ServerHelloV4, SharedSecret) {
        let (ct, ss) = encapsulate(suite.kem(), run.hello.share_for(suite.kem()).unwrap()).unwrap();
        let hybrid = mode == KeyMode::Hybrid;
        let mut sh = ServerHelloV4 {
            server_random: [0x22; 32],
            chosen_suite: suite,
            server_vk: run.server.vk().to_vec(),
            kem_ciphertext: ct,
            key_mode: mode,
            qkd_key_id: if hybrid {
                "8f4b2c1e-0000-4000-8000-000000000001".to_owned()
            } else {
                String::new()
            },
            master_sae_id: "sae-gateway-1".to_owned(),
            qkd_key_len: if hybrid { 32 } else { 0 },
            policy_serial: 7,
            transcript_sig: Vec::new(),
        };
        sh.sign_with_identity(&run.server, &run.hello).unwrap();
        (sh, ss)
    }

    #[test]
    fn the_prefix_is_what_a_gateway_of_today_reads_as_version_4_0() {
        #[derive(serde::Deserialize)]
        struct Peek {
            version: String,
        }
        let run = signed_hello(Suite::Compact);
        let bytes = run.hello.encode().unwrap();
        let peek: Peek = bincode::deserialize(&bytes).unwrap();
        assert_eq!(peek.version, WIRE_4_0);
        assert_eq!(bincode::serialize(WIRE_4_0).unwrap(), PREFIX);
    }

    #[test]
    fn both_ends_get_the_same_keys_with_every_suite_and_in_both_modes() {
        for suite in Suite::ALL {
            for mode in [KeyMode::PqcOnly, KeyMode::Hybrid] {
                let mut run = signed_hello(suite);
                let qkd = [0x5c; 32];
                let qkd = (mode == KeyMode::Hybrid).then_some(&qkd[..]);

                // The server reads the hello off the wire, checks it, answers.
                let wire = run.hello.encode().unwrap();
                assert_eq!(wire.len(), run.hello.encoded_len());
                let seen = ClientHelloV4::decode(&wire).unwrap();
                assert_eq!(seen, run.hello);
                seen.verify_sig().unwrap();
                let (sh, ss) = server_hello(&run, suite, mode);
                let transcript = sh.transcript(&seen).unwrap();
                let server_keys = sh.derive_keys(&transcript, &ss, qkd).unwrap();

                // The client reads the answer, checks it, derives.
                let wire = sh.encode().unwrap();
                assert_eq!(wire.len(), sh.encoded_len());
                let answer = ServerHelloV4::decode(&wire).unwrap();
                assert_eq!(answer, sh);
                assert_eq!(
                    suite::check_chosen(&run.hello.offered_suites, answer.chosen_suite.id())
                        .unwrap(),
                    suite
                );
                let transcript_c = answer.verify_sig(&run.hello).unwrap();
                assert_eq!(transcript_c, transcript);
                let ss_c = run
                    .kem
                    .take()
                    .unwrap()
                    .decapsulate(&answer.kem_ciphertext)
                    .unwrap();
                let client_keys = answer.derive_keys(&transcript_c, &ss_c, qkd).unwrap();

                assert_eq!(
                    client_keys.c2s,
                    server_keys.c2s,
                    "{} {mode:?}",
                    suite.name()
                );
                assert_eq!(
                    client_keys.s2c,
                    server_keys.s2c,
                    "{} {mode:?}",
                    suite.name()
                );
                assert_ne!(client_keys.c2s, client_keys.s2c);
                let _ = &run.client;
            }
        }
    }

    #[test]
    fn the_hellos_have_the_sizes_the_tables_give() {
        // prefix, random, time, target, offer of one, one share, algorithm,
        // key, key size, SAE ID of 12 bytes, flag, signature.
        let client = |s: Suite| {
            11 + 32
                + 8
                + 32
                + (1 + 2)
                + (1 + 2 + 2 + s.kem().ek_len())
                + 2
                + (2 + s.sig().vk_len())
                + 4
                + (2 + 12)
                + 1
                + (2 + s.sig().sig_len())
        };
        assert_eq!(client(Suite::Std5), 8_903);
        assert_eq!(client(Suite::Std3), 6_561);
        assert_eq!(client(Suite::Compact), 3_006);
        assert_eq!(client(Suite::Hash5), 31_540);
        assert_eq!(client(Suite::Hash1), 18_420);
        assert_eq!(client(Suite::Hash5f), 51_604);
        for suite in Suite::ALL {
            let run = signed_hello(suite);
            assert_eq!(run.hello.encode().unwrap().len(), client(suite));
            // Under the cap on a hello frame of wire 4.0. The suites of the
            // hash profile, and they alone, are over the 16 KiB of the
            // earlier versions: that is why this version has its own cap.
            assert!(client(suite) < MAX_HELLO_BYTES);
            assert_eq!(
                client(suite) > 16 * 1024,
                suite.profile() == crate::suite::Profile::Hash
            );
            let (sh, _) = server_hello(&run, suite, KeyMode::Hybrid);
            let server = 11
                + 32
                + 2
                + (2 + suite.sig().vk_len())
                + (2 + suite.kem().ct_len())
                + 1
                + (2 + 36)
                + (2 + 13)
                + 4
                + 8
                + (2 + suite.sig().sig_len());
            assert_eq!(sh.encode().unwrap().len(), server);
            assert!(server < MAX_HELLO_BYTES);
        }
    }

    #[test]
    fn a_hello_cut_short_or_followed_by_a_byte_is_refused() {
        let run = signed_hello(Suite::Compact);
        let wire = run.hello.encode().unwrap();
        for cut in 0..wire.len() {
            assert!(
                ClientHelloV4::decode(&wire[..cut]).is_err(),
                "a hello cut at {cut} was read"
            );
        }
        let mut longer = wire.clone();
        longer.push(0);
        assert_eq!(
            ClientHelloV4::decode(&longer),
            Err(WireError::TrailingBytes(1))
        );

        let (sh, _) = server_hello(&run, Suite::Compact, KeyMode::Hybrid);
        let wire = sh.encode().unwrap();
        for cut in 0..wire.len() {
            assert!(
                ServerHelloV4::decode(&wire[..cut]).is_err(),
                "a server hello cut at {cut} was read"
            );
        }
        let mut longer = wire;
        longer.push(0);
        assert_eq!(
            ServerHelloV4::decode(&longer),
            Err(WireError::TrailingBytes(1))
        );
    }

    #[test]
    fn what_is_read_encodes_back_to_the_same_bytes() {
        // Flip each byte of a hello in turn. Whatever still reads must write
        // back the bytes it was read from: an encoding is unique.
        let run = signed_hello(Suite::Compact);
        let wire = run.hello.encode().unwrap();
        let mut read = 0;
        for i in 0..wire.len() {
            let mut bytes = wire.clone();
            bytes[i] ^= 0x01;
            if let Ok(hello) = ClientHelloV4::decode(&bytes) {
                assert_eq!(hello.encode().unwrap(), bytes, "byte {i}");
                read += 1;
            }
        }
        assert!(read > 0);
        let (sh, _) = server_hello(&run, Suite::Compact, KeyMode::Hybrid);
        let wire = sh.encode().unwrap();
        for i in 0..wire.len() {
            let mut bytes = wire.clone();
            bytes[i] ^= 0x01;
            if let Ok(hello) = ServerHelloV4::decode(&bytes) {
                assert_eq!(hello.encode().unwrap(), bytes, "byte {i}");
            }
        }
    }

    #[test]
    fn the_client_signature_covers_every_byte_before_it() {
        let run = signed_hello(Suite::Compact);
        let wire = run.hello.encode().unwrap();
        let signed = run.hello.unsigned_bytes().unwrap().len();
        let mut still_read = 0;
        for i in 0..signed {
            let mut bytes = wire.clone();
            bytes[i] ^= 0x01;
            if let Ok(hello) = ClientHelloV4::decode(&bytes) {
                still_read += 1;
                assert!(
                    hello.verify_sig().is_err(),
                    "byte {i} changed and the signature still verifies"
                );
            }
        }
        // Most single-bit changes leave a hello that reads; all of those
        // must fail at the signature.
        assert!(still_read > signed / 2, "{still_read} of {signed}");
    }

    #[test]
    fn the_server_signature_covers_every_byte_of_both_hellos() {
        let run = signed_hello(Suite::Compact);
        let (sh, _) = server_hello(&run, Suite::Compact, KeyMode::Hybrid);
        sh.verify_sig(&run.hello).unwrap();

        // The server's own fields.
        let wire = sh.encode().unwrap();
        let signed = sh.unsigned_bytes().unwrap().len();
        let mut still_read = 0;
        for i in 0..signed {
            let mut bytes = wire.clone();
            bytes[i] ^= 0x01;
            if let Ok(changed) = ServerHelloV4::decode(&bytes) {
                still_read += 1;
                assert!(
                    changed.verify_sig(&run.hello).is_err(),
                    "byte {i} changed and the signature still verifies"
                );
            }
        }
        assert!(still_read > signed / 2);

        // The client's hello, its signature included.
        let wire = run.hello.encode().unwrap();
        for i in 0..wire.len() {
            let mut bytes = wire.clone();
            bytes[i] ^= 0x01;
            if let Ok(changed) = ClientHelloV4::decode(&bytes) {
                assert!(
                    sh.verify_sig(&changed).is_err(),
                    "byte {i} of the client's hello changed and the transcript still verifies"
                );
            }
        }
    }

    #[test]
    fn the_offer_and_the_choice_are_under_the_signatures() {
        let run = signed_hello(Suite::Std3);
        // A suite added to, removed from or reordered in the offer.
        for offer in [
            vec![Suite::Std3.id(), Suite::Std5.id()],
            vec![Suite::Std5.id()],
            vec![0x1fff, Suite::Std3.id()],
        ] {
            let mut changed = run.hello.clone();
            changed.offered_suites = offer;
            assert!(changed.verify_sig().is_err());
        }
        let (sh, _) = server_hello(&run, Suite::Std3, KeyMode::Hybrid);
        // The mode, the serial, the key identifier, changed on the way.
        let mut changed = sh.clone();
        changed.key_mode = KeyMode::PqcOnly;
        changed.qkd_key_id.clear();
        changed.qkd_key_len = 0;
        assert!(changed.verify_sig(&run.hello).is_err());
        let mut changed = sh.clone();
        changed.policy_serial -= 1;
        assert!(changed.verify_sig(&run.hello).is_err());
        let mut changed = sh.clone();
        changed.qkd_key_id = "8f4b2c1e-0000-4000-8000-000000000002".to_owned();
        assert!(changed.verify_sig(&run.hello).is_err());
        let mut changed = sh;
        changed.master_sae_id.push('x');
        assert!(changed.verify_sig(&run.hello).is_err());
    }

    #[test]
    fn a_signature_made_for_one_purpose_is_not_one_for_the_other() {
        let run = signed_hello(Suite::Std3);
        let digest = run.hello.digest().unwrap();
        // The client's signature, taken as a server's signature on the same
        // 32 bytes.
        assert!(suite::verify(
            SigAlg::MlDsa65,
            DOMAIN_SERVER_TRANSCRIPT,
            &run.hello.client_vk,
            &digest,
            &run.hello.hello_sig,
        )
        .is_err());
        suite::verify(
            SigAlg::MlDsa65,
            DOMAIN_CLIENT_HELLO,
            &run.hello.client_vk,
            &digest,
            &run.hello.hello_sig,
        )
        .unwrap();
    }

    #[test]
    fn a_hello_is_signed_only_by_the_key_it_carries() {
        let mut run = signed_hello(Suite::Std3);
        let other = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
        assert!(run.hello.sign(&other).is_err());
        let falcon = SigIdentity::generate(SigAlg::Falcon512).unwrap();
        assert!(run.hello.sign(&falcon).is_err());

        let (ct, _) = encapsulate(
            KemAlg::MlKem768,
            run.hello.share_for(KemAlg::MlKem768).unwrap(),
        )
        .unwrap();
        let mut sh = ServerHelloV4 {
            server_random: [0; 32],
            chosen_suite: Suite::Std3,
            server_vk: run.server.vk().to_vec(),
            kem_ciphertext: ct,
            key_mode: KeyMode::PqcOnly,
            qkd_key_id: String::new(),
            master_sae_id: String::new(),
            qkd_key_len: 0,
            policy_serial: 0,
            transcript_sig: Vec::new(),
        };
        assert!(sh.sign_with_identity(&other, &run.hello).is_err());
        assert!(sh.sign_with_identity(&falcon, &run.hello).is_err());
        // Not signed: it does not travel.
        assert!(matches!(
            sh.encode(),
            Err(WireError::Length {
                field: "transcript_sig",
                ..
            })
        ));
        sh.sign_with_identity(&run.server, &run.hello).unwrap();
        sh.encode().unwrap();
    }

    /// A folder of its own under the system's temporary folder, removed
    /// when dropped.
    struct TempDir(std::path::PathBuf);

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn the_server_signs_with_a_gateway_handshake_key_of_the_suites_algorithm() {
        use crate::keystore::{KeyRecord, KeyStore};
        let dir =
            TempDir(std::env::temp_dir().join(format!("pqtg-wire4-test-{}", uuid::Uuid::new_v4())));
        let mut store = KeyStore::create(&dir.0).unwrap();
        let mut add = |algorithm: KeyAlg, role: Role| {
            let provider = provider::current();
            let (key, public) = provider
                .generate_signing_key(algorithm.sign_algorithm())
                .unwrap();
            let record = KeyRecord {
                algorithm,
                role,
                created: 1_794_000_000,
                not_after: 1_794_000_000 + 365 * 86_400,
                secret: provider.export_signing_key(&key).unwrap(),
                public,
            };
            store.add(&record).unwrap().fingerprint
        };
        let gateway = add(KeyAlg::MlDsa87, Role::GatewayHandshake);
        let lighter = add(KeyAlg::MlDsa65, Role::GatewayHandshake);
        let relay = add(KeyAlg::MlDsa87, Role::RelayHandshake);
        let key = |role, algorithm, print: &[u8; 32]| store.find(role, algorithm, print).unwrap();
        let gateway = key(Role::GatewayHandshake, KeyAlg::MlDsa87, &gateway);
        let lighter = key(Role::GatewayHandshake, KeyAlg::MlDsa65, &lighter);
        let relay = key(Role::RelayHandshake, KeyAlg::MlDsa87, &relay);

        let run = signed_hello(Suite::Std5);
        let (ct, _) = encapsulate(
            KemAlg::MlKem1024,
            run.hello.share_for(KemAlg::MlKem1024).unwrap(),
        )
        .unwrap();
        let hello_with = |vk: &[u8]| ServerHelloV4 {
            server_random: [0x22; 32],
            chosen_suite: Suite::Std5,
            server_vk: vk.to_vec(),
            kem_ciphertext: ct.clone(),
            key_mode: KeyMode::PqcOnly,
            qkd_key_id: String::new(),
            master_sae_id: "sae-gateway-1".to_owned(),
            qkd_key_len: 0,
            policy_serial: 0,
            transcript_sig: Vec::new(),
        };

        // A key of another role, of another algorithm, and another key
        // than the hello carries: no signature.
        let (refusals, sites) = crate::signing::sites::during(|| {
            let mut sh = hello_with(&relay.public);
            let a = sh.sign(relay, &run.hello).unwrap_err().to_string();
            let mut sh = hello_with(&gateway.public);
            let b = sh.sign(lighter, &run.hello).unwrap_err().to_string();
            let mut sh = hello_with(&[0x55; 2592]);
            let c = sh.sign(gateway, &run.hello).unwrap_err().to_string();
            assert!(sh.transcript_sig.is_empty());
            [a, b, c]
        });
        assert!(
            refusals[0].contains("a key has one role"),
            "{}",
            refusals[0]
        );
        assert!(refusals[1].contains("ML-DSA-87"), "{}", refusals[1]);
        assert!(refusals[2].contains("does not carry"), "{}", refusals[2]);
        assert!(sites.is_empty(), "a refused key signed: {sites:?}");

        // The gateway's key of the suite's algorithm signs, and the client
        // verifies what travelled.
        let mut sh = hello_with(&gateway.public);
        sh.sign(gateway, &run.hello).unwrap();
        let read = ServerHelloV4::decode(&sh.encode().unwrap()).unwrap();
        read.verify_sig(&run.hello).unwrap();
    }

    #[test]
    fn each_signature_names_its_site() {
        let (run, client_sites) = crate::signing::sites::during(|| signed_hello(Suite::Std3));
        assert_eq!(client_sites, vec![SignSite::GatewayV4ClientHello]);
        let (_, server_sites) =
            crate::signing::sites::during(|| server_hello(&run, Suite::Std3, KeyMode::PqcOnly));
        assert_eq!(server_sites, vec![SignSite::GatewayV4Transcript]);
    }

    #[test]
    fn fields_of_the_wrong_length_are_refused_on_both_paths() {
        let run = signed_hello(Suite::Std5);
        let refused = |hello: &ClientHelloV4| hello.unsigned_bytes().unwrap_err();
        let mut h = run.hello.clone();
        h.client_vk.pop();
        assert!(matches!(
            refused(&h),
            WireError::Length {
                field: "client_vk",
                ..
            }
        ));
        let mut h = run.hello.clone();
        h.kem_shares[0].ek.push(0);
        assert!(matches!(
            refused(&h),
            WireError::Length {
                field: "a key share",
                ..
            }
        ));
        let mut h = run.hello.clone();
        h.kem_shares.push(h.kem_shares[0].clone());
        assert_eq!(
            refused(&h),
            WireError::DuplicateShare(KemAlg::MlKem1024.id())
        );
        let mut h = run.hello.clone();
        h.kem_shares[0].kem_id = 0;
        assert!(matches!(refused(&h), WireError::ZeroIdentifier(_)));
        let mut h = run.hello.clone();
        h.offered_suites.clear();
        assert_eq!(refused(&h), WireError::OfferSize(0));
        let mut h = run.hello.clone();
        h.offered_suites = (1..=9).collect();
        assert_eq!(refused(&h), WireError::OfferSize(9));
        let mut h = run.hello.clone();
        h.kem_shares.clear();
        assert_eq!(refused(&h), WireError::ShareCount(0));
        let mut h = run.hello.clone();
        h.client_sae_id = "s".repeat(MAX_SAE_ID_BYTES + 1);
        assert!(matches!(
            refused(&h),
            WireError::Length {
                field: "client_sae_id",
                ..
            }
        ));
        // A share for an algorithm this build does not know is carried.
        let mut h = run.hello.clone();
        h.kem_shares.push(KemShare {
            kem_id: 0x01ff,
            ek: vec![9; 100],
        });
        h.sign(&run.client).unwrap();
        let read = ClientHelloV4::decode(&h.encode().unwrap()).unwrap();
        assert_eq!(read.kem_shares[1].ek.len(), 100);
        assert!(read.share_for(KemAlg::MlKem768).is_none());
        read.verify_sig().unwrap();
    }

    #[test]
    fn the_key_mode_and_the_qkd_fields_must_agree() {
        let run = signed_hello(Suite::Compact);
        let (sh, ss) = server_hello(&run, Suite::Compact, KeyMode::Hybrid);
        let mut bad = sh.clone();
        bad.qkd_key_id.clear();
        assert_eq!(bad.unsigned_bytes(), Err(WireError::ModeFields));
        let mut bad = sh.clone();
        bad.qkd_key_len = 0;
        assert_eq!(bad.unsigned_bytes(), Err(WireError::ModeFields));
        let mut bad = sh.clone();
        bad.key_mode = KeyMode::PqcOnly;
        assert_eq!(bad.unsigned_bytes(), Err(WireError::ModeFields));

        // The mode byte on the wire is the byte under the signature, and a
        // third value is refused.
        let wire = sh.encode().unwrap();
        let at = 11 + 32 + 2 + 2 + 897 + 2 + 1088;
        assert_eq!(wire[at], 0x01);
        let mut bytes = wire.clone();
        bytes[at] = 0x02;
        assert_eq!(
            ServerHelloV4::decode(&bytes),
            Err(WireError::Flag {
                field: "key_mode",
                got: 2
            })
        );

        // The QKD key is held to the mode and to the length the hello says.
        let t = sh.transcript(&run.hello).unwrap();
        assert!(sh.derive_keys(&t, &ss, None).is_err());
        assert!(sh.derive_keys(&t, &ss, Some(&[1; 31])).is_err());
        sh.derive_keys(&t, &ss, Some(&[1; 32])).unwrap();
        let (pqc, ss) = server_hello(&run, Suite::Compact, KeyMode::PqcOnly);
        let t = pqc.transcript(&run.hello).unwrap();
        assert!(pqc.derive_keys(&t, &ss, Some(&[1; 32])).is_err());
        pqc.derive_keys(&t, &ss, None).unwrap();
    }

    #[test]
    fn an_unknown_algorithm_or_suite_is_refused_by_name() {
        let run = signed_hello(Suite::Compact);
        let mut wire = run.hello.encode().unwrap();
        // client_sig_alg sits after the one share.
        let at = 11 + 32 + 8 + 32 + 3 + 1 + 2 + 2 + 1184;
        assert_eq!(&wire[at..at + 2], &SigAlg::Falcon512.id().to_be_bytes());
        wire[at..at + 2].copy_from_slice(&0x02ffu16.to_be_bytes());
        assert_eq!(
            ClientHelloV4::decode(&wire),
            Err(WireError::UnknownSignatureAlgorithm(0x02ff))
        );

        let (sh, _) = server_hello(&run, Suite::Compact, KeyMode::PqcOnly);
        let mut wire = sh.encode().unwrap();
        wire[11 + 32..11 + 34].copy_from_slice(&0x1fffu16.to_be_bytes());
        assert_eq!(
            ServerHelloV4::decode(&wire),
            Err(WireError::UnknownSuite(0x1fff))
        );
        // And bytes of another wire version are not read at all.
        assert_eq!(ClientHelloV4::decode(b"3.2"), Err(WireError::NotWire4));
        let mut v3 = PREFIX.to_vec();
        v3[8] = b'3';
        v3.extend_from_slice(&[0; 200]);
        assert_eq!(ClientHelloV4::decode(&v3), Err(WireError::NotWire4));
    }

    #[test]
    fn the_keys_depend_on_every_input_and_on_the_mode() {
        let t = [1u8; 32];
        let ss = [2u8; 32];
        let base = key_schedule(&t, &ss, &[]);
        assert_ne!(base.c2s, base.s2c);
        let other = key_schedule(&[9u8; 32], &ss, &[]);
        assert_ne!(base.c2s, other.c2s);
        assert_ne!(base.s2c, other.s2c);
        let other = key_schedule(&t, &[9u8; 32], &[]);
        assert_ne!(base.c2s, other.c2s);
        let hybrid = key_schedule(&t, &ss, &[3u8; 32]);
        assert_ne!(base.c2s, hybrid.c2s);
        assert_ne!(base.s2c, hybrid.s2c);
        let other = key_schedule(&t, &ss, &[4u8; 32]);
        assert_ne!(hybrid.c2s, other.c2s);
        // Deterministic.
        assert_eq!(base.c2s, key_schedule(&t, &ss, &[]).c2s);
        // And not the keys of wire 3.2 for the same inputs.
        let v3 = crate::crypto::derive_direction_keys(
            &crate::crypto::derive_v3_session_key(&ss, None, &t),
            crate::crypto::HandshakeVersion::V3,
        );
        assert_ne!(base.c2s, v3.c2s);
        assert_ne!(base.s2c, v3.s2c);
    }

    #[test]
    fn a_key_share_serves_its_own_algorithm_only() {
        let kem = EphemeralKem::generate(KemAlg::MlKem1024).unwrap();
        assert_eq!(kem.alg(), KemAlg::MlKem1024);
        let share = kem.share();
        assert_eq!(share.ek.len(), 1568);
        assert!(encapsulate(KemAlg::MlKem768, &share.ek).is_err());
        let (ct, ss) = encapsulate(KemAlg::MlKem1024, &share.ek).unwrap();
        assert_eq!(ct.len(), 1568);
        assert!(EphemeralKem::generate(KemAlg::MlKem1024)
            .unwrap()
            .decapsulate(&ct[..1088])
            .is_err());
        assert_eq!(*kem.decapsulate(&ct).unwrap(), *ss);
    }
}
