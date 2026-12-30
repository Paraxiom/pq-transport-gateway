//! Wire 4.0, second part: what each end checks, and in which order.
//!
//! `src/wire4.rs` gives the bytes, the signatures and the keys. This module
//! is the two ends of the handshake built on them, still with no socket and
//! no key manager: a caller hands it the bytes it read, the clock, and in
//! Hybrid the QKD key, and gets the bytes to send and the session's keys,
//! or a refusal that says which check failed.
//!
//! **A gateway speaks it when its `proxy.versions` lists `"4.0"`**: the
//! listener is `ProxyServer::handshake_v4` (`src/proxy.rs`), which also
//! counts each admitted hello against the client's allowance of handshakes
//! and draws the QKD key. The session is `src/session4.rs`.
//!
//! # The server ([`Gateway::admit`], then [`Admitted::respond`])
//!
//! The order is the design's
//! (`docs/design/ALGORITHM-PROFILES-2026-11-09.md`, section 4.3), cheapest
//! first, and nothing is spent on a stranger:
//!
//! 1. the bytes are a well-formed 4.0 hello, every length its algorithm's;
//! 2. the hello's target is this gateway's, for what this listener serves
//!    ([`Purpose`]): its install identifier for key delivery, for a tunnel
//!    a hash of it ([`tunnel_target`], or [`switching_tunnel_target`] from
//!    a client that answers an ask to move to another suite), and for the
//!    handshake of such a move, inside an open tunnel, a hash of it and of
//!    that tunnel's binding ([`switch_target`]). A hello signed for one is
//!    refused by every other;
//! 3. the client's key is in the registry of clients, and for a tunnel, at
//!    its opening or inside it, a line of that client says `tunnel=yes`;
//! 4. the key's algorithm is one this client's policy signs with;
//! 5. the SAE ID, if the hello names one, is one this key may name;
//! 6. the offer holds one profile, the client's, and a suite of its policy
//!    for which there is a key share and a server key
//!    (`suite::choose_suite`);
//! 7. the hello's signature verifies under the client's key;
//! 8. the hello's time is within the allowed skew of the server's clock;
//! 9. the hello was not seen before (the replay guard), and, through
//!    [`Gateway::admit_counted`], the caller's count of the client's
//!    handshakes accepts it. The two are one step under the guard's lock: a
//!    hello is remembered only if it is counted, so a client over its
//!    allowance cannot fill the guard, which refuses everyone once it is
//!    full.
//!
//! Checks 1 to 6 do no cryptography. Until check 7 has passed the sender is
//! a stranger who copied a public key: [`Refused::proves_the_client`] says
//! whether a refusal may be recorded against the client by name. The guard
//! is touched only by hellos a registered client signed.
//!
//! Only then does the caller ask its key manager for a key, and
//! [`Admitted::respond`] encapsulates, signs the transcript with the
//! gateway's key of the suite's algorithm, and derives the keys.
//!
//! # The client ([`ClientHandshake::start`], then [`ClientHandshake::finish`])
//!
//! 1. the answer is a well-formed 4.0 hello;
//! 2. the chosen suite is one the client offered;
//! 3. the server's key is one the client pins for that algorithm, checked
//!    before the signature;
//! 4. the transcript signature verifies;
//! 5. the key mode is one the client accepts: PqcOnly only if it said so,
//!    Hybrid only if it asked for it;
//! 6. the policy serial is not lower than the highest the client has seen;
//! 7. decapsulate, and with the QKD key in Hybrid, derive
//!    ([`Accepted::keys`]).
//!
//! A client never retries with less after a refusal: one configuration, one
//! version, one profile.
//!
//! # A client's policy
//!
//! The registry gives each client one profile and one list of suites
//! (`src/policy.rs`): those its lines name with `suites=`, in the order the
//! gateway prefers them, or the default suite of its profile alone, which is
//! ML-KEM-1024 with ML-DSA-87 in the standard profile and the compact suite
//! in the compact one. A client's own key must be of the signature algorithm
//! of a suite of its list: under the default list a client that signs with
//! ML-DSA-65 is refused (check 4), since it would be let in at the strength
//! of the lighter key. It is let in where a line of that client says
//! `suites=std-3`, or `suites=std-5,std-3`.

use crate::crypto::{random_bytes, DirectionKeys, Role as End};
use crate::keystore::{self, KeyStore, Role};
use crate::policy::{Client, ClientKey, ClientRegistry};
use crate::provider::SharedSecret;
use crate::proxy::KeyMode;
use crate::replay::{ReplayGuard, Verdict};
use crate::session4::Session4;
use crate::suite::{self, PeerPolicy, SigAlg, SigIdentity, Suite};
use crate::wire4::{
    self, key_alg, ClientHelloV4, EphemeralKem, KemShare, ServerHelloV4, WireError,
};
use anyhow::{anyhow, bail, Result};
use std::sync::Mutex;
use std::time::Instant;

// ── The server ─────────────────────────────────────────────────────────────

/// What a listener serves under this handshake. The purposes are told apart
/// by the hello's target, which is under the client's signature and in the
/// transcript the gateway signs: the message format is the same.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Purpose {
    /// Keys, in a session of `src/session4.rs`. The target is the gateway's
    /// install identifier.
    KeyDelivery,
    /// A tunnel (`relay::RelaySession::from_wire4`). The target is
    /// [`tunnel_target`] of the install identifier, and the client's line
    /// must say `tunnel=yes`.
    Tunnel,
    /// A tunnel whose client answers an ask to move to another suite inside
    /// it (`src/tunnel_switch.rs`). The target is
    /// [`switching_tunnel_target`] of the install identifier: the same
    /// tunnel, and the gateway knows from the target that it may send this
    /// client the messages of a switch.
    SwitchingTunnel,
    /// The handshake run inside an open tunnel to move it to another suite.
    /// The target is [`switch_target`] of the install identifier and of the
    /// tunnel's binding, so the hello serves that one tunnel and nothing
    /// else.
    Switch {
        /// The tunnel's binding (`tunnel_switch::binding`).
        binding: [u8; 32],
    },
}

impl std::fmt::Debug for Purpose {
    /// The purpose's name. A tunnel's binding is not printed.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Purpose::KeyDelivery => "KeyDelivery",
            Purpose::Tunnel => "Tunnel",
            Purpose::SwitchingTunnel => "SwitchingTunnel",
            Purpose::Switch { .. } => "Switch",
        })
    }
}

impl Purpose {
    /// The target a hello for this purpose names at the gateway whose
    /// install identifier is `install_id`.
    pub fn target(self, install_id: &[u8; 32]) -> [u8; 32] {
        match self {
            Purpose::KeyDelivery => *install_id,
            Purpose::Tunnel => tunnel_target(install_id),
            Purpose::SwitchingTunnel => switching_tunnel_target(install_id),
            Purpose::Switch { binding } => switch_target(install_id, &binding),
        }
    }

    /// Whether the purpose is a tunnel, at its opening or inside it: the
    /// client's line must then say `tunnel=yes`.
    pub fn is_of_a_tunnel(self) -> bool {
        !matches!(self, Purpose::KeyDelivery)
    }
}

/// The target of a hello that opens a tunnel at the gateway whose install
/// identifier is `install_id`: `H(D[relay/v8/target], install_id)`.
pub fn tunnel_target(install_id: &[u8; 32]) -> [u8; 32] {
    crate::kdf::hash(&crate::kdf::RELAY_V8_TARGET, &[install_id])
}

/// The target of a hello that opens a tunnel whose client answers an ask to
/// move to another suite inside it: `H(D[relay/v9/target], install_id)`.
pub fn switching_tunnel_target(install_id: &[u8; 32]) -> [u8; 32] {
    crate::kdf::hash(&crate::kdf::RELAY_V9_TARGET, &[install_id])
}

/// The target of the hello of a switch inside the tunnel whose binding is
/// `binding`: `H(D[relay/v9/switch/target], install_id, binding)`.
pub fn switch_target(install_id: &[u8; 32], binding: &[u8; 32]) -> [u8; 32] {
    crate::kdf::hash(&crate::kdf::RELAY_V9_SWITCH_TARGET, &[install_id, binding])
}

/// What a gateway needs to judge a hello and to answer it.
pub struct Gateway<'a> {
    /// This install's identifier.
    pub install_id: &'a [u8; 32],
    /// What this listener serves: it fixes the target a hello must name.
    pub purpose: Purpose,
    /// The clients this gateway lets in.
    pub registry: &'a ClientRegistry,
    /// The key store that holds the gateway's handshake keys.
    pub keys: &'a KeyStore,
    /// How far a hello's time may be from the server's clock, in seconds.
    pub max_skew_secs: u64,
    /// The serial number of the policy in force.
    pub policy_serial: u64,
    /// The order of the root in force, if any (`src/suite_order.rs`): a
    /// retired suite gives way to another, and is refused from the order's
    /// second moment on.
    pub order: Option<&'a crate::suite_order::SuiteOrder>,
}

/// Why the server refuses a hello. The peer is told nothing of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The bytes are not a well-formed 4.0 hello.
    Malformed(WireError),
    /// The hello is addressed to another gateway, or to this one for
    /// another purpose: a hello for key delivery sent to the tunnel, or the
    /// reverse.
    WrongTarget,
    /// The client's key is not in the registry.
    UnknownClient,
    /// The hello asks for a tunnel, and no line of the client says
    /// `tunnel=yes`.
    TunnelNotAllowed,
    /// The client's key is not of an algorithm its policy signs with.
    ClientAlgorithm(SigAlg),
    /// The hello names an SAE ID this key may not name.
    SaeNotBound,
    /// The offer mixes profiles, is of another profile than the client's,
    /// or holds no suite the policy allows with a key share and a server
    /// key.
    Offer(String),
    /// An order of the root retired the only suite this hello could have,
    /// and the moment from which it is refused has come.
    Retired { suite: Suite, order: u64 },
    /// The hello's signature does not verify under the client's key.
    BadSignature,
    /// The hello's time is too far from the server's clock.
    Stale { skew_secs: u64 },
    /// This hello was already admitted.
    Replay,
    /// The replay guard is full: refused, so that the window stays shut.
    ReplayCacheFull,
}

impl Refused {
    /// Whether the refusal came after the hello's signature verified, so
    /// that the client itself sent this hello. Every other refusal is of a
    /// stranger who may have copied a client's public key: a record of it
    /// must not name the client.
    pub fn proves_the_client(&self) -> bool {
        matches!(
            self,
            Refused::Stale { .. } | Refused::Replay | Refused::ReplayCacheFull
        )
    }
}

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Refused::Malformed(e) => write!(f, "malformed hello: {e}"),
            Refused::WrongTarget => write!(
                f,
                "the hello is addressed to another gateway, or to this one for another purpose"
            ),
            Refused::UnknownClient => write!(f, "the client's key is not registered"),
            Refused::TunnelNotAllowed => {
                write!(f, "no line of this client says tunnel=yes")
            }
            Refused::ClientAlgorithm(alg) => {
                write!(f, "the client's policy does not sign with {}", alg.name())
            }
            Refused::SaeNotBound => write!(f, "the key may not name this SAE ID"),
            Refused::Offer(why) => write!(f, "the offer: {why}"),
            Refused::Retired { suite, order } => write!(
                f,
                "the suite {} is retired by order {} of the root and refused from now on, and \
                 the hello can have no other",
                suite.name(),
                order
            ),
            Refused::BadSignature => write!(f, "the hello's signature does not verify"),
            Refused::Stale { skew_secs } => write!(
                f,
                "the hello's time is {skew_secs} s from the server's clock"
            ),
            Refused::Replay => write!(f, "the hello was already admitted"),
            Refused::ReplayCacheFull => write!(f, "the replay guard is full"),
        }
    }
}

impl std::error::Error for Refused {}

/// The policy of a client of the registry: its profile and its list of
/// suites, in the registry's order. See the module's documentation.
///
/// The registry builds a client's list so that it is a policy (one profile,
/// no suite twice, not empty). Should one ever not be, the client gets the
/// default suite of its profile and nothing more, which is the narrowest
/// answer.
pub fn policy_of(client: &Client) -> PeerPolicy {
    PeerPolicy::new(client.profile, &client.suites).unwrap_or_else(|_| {
        PeerPolicy::new(
            client.profile,
            &crate::policy::default_suites(client.profile),
        )
        .expect("a profile's default suite is a policy")
    })
}

/// A hello that passed every check, and the suite chosen for it. Nothing
/// has been spent on it yet but one signature verification.
#[derive(Debug)]
pub struct Admitted<'a> {
    hello: ClientHelloV4,
    client: &'a ClientKey,
    suite: Suite,
}

/// Why [`Gateway::admit_counted`] did not admit a hello.
#[derive(Debug)]
pub enum NotAdmitted<E> {
    /// Refused by one of the checks of the module's documentation.
    Refused(Refused),
    /// Signed, fresh and not seen before, and refused by the caller's count
    /// of the client's handshakes: what the count said. The hello is not
    /// remembered in the replay guard.
    OverAllowance(E),
}

impl<'a> Gateway<'a> {
    /// Judge the bytes of a hello, in the order of the module's
    /// documentation. `now_unix` is the server's clock in seconds since
    /// 1970-01-01 00:00:00 UTC, and `now` the same moment on the clock the
    /// replay guard counts with.
    ///
    /// No count of the client's handshakes: the gateway and the relay count
    /// every hello that opens a session, with [`Gateway::admit_counted`].
    /// The one hello the program judges here is that of a switch of suite
    /// inside an open tunnel (`src/tunnel_switch.rs`): the gateway asked
    /// for it and takes one for each ask, so a client cannot add to them.
    pub fn admit(
        &self,
        bytes: &[u8],
        now_unix: u64,
        guard: &Mutex<ReplayGuard>,
        now: Instant,
    ) -> Result<Admitted<'a>, Refused> {
        self.admit_counted(bytes, now_unix, guard, now, |_| {
            Ok::<(), std::convert::Infallible>(())
        })
        .map_err(|e| match e {
            NotAdmitted::Refused(refused) => refused,
            NotAdmitted::OverAllowance(never) => match never {},
        })
    }

    /// [`Gateway::admit`], with the client's allowance of handshakes:
    /// `count` is asked, with the registry's key the hello was signed with,
    /// for a hello that passed checks 1 to 8 and is neither a replay nor
    /// refused for lack of room in the guard, and the hello is remembered
    /// only if `count` accepts it. Both happen under the guard's lock
    /// (`ReplayGuard::check_and_insert_if`, which is outside the Verus
    /// proof), so `count` should take no more than a moment.
    ///
    /// Before, the gateway counted a hello after the guard had remembered
    /// it: a client over its allowance was refused every time and filled the
    /// guard all the same, and a full guard refuses every client.
    pub fn admit_counted<E>(
        &self,
        bytes: &[u8],
        now_unix: u64,
        guard: &Mutex<ReplayGuard>,
        now: Instant,
        count: impl FnOnce(&'a ClientKey) -> Result<(), E>,
    ) -> Result<Admitted<'a>, NotAdmitted<E>> {
        let (hello, client_key, suite) =
            self.judge(bytes, now_unix).map_err(NotAdmitted::Refused)?;
        let mut guard = guard.lock().unwrap_or_else(|p| p.into_inner());
        match guard
            .check_and_insert_if(hello.client_random, now, || count(client_key))
            .map_err(NotAdmitted::OverAllowance)?
        {
            Verdict::Fresh => {}
            Verdict::Replay => return Err(NotAdmitted::Refused(Refused::Replay)),
            Verdict::Full => return Err(NotAdmitted::Refused(Refused::ReplayCacheFull)),
        }
        Ok(Admitted {
            hello,
            client: client_key,
            suite,
        })
    }

    /// Checks 1 to 8 of the module's documentation: everything but the
    /// replay guard.
    fn judge(
        &self,
        bytes: &[u8],
        now_unix: u64,
    ) -> Result<(ClientHelloV4, &'a ClientKey, Suite), Refused> {
        let hello = ClientHelloV4::decode(bytes).map_err(Refused::Malformed)?;
        if hello.target != self.purpose.target(self.install_id) {
            return Err(Refused::WrongTarget);
        }
        let client_key = self
            .registry
            .find(hello.client_sig_alg, &hello.client_vk)
            .ok_or(Refused::UnknownClient)?;
        let client = self
            .registry
            .client(&client_key.client)
            .ok_or(Refused::UnknownClient)?;
        if self.purpose.is_of_a_tunnel() && !client.tunnel {
            return Err(Refused::TunnelNotAllowed);
        }
        let policy = policy_of(client);
        if !policy
            .suites()
            .iter()
            .any(|s| s.sig() == hello.client_sig_alg)
        {
            return Err(Refused::ClientAlgorithm(hello.client_sig_alg));
        }
        if !hello.client_sae_id.is_empty() && !client_key.may_name_sae(&hello.client_sae_id) {
            return Err(Refused::SaeNotBound);
        }
        let suite = suite::choose_suite(
            &policy,
            &hello.offered_suites,
            |kem| hello.share_for(kem).is_some(),
            |sig| self.signer(sig, now_unix).is_some(),
        )
        .map_err(|e| Refused::Offer(e.to_string()))?;
        // An order of the root in force: a retired suite gives way to the
        // suite adopted, or to another one this hello could have, and is
        // refused once the order's second moment has come.
        let suite = match self.order {
            None => suite,
            Some(order) => {
                let usable: Vec<Suite> = policy
                    .suites()
                    .iter()
                    .copied()
                    .filter(|s| {
                        hello.offered_suites.contains(&s.id())
                            && hello.share_for(s.kem()).is_some()
                            && self.signer(s.sig(), now_unix).is_some()
                    })
                    .collect();
                order
                    .choose_under(suite, &usable, now_unix)
                    .map_err(|retired| Refused::Retired {
                        suite: retired,
                        order: order.serial,
                    })?
            }
        };

        hello.verify_sig().map_err(|_| Refused::BadSignature)?;
        let skew_secs = hello.timestamp.abs_diff(now_unix);
        if skew_secs > self.max_skew_secs {
            return Err(Refused::Stale { skew_secs });
        }
        Ok((hello, client_key, suite))
    }

    /// The gateway's handshake key of `algorithm` that signs at `now_unix`.
    fn signer(&self, algorithm: SigAlg, now_unix: u64) -> Option<&'a keystore::StoredKey> {
        self.keys
            .signer(Role::GatewayHandshake, key_alg(algorithm), now_unix)
    }
}

/// A QKD key the gateway drew for a session, and its identifier.
pub struct QkdKey<'k> {
    pub key_id: &'k str,
    pub key: &'k [u8],
}

/// The server's end of a finished handshake.
pub struct Answer {
    /// The server's hello, to send as one frame.
    pub server_hello: Vec<u8>,
    /// The session's two record keys.
    pub keys: DirectionKeys,
    pub transcript: [u8; 32],
    pub suite: Suite,
    pub key_mode: KeyMode,
}

impl Answer {
    /// The server's end of the session this handshake opened.
    pub fn session(&self) -> Session4 {
        Session4::new(&self.keys, End::Server, &self.transcript)
    }
}

impl std::fmt::Debug for Answer {
    /// The answer's public fields. The keys are not printed.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Answer")
            .field("suite", &self.suite)
            .field("key_mode", &self.key_mode)
            .field("server_hello_len", &self.server_hello.len())
            .finish()
    }
}

impl<'a> Admitted<'a> {
    /// The registry's key the hello was signed with.
    pub fn client(&self) -> &'a ClientKey {
        self.client
    }

    pub fn suite(&self) -> Suite {
        self.suite
    }

    /// The SAE ID to draw a QKD key for, when the client can use one: it
    /// said so, and named an SAE ID, which the registry binds to its key.
    /// `None`: the session is PqcOnly.
    pub fn sae_for_qkd(&self) -> Option<&str> {
        (self.hello.qkd_capable && !self.hello.client_sae_id.is_empty())
            .then_some(self.hello.client_sae_id.as_str())
    }

    /// The size of key the client said it will ask for, in bytes.
    pub fn requested_key_size(&self) -> u32 {
        self.hello.requested_key_size
    }

    /// Answer: encapsulate to the client's share, sign the transcript with
    /// the gateway's key of the suite's algorithm, derive the keys. With
    /// `qkd` the session is Hybrid, and without it PqcOnly.
    ///
    /// Refused: a QKD key for a client that could not use one
    /// ([`Self::sae_for_qkd`]), and a gateway with no key of the suite's
    /// algorithm that still signs at `now_unix`.
    pub fn respond(
        self,
        gateway: &Gateway<'_>,
        now_unix: u64,
        qkd: Option<QkdKey<'_>>,
        master_sae_id: &str,
    ) -> Result<Answer> {
        if qkd.is_some() && self.sae_for_qkd().is_none() {
            bail!("a QKD key was drawn for a client that asked for none");
        }
        let key = gateway.signer(self.suite.sig(), now_unix).ok_or_else(|| {
            anyhow!(
                "no gateway handshake key of {} signs now",
                self.suite.sig().name()
            )
        })?;
        let share = self
            .hello
            .share_for(self.suite.kem())
            .ok_or_else(|| anyhow!("the hello has no key share for the chosen suite"))?;
        let (kem_ciphertext, kem_ss) = wire4::encapsulate(self.suite.kem(), share)?;
        let key_mode = if qkd.is_some() {
            KeyMode::Hybrid
        } else {
            KeyMode::PqcOnly
        };
        let mut hello = ServerHelloV4 {
            server_random: random_bytes::<32>(),
            chosen_suite: self.suite,
            server_vk: key.public.clone(),
            kem_ciphertext,
            key_mode,
            qkd_key_id: qkd.as_ref().map_or(String::new(), |q| q.key_id.to_owned()),
            master_sae_id: master_sae_id.to_owned(),
            qkd_key_len: qkd.as_ref().map_or(0, |q| q.key.len() as u32),
            policy_serial: gateway.policy_serial,
            transcript_sig: Vec::new(),
        };
        hello.sign(key, &self.hello)?;
        let transcript = hello.transcript(&self.hello)?;
        let keys = hello.derive_keys(&transcript, &kem_ss, qkd.as_ref().map(|q| q.key))?;
        Ok(Answer {
            server_hello: hello.encode()?,
            keys,
            transcript,
            suite: self.suite,
            key_mode,
        })
    }
}

// ── The client ─────────────────────────────────────────────────────────────

/// A server key the client trusts: its algorithm and its fingerprint,
/// version 2 (`keystore::fingerprint`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServerPin {
    pub algorithm: SigAlg,
    pub fingerprint: [u8; 32],
}

/// What a client is set up with for one gateway.
#[derive(Clone, Debug)]
pub struct ClientConfig {
    /// What the hello is addressed to: the gateway's install identifier for
    /// key delivery, [`tunnel_target`] of it for a tunnel.
    pub target: [u8; 32],
    /// The suites to offer, in the client's order: all of one profile.
    pub offer: Vec<Suite>,
    /// The gateway's keys the client trusts.
    pub pins: Vec<ServerPin>,
    /// The client's SAE ID at its key manager. Empty: it has none.
    pub sae_id: String,
    /// Whether the client can fetch a QKD key.
    pub qkd_capable: bool,
    /// The size of key the client will ask for, in bytes.
    pub requested_key_size: u32,
    /// Whether a session with no QKD key is acceptable.
    pub accept_pqc_only: bool,
    /// The highest policy serial this client has seen from this gateway.
    pub highest_serial_seen: u64,
}

/// Why the client refuses the server's answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClientRefused {
    /// The bytes are not a well-formed 4.0 hello.
    Malformed(WireError),
    /// The server chose a suite the client did not offer.
    NotOffered(u16),
    /// The server's key is not one the client pins for that algorithm.
    NotPinned,
    /// The transcript signature does not verify.
    BadSignature,
    /// The session has no QKD key and the client does not accept that.
    PqcOnlyRefused,
    /// The server answered with a QKD key the client did not ask for.
    HybridNotAsked,
    /// The server's policy serial is lower than one seen before: an old
    /// policy is being replayed, or the gateway was set back.
    SerialWentBack { seen: u64, got: u64 },
    /// The key encapsulation failed.
    Kem(String),
}

impl std::fmt::Display for ClientRefused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ClientRefused::Malformed(e) => write!(f, "malformed server hello: {e}"),
            ClientRefused::NotOffered(id) => {
                write!(
                    f,
                    "the server chose suite 0x{id:04x}, which was not offered"
                )
            }
            ClientRefused::NotPinned => write!(f, "the server's key is not pinned"),
            ClientRefused::BadSignature => {
                write!(f, "the server's signature does not verify")
            }
            ClientRefused::PqcOnlyRefused => {
                write!(
                    f,
                    "the session has no QKD key, and this client requires one"
                )
            }
            ClientRefused::HybridNotAsked => {
                write!(
                    f,
                    "the server answered with a QKD key that was not asked for"
                )
            }
            ClientRefused::SerialWentBack { seen, got } => write!(
                f,
                "ALARM: the server's policy serial went back from {seen} to {got}"
            ),
            ClientRefused::Kem(why) => write!(f, "key encapsulation: {why}"),
        }
    }
}

impl std::error::Error for ClientRefused {}

/// The client's end of a handshake between its hello and the answer.
pub struct ClientHandshake {
    hello: ClientHelloV4,
    kems: Vec<EphemeralKem>,
    pins: Vec<ServerPin>,
    accept_pqc_only: bool,
    highest_serial_seen: u64,
}

impl ClientHandshake {
    /// Build and sign the hello with an identity made in memory. Refused:
    /// an empty offer, one that repeats a suite or mixes profiles, an
    /// identity of another profile than the offer, no pin, and a client
    /// that says it can fetch a QKD key and names no SAE ID.
    pub fn start(
        config: &ClientConfig,
        identity: &SigIdentity,
        now_unix: u64,
    ) -> Result<ClientHandshake> {
        Self::start_as(config, identity.alg(), identity.vk(), now_unix, |hello| {
            hello.sign(identity)
        })
    }

    /// [`Self::start`] with a `gateway-client` key of the key store.
    /// Refused as well: a key of another role, and one past its end.
    pub fn start_with_key(
        config: &ClientConfig,
        key: &keystore::StoredKey,
        now_unix: u64,
    ) -> Result<ClientHandshake> {
        let algorithm = wire4::sig_alg(key.algorithm)
            .ok_or_else(|| anyhow!("a {} key signs no handshake", key.algorithm.name()))?;
        if key.ended_at(now_unix) {
            bail!(
                "the client's key {} is past its end",
                key.printed_fingerprint()
            );
        }
        Self::start_as(config, algorithm, &key.public, now_unix, |hello| {
            hello.sign_with_key(key)
        })
    }

    fn start_as(
        config: &ClientConfig,
        algorithm: SigAlg,
        public: &[u8],
        now_unix: u64,
        sign: impl FnOnce(&mut ClientHelloV4) -> Result<()>,
    ) -> Result<ClientHandshake> {
        let first = config
            .offer
            .first()
            .ok_or_else(|| anyhow!("a client offers at least one suite"))?;
        // The rules of a peer's policy are those of an offer.
        PeerPolicy::new(first.profile(), &config.offer)?;
        if algorithm.profile() != first.profile() {
            bail!(
                "a {} identity does not offer the {} profile",
                algorithm.name(),
                first.profile().name()
            );
        }
        if config.pins.is_empty() {
            bail!("a client pins at least one key of the gateway");
        }
        if config.qkd_capable && config.sae_id.is_empty() {
            bail!("a client that can fetch a QKD key names its SAE ID");
        }
        let mut kems: Vec<EphemeralKem> = Vec::new();
        for suite in &config.offer {
            if !kems.iter().any(|k| k.alg() == suite.kem()) {
                kems.push(EphemeralKem::generate(suite.kem())?);
            }
        }
        let mut hello = ClientHelloV4 {
            client_random: random_bytes::<32>(),
            timestamp: now_unix,
            target: config.target,
            offered_suites: config.offer.iter().map(|s| s.id()).collect(),
            kem_shares: kems
                .iter()
                .map(EphemeralKem::share)
                .collect::<Vec<KemShare>>(),
            client_sig_alg: algorithm,
            client_vk: public.to_vec(),
            requested_key_size: config.requested_key_size,
            client_sae_id: config.sae_id.clone(),
            qkd_capable: config.qkd_capable,
            hello_sig: Vec::new(),
        };
        sign(&mut hello)?;
        Ok(ClientHandshake {
            hello,
            kems,
            pins: config.pins.clone(),
            accept_pqc_only: config.accept_pqc_only,
            highest_serial_seen: config.highest_serial_seen,
        })
    }

    /// The hello, to send as one frame.
    pub fn hello_bytes(&self) -> Result<Vec<u8>, WireError> {
        self.hello.encode()
    }

    /// Judge the server's answer, in the order of the module's
    /// documentation, and decapsulate. Takes the handshake: its key shares
    /// serve one answer.
    pub fn finish(self, server_hello: &[u8]) -> Result<Accepted, ClientRefused> {
        let answer = ServerHelloV4::decode(server_hello).map_err(ClientRefused::Malformed)?;
        let chosen = answer.chosen_suite;
        if !self.hello.offered_suites.contains(&chosen.id()) {
            return Err(ClientRefused::NotOffered(chosen.id()));
        }
        let print = keystore::fingerprint(key_alg(chosen.sig()), &answer.server_vk)
            .map_err(|_| ClientRefused::NotPinned)?;
        if !self
            .pins
            .iter()
            .any(|pin| pin.algorithm == chosen.sig() && pin.fingerprint == print)
        {
            return Err(ClientRefused::NotPinned);
        }
        let transcript = answer
            .verify_sig(&self.hello)
            .map_err(|_| ClientRefused::BadSignature)?;
        match answer.key_mode {
            KeyMode::PqcOnly if !self.accept_pqc_only => {
                return Err(ClientRefused::PqcOnlyRefused);
            }
            KeyMode::Hybrid if !self.hello.qkd_capable => {
                return Err(ClientRefused::HybridNotAsked);
            }
            _ => {}
        }
        if answer.policy_serial < self.highest_serial_seen {
            return Err(ClientRefused::SerialWentBack {
                seen: self.highest_serial_seen,
                got: answer.policy_serial,
            });
        }
        let kem = self
            .kems
            .into_iter()
            .find(|k| k.alg() == chosen.kem())
            .ok_or_else(|| ClientRefused::Kem("no key share for the chosen suite".to_owned()))?;
        let kem_ss = kem
            .decapsulate(&answer.kem_ciphertext)
            .map_err(|e| ClientRefused::Kem(e.to_string()))?;
        Ok(Accepted {
            answer,
            transcript,
            kem_ss,
        })
    }
}

/// A server's answer the client accepted. In Hybrid the client now fetches
/// the QKD key named [`Self::qkd_key_id`] from its key manager.
pub struct Accepted {
    answer: ServerHelloV4,
    transcript: [u8; 32],
    kem_ss: SharedSecret,
}

impl std::fmt::Debug for Accepted {
    /// The answer's public fields. The shared secret is not printed.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Accepted")
            .field("suite", &self.answer.chosen_suite)
            .field("key_mode", &self.answer.key_mode)
            .field("policy_serial", &self.answer.policy_serial)
            .finish()
    }
}

impl Accepted {
    pub fn suite(&self) -> Suite {
        self.answer.chosen_suite
    }

    pub fn key_mode(&self) -> KeyMode {
        self.answer.key_mode
    }

    /// The identifier of the QKD key to fetch. Empty in PqcOnly.
    pub fn qkd_key_id(&self) -> &str {
        &self.answer.qkd_key_id
    }

    /// The gateway's SAE ID, for the request to the key manager.
    pub fn master_sae_id(&self) -> &str {
        &self.answer.master_sae_id
    }

    /// The serial to remember as the highest seen from this gateway.
    pub fn policy_serial(&self) -> u64 {
        self.answer.policy_serial
    }

    pub fn transcript(&self) -> &[u8; 32] {
        &self.transcript
    }

    /// The session's two record keys. In Hybrid `qkd` is the key the client
    /// fetched, of the length the server's hello says; in PqcOnly, `None`.
    pub fn keys(self, qkd: Option<&[u8]>) -> Result<DirectionKeys> {
        self.answer.derive_keys(&self.transcript, &self.kem_ss, qkd)
    }

    /// The client's end of the session this handshake opened, with the QKD
    /// key as for [`Self::keys`].
    pub fn session(self, qkd: Option<&[u8]>) -> Result<Session4> {
        let transcript = self.transcript;
        let keys = self.keys(qkd)?;
        Ok(Session4::new(&keys, End::Client, &transcript))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keystore::{KeyAlg, KeyRecord};
    use crate::provider;
    use crate::suite::Profile;
    use base64::{engine::general_purpose, Engine as _};
    use std::time::Duration;

    const INSTALL: [u8; 32] = [0x7a; 32];
    const NOW: u64 = 1_795_000_000;
    const SKEW: u64 = 120;

    struct TempDir(std::path::PathBuf);

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// A gateway with a handshake key of each algorithm, and four clients:
    /// `alice` (ML-DSA-87, standard, SAE `sae-a`), `bob` (ML-DSA-87,
    /// standard, no SAE), `carol` (Falcon-512, compact, SAE `sae-c`) and
    /// `dave` (ML-DSA-65, standard).
    struct Bench {
        _dir: TempDir,
        store: KeyStore,
        registry: ClientRegistry,
        alice: SigIdentity,
        bob: SigIdentity,
        carol: SigIdentity,
        dave: SigIdentity,
        guard: Mutex<ReplayGuard>,
        t0: Instant,
    }

    fn add(store: &mut KeyStore, algorithm: KeyAlg, role: Role) -> [u8; 32] {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(algorithm.sign_algorithm())
            .unwrap();
        let record = KeyRecord {
            algorithm,
            role,
            created: NOW - 86_400,
            not_after: NOW + 365 * 86_400,
            secret: provider.export_signing_key(&key).unwrap(),
            public,
        };
        store.add(&record).unwrap().fingerprint
    }

    impl Bench {
        fn new() -> Bench {
            Bench::with_gateway_keys(&[KeyAlg::MlDsa87, KeyAlg::MlDsa65, KeyAlg::Falcon512])
        }

        fn with_gateway_keys(algorithms: &[KeyAlg]) -> Bench {
            let dir = TempDir(
                std::env::temp_dir().join(format!("pqtg-handshake4-test-{}", uuid::Uuid::new_v4())),
            );
            let mut store = KeyStore::create(&dir.0).unwrap();
            for algorithm in algorithms {
                add(&mut store, *algorithm, Role::GatewayHandshake);
            }
            // A relay key, which must never sign a gateway handshake.
            add(&mut store, KeyAlg::MlDsa87, Role::RelayHandshake);
            let alice = SigIdentity::generate(SigAlg::MlDsa87).unwrap();
            let bob = SigIdentity::generate(SigAlg::MlDsa87).unwrap();
            let carol = SigIdentity::generate(SigAlg::Falcon512).unwrap();
            let dave = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
            let b64 = |id: &SigIdentity| general_purpose::STANDARD.encode(id.vk());
            let registry = ClientRegistry::parse(&format!(
                "ml-dsa-87 {} client=alice sae=sae-a\n\
                 ml-dsa-87 {} client=bob tunnel=yes\n\
                 falcon-512 {} client=carol profile=compact sae=sae-c\n\
                 ml-dsa-65 {} client=dave\n",
                b64(&alice),
                b64(&bob),
                b64(&carol),
                b64(&dave)
            ));
            assert!(registry.refused().is_empty(), "{:?}", registry.refused());
            assert_eq!(registry.key_count(), 4);
            Bench {
                _dir: dir,
                store,
                registry,
                alice,
                bob,
                carol,
                dave,
                guard: Mutex::new(ReplayGuard::for_skew(SKEW, 1024)),
                t0: Instant::now(),
            }
        }

        fn gateway(&self) -> Gateway<'_> {
            Gateway {
                install_id: &INSTALL,
                purpose: Purpose::KeyDelivery,
                registry: &self.registry,
                keys: &self.store,
                max_skew_secs: SKEW,
                policy_serial: 7,
                order: None,
            }
        }

        fn pins(&self) -> Vec<ServerPin> {
            self.store
                .with_role(Role::GatewayHandshake)
                .map(|k| ServerPin {
                    algorithm: match k.algorithm {
                        KeyAlg::MlDsa87 => SigAlg::MlDsa87,
                        KeyAlg::MlDsa65 => SigAlg::MlDsa65,
                        _ => SigAlg::Falcon512,
                    },
                    fingerprint: k.fingerprint,
                })
                .collect()
        }

        fn config(&self, offer: &[Suite], sae: &str) -> ClientConfig {
            ClientConfig {
                target: INSTALL,
                offer: offer.to_vec(),
                pins: self.pins(),
                sae_id: sae.to_owned(),
                qkd_capable: !sae.is_empty(),
                requested_key_size: 32,
                accept_pqc_only: true,
                highest_serial_seen: 0,
            }
        }

        fn admit(&self, bytes: &[u8]) -> Result<Admitted<'_>, Refused> {
            self.gateway().admit(bytes, NOW, &self.guard, self.t0)
        }

        fn guard_len(&self) -> usize {
            self.guard.lock().unwrap().len()
        }
    }

    const QKD: [u8; 32] = [0x5c; 32];
    const KEY_ID: &str = "8f4b2c1e-0000-4000-8000-000000000001";

    fn qkd() -> Option<QkdKey<'static>> {
        Some(QkdKey {
            key_id: KEY_ID,
            key: &QKD,
        })
    }

    #[test]
    fn a_registered_client_and_the_gateway_agree_with_every_suite() {
        let bench = Bench::new();
        let cases: [(&SigIdentity, Suite, &str); 3] = [
            (&bench.alice, Suite::Std5, "sae-a"),
            (&bench.bob, Suite::Std5, ""),
            (&bench.carol, Suite::Compact, "sae-c"),
        ];
        for (identity, suite, sae) in cases {
            let hybrid = !sae.is_empty();
            let client =
                ClientHandshake::start(&bench.config(&[suite], sae), identity, NOW).unwrap();
            let admitted = bench.admit(&client.hello_bytes().unwrap()).unwrap();
            assert_eq!(admitted.suite(), suite);
            assert_eq!(admitted.sae_for_qkd(), hybrid.then_some(sae));
            assert_eq!(admitted.requested_key_size(), 32);
            let answer = admitted
                .respond(
                    &bench.gateway(),
                    NOW,
                    if hybrid { qkd() } else { None },
                    "sae-gw",
                )
                .unwrap();
            let accepted = client.finish(&answer.server_hello).unwrap();
            assert_eq!(accepted.suite(), suite);
            assert_eq!(accepted.policy_serial(), 7);
            assert_eq!(accepted.master_sae_id(), "sae-gw");
            assert_eq!(accepted.transcript(), &answer.transcript);
            assert_eq!(
                accepted.key_mode(),
                if hybrid {
                    KeyMode::Hybrid
                } else {
                    KeyMode::PqcOnly
                }
            );
            assert_eq!(accepted.qkd_key_id(), if hybrid { KEY_ID } else { "" });
            let keys = accepted.keys(hybrid.then_some(&QKD[..])).unwrap();
            assert_eq!(keys.c2s, answer.keys.c2s, "{}", suite.name());
            assert_eq!(keys.s2c, answer.keys.s2c, "{}", suite.name());
        }
        assert_eq!(bench.guard_len(), 3);
    }

    #[test]
    fn the_handshake_opens_a_session_both_ends_can_use() {
        let bench = Bench::new();
        for (with_qkd, right_key) in [(true, true), (false, true), (true, false)] {
            let config = bench.config(&[Suite::Std5], "sae-a");
            let (client, answer) = answered(&bench, &config, with_qkd);
            let mut server = answer.session();
            let accepted = client.finish(&answer.server_hello).unwrap();
            let qkd_key = if right_key { QKD } else { [0x5d; 32] };
            let mut client = accepted.session(with_qkd.then_some(&qkd_key[..])).unwrap();
            assert_eq!(client.id(), &answer.transcript);
            assert_eq!(server.id(), client.id());
            let request = client.seal(b"a key request").unwrap();
            if right_key {
                assert_eq!(server.open(&request).unwrap(), b"a key request");
                let response = server.seal(b"a key").unwrap();
                assert_eq!(client.open(&response).unwrap(), b"a key");
            } else {
                // A client that fetched another QKD key has other keys:
                // the handshake finished and the session does not open.
                assert!(server.open(&request).is_err());
            }
        }
    }

    #[test]
    fn the_server_checks_in_order_and_spends_nothing_on_a_stranger() {
        let bench = Bench::new();
        let config = bench.config(&[Suite::Std5], "sae-a");
        let good = ClientHandshake::start(&config, &bench.alice, NOW).unwrap();
        let hello = good.hello.clone();
        let wire = |h: &ClientHelloV4| h.encode().unwrap();

        // Each hello below fails the check named and every later one it
        // can: the first refusal is the one given. Its signature is broken
        // by the change, which is what a stranger's hello looks like.
        let mut h = hello.clone();
        h.target = [0; 32];
        h.client_vk = bench.dave.vk().to_vec();
        h.client_sig_alg = SigAlg::MlDsa65;
        h.hello_sig = vec![0; SigAlg::MlDsa65.sig_len()];
        assert_eq!(bench.admit(&wire(&h)).unwrap_err(), Refused::WrongTarget);

        // A key nobody registered, with an SAE ID and a bad signature.
        let stranger = SigIdentity::generate(SigAlg::MlDsa87).unwrap();
        let mut h = hello.clone();
        h.client_vk = stranger.vk().to_vec();
        assert_eq!(bench.admit(&wire(&h)).unwrap_err(), Refused::UnknownClient);

        // dave: registered, standard, signs with ML-DSA-65, which the
        // default policy does not sign with. Refused before his offer or
        // his signature is looked at.
        let mut h = hello.clone();
        h.client_vk = bench.dave.vk().to_vec();
        h.client_sig_alg = SigAlg::MlDsa65;
        h.hello_sig = vec![0; SigAlg::MlDsa65.sig_len()];
        h.client_sae_id = "sae-a".to_owned();
        assert_eq!(
            bench.admit(&wire(&h)).unwrap_err(),
            Refused::ClientAlgorithm(SigAlg::MlDsa65)
        );

        // alice names bob's... no: an SAE ID that is not on her line, and
        // an offer of the other profile.
        let mut h = hello.clone();
        h.client_sae_id = "sae-c".to_owned();
        h.offered_suites = vec![Suite::Compact.id()];
        assert_eq!(bench.admit(&wire(&h)).unwrap_err(), Refused::SaeNotBound);

        // An offer of the other profile, with a broken signature.
        let mut h = hello.clone();
        h.offered_suites = vec![Suite::Compact.id()];
        assert!(matches!(
            bench.admit(&wire(&h)).unwrap_err(),
            Refused::Offer(_)
        ));

        // A good offer, a broken signature and a stale time: the signature
        // is what is said, and the time is not looked at.
        let mut h = hello.clone();
        h.timestamp = NOW - 10_000;
        assert_eq!(bench.admit(&wire(&h)).unwrap_err(), Refused::BadSignature);

        // None of these touched the replay guard, and none may be recorded
        // against a client by name.
        assert_eq!(bench.guard_len(), 0);
        for refusal in [
            Refused::Malformed(WireError::NotWire4),
            Refused::WrongTarget,
            Refused::UnknownClient,
            Refused::ClientAlgorithm(SigAlg::MlDsa65),
            Refused::SaeNotBound,
            Refused::Offer(String::new()),
            Refused::BadSignature,
        ] {
            assert!(!refusal.proves_the_client(), "{refusal}");
        }
        for refusal in [
            Refused::Stale { skew_secs: 1 },
            Refused::Replay,
            Refused::ReplayCacheFull,
        ] {
            assert!(refusal.proves_the_client(), "{refusal}");
        }

        // The untouched hello is still fresh: nothing above used it up.
        bench.admit(&wire(&hello)).unwrap();
        assert_eq!(bench.guard_len(), 1);
    }

    #[test]
    fn bytes_that_are_no_hello_are_refused_first() {
        let bench = Bench::new();
        assert_eq!(
            bench.admit(b"hello").unwrap_err(),
            Refused::Malformed(WireError::NotWire4)
        );
        let client =
            ClientHandshake::start(&bench.config(&[Suite::Std5], "sae-a"), &bench.alice, NOW)
                .unwrap();
        let mut bytes = client.hello_bytes().unwrap();
        bytes.push(0);
        assert_eq!(
            bench.admit(&bytes).unwrap_err(),
            Refused::Malformed(WireError::TrailingBytes(1))
        );
        // A 3.2 version string in the prefix's place.
        let mut bytes = client.hello_bytes().unwrap();
        bytes[8] = b'3';
        bytes[10] = b'2';
        assert_eq!(
            bench.admit(&bytes).unwrap_err(),
            Refused::Malformed(WireError::NotWire4)
        );
        assert_eq!(bench.guard_len(), 0);
    }

    #[test]
    fn a_stale_or_replayed_hello_is_refused_after_its_signature() {
        let bench = Bench::new();
        let config = bench.config(&[Suite::Std5], "sae-a");

        // The edge of the window is inside it; one second past is not.
        for (at, inside) in [
            (NOW - SKEW, true),
            (NOW + SKEW, true),
            (NOW - SKEW - 1, false),
            (NOW + SKEW + 1, false),
        ] {
            let client = ClientHandshake::start(&config, &bench.alice, at).unwrap();
            let got = bench.admit(&client.hello_bytes().unwrap());
            if inside {
                got.unwrap();
            } else {
                assert_eq!(
                    got.unwrap_err(),
                    Refused::Stale {
                        skew_secs: SKEW + 1
                    }
                );
            }
        }
        // A stale hello is not remembered: only admitted ones are.
        assert_eq!(bench.guard_len(), 2);

        // The same bytes a second time, at once and later in the window.
        let client = ClientHandshake::start(&config, &bench.alice, NOW).unwrap();
        let bytes = client.hello_bytes().unwrap();
        bench.admit(&bytes).unwrap();
        assert_eq!(bench.admit(&bytes).unwrap_err(), Refused::Replay);
        let later = bench.t0 + Duration::from_secs(SKEW);
        assert_eq!(
            bench
                .gateway()
                .admit(&bytes, NOW + SKEW, &bench.guard, later)
                .unwrap_err(),
            Refused::Replay
        );

        // A full guard refuses, and does not forget to make room.
        let small = Mutex::new(ReplayGuard::for_skew(SKEW, 1));
        let first = ClientHandshake::start(&config, &bench.alice, NOW).unwrap();
        let second = ClientHandshake::start(&config, &bench.alice, NOW).unwrap();
        bench
            .gateway()
            .admit(&first.hello_bytes().unwrap(), NOW, &small, bench.t0)
            .unwrap();
        assert_eq!(
            bench
                .gateway()
                .admit(&second.hello_bytes().unwrap(), NOW, &small, bench.t0)
                .unwrap_err(),
            Refused::ReplayCacheFull
        );
    }

    #[test]
    fn a_hello_for_one_gateway_is_refused_by_another() {
        let bench = Bench::new();
        let client =
            ClientHandshake::start(&bench.config(&[Suite::Std5], "sae-a"), &bench.alice, NOW)
                .unwrap();
        let bytes = client.hello_bytes().unwrap();
        // Another gateway that lists the same clients and holds the same
        // keys, with another install identifier.
        let other_install = [0x7b; 32];
        let other = Gateway {
            install_id: &other_install,
            ..bench.gateway()
        };
        assert_eq!(
            other
                .admit(&bytes, NOW, &bench.guard, bench.t0)
                .unwrap_err(),
            Refused::WrongTarget
        );
        bench.admit(&bytes).unwrap();
    }

    /// A tunnel and key delivery are told apart by the hello's target. Each
    /// listener refuses a hello signed for the other, and a tunnel is
    /// refused to a client whose line does not say `tunnel=yes`.
    #[test]
    fn a_hello_for_a_tunnel_and_one_for_keys_are_each_refused_by_the_other() {
        let bench = Bench::new();
        let for_tunnels = Gateway {
            purpose: Purpose::Tunnel,
            ..bench.gateway()
        };
        let target = tunnel_target(&INSTALL);
        assert_ne!(target, INSTALL);
        assert_ne!(target, tunnel_target(&[0x7b; 32]));
        assert_eq!(Purpose::Tunnel.target(&INSTALL), target);
        assert_eq!(Purpose::KeyDelivery.target(&INSTALL), INSTALL);

        // bob's line says tunnel=yes.
        let to_tunnel = ClientConfig {
            target,
            ..bench.config(&[Suite::Std5], "")
        };
        let hello = ClientHandshake::start(&to_tunnel, &bench.bob, NOW)
            .unwrap()
            .hello_bytes()
            .unwrap();
        assert_eq!(bench.admit(&hello).unwrap_err(), Refused::WrongTarget);
        let admitted = for_tunnels
            .admit(&hello, NOW, &bench.guard, bench.t0)
            .unwrap();
        assert_eq!(admitted.client().client, "bob");

        // His hello for keys opens no tunnel, and is served keys.
        let hello = ClientHandshake::start(&bench.config(&[Suite::Std5], ""), &bench.bob, NOW)
            .unwrap()
            .hello_bytes()
            .unwrap();
        assert_eq!(
            for_tunnels
                .admit(&hello, NOW, &bench.guard, bench.t0)
                .unwrap_err(),
            Refused::WrongTarget
        );
        bench.admit(&hello).unwrap();

        // alice's line does not say it: no tunnel, whatever she signs, and
        // the refusal comes before her signature is looked at, so it names
        // nobody.
        let hello = ClientHandshake::start(
            &ClientConfig {
                target,
                ..bench.config(&[Suite::Std5], "sae-a")
            },
            &bench.alice,
            NOW,
        )
        .unwrap()
        .hello_bytes()
        .unwrap();
        let refusal = for_tunnels
            .admit(&hello, NOW, &bench.guard, bench.t0)
            .unwrap_err();
        assert_eq!(refusal, Refused::TunnelNotAllowed);
        assert!(!refusal.proves_the_client());
        assert_eq!(
            refusal.to_string(),
            "no line of this client says tunnel=yes"
        );
    }

    /// The purposes of a hello: keys, a tunnel, a tunnel whose client
    /// answers asks to switch, and the switch of one tunnel, here of two
    /// tunnels with two bindings. A hello signed for one of the five is
    /// admitted by the gateway that serves that one and refused by the four
    /// others, at the check of the target, which comes before the client is
    /// looked up: the refusal names nobody.
    #[test]
    fn a_hello_for_one_purpose_is_refused_under_every_other() {
        let bench = Bench::new();
        let purposes = [
            Purpose::KeyDelivery,
            Purpose::Tunnel,
            Purpose::SwitchingTunnel,
            Purpose::Switch {
                binding: [0x11; 32],
            },
            Purpose::Switch {
                binding: [0x12; 32],
            },
        ];
        // Five targets, all different, and each of them other at another
        // gateway.
        let other_install = [0x7b; 32];
        for (i, a) in purposes.iter().enumerate() {
            assert_ne!(a.target(&INSTALL), a.target(&other_install), "{a:?}");
            for b in &purposes[i + 1..] {
                assert_ne!(a.target(&INSTALL), b.target(&INSTALL), "{a:?} and {b:?}");
            }
        }
        assert_eq!(
            Purpose::SwitchingTunnel.target(&INSTALL),
            switching_tunnel_target(&INSTALL)
        );
        assert_eq!(
            purposes[3].target(&INSTALL),
            switch_target(&INSTALL, &[0x11; 32])
        );

        // bob's line says tunnel=yes, so only the target can refuse him.
        for signed_for in purposes {
            let hello = ClientHandshake::start(
                &ClientConfig {
                    target: signed_for.target(&INSTALL),
                    ..bench.config(&[Suite::Std5], "")
                },
                &bench.bob,
                NOW,
            )
            .unwrap()
            .hello_bytes()
            .unwrap();
            for served in purposes {
                if served == signed_for {
                    continue;
                }
                let refusal = Gateway {
                    purpose: served,
                    ..bench.gateway()
                }
                .admit(&hello, NOW, &bench.guard, bench.t0)
                .unwrap_err();
                assert_eq!(
                    refusal,
                    Refused::WrongTarget,
                    "signed for {signed_for:?}, served {served:?}"
                );
                assert!(!refusal.proves_the_client());
            }
            // Refused four times, the hello left nothing in the replay
            // guard: the purpose it was signed for still admits it.
            let admitted = Gateway {
                purpose: signed_for,
                ..bench.gateway()
            }
            .admit(&hello, NOW, &bench.guard, bench.t0)
            .unwrap();
            assert_eq!(admitted.client().client, "bob");
        }

        // The three purposes of a tunnel ask for tunnel=yes: alice's line
        // does not say it.
        for purpose in &purposes[1..] {
            assert!(purpose.is_of_a_tunnel());
            let hello = ClientHandshake::start(
                &ClientConfig {
                    target: purpose.target(&INSTALL),
                    ..bench.config(&[Suite::Std5], "sae-a")
                },
                &bench.alice,
                NOW,
            )
            .unwrap()
            .hello_bytes()
            .unwrap();
            assert_eq!(
                Gateway {
                    purpose: *purpose,
                    ..bench.gateway()
                }
                .admit(&hello, NOW, &bench.guard, bench.t0)
                .unwrap_err(),
                Refused::TunnelNotAllowed,
                "{purpose:?}"
            );
        }
        assert!(!Purpose::KeyDelivery.is_of_a_tunnel());

        // The binding of a tunnel is not printed.
        assert_eq!(format!("{:?}", purposes[3]), "Switch");
    }

    #[test]
    fn an_offer_changed_on_the_way_fails_before_any_key_is_drawn() {
        let bench = Bench::new();
        let client =
            ClientHandshake::start(&bench.config(&[Suite::Std5], "sae-a"), &bench.alice, NOW)
                .unwrap();
        // A suite added, an unknown one added in front, the order changed:
        // each offer still holds a suite the policy allows, so the choice
        // succeeds and the signature is what refuses.
        for offer in [
            vec![Suite::Std5.id(), Suite::Std3.id()],
            vec![0x10ff, Suite::Std5.id()],
            vec![Suite::Std5.id(), 0x10ff],
        ] {
            let mut h = client.hello.clone();
            h.offered_suites = offer;
            assert_eq!(
                bench.admit(&h.encode().unwrap()).unwrap_err(),
                Refused::BadSignature
            );
        }
        assert_eq!(bench.guard_len(), 0);
    }

    #[test]
    fn an_offer_that_mixes_profiles_or_is_of_the_other_one_is_refused() {
        let bench = Bench::new();
        // Signed by the client itself, so nothing but the offer is wrong.
        let signed = |identity: &SigIdentity, offer: Vec<u16>, kem: wire4::KemShare| {
            let mut h = ClientHelloV4 {
                client_random: random_bytes::<32>(),
                timestamp: NOW,
                target: INSTALL,
                offered_suites: offer,
                kem_shares: vec![kem],
                client_sig_alg: identity.alg(),
                client_vk: identity.vk().to_vec(),
                requested_key_size: 32,
                client_sae_id: String::new(),
                qkd_capable: false,
                hello_sig: Vec::new(),
            };
            h.sign(identity).unwrap();
            h.encode().unwrap()
        };
        let share768 = || {
            EphemeralKem::generate(suite::KemAlg::MlKem768)
                .unwrap()
                .share()
        };
        let share1024 = || {
            EphemeralKem::generate(suite::KemAlg::MlKem1024)
                .unwrap()
                .share()
        };
        let offer_refused = |bytes: Vec<u8>, word: &str| match bench.admit(&bytes).unwrap_err() {
            Refused::Offer(why) => assert!(why.contains(word), "{why}"),
            other => panic!("{other}"),
        };
        // alice, standard: a mixed offer; the compact suite alone; the
        // lighter standard suite alone, which her policy does not list; an
        // unknown suite alone; her suite with no key share for it.
        offer_refused(
            signed(
                &bench.alice,
                vec![Suite::Std5.id(), Suite::Compact.id()],
                share1024(),
            ),
            "mixes profiles",
        );
        offer_refused(
            signed(&bench.alice, vec![Suite::Compact.id()], share768()),
            "its policy is standard",
        );
        offer_refused(
            signed(&bench.alice, vec![Suite::Std3.id()], share768()),
            "no suite in common",
        );
        offer_refused(
            signed(&bench.alice, vec![0x10ff], share1024()),
            "no suite in common",
        );
        offer_refused(
            signed(&bench.alice, vec![Suite::Std5.id()], share768()),
            "no suite in common",
        );
        // carol, compact: a standard suite.
        offer_refused(
            signed(&bench.carol, vec![Suite::Std5.id()], share1024()),
            "its policy is compact",
        );
        // An offer of both standard suites is served with the policy's
        // one, whatever the client's order.
        let admitted = bench
            .admit(&signed(
                &bench.alice,
                vec![Suite::Std3.id(), Suite::Std5.id()],
                share1024(),
            ))
            .unwrap();
        assert_eq!(admitted.suite(), Suite::Std5);
    }

    #[test]
    fn a_gateway_with_no_key_of_the_suite_cannot_choose_it() {
        // A gateway that holds a Falcon key only: a standard client finds
        // no suite, though the store has an ML-DSA-87 key of the relay.
        let bench = Bench::with_gateway_keys(&[KeyAlg::Falcon512]);
        let mut config = bench.config(&[Suite::Std5], "sae-a");
        config.pins = vec![ServerPin {
            algorithm: SigAlg::MlDsa87,
            fingerprint: [1; 32],
        }];
        let client = ClientHandshake::start(&config, &bench.alice, NOW).unwrap();
        assert!(matches!(
            bench.admit(&client.hello_bytes().unwrap()).unwrap_err(),
            Refused::Offer(_)
        ));
        // And a key past its end does not sign: admitted now, the answer a
        // year and a day later finds no key.
        let bench = Bench::new();
        let client =
            ClientHandshake::start(&bench.config(&[Suite::Std5], ""), &bench.bob, NOW).unwrap();
        let admitted = bench.admit(&client.hello_bytes().unwrap()).unwrap();
        assert!(admitted
            .respond(&bench.gateway(), NOW + 366 * 86_400, None, "sae-gw")
            .is_err());
    }

    #[test]
    fn a_qkd_key_goes_only_to_a_client_that_asked_and_is_bound() {
        let bench = Bench::new();
        // bob has no SAE ID: no key is drawn for him.
        let client =
            ClientHandshake::start(&bench.config(&[Suite::Std5], ""), &bench.bob, NOW).unwrap();
        let admitted = bench.admit(&client.hello_bytes().unwrap()).unwrap();
        assert_eq!(admitted.sae_for_qkd(), None);
        assert_eq!(admitted.client().client, "bob");
        assert!(admitted
            .respond(&bench.gateway(), NOW, qkd(), "sae-gw")
            .is_err());
        // bob naming alice's SAE ID, signed by bob himself.
        let mut config = bench.config(&[Suite::Std5], "sae-a");
        config.qkd_capable = true;
        let client = ClientHandshake::start(&config, &bench.bob, NOW).unwrap();
        assert_eq!(
            bench.admit(&client.hello_bytes().unwrap()).unwrap_err(),
            Refused::SaeNotBound
        );
    }

    /// One handshake of alice's up to the server's answer, with the hello
    /// the server saw, so a test can make another answer to it.
    fn answered(bench: &Bench, config: &ClientConfig, with_qkd: bool) -> (ClientHandshake, Answer) {
        let client = ClientHandshake::start(config, &bench.alice, NOW).unwrap();
        let admitted = bench.admit(&client.hello_bytes().unwrap()).unwrap();
        let answer = admitted
            .respond(
                &bench.gateway(),
                NOW,
                if with_qkd { qkd() } else { None },
                "sae-gw",
            )
            .unwrap();
        (client, answer)
    }

    #[test]
    fn the_client_refuses_a_key_it_does_not_pin_before_the_signature() {
        let bench = Bench::new();
        let mut config = bench.config(&[Suite::Std5], "sae-a");
        // Pinned for another algorithm only: the fingerprint is the right
        // one and the algorithm is not.
        let right = bench
            .store
            .signer(Role::GatewayHandshake, KeyAlg::MlDsa87, NOW)
            .unwrap()
            .fingerprint;
        config.pins = vec![ServerPin {
            algorithm: SigAlg::MlDsa65,
            fingerprint: right,
        }];
        let (client, answer) = answered(&bench, &config, true);
        assert_eq!(
            client.finish(&answer.server_hello).unwrap_err(),
            ClientRefused::NotPinned
        );

        // A server that is not the gateway: its own key, a valid signature
        // of its own. The pin refuses it.
        let config = bench.config(&[Suite::Std5], "sae-a");
        let client = ClientHandshake::start(&config, &bench.alice, NOW).unwrap();
        let impostor = SigIdentity::generate(SigAlg::MlDsa87).unwrap();
        let (ct, _) = wire4::encapsulate(
            suite::KemAlg::MlKem1024,
            client.hello.share_for(suite::KemAlg::MlKem1024).unwrap(),
        )
        .unwrap();
        let mut sh = ServerHelloV4 {
            server_random: [9; 32],
            chosen_suite: Suite::Std5,
            server_vk: impostor.vk().to_vec(),
            kem_ciphertext: ct,
            key_mode: KeyMode::PqcOnly,
            qkd_key_id: String::new(),
            master_sae_id: "sae-gw".to_owned(),
            qkd_key_len: 0,
            policy_serial: 7,
            transcript_sig: Vec::new(),
        };
        sh.sign_with_identity(&impostor, &client.hello).unwrap();
        assert_eq!(
            client.finish(&sh.encode().unwrap()).unwrap_err(),
            ClientRefused::NotPinned
        );
    }

    #[test]
    fn the_client_refuses_an_answer_changed_on_the_way() {
        let bench = Bench::new();
        let config = bench.config(&[Suite::Std5], "sae-a");

        // Each field of the answer changed in turn: the signature refuses.
        let changes: [fn(&mut ServerHelloV4); 5] = [
            |sh| sh.policy_serial += 1,
            |sh| sh.qkd_key_id = "8f4b2c1e-0000-4000-8000-000000000002".to_owned(),
            |sh| sh.master_sae_id.push('x'),
            |sh| sh.server_random[0] ^= 1,
            |sh| {
                // Hybrid turned into PqcOnly.
                sh.key_mode = KeyMode::PqcOnly;
                sh.qkd_key_id.clear();
                sh.qkd_key_len = 0;
            },
        ];
        for change in changes {
            let (client, answer) = answered(&bench, &config, true);
            let mut sh = ServerHelloV4::decode(&answer.server_hello).unwrap();
            change(&mut sh);
            assert_eq!(
                client.finish(&sh.encode().unwrap()).unwrap_err(),
                ClientRefused::BadSignature
            );
        }

        // An answer to another hello of the same client.
        let (_, other) = answered(&bench, &config, true);
        let (client, _) = answered(&bench, &config, true);
        assert_eq!(
            client.finish(&other.server_hello).unwrap_err(),
            ClientRefused::BadSignature
        );

        // The version rewritten.
        let (client, answer) = answered(&bench, &config, true);
        let mut bytes = answer.server_hello.clone();
        bytes[8] = b'3';
        assert_eq!(
            client.finish(&bytes).unwrap_err(),
            ClientRefused::Malformed(WireError::NotWire4)
        );
    }

    #[test]
    fn the_client_refuses_a_suite_it_did_not_offer() {
        // carol offers compact. A gateway key of ML-DSA-87 answers with
        // std-5, signed and pinned: refused because it was not offered.
        let bench = Bench::new();
        let config = bench.config(&[Suite::Compact], "sae-c");
        let client = ClientHandshake::start(&config, &bench.carol, NOW).unwrap();
        let key = bench
            .store
            .signer(Role::GatewayHandshake, KeyAlg::MlDsa87, NOW)
            .unwrap();
        let throwaway = EphemeralKem::generate(suite::KemAlg::MlKem1024).unwrap();
        let (ct, _) = wire4::encapsulate(suite::KemAlg::MlKem1024, &throwaway.share().ek).unwrap();
        let mut sh = ServerHelloV4 {
            server_random: [9; 32],
            chosen_suite: Suite::Std5,
            server_vk: key.public.clone(),
            kem_ciphertext: ct,
            key_mode: KeyMode::PqcOnly,
            qkd_key_id: String::new(),
            master_sae_id: "sae-gw".to_owned(),
            qkd_key_len: 0,
            policy_serial: 7,
            transcript_sig: Vec::new(),
        };
        sh.sign(key, &client.hello).unwrap();
        assert_eq!(
            client.finish(&sh.encode().unwrap()).unwrap_err(),
            ClientRefused::NotOffered(Suite::Std5.id())
        );
    }

    #[test]
    fn the_client_holds_the_key_mode_and_the_serial() {
        let bench = Bench::new();

        // A client that requires a QKD key, answered without one.
        let mut config = bench.config(&[Suite::Std5], "sae-a");
        config.accept_pqc_only = false;
        let (client, answer) = answered(&bench, &config, false);
        assert_eq!(
            client.finish(&answer.server_hello).unwrap_err(),
            ClientRefused::PqcOnlyRefused
        );
        // The same client, answered with one.
        let (client, answer) = answered(&bench, &config, true);
        client.finish(&answer.server_hello).unwrap();

        // A serial lower than one seen before; the same serial is fine.
        let mut config = bench.config(&[Suite::Std5], "sae-a");
        config.highest_serial_seen = 8;
        let (client, answer) = answered(&bench, &config, true);
        let refusal = client.finish(&answer.server_hello).unwrap_err();
        assert_eq!(refusal, ClientRefused::SerialWentBack { seen: 8, got: 7 });
        assert!(refusal.to_string().starts_with("ALARM"));
        config.highest_serial_seen = 7;
        let (client, answer) = answered(&bench, &config, true);
        client.finish(&answer.server_hello).unwrap();

        // In Hybrid the keys need the QKD key, at its length.
        let config = bench.config(&[Suite::Std5], "sae-a");
        let (client, answer) = answered(&bench, &config, true);
        assert!(client
            .finish(&answer.server_hello)
            .unwrap()
            .keys(None)
            .is_err());
        let (client, answer) = answered(&bench, &config, true);
        let wrong = client
            .finish(&answer.server_hello)
            .unwrap()
            .keys(Some(&[0x5d; 32]))
            .unwrap();
        assert_ne!(wrong.c2s, answer.keys.c2s, "another QKD key, other keys");
    }

    #[test]
    fn a_client_that_asked_for_no_qkd_key_refuses_one() {
        // bob asks for none. An answer in Hybrid, signed by the gateway's
        // own key over bob's own hello, is refused by bob.
        let bench = Bench::new();
        let config = bench.config(&[Suite::Std5], "");
        let client = ClientHandshake::start(&config, &bench.bob, NOW).unwrap();
        let key = bench
            .store
            .signer(Role::GatewayHandshake, KeyAlg::MlDsa87, NOW)
            .unwrap();
        let (ct, _) = wire4::encapsulate(
            suite::KemAlg::MlKem1024,
            client.hello.share_for(suite::KemAlg::MlKem1024).unwrap(),
        )
        .unwrap();
        let mut sh = ServerHelloV4 {
            server_random: [9; 32],
            chosen_suite: Suite::Std5,
            server_vk: key.public.clone(),
            kem_ciphertext: ct,
            key_mode: KeyMode::Hybrid,
            qkd_key_id: KEY_ID.to_owned(),
            master_sae_id: "sae-gw".to_owned(),
            qkd_key_len: 32,
            policy_serial: 7,
            transcript_sig: Vec::new(),
        };
        sh.sign(key, &client.hello).unwrap();
        assert_eq!(
            client.finish(&sh.encode().unwrap()).unwrap_err(),
            ClientRefused::HybridNotAsked
        );
    }

    #[test]
    fn a_client_that_can_fetch_a_key_and_names_no_sae_id_gets_none() {
        // This library's client refuses to be set up so; a hello written by
        // hand can still say it. bob signs one.
        let bench = Bench::new();
        let mut h = ClientHelloV4 {
            client_random: random_bytes::<32>(),
            timestamp: NOW,
            target: INSTALL,
            offered_suites: vec![Suite::Std5.id()],
            kem_shares: vec![EphemeralKem::generate(suite::KemAlg::MlKem1024)
                .unwrap()
                .share()],
            client_sig_alg: SigAlg::MlDsa87,
            client_vk: bench.bob.vk().to_vec(),
            requested_key_size: 32,
            client_sae_id: String::new(),
            qkd_capable: true,
            hello_sig: Vec::new(),
        };
        h.sign(&bench.bob).unwrap();
        let admitted = bench.admit(&h.encode().unwrap()).unwrap();
        assert_eq!(admitted.sae_for_qkd(), None);
        assert!(admitted
            .respond(&bench.gateway(), NOW, qkd(), "sae-gw")
            .is_err());
    }

    #[test]
    fn an_unpinned_key_is_refused_whatever_its_signature_says() {
        // The pin comes before the signature: an answer under an unpinned
        // key with a signature that does not verify is refused for the
        // key, so no signature of a stranger is ever checked.
        let bench = Bench::new();
        let config = bench.config(&[Suite::Std5], "sae-a");
        let (client, answer) = answered(&bench, &config, true);
        let mut sh = ServerHelloV4::decode(&answer.server_hello).unwrap();
        sh.server_vk = SigIdentity::generate(SigAlg::MlDsa87)
            .unwrap()
            .vk()
            .to_vec();
        assert_eq!(
            client.finish(&sh.encode().unwrap()).unwrap_err(),
            ClientRefused::NotPinned
        );
    }

    #[test]
    fn a_client_signs_with_a_gateway_client_key_of_its_key_store() {
        let bench = Bench::new();
        let dir = TempDir(
            std::env::temp_dir().join(format!("pqtg-handshake4-client-{}", uuid::Uuid::new_v4())),
        );
        let mut store = KeyStore::create(&dir.0).unwrap();
        let print = add(&mut store, KeyAlg::MlDsa87, Role::GatewayClient);
        let wrong_role = add(&mut store, KeyAlg::MlDsa87, Role::GatewayHandshake);
        let key = store
            .find(Role::GatewayClient, KeyAlg::MlDsa87, &print)
            .unwrap();
        // The gateway lists this key as a client named erin.
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-87 {} client=erin\n",
            general_purpose::STANDARD.encode(&key.public)
        ));
        let gateway = Gateway {
            registry: &registry,
            ..bench.gateway()
        };
        let config = bench.config(&[Suite::Std5], "");

        let (client, sites) = crate::signing::sites::during(|| {
            ClientHandshake::start_with_key(&config, key, NOW).unwrap()
        });
        assert_eq!(sites, vec![crate::signing::SignSite::GatewayV4ClientHello]);
        let admitted = gateway
            .admit(&client.hello_bytes().unwrap(), NOW, &bench.guard, bench.t0)
            .unwrap();
        assert_eq!(admitted.client().client, "erin");
        let answer = admitted.respond(&gateway, NOW, None, "sae-gw").unwrap();
        let keys = client
            .finish(&answer.server_hello)
            .unwrap()
            .keys(None)
            .unwrap();
        assert_eq!(keys.c2s, answer.keys.c2s);

        // A key of another role signs no hello, and neither does a key past
        // its end; no signature is made for either.
        let handshake_key = store
            .find(Role::GatewayHandshake, KeyAlg::MlDsa87, &wrong_role)
            .unwrap();
        let (refusals, sites) = crate::signing::sites::during(|| {
            (
                ClientHandshake::start_with_key(&config, handshake_key, NOW).err(),
                ClientHandshake::start_with_key(&config, key, NOW + 366 * 86_400).err(),
            )
        });
        assert!(refusals
            .0
            .unwrap()
            .to_string()
            .contains("a key has one role"));
        assert!(refusals.1.unwrap().to_string().contains("past its end"));
        assert!(sites.is_empty(), "{sites:?}");
    }

    #[test]
    fn a_client_is_set_up_with_one_profile_and_a_pin() {
        let bench = Bench::new();
        let start = |config: &ClientConfig, id: &SigIdentity| {
            ClientHandshake::start(config, id, NOW).map(|_| ())
        };
        let good = bench.config(&[Suite::Std5], "sae-a");
        start(&good, &bench.alice).unwrap();

        let mut c = good.clone();
        c.offer.clear();
        assert!(start(&c, &bench.alice).is_err());
        let mut c = good.clone();
        c.offer = vec![Suite::Std5, Suite::Compact];
        assert!(start(&c, &bench.alice).is_err());
        let mut c = good.clone();
        c.offer = vec![Suite::Std5, Suite::Std5];
        assert!(start(&c, &bench.alice).is_err());
        let mut c = good.clone();
        c.pins.clear();
        assert!(start(&c, &bench.alice).is_err());
        let mut c = good.clone();
        c.sae_id.clear();
        assert!(start(&c, &bench.alice).is_err());
        // A Falcon identity offering the standard profile.
        assert!(start(&good, &bench.carol).is_err());

        // Two suites of one profile: one key share for each algorithm.
        let mut c = good.clone();
        c.offer = vec![Suite::Std5, Suite::Std3];
        let client = ClientHandshake::start(&c, &bench.alice, NOW).unwrap();
        assert_eq!(client.hello.kem_shares.len(), 2);
        let admitted = bench.admit(&client.hello_bytes().unwrap()).unwrap();
        assert_eq!(admitted.suite(), Suite::Std5);
    }

    #[test]
    fn the_policy_of_a_client_is_its_profiles_default() {
        let bench = Bench::new();
        let policy = |name: &str| policy_of(bench.registry.client(name).unwrap());
        assert_eq!(policy("alice").suites(), &[Suite::Std5]);
        assert_eq!(policy("dave").suites(), &[Suite::Std5]);
        assert_eq!(policy("carol").suites(), &[Suite::Compact]);
        assert_eq!(policy("carol").profile(), Profile::Compact);
    }

    /// The lighter suite of the standard profile is for a client whose lines
    /// list it with `suites=`, and for nobody else. `eve` lists it alone;
    /// `finn` lists both while he moves from one key size to the other, the
    /// default first; `dave` holds a key of the same size as eve's and lists
    /// nothing, so he stays refused.
    #[test]
    fn the_lighter_suite_is_for_a_client_whose_lines_list_it() {
        let mut bench = Bench::new();
        let eve = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
        let finn_87 = SigIdentity::generate(SigAlg::MlDsa87).unwrap();
        let finn_65 = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
        let b64 = |id: &SigIdentity| general_purpose::STANDARD.encode(id.vk());
        bench.registry = ClientRegistry::parse(&format!(
            "ml-dsa-87 {} client=alice\n\
             ml-dsa-65 {} client=dave\n\
             ml-dsa-65 {} client=eve suites=std-3\n\
             ml-dsa-87 {} client=finn suites=std-5,std-3\n\
             ml-dsa-65 {} client=finn\n",
            b64(&bench.alice),
            b64(&bench.dave),
            b64(&eve),
            b64(&finn_87),
            b64(&finn_65)
        ));
        assert!(
            bench.registry.refused().is_empty(),
            "{:?}",
            bench.registry.refused()
        );
        let policy = |name: &str| policy_of(bench.registry.client(name).unwrap());
        assert_eq!(policy("dave").suites(), &[Suite::Std5]);
        assert_eq!(policy("eve").suites(), &[Suite::Std3]);
        assert_eq!(policy("finn").suites(), &[Suite::Std5, Suite::Std3]);

        // What the gateway chooses for an offer signed by a client's key.
        let chosen = |identity: &SigIdentity, offer: &[Suite]| {
            let client = ClientHandshake::start(&bench.config(offer, ""), identity, NOW).unwrap();
            bench
                .admit(&client.hello_bytes().unwrap())
                .map(|admitted| admitted.suite())
        };

        // eve: a whole handshake on the lighter suite, the same keys at
        // both ends, signed by the gateway's ML-DSA-65 key.
        let client = ClientHandshake::start(&bench.config(&[Suite::Std3], ""), &eve, NOW).unwrap();
        let admitted = bench.admit(&client.hello_bytes().unwrap()).unwrap();
        assert_eq!(admitted.suite(), Suite::Std3);
        assert_eq!(admitted.client().client, "eve");
        let answer = admitted
            .respond(&bench.gateway(), NOW, None, "sae-gw")
            .unwrap();
        let accepted = client.finish(&answer.server_hello).unwrap();
        assert_eq!(accepted.suite(), Suite::Std3);
        let keys = accepted.keys(None).unwrap();
        assert_eq!(keys.c2s, answer.keys.c2s);
        assert_eq!(keys.s2c, answer.keys.s2c);
        // Her list holds the lighter suite alone: an offer of the default
        // suite, or of both, gets the lighter one or nothing.
        assert_eq!(
            chosen(&eve, &[Suite::Std5, Suite::Std3]).unwrap(),
            Suite::Std3
        );
        match chosen(&eve, &[Suite::Std5]).unwrap_err() {
            Refused::Offer(why) => assert!(why.contains("no suite in common"), "{why}"),
            other => panic!("{other}"),
        }

        // dave: the same key size, and no `suites=` on any line of his.
        assert_eq!(
            chosen(&bench.dave, &[Suite::Std3]).unwrap_err(),
            Refused::ClientAlgorithm(SigAlg::MlDsa65)
        );

        // finn: both of his keys sign in, and the gateway takes the first
        // suite of his list that he offers, whichever key signed and
        // whatever his own order. The lighter suite is chosen only when it
        // is all he offers.
        assert_eq!(
            chosen(&finn_87, &[Suite::Std5, Suite::Std3]).unwrap(),
            Suite::Std5
        );
        assert_eq!(
            chosen(&finn_65, &[Suite::Std3, Suite::Std5]).unwrap(),
            Suite::Std5
        );
        assert_eq!(chosen(&finn_65, &[Suite::Std3]).unwrap(), Suite::Std3);
        assert_eq!(chosen(&finn_87, &[Suite::Std3]).unwrap(), Suite::Std3);

        // alice lists nothing: the lighter suite alone is still refused her.
        match chosen(&bench.alice, &[Suite::Std3]).unwrap_err() {
            Refused::Offer(why) => assert!(why.contains("no suite in common"), "{why}"),
            other => panic!("{other}"),
        }
    }

    /// An order of the root in force (`src/suite_order.rs`): a hello that
    /// would get a retired suite gets the suite adopted if it can have it,
    /// another one if not, the retired one while it has nothing else, and a
    /// refusal from the order's second moment on. A client on a suite the
    /// order does not retire sees nothing of it.
    #[test]
    fn an_order_of_the_root_moves_a_hello_off_a_retired_suite() {
        use crate::suite_order::{SuiteOrder, EVERY_GATEWAY};
        let mut bench = Bench::new();
        let eve = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
        let finn = SigIdentity::generate(SigAlg::MlDsa87).unwrap();
        let finn_65 = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
        let b64 = |id: &SigIdentity| general_purpose::STANDARD.encode(id.vk());
        bench.registry = ClientRegistry::parse(&format!(
            "ml-dsa-87 {} client=alice\n\
             ml-dsa-65 {} client=eve suites=std-3\n\
             ml-dsa-87 {} client=finn suites=std-5,std-3\n\
             ml-dsa-65 {} client=finn\n",
            b64(&bench.alice),
            b64(&eve),
            b64(&finn),
            b64(&finn_65)
        ));
        assert!(bench.registry.refused().is_empty());

        let (from, refused_at) = (NOW + 100, NOW + 200);
        let leave_std5 = SuiteOrder {
            scope: EVERY_GATEWAY,
            serial: 9,
            issued: NOW,
            adopt: Suite::Std3,
            adopt_from: from,
            retire: vec![Suite::Std5],
            refuse_after: refused_at,
        };
        // What the gateway chooses at `at`, with and without the order.
        let chosen = |order: Option<&SuiteOrder>, identity: &SigIdentity, offer: &[Suite], at| {
            let gateway = Gateway {
                order,
                ..bench.gateway()
            };
            let client = ClientHandshake::start(&bench.config(offer, ""), identity, at).unwrap();
            gateway
                .admit(&client.hello_bytes().unwrap(), at, &bench.guard, bench.t0)
                .map(|admitted| admitted.suite())
        };
        let both = [Suite::Std5, Suite::Std3];
        let order = Some(&leave_std5);

        // Without an order, and before the order's first moment: as ever.
        assert_eq!(chosen(None, &finn, &both, from).unwrap(), Suite::Std5);
        assert_eq!(chosen(order, &finn, &both, from - 1).unwrap(), Suite::Std5);
        // From the first moment: the suite adopted, since his line has it
        // and he offers it.
        assert_eq!(chosen(order, &finn, &both, from).unwrap(), Suite::Std3);
        assert_eq!(
            chosen(order, &finn, &both, refused_at).unwrap(),
            Suite::Std3
        );
        // He offers the retired suite alone: it is served until the second
        // moment, and refused from then on.
        let only = [Suite::Std5];
        assert_eq!(
            chosen(order, &finn, &only, refused_at - 1).unwrap(),
            Suite::Std5
        );
        let refusal = chosen(order, &finn, &only, refused_at).unwrap_err();
        assert_eq!(
            refusal,
            Refused::Retired {
                suite: Suite::Std5,
                order: 9
            }
        );
        // Said before the hello's signature was verified: of a stranger.
        assert!(!refusal.proves_the_client());
        assert!(refusal.to_string().contains("std-5"), "{refusal}");
        assert!(refusal.to_string().contains("order 9"), "{refusal}");

        // alice's line has the retired suite alone: the same.
        assert_eq!(
            chosen(order, &bench.alice, &only, refused_at - 1).unwrap(),
            Suite::Std5
        );
        assert!(matches!(
            chosen(order, &bench.alice, &only, refused_at),
            Err(Refused::Retired { .. })
        ));
        // eve is on a suite the order does not retire: nothing changes.
        for at in [from - 1, from, refused_at, refused_at + 1_000] {
            assert_eq!(
                chosen(order, &eve, &[Suite::Std3], at).unwrap(),
                Suite::Std3
            );
        }

        // An order that adopts a suite of another profile: finn cannot have
        // it, so he gets the first suite of his line that is not retired.
        let to_hash = SuiteOrder {
            adopt: Suite::Hash5f,
            ..leave_std5.clone()
        };
        assert_eq!(
            chosen(Some(&to_hash), &finn, &both, from).unwrap(),
            Suite::Std3
        );
        // An order that retires both of his suites: served until the second
        // moment on the one his line puts first, then refused.
        let leave_both = SuiteOrder {
            adopt: Suite::Hash5f,
            retire: vec![Suite::Std5, Suite::Std3],
            ..leave_std5.clone()
        };
        let order = Some(&leave_both);
        assert_eq!(
            chosen(order, &finn, &both, refused_at - 1).unwrap(),
            Suite::Std5
        );
        assert!(matches!(
            chosen(order, &finn, &both, refused_at),
            Err(Refused::Retired {
                suite: Suite::Std5,
                ..
            })
        ));
        assert!(matches!(
            chosen(order, &eve, &[Suite::Std3], refused_at),
            Err(Refused::Retired {
                suite: Suite::Std3,
                ..
            })
        ));
    }
}
