//! The switch of suite inside an open tunnel: the messages, tied to the
//! tunnel, and the tunnel's keys taking the secret of the new handshake.
//!
//! A tunnel opened under wire 4.0 runs on the suite of its opening
//! handshake (`src/relay.rs`, `src/handshake4.rs`). Before this module, to
//! leave that suite the tunnel was closed and the device dialled again
//! (`src/suite_order.rs`). Here the tunnel stays open: the gateway asks,
//! the two ends run a full wire 4.0 handshake under the new suite inside
//! the tunnel, and each direction of the tunnel then mixes what that
//! handshake gave into its next key.
//!
//! ```text
//! gateway  -> device   ASK     the suite to move to
//! device   -> gateway  HELLO   a wire 4.0 hello, offering that suite alone
//! gateway  -> device   ANSWER  the wire 4.0 answer
//! device   -> gateway  DONE    in the last record of an epoch: from the
//!                              next record on, what the device sends is
//!                              under a key that took the handshake's secret
//! gateway  -> device   DONE    the same, for what the gateway sends
//! ```
//!
//! and, either way, `CANNOT` with a reason, from an end that cannot or will
//! not go on.
//!
//! # What the handshake proves
//!
//! When the hello and the answer have passed, each end has proved to the
//! other that it holds a key of the new suite's signature algorithm: the
//! device with a `gateway-client` key the clients' file lists for the
//! tunnel's own client, the gateway with a `gateway-handshake` key the
//! device pins. Both signatures are over this very tunnel (see "Tied to the
//! tunnel").
//!
//! # What the tunnel's keys take
//!
//! The handshake ends, as every handshake of wire 4.0, with two keys and a
//! transcript. The tunnel does not seal with them. Each direction takes
//!
//! ```text
//! switch_c2s = prf(k_c2s, D[relay/v9/switch/key/c2s], transcript)
//! switch_s2c = prf(k_s2c, D[relay/v9/switch/key/s2c], transcript)
//! ```
//!
//! ([`switch_keys`]) and mixes it into its ratchet at one step, the one
//! that follows the record that carries that direction's `DONE`
//! (`relay::ratchet_step_with_switch`):
//!
//! ```text
//! k_{n+1} = prf(k_n, D[relay/v9/switch/ratchet], n+1, fresh, physical, switch_dir)
//! ```
//!
//! The key of the step is the tunnel's current key, so the next key is
//! never less secret than the one before; and it is as secret as the new
//! handshake's secret is, whoever knew the old key. The step has a domain
//! of its own: a step that took the secret of a switch is never the step
//! that took none.
//!
//! The record that carries `DONE` is a COMMIT of the tunnel (`src/relay.rs`,
//! "Record layout"), with a flag that says its step takes that secret. So
//! both ends of a direction change key at the same record, whatever else is
//! under way, and nothing can race it: there is no moment at which one end
//! seals under a key the other does not have. A tunnel counts as being on
//! the new suite once both `DONE` have passed ([`Report::Moved`]).
//!
//! # Tied to the tunnel
//!
//! The hello of a switch is an ordinary wire 4.0 hello. What ties it to the
//! tunnel is its target, a field under the device's signature and in the
//! transcript the gateway signs:
//!
//! ```text
//! binding = prf(K_c2s, D[relay/v9/switch/binding], transcript)
//! target  = H(D[relay/v9/switch/target], install_id, binding)
//! ```
//!
//! where `K_c2s` and `transcript` are those of the handshake that opened the
//! tunnel ([`binding`], `handshake4::switch_target`). Two tunnels never share
//! a binding, since each opening has its own transcript. So a hello signed
//! for one tunnel is refused by every other tunnel, by the opening of a
//! tunnel and by key delivery, at the check of the target, before any
//! signature is verified.
//!
//! This is what the switch is for when a signature algorithm falls. Someone
//! who could forge the old algorithm may have opened one tunnel with the
//! device and another with the gateway, and sit between them. Those are two
//! tunnels with two bindings: the device's hello, signed for the first, is
//! refused in the second, and nobody but the device can sign one for the
//! second with the device's key of the new algorithm. The switch fails at
//! both ends, which is an alarm.
//!
//! # Which tunnels
//!
//! Only a tunnel whose client said, in the hello that opened it, that it
//! answers such asks (`handshake4::Purpose::SwitchingTunnel`): software from
//! before this module refuses a record it does not know and closes, so the
//! gateway sends it none.
//!
//! # The number of an ask
//!
//! The gateway numbers its asks on a tunnel 1, 2, 3, and every message
//! carries the number of the ask it belongs to. An ask replaces the one
//! before it, and an end that waited too long gives its part up: a message
//! of an ask that is no longer under way is then set aside, and its sender
//! told so (`Cannot::TooLate`), in place of being taken for the next ask's.
//! The number is under no signature: it rides inside the tunnel's
//! encryption, which only the two ends of the tunnel can write.
//!
//! # When a switch does not finish
//!
//! The tunnel stays open, on the suite it was on. A direction may by then
//! have taken the handshake's secret while the other has not (the device
//! sent its `DONE`, and the gateway had given the ask up): both ends of that
//! direction took it at the same record, so nothing is out of step, the key
//! is no weaker for it, and the tunnel still counts as being on the suite
//! it was on. What an end holds of a handshake stays with it until the next
//! handshake replaces it, and serves one step of each direction.
//!
//! # On the wire
//!
//! Each message is the data of one record of the tunnel, marked as a
//! message of the switch by a bit of the record's type, which is inside the
//! encryption (`src/relay.rs`, "Record layout"). Such a record is sized,
//! counted and sequenced as a record of the application's data of the same
//! length. An observer who cannot decrypt sees records the application did
//! not cause, of the sizes of a hello and of an answer of the new suite,
//! then one record of the size of a COMMIT each way, out of its usual
//! place: that a switch took place is visible, and with the hash suites so
//! is the size of their signatures.
//!
//! # When the gateway asks
//!
//! When the order of the root in force says so (`src/suite_order.rs`):
//! from the order's first moment, the gateway asks the device of each
//! tunnel that is on a suite the order retires, to move to the suite a
//! hello of that client would get under the order ([`GatewaySwitch::by_order`];
//! the task of the tunnel follows it, `src/relay.rs`). It asks once. A
//! switch so asked that does not take place is an alarm; the tunnel runs
//! on, on the suite it was on, and is closed at the order's second moment
//! as every tunnel on a retired suite is. After a reload of the clients'
//! file the gateway asks once more, since the file may then list what was
//! missing. A tunnel whose client's line has no suite to move to is asked
//! nothing, which is said once. A caller of the library can ask as well
//! (`relay::RelayServer::ask_to_switch`).
//!
//! # Limits
//!
//! - A tunnel whose client did not say it answers asks is not asked, and a
//!   session of key delivery is never moved: both are closed, or left, as
//!   before this module.
//! - A client of the clients' file has one profile, that is one signature
//!   family (`src/policy.rs`). So a switch moves a device inside a family
//!   (from ML-DSA-65 to ML-DSA-87, or from one SLH-DSA to another), not
//!   from one family to another, until a device may hold keys of two.
//! - The key exchange of the tunnel's own renewals is that of the suite
//!   the tunnel is on, each direction from the record at which it takes the
//!   secret of a switch (`src/relay.rs`, `Layout`). The first renewal of a
//!   direction after a switch can still use an offer made before it.
//! - No symbolic model, no Lean statement and no Verus contract covers
//!   these messages or the step that takes their secret.

use crate::client4;
use crate::crypto::DirectionKeys;
use crate::handshake4::{self, ClientConfig, ClientHandshake, Purpose, ServerPin};
use crate::kdf;
use crate::keystore::{KeyStore, Role};
use crate::live::Live;
use crate::policy::{ClientKey, ClientRegistry};
use crate::replay::ReplayGuard;
use crate::suite::{KemAlg, Suite};
use crate::suite_order::{Orders, SuiteOrder};
use crate::wire4;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use zeroize::Zeroizing;

/// The binding of a tunnel opened under wire 4.0, from the two keys and
/// the transcript of the handshake that opened it:
/// `prf(K_c2s, D[relay/v9/switch/binding], transcript)`. Both ends compute
/// it, and it is sent nowhere; the hello of a switch names a hash of it
/// (`handshake4::switch_target`). Public so that the published vectors can
/// pin it.
pub fn binding(keys: &DirectionKeys, transcript: &[u8; 32]) -> [u8; 32] {
    kdf::prf(&keys.c2s, &kdf::RELAY_V9_SWITCH_BINDING, &[transcript])
}

/// What each direction of a tunnel takes from the handshake of a switch,
/// from that handshake's two keys and its transcript:
/// `prf(k_dir, D[relay/v9/switch/key/dir], transcript)`. Neither is a key
/// the tunnel seals with: each enters one step of its direction's ratchet
/// (`relay::ratchet_step_with_switch`). Public so that the published
/// vectors can pin it.
pub fn switch_keys(keys: &DirectionKeys, transcript: &[u8; 32]) -> DirectionKeys {
    DirectionKeys {
        c2s: kdf::prf(&keys.c2s, &kdf::RELAY_V9_SWITCH_KEY_C2S, &[transcript]),
        s2c: kdf::prf(&keys.s2c, &kdf::RELAY_V9_SWITCH_KEY_S2C, &[transcript]),
    }
}

// ── What the tunnel's two directions take ──────────────────────────────────

/// Where one end of a tunnel leaves what its two directions take from the
/// handshake of a switch ([`switch_keys`]), between the moment that
/// handshake finishes at this end and the record at which each direction
/// takes its part (`src/relay.rs`). The end's part of the switches puts it
/// there; the direction that sends and the one that receives each take
/// theirs once.
///
/// What is put replaces what was held. Nothing takes it back: a part that
/// no record claims stays until the next handshake or the end of the
/// tunnel, and is wiped then.
///
/// Each part comes with the key encapsulation of the suite the handshake
/// ran under: from the step that takes the part on, the direction makes
/// the offers of its key changes with it (`src/relay.rs`, "The key
/// encapsulation of a tunnel that takes switches").
#[derive(Clone, Default)]
pub struct KeySlot(Arc<Mutex<Held>>);

/// What one direction takes from the handshake of a switch: the value
/// that enters its key, and the key encapsulation of the suite moved to.
pub type Part = (Zeroizing<[u8; 32]>, KemAlg);

#[derive(Default)]
struct Held {
    sending: Option<Part>,
    receiving: Option<Part>,
}

impl KeySlot {
    pub fn new() -> KeySlot {
        KeySlot::default()
    }

    fn held(&self) -> std::sync::MutexGuard<'_, Held> {
        self.0
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// Hold what the direction this end sends in and the one it receives
    /// in each take, in place of whatever was held, with the key
    /// encapsulation of the suite the handshake ran under.
    pub fn put(&self, sending: &[u8; 32], receiving: &[u8; 32], kem: KemAlg) {
        let mut held = self.held();
        held.sending = Some((Zeroizing::new(*sending), kem));
        held.receiving = Some((Zeroizing::new(*receiving), kem));
    }

    /// Hold what a handshake of a switch gives this end of the tunnel:
    /// the device sends client to server, the gateway server to client.
    fn put_for(&self, end: Side, keys: &DirectionKeys, transcript: &[u8; 32], suite: Suite) {
        let taken = switch_keys(keys, transcript);
        match end {
            Side::Device => self.put(&taken.c2s, &taken.s2c, suite.kem()),
            Side::Gateway => self.put(&taken.s2c, &taken.c2s, suite.kem()),
        }
    }

    /// Whether the direction this end sends in has a part to take.
    pub fn holds_sending(&self) -> bool {
        self.held().sending.is_some()
    }

    /// Whether the direction this end receives in has a part to take.
    pub fn holds_receiving(&self) -> bool {
        self.held().receiving.is_some()
    }

    /// The part of the direction this end sends in: taken once.
    pub fn take_sending_part(&self) -> Option<Part> {
        self.held().sending.take()
    }

    /// The part of the direction this end receives in: taken once.
    pub fn take_receiving_part(&self) -> Option<Part> {
        self.held().receiving.take()
    }

    /// Tests: [`Self::take_sending_part`], the value alone.
    #[cfg(test)]
    pub fn take_sending(&self) -> Option<Zeroizing<[u8; 32]>> {
        self.take_sending_part().map(|(value, _)| value)
    }

    /// Tests: [`Self::take_receiving_part`], the value alone.
    #[cfg(test)]
    pub fn take_receiving(&self) -> Option<Zeroizing<[u8; 32]>> {
        self.take_receiving_part().map(|(value, _)| value)
    }
}

/// Which end of a tunnel.
#[derive(Clone, Copy)]
enum Side {
    Gateway,
    Device,
}

// ── The messages ───────────────────────────────────────────────────────────

/// The most bytes a message of the switch takes: what one record of the
/// tunnel carries.
pub const MAX_MESSAGE_BYTES: usize = crate::relay::MAX_DATA_BYTES;

/// The kind of a message and the number of its ask, in front of each.
const HEADER_BYTES: usize = 1 + 4;

// Whatever hello or answer fits a message is of a length wire 4.0 allows.
const _: () = assert!(MAX_MESSAGE_BYTES - HEADER_BYTES <= wire4::MAX_HELLO_BYTES);

const KIND_ASK: u8 = 0x01;
const KIND_HELLO: u8 = 0x02;
const KIND_ANSWER: u8 = 0x03;
const KIND_CANNOT: u8 = 0x04;
const KIND_DONE: u8 = 0x05;

/// Why an end does not go on with a switch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cannot {
    /// The device's settings do not list the suite.
    NotListed,
    /// The device holds no key that signs for the suite.
    NoKey,
    /// The device pins no key of the gateway for the suite's signature.
    NoPin,
    /// The tunnel is on that suite already.
    AlreadyOn,
    /// The sender refused the message it was sent (the gateway the hello,
    /// the device the answer), or could not make its own.
    Refused,
    /// The message came for an ask the sender had given up, or that another
    /// ask had replaced.
    TooLate,
}

impl Cannot {
    const ALL: [Cannot; 6] = [
        Cannot::NotListed,
        Cannot::NoKey,
        Cannot::NoPin,
        Cannot::AlreadyOn,
        Cannot::Refused,
        Cannot::TooLate,
    ];

    const fn code(self) -> u8 {
        match self {
            Cannot::NotListed => 1,
            Cannot::NoKey => 2,
            Cannot::NoPin => 3,
            Cannot::AlreadyOn => 4,
            Cannot::Refused => 5,
            Cannot::TooLate => 6,
        }
    }

    fn from_code(code: u8) -> Option<Cannot> {
        Cannot::ALL.into_iter().find(|why| why.code() == code)
    }
}

impl std::fmt::Display for Cannot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Cannot::NotListed => "its settings do not list the suite",
            Cannot::NoKey => "it holds no key that signs for the suite",
            Cannot::NoPin => "it pins no key of the gateway for the suite's signature",
            Cannot::AlreadyOn => "the tunnel is on that suite already",
            Cannot::Refused => "it refused the message it was sent, or could not make its own",
            Cannot::TooLate => "the message came after it gave that switch up, or asked another",
        })
    }
}

/// A message of the switch: the data of one record of the tunnel.
///
/// ```text
/// ASK     0x01 ‖ number ‖ suite identifier (2 bytes, big-endian)
/// HELLO   0x02 ‖ number ‖ a wire 4.0 client hello
/// ANSWER  0x03 ‖ number ‖ a wire 4.0 server hello
/// CANNOT  0x04 ‖ number ‖ reason (1 byte)
/// DONE    0x05 ‖ number
/// ```
///
/// `number` is the number of the ask the message belongs to, 4 bytes,
/// big-endian, never 0. `DONE` is the data of the record after which its
/// sender's direction takes the secret of the handshake.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Message {
    Ask { number: u32, suite: Suite },
    Hello { number: u32, hello: Vec<u8> },
    Answer { number: u32, answer: Vec<u8> },
    Cannot { number: u32, why: Cannot },
    Done { number: u32 },
}

/// Why bytes are no message of the switch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unreadable {
    Empty,
    UnknownKind(u8),
    /// More bytes than one record carries.
    TooLong(usize),
    /// A message of a fixed length that has another.
    Length {
        kind: &'static str,
        got: usize,
        expected: usize,
    },
    /// A hello or an answer with no byte of wire 4.0 in it.
    Nothing {
        kind: &'static str,
        got: usize,
    },
    /// The number 0, which no ask has.
    NumberZero,
    UnknownSuite(u16),
    UnknownReason(u8),
}

impl std::fmt::Display for Unreadable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Unreadable::Empty => write!(f, "it is empty"),
            Unreadable::UnknownKind(kind) => write!(f, "its kind, {kind:#04x}, is not known"),
            Unreadable::TooLong(len) => write!(
                f,
                "it is of {len} bytes, where one record carries {MAX_MESSAGE_BYTES} at most"
            ),
            Unreadable::Length {
                kind,
                got,
                expected,
            } => write!(f, "{kind} of {got} bytes, where {expected} are expected"),
            Unreadable::Nothing { kind, got } => write!(
                f,
                "{kind} of {got} bytes, where more than {HEADER_BYTES} are expected"
            ),
            Unreadable::NumberZero => write!(f, "it gives its ask the number 0"),
            Unreadable::UnknownSuite(id) => {
                write!(f, "it names suite 0x{id:04x}, which is not known")
            }
            Unreadable::UnknownReason(code) => write!(f, "its reason, {code}, is not known"),
        }
    }
}

impl Message {
    /// The number of the ask the message belongs to.
    pub const fn number(&self) -> u32 {
        match self {
            Message::Ask { number, .. }
            | Message::Hello { number, .. }
            | Message::Answer { number, .. }
            | Message::Cannot { number, .. }
            | Message::Done { number } => *number,
        }
    }

    /// The bytes to send as the data of one record. Refused: the number 0,
    /// a hello or an answer with no bytes, or one that would not fit one
    /// record.
    pub fn encode(&self) -> Result<Vec<u8>, String> {
        let suite_id;
        let reason;
        let (kind, body): (u8, &[u8]) = match self {
            Message::Ask { suite, .. } => {
                suite_id = suite.id().to_be_bytes();
                (KIND_ASK, &suite_id)
            }
            Message::Hello { hello, .. } => (KIND_HELLO, hello),
            Message::Answer { answer, .. } => (KIND_ANSWER, answer),
            Message::Cannot { why, .. } => {
                reason = [why.code()];
                (KIND_CANNOT, &reason)
            }
            Message::Done { .. } => (KIND_DONE, &[]),
        };
        if self.number() == 0 {
            return Err("a message of the switch for an ask numbered 0: no ask is".to_owned());
        }
        if body.is_empty() && kind != KIND_DONE {
            return Err("a message of the switch with no hello and no answer in it".to_owned());
        }
        let len = HEADER_BYTES + body.len();
        if len > MAX_MESSAGE_BYTES {
            return Err(format!(
                "a message of the switch of {len} bytes does not fit one record \
                 ({MAX_MESSAGE_BYTES} bytes)"
            ));
        }
        let mut out = Vec::with_capacity(len);
        out.push(kind);
        out.extend_from_slice(&self.number().to_be_bytes());
        out.extend_from_slice(body);
        Ok(out)
    }

    /// Read the data of one record. Every length is checked, and nothing
    /// may follow a message.
    pub fn decode(bytes: &[u8]) -> Result<Message, Unreadable> {
        let Some(&kind) = bytes.first() else {
            return Err(Unreadable::Empty);
        };
        if bytes.len() > MAX_MESSAGE_BYTES {
            return Err(Unreadable::TooLong(bytes.len()));
        }
        // The name of the kind, and its length where it has one.
        let (name, fixed) = match kind {
            KIND_ASK => ("an ask", Some(HEADER_BYTES + 2)),
            KIND_HELLO => ("a hello", None),
            KIND_ANSWER => ("an answer", None),
            KIND_CANNOT => ("a refusal", Some(HEADER_BYTES + 1)),
            KIND_DONE => ("a done", Some(HEADER_BYTES)),
            other => return Err(Unreadable::UnknownKind(other)),
        };
        match fixed {
            Some(expected) if bytes.len() != expected => {
                return Err(Unreadable::Length {
                    kind: name,
                    got: bytes.len(),
                    expected,
                })
            }
            None if bytes.len() <= HEADER_BYTES => {
                return Err(Unreadable::Nothing {
                    kind: name,
                    got: bytes.len(),
                })
            }
            _ => {}
        }
        let (header, body) = bytes.split_at(HEADER_BYTES);
        let number = u32::from_be_bytes([header[1], header[2], header[3], header[4]]);
        if number == 0 {
            return Err(Unreadable::NumberZero);
        }
        match kind {
            KIND_ASK => {
                let id = u16::from_be_bytes([body[0], body[1]]);
                match Suite::from_id(id) {
                    Some(suite) => Ok(Message::Ask { number, suite }),
                    None => Err(Unreadable::UnknownSuite(id)),
                }
            }
            KIND_HELLO => Ok(Message::Hello {
                number,
                hello: body.to_vec(),
            }),
            KIND_ANSWER => Ok(Message::Answer {
                number,
                answer: body.to_vec(),
            }),
            KIND_DONE => Ok(Message::Done { number }),
            _ => match Cannot::from_code(body[0]) {
                Some(why) => Ok(Message::Cannot { number, why }),
                None => Err(Unreadable::UnknownReason(body[0])),
            },
        }
    }
}

// ── What an end says of a switch ───────────────────────────────────────────

/// What happened at one end of a switch, for the logs and for whoever asked.
/// At each end, whatever is `Asked` is later `Moved` or `Failed`, with a
/// `Completed` in between when the handshake finished there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Report {
    /// The gateway sent its ask, or the device took one and sent its hello.
    Asked(Suite),
    /// The handshake under the suite finished at this end: the peer proved
    /// that it holds its key of the suite's signature algorithm, for this
    /// tunnel. The tunnel has not moved yet.
    Completed(Suite),
    /// Both directions of the tunnel have taken the secret of the
    /// handshake: the tunnel is on the suite from here on.
    Moved(Suite),
    /// The switch did not take place. `suite` is the one that was asked
    /// for, when this end knows it.
    Failed { suite: Option<Suite>, why: String },
}

impl std::fmt::Display for Report {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Report::Asked(suite) => write!(f, "asked to move to {}", suite.name()),
            Report::Completed(suite) => write!(
                f,
                "the handshake under {} finished at this end, inside the tunnel",
                suite.name()
            ),
            Report::Moved(suite) => write!(
                f,
                "the tunnel is on {} from here on: both its directions took the secret of the \
                 handshake",
                suite.name()
            ),
            Report::Failed {
                suite: Some(suite),
                why,
            } => write!(f, "the move to {} did not take place: {why}", suite.name()),
            Report::Failed { suite: None, why } => write!(f, "no move took place: {why}"),
        }
    }
}

/// What an end awaits from its peer: the next message of the ask of that
/// number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Awaited {
    /// The handshake's message: the device's hello at the gateway, the
    /// gateway's answer at the device.
    Handshake(u32),
    /// The peer's `DONE`.
    Done(u32),
}

impl Awaited {
    /// The number of the ask.
    pub const fn number(self) -> u32 {
        match self {
            Awaited::Handshake(number) | Awaited::Done(number) => number,
        }
    }
}

/// What an end does after an event: a message to send, things to say, both
/// or neither.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Step {
    /// The data of a record to send to the peer, as a message of the switch.
    pub send: Option<Vec<u8>>,
    /// The record that carries `send` is the one after which this end's
    /// sending direction takes the secret of the handshake
    /// (`relay::DirectionalCipher::seal_switch_commit`).
    pub with_key: bool,
    /// What happened, in order.
    pub reports: Vec<Report>,
}

impl Step {
    fn failed(suite: Option<Suite>, why: impl Into<String>) -> Step {
        Step {
            reports: vec![Report::Failed {
                suite,
                why: why.into(),
            }],
            ..Step::default()
        }
    }

    /// A refusal of the ask numbered `number`, sent to the peer and said
    /// of nothing here. A refusal is six bytes, so it always fits a record;
    /// `number` is one a message carried or an ask had, so it is not 0.
    fn tell(number: u32, why: Cannot) -> Step {
        Step {
            send: Message::Cannot { number, why }.encode().ok(),
            ..Step::default()
        }
    }

    /// A refusal sent to the peer, and the failure said here.
    fn cannot(number: u32, suite: Option<Suite>, code: Cannot, why: impl Into<String>) -> Step {
        Step {
            reports: Step::failed(suite, why).reports,
            ..Step::tell(number, code)
        }
    }

    /// This end's `DONE` for the ask numbered `number`, to seal as the
    /// record after which its sending direction takes the secret.
    fn done(number: u32, report: Report) -> Step {
        Step {
            send: Message::Done { number }.encode().ok(),
            with_key: true,
            reports: vec![report],
        }
    }
}

/// A `DONE` comes in the record after which its sender's direction takes
/// the secret of the handshake, and no other message does. What is wrong
/// with `message` in that respect, if anything is.
fn misplaced(message: &Message, with_key: bool) -> Option<&'static str> {
    match (matches!(message, Message::Done { .. }), with_key) {
        (true, false) => Some(
            "the confirmation of a switch in a record after which its direction took no secret",
        ),
        (false, true) => Some(
            "a message of the switch that is no confirmation in the record after which its \
             direction took the secret",
        ),
        _ => None,
    }
}

// ── The gateway's end ──────────────────────────────────────────────────────

/// What the gateway's end of a tunnel judges a hello of a switch with: what
/// the listener judges the hello that opens a tunnel with.
#[derive(Clone)]
pub struct GatewayContext {
    pub keys: Arc<KeyStore>,
    /// The clients' file in force: read at each hello.
    pub registry: Arc<Live<ClientRegistry>>,
    /// The order of the root in force, if any: read at each hello.
    pub orders: Arc<Orders>,
    /// The listener's replay guard.
    pub guard: Arc<Mutex<ReplayGuard>>,
    /// How far a hello's time may be from this clock, in seconds.
    pub max_skew_secs: u64,
}

/// An ask whose handshake finished at the gateway, while the device's
/// `DONE` is awaited.
struct Answered {
    number: u32,
    suite: Suite,
    /// The key that signed the hello, as the clients' file has it.
    key: ClientKey,
}

/// What the order of the root in force asks of a tunnel, at a moment
/// ([`GatewaySwitch::by_order`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByOrder {
    /// Nothing: no order is in force, or it does not retire the suite the
    /// tunnel is on.
    Nothing,
    /// The order retires the tunnel's suite and asks sessions to move from
    /// the moment `at` (seconds since 1970, UTC), which has not come.
    NotBefore { at: u64, order: u64 },
    /// The device is to be asked, now, to move the tunnel to `suite`.
    Move { suite: Suite, order: u64 },
    /// The order retires the tunnel's suite, and the line of the tunnel's
    /// client has no suite this gateway can move it to. Nothing is asked:
    /// the tunnel is closed at the order's second moment, `closes_at`.
    Nowhere { order: u64, closes_at: u64 },
}

/// The means to learn of each order of the root and of each clients' file
/// put in force after a moment ([`GatewaySwitch::changes`]).
pub type Changes = (
    tokio::sync::watch::Receiver<Arc<Option<SuiteOrder>>>,
    tokio::sync::watch::Receiver<Arc<ClientRegistry>>,
);

/// What the gateway's end calls when a tunnel has moved: the suite it is
/// on, and the key of its client that signed for it.
type OnMove = Box<dyn Fn(Suite, &ClientKey) + Send + Sync>;

/// The gateway's end of the switches of one tunnel.
pub struct GatewaySwitch {
    ctx: GatewayContext,
    /// The tunnel's client, by its name in the clients' file.
    client: String,
    /// The suite the tunnel is on.
    suite: Suite,
    binding: [u8; 32],
    /// Where the tunnel's two directions find what they take.
    slot: KeySlot,
    /// The number of the last ask sent on this tunnel: 0 before the first.
    number: u32,
    /// The ask whose hello is awaited: its number and its suite.
    asked: Option<(u32, Suite)>,
    /// The ask whose handshake finished here, whose `DONE` is awaited.
    answered: Option<Answered>,
    on_move: Option<OnMove>,
}

impl GatewaySwitch {
    /// The end of the tunnel that `client` opened under `suite`, whose
    /// binding is `binding` ([`binding`]) and whose two directions take
    /// what a handshake gives them from `slot`.
    pub fn new(
        ctx: GatewayContext,
        client: String,
        suite: Suite,
        binding: [u8; 32],
        slot: KeySlot,
    ) -> Self {
        GatewaySwitch {
            ctx,
            client,
            suite,
            binding,
            slot,
            number: 0,
            asked: None,
            answered: None,
            on_move: None,
        }
    }

    /// Call `told` each time the tunnel has moved, with the suite it is on
    /// and the key of its client that signed for it: what lets the tunnel
    /// in from then on (`src/relay.rs`).
    pub fn telling_of_moves(
        mut self,
        told: impl Fn(Suite, &ClientKey) + Send + Sync + 'static,
    ) -> Self {
        self.on_move = Some(Box::new(told));
        self
    }

    /// What is awaited from the device, if anything is: the hello of an
    /// ask, or its `DONE`.
    pub fn awaited(&self) -> Option<Awaited> {
        self.asked
            .map(|(number, _)| Awaited::Handshake(number))
            .or(self
                .answered
                .as_ref()
                .map(|answered| Awaited::Done(answered.number)))
    }

    /// The suite of the handshake that finished here and whose `DONE` is
    /// awaited, if one is.
    // The library's: the binary reads the reports.
    #[allow(dead_code)]
    pub fn completed(&self) -> Option<Suite> {
        self.answered.as_ref().map(|answered| answered.suite)
    }

    /// The suite the tunnel is on.
    // The library's, as `completed`.
    #[allow(dead_code)]
    pub fn suite(&self) -> Suite {
        self.suite
    }

    /// What the order of the root in force asks of this tunnel at
    /// `now_unix` (seconds since 1970, UTC).
    ///
    /// An order asks a session on a suite it retires to move, from its
    /// first moment on (`SuiteOrder::asks_to_move`). Where to: the suite a
    /// hello of the tunnel's client would get under the order
    /// (`SuiteOrder::choose_under`), that is the suite adopted if the
    /// client's line has it, otherwise the first suite of the line that
    /// the order does not retire; in both cases a suite this gateway holds
    /// a handshake key for. The device's own settings are not known here:
    /// a device that cannot follow says so, and the switch fails.
    pub fn by_order(&self, now_unix: u64) -> ByOrder {
        let order = self.ctx.orders.now();
        let Some(order) = order.as_ref().as_ref() else {
            return ByOrder::Nothing;
        };
        if !order.retire.contains(&self.suite) {
            return ByOrder::Nothing;
        }
        if !order.asks_to_move(self.suite, now_unix) {
            return ByOrder::NotBefore {
                at: order.adopt_from,
                order: order.serial,
            };
        }
        let registry = self.ctx.registry.now();
        // A client the file no longer lists has its tunnel closed at that
        // reload (`src/relay.rs`): nothing is asked of it.
        let Some(client) = registry.client(&self.client) else {
            return ByOrder::Nothing;
        };
        let usable: Vec<Suite> = client
            .suites
            .iter()
            .copied()
            .filter(|suite| {
                self.ctx
                    .keys
                    .signer(
                        Role::GatewayHandshake,
                        wire4::key_alg(suite.sig()),
                        now_unix,
                    )
                    .is_some()
            })
            .collect();
        match order.choose_under(self.suite, &usable, now_unix) {
            Ok(suite) if suite != self.suite => ByOrder::Move {
                suite,
                order: order.serial,
            },
            _ => ByOrder::Nowhere {
                order: order.serial,
                closes_at: order.refuse_after,
            },
        }
    }

    /// The means to learn of each order of the root and of each clients'
    /// file put in force from now on: what [`Self::by_order`] reads may
    /// have changed after either.
    pub fn changes(&self) -> Changes {
        (self.ctx.orders.changes().1, self.ctx.registry.changes().1)
    }

    /// Ask the device to move to `suite`. An ask replaces the one before
    /// it, which is said to have failed if it had not run to its end.
    /// Refused, with nothing sent and nothing replaced: the suite the
    /// tunnel is on.
    pub fn ask(&mut self, suite: Suite) -> Step {
        if suite == self.suite {
            return Step::failed(
                Some(suite),
                "the tunnel is on that suite already, so nothing was asked",
            );
        }
        let Some(number) = self.number.checked_add(1) else {
            return Step::failed(Some(suite), "this tunnel has no number left for an ask");
        };
        let message = match (Message::Ask { number, suite }).encode() {
            Ok(message) => message,
            Err(why) => return Step::failed(Some(suite), why),
        };
        self.number = number;
        let mut reports = Vec::with_capacity(2);
        if let Some((_, replaced)) = self.asked.replace((number, suite)) {
            reports.push(Report::Failed {
                suite: Some(replaced),
                why: "the gateway asked again before the device's hello came".to_owned(),
            });
        }
        if let Some(replaced) = self.answered.take() {
            reports.push(Report::Failed {
                suite: Some(replaced.suite),
                why: "the gateway asked again before the device confirmed the handshake".to_owned(),
            });
        }
        reports.push(Report::Asked(suite));
        Step {
            send: Some(message),
            reports,
            ..Step::default()
        }
    }

    /// The device did not send its next message in time. Nothing is sent:
    /// what comes later for that ask is answered with `Cannot::TooLate`.
    pub fn give_up(&mut self, after: Duration) -> Step {
        if let Some((_, suite)) = self.asked.take() {
            return Step::failed(
                Some(suite),
                format!("the device sent no hello in {after:?}"),
            );
        }
        match self.answered.take() {
            Some(answered) => Step::failed(
                Some(answered.suite),
                format!("the device did not confirm the handshake in {after:?}"),
            ),
            None => Step::default(),
        }
    }

    /// Take a message of the switch that the device sent. `now_unix` is
    /// this end's clock in seconds since 1970-01-01 00:00:00 UTC.
    ///
    /// A hello is judged as the hello that opens a tunnel is
    /// (`handshake4::Gateway::admit`), against the clients' file and the
    /// order in force now, with the tunnel's own target, and then: it is
    /// signed by a key of the tunnel's client, and its suite is the one
    /// asked for. What the tunnel's directions take from the handshake is
    /// held from then on. The device's `DONE` says that what it sends has
    /// taken its part; this end's own `DONE` goes back, and the tunnel has
    /// moved. Signing the answer can take long with a hash suite: call this
    /// off the runtime's workers.
    ///
    /// `with_key`: the record that carried the message is the one after
    /// which what this end receives took the secret of the handshake
    /// (`relay::OpenedRecord::SwitchWithKey`). A `DONE` comes in such a
    /// record and nothing else does: either without the other is refused.
    pub fn on_message(&mut self, bytes: &[u8], with_key: bool, now_unix: u64) -> Step {
        let message = match Message::decode(bytes) {
            Ok(message) => message,
            Err(why) => {
                return self.out_of_place(format!(
                    "the device sent a message of the switch that does not read: {why}"
                ))
            }
        };
        if let Some(why) = misplaced(&message, with_key) {
            return self.out_of_place(format!("the device sent {why}"));
        }
        match message {
            Message::Hello { number, hello } => {
                let suite = match self.asked {
                    Some((asked, suite)) if asked == number => suite,
                    _ => return self.stray(number, "the hello"),
                };
                self.asked = None;
                match self.answer(&hello, number, suite, now_unix) {
                    Ok((answer, key)) => {
                        self.answered = Some(Answered { number, suite, key });
                        Step {
                            send: Some(answer),
                            reports: vec![Report::Completed(suite)],
                            ..Step::default()
                        }
                    }
                    Err(why) => Step::cannot(number, Some(suite), Cannot::Refused, why),
                }
            }
            Message::Done { number } => {
                let answered = match self.answered.take() {
                    Some(answered) if answered.number == number => answered,
                    other => {
                        self.answered = other;
                        return self.stray(number, "the confirmation");
                    }
                };
                // What the device sends has taken its part, at the record
                // that carried this message. This end's sending direction
                // takes its own at the record that carries the answer.
                self.suite = answered.suite;
                if let Some(told) = &self.on_move {
                    told(answered.suite, &answered.key);
                }
                Step::done(number, Report::Moved(answered.suite))
            }
            Message::Cannot { number, why } => {
                let under_way = if self.asked.is_some_and(|(n, _)| n == number) {
                    self.asked.take().map(|(_, suite)| suite)
                } else if self.answered.as_ref().is_some_and(|a| a.number == number) {
                    self.answered.take().map(|answered| answered.suite)
                } else {
                    None
                };
                match under_way {
                    Some(suite) => {
                        Step::failed(Some(suite), format!("the device does not go on: {why}"))
                    }
                    // Of an ask this end gave up or replaced: it was said.
                    None if number <= self.number => Step::default(),
                    None => Step::failed(
                        None,
                        format!("the device refused a switch that was not asked for: {why}"),
                    ),
                }
            }
            Message::Ask { .. } | Message::Answer { .. } => self.out_of_place(
                "the device sent a message of the switch that only a gateway sends".to_owned(),
            ),
        }
    }

    /// A hello or a confirmation whose ask is not the one awaited for it.
    fn stray(&mut self, number: u32, what: &str) -> Step {
        if self
            .awaited()
            .is_some_and(|awaited| awaited.number() == number)
        {
            // The right ask, the wrong moment: a second hello where the
            // confirmation is awaited, or a confirmation before the hello.
            return self.out_of_place(format!(
                "the device sent {what} of a switch at a moment that has no place for it"
            ));
        }
        if number <= self.number {
            // Of an ask this end gave up or replaced: it was said then.
            return Step::tell(number, Cannot::TooLate);
        }
        Step::cannot(
            number,
            None,
            Cannot::Refused,
            format!("the device sent {what} of a switch that was not asked for"),
        )
    }

    /// A message that has no place here. What was awaited ends with it, and
    /// the device is told.
    fn out_of_place(&mut self, why: String) -> Step {
        let under_way = self
            .asked
            .take()
            .or(self.answered.take().map(|a| (a.number, a.suite)));
        match under_way {
            Some((number, suite)) => Step::cannot(number, Some(suite), Cannot::Refused, why),
            None => Step::failed(None, why),
        }
    }

    /// Judge the hello, hold what the tunnel's directions take from the
    /// handshake, and make the answer's message.
    fn answer(
        &self,
        hello: &[u8],
        number: u32,
        asked: Suite,
        now_unix: u64,
    ) -> Result<(Vec<u8>, ClientKey), String> {
        let registry = self.ctx.registry.now();
        let order = self.ctx.orders.now();
        let gateway = handshake4::Gateway {
            install_id: self.ctx.keys.install_id(),
            purpose: Purpose::Switch {
                binding: self.binding,
            },
            registry: &registry,
            keys: &self.ctx.keys,
            max_skew_secs: self.ctx.max_skew_secs,
            // No signed policy changes yet: the serial stays 0.
            policy_serial: 0,
            order: order.as_ref().as_ref(),
        };
        // Remembered in the listener's replay guard, and not counted
        // against the client's allowance of handshakes a minute
        // (`relay.client_handshakes_per_minute`): this end asked for the
        // hello and takes one for each ask (`on_message`), so the client
        // cannot add to them, and an order that moves every tunnel of one
        // client at once is not held back by a bound on abuse.
        let admitted = gateway
            .admit(hello, now_unix, &self.ctx.guard, Instant::now())
            .map_err(|refusal| format!("the hello was refused: {refusal}"))?;
        // The hello's signature has verified: its client is named.
        if admitted.client().client != self.client {
            return Err(format!(
                "the hello is signed by a key of {}, and the tunnel is {}'s",
                admitted.client().client,
                self.client
            ));
        }
        if admitted.suite() != asked {
            return Err(format!(
                "the hello gives the suite {}, and {} was asked for",
                admitted.suite().name(),
                asked.name()
            ));
        }
        let key = admitted.client().clone();
        let answer = admitted
            .respond(&gateway, now_unix, None, "")
            .map_err(|e| format!("the answer could not be made: {e:#}"))?;
        let message = Message::Answer {
            number,
            answer: answer.server_hello.clone(),
        }
        .encode()?;
        // Held before the answer leaves: the device's `DONE` can be the
        // next record this end opens. The handshake's two keys are wiped
        // as `answer` drops.
        self.slot
            .put_for(Side::Gateway, &answer.keys, &answer.transcript, asked);
        Ok((message, key))
    }
}

// ── The device's end ───────────────────────────────────────────────────────

/// What the device's end of a tunnel answers an ask with.
#[derive(Clone)]
pub struct DeviceContext {
    /// The gateway's install identifier.
    pub install_id: [u8; 32],
    /// The suites this device's settings list: it moves to no other.
    pub accepts: Vec<Suite>,
    /// The gateway's keys this device trusts.
    pub pins: Vec<ServerPin>,
    /// The key store that holds the device's `gateway-client` keys.
    pub keys: Arc<KeyStore>,
    /// Where the highest policy serial seen from the gateway is kept.
    pub serial_file: Option<String>,
}

/// An ask the device sent its hello for, while the gateway's answer is
/// awaited.
struct Pending {
    number: u32,
    suite: Suite,
    handshake: ClientHandshake,
    /// The policy serial seen when the handshake started.
    seen: u64,
}

/// The device's end of the switches of one tunnel.
pub struct DeviceSwitch {
    ctx: DeviceContext,
    /// The suite the tunnel is on.
    suite: Suite,
    binding: [u8; 32],
    /// Where the tunnel's two directions find what they take.
    slot: KeySlot,
    /// The number of the last ask taken on this tunnel: 0 before the first.
    last_ask: u32,
    /// Boxed: a handshake that awaits its answer holds its key shares.
    pending: Option<Box<Pending>>,
    /// The ask whose handshake finished here and whose `DONE` this end
    /// sent, while the gateway's is awaited.
    confirming: Option<(u32, Suite)>,
    /// The same, once this end waited too long for the gateway's `DONE`:
    /// it may still come.
    gave_up: Option<(u32, Suite)>,
}

impl DeviceSwitch {
    /// The end of the tunnel this device opened under `suite`, whose
    /// binding is `binding` ([`binding`]) and whose two directions take
    /// what a handshake gives them from `slot`.
    pub fn new(ctx: DeviceContext, suite: Suite, binding: [u8; 32], slot: KeySlot) -> Self {
        DeviceSwitch {
            ctx,
            suite,
            binding,
            slot,
            last_ask: 0,
            pending: None,
            confirming: None,
            gave_up: None,
        }
    }

    /// What is awaited from the gateway, if anything is: the answer to
    /// this end's hello, or the gateway's `DONE`.
    pub fn awaited(&self) -> Option<Awaited> {
        self.pending
            .as_ref()
            .map(|pending| Awaited::Handshake(pending.number))
            .or(self.confirming.map(|(number, _)| Awaited::Done(number)))
    }

    /// The suite of the handshake that finished here and whose `DONE` from
    /// the gateway is awaited, if one is.
    // The library's: the binary reads the reports.
    #[allow(dead_code)]
    pub fn completed(&self) -> Option<Suite> {
        self.confirming.map(|(_, suite)| suite)
    }

    /// The suite the tunnel is on.
    // The library's, as `completed`.
    #[allow(dead_code)]
    pub fn suite(&self) -> Suite {
        self.suite
    }

    /// The gateway did not send its next message in time. Nothing is sent.
    /// An answer that comes later is answered with `Cannot::TooLate`; a
    /// `DONE` that comes later still moves the tunnel, since by then both
    /// directions have taken the handshake's secret.
    pub fn give_up(&mut self, after: Duration) -> Step {
        if let Some(pending) = self.pending.take() {
            return Step::failed(
                Some(pending.suite),
                format!("the gateway sent no answer in {after:?}"),
            );
        }
        match self.confirming.take() {
            Some((number, suite)) => {
                self.gave_up = Some((number, suite));
                Step::failed(
                    Some(suite),
                    format!(
                        "the gateway did not confirm the handshake in {after:?}: what this \
                         device sends has taken its secret, what it receives has not"
                    ),
                )
            }
            None => Step::default(),
        }
    }

    /// Take a message of the switch that the gateway sent. `now_unix` is
    /// this end's clock in seconds since 1970-01-01 00:00:00 UTC.
    ///
    /// An ask is answered with a hello only for a suite the settings list,
    /// with a key the store holds and a pin for the gateway's key; an ask
    /// replaces the one before it, and its number is above every number
    /// before it. An answer is judged as the answer to the hello that opens
    /// a tunnel is (`handshake4::ClientHandshake::finish`): the gateway's
    /// key is pinned, then its signature verifies. What the tunnel's
    /// directions take from the handshake is held from then on, and this
    /// end's `DONE` goes out. The gateway's `DONE` says that what it sends
    /// has taken its part: the tunnel has moved. Signing the hello can take
    /// long with a hash suite: call this off the runtime's workers.
    ///
    /// `with_key`: as for the gateway's end
    /// ([`GatewaySwitch::on_message`]).
    pub fn on_message(&mut self, bytes: &[u8], with_key: bool, now_unix: u64) -> Step {
        let message = match Message::decode(bytes) {
            Ok(message) => message,
            Err(why) => {
                return self.out_of_place(format!(
                    "the gateway sent a message of the switch that does not read: {why}"
                ))
            }
        };
        if let Some(why) = misplaced(&message, with_key) {
            return self.out_of_place(format!("the gateway sent {why}"));
        }
        match message {
            Message::Ask { number, suite } => {
                if number <= self.last_ask {
                    return self.out_of_place(format!(
                        "the gateway numbered an ask {number}, which is not above {}",
                        self.last_ask
                    ));
                }
                self.last_ask = number;
                self.gave_up = None;
                let replaced = match (self.pending.take(), self.confirming.take()) {
                    (Some(pending), _) => Some((
                        pending.suite,
                        "the gateway asked again before its answer came",
                    )),
                    (None, Some((_, suite))) => Some((
                        suite,
                        "the gateway asked again before it confirmed the handshake",
                    )),
                    (None, None) => None,
                };
                let mut step = match self.hello(number, suite, now_unix) {
                    Ok((pending, message)) => {
                        self.pending = Some(pending);
                        Step {
                            send: Some(message),
                            reports: vec![Report::Asked(suite)],
                            ..Step::default()
                        }
                    }
                    Err((code, why)) => Step::cannot(number, Some(suite), code, why),
                };
                if let Some((suite, why)) = replaced {
                    step.reports.insert(
                        0,
                        Report::Failed {
                            suite: Some(suite),
                            why: why.to_owned(),
                        },
                    );
                }
                step
            }
            Message::Answer { number, answer } => {
                let pending = match self.pending.take() {
                    Some(pending) if pending.number == number => pending,
                    other => {
                        self.pending = other;
                        return self.stray(number, "the answer");
                    }
                };
                let suite = pending.suite;
                match self.accept(*pending, &answer) {
                    Ok(()) => {
                        self.confirming = Some((number, suite));
                        Step::done(number, Report::Completed(suite))
                    }
                    Err(why) => Step::cannot(number, Some(suite), Cannot::Refused, why),
                }
            }
            Message::Done { number } => {
                let confirmed = [&mut self.confirming, &mut self.gave_up]
                    .into_iter()
                    .find(|held| held.is_some_and(|(n, _)| n == number))
                    .and_then(Option::take);
                match confirmed {
                    Some((_, suite)) => {
                        // What the gateway sends took its part at the
                        // record that carried this message, and what this
                        // end sends took its own before.
                        self.suite = suite;
                        Step {
                            reports: vec![Report::Moved(suite)],
                            ..Step::default()
                        }
                    }
                    None => self.stray(number, "the confirmation"),
                }
            }
            Message::Cannot { number, why } => {
                let under_way = if self.pending.as_ref().is_some_and(|p| p.number == number) {
                    self.pending.take().map(|pending| pending.suite)
                } else if self.confirming.is_some_and(|(n, _)| n == number) {
                    self.confirming.take().map(|(_, suite)| suite)
                } else {
                    None
                };
                match under_way {
                    Some(suite) => {
                        Step::failed(Some(suite), format!("the gateway does not go on: {why}"))
                    }
                    // Of an ask this end gave up, or that another replaced:
                    // it was said then.
                    None if number <= self.last_ask => {
                        if self.gave_up.is_some_and(|(n, _)| n == number) {
                            self.gave_up = None;
                        }
                        Step::default()
                    }
                    None => Step::failed(
                        None,
                        format!("the gateway refused a switch that it did not ask for: {why}"),
                    ),
                }
            }
            Message::Hello { .. } => self.out_of_place(
                "the gateway sent a message of the switch that only a device sends".to_owned(),
            ),
        }
    }

    /// An answer or a confirmation whose ask is not the one awaited for it.
    fn stray(&mut self, number: u32, what: &str) -> Step {
        if self
            .awaited()
            .is_some_and(|awaited| awaited.number() == number)
        {
            // The right ask, the wrong moment: a second answer where the
            // confirmation is awaited, or a confirmation before the answer.
            return self.out_of_place(format!(
                "the gateway sent {what} of a switch at a moment that has no place for it"
            ));
        }
        if number <= self.last_ask {
            // Of an ask this end gave up, or that another replaced: it was
            // said then. The gateway counts that handshake as finished, so
            // it is told.
            return Step::tell(number, Cannot::TooLate);
        }
        Step::cannot(
            number,
            None,
            Cannot::Refused,
            format!("the gateway sent {what} of a switch it did not ask for"),
        )
    }

    /// A message that has no place here. What was awaited ends with it, and
    /// the gateway is told.
    fn out_of_place(&mut self, why: String) -> Step {
        let under_way = self
            .pending
            .take()
            .map(|pending| (pending.number, pending.suite))
            .or(self.confirming.take());
        match under_way {
            Some((number, suite)) => Step::cannot(number, Some(suite), Cannot::Refused, why),
            None => Step::failed(None, why),
        }
    }

    /// The hello for the ask numbered `number` to move to `suite`, signed,
    /// with what awaits its answer.
    fn hello(
        &self,
        number: u32,
        suite: Suite,
        now_unix: u64,
    ) -> Result<(Box<Pending>, Vec<u8>), (Cannot, String)> {
        if suite == self.suite {
            return Err((
                Cannot::AlreadyOn,
                "the gateway asks for the suite the tunnel is on".to_owned(),
            ));
        }
        if !self.ctx.accepts.contains(&suite) {
            return Err((
                Cannot::NotListed,
                "this device's settings do not list that suite".to_owned(),
            ));
        }
        let algorithm = wire4::key_alg(suite.sig());
        let Some(key) = self
            .ctx
            .keys
            .signer(Role::GatewayClient, algorithm, now_unix)
        else {
            return Err((
                Cannot::NoKey,
                format!(
                    "the key store {} has no gateway-client key of {} that still signs",
                    self.ctx.keys.folder().display(),
                    suite.sig().name()
                ),
            ));
        };
        if !self.ctx.pins.iter().any(|pin| pin.algorithm == suite.sig()) {
            return Err((
                Cannot::NoPin,
                format!(
                    "this device pins no key of the gateway of {}",
                    suite.sig().name()
                ),
            ));
        }
        let local = |e: anyhow::Error| (Cannot::Refused, format!("{e:#}"));
        let seen = client4::read_serial(self.ctx.serial_file.as_deref()).map_err(local)?;
        let config = ClientConfig {
            target: Purpose::Switch {
                binding: self.binding,
            }
            .target(&self.ctx.install_id),
            offer: vec![suite],
            pins: self.ctx.pins.clone(),
            // A tunnel's handshake takes no key from a key manager yet.
            sae_id: String::new(),
            qkd_capable: false,
            requested_key_size: 0,
            accept_pqc_only: true,
            highest_serial_seen: seen,
        };
        let handshake = ClientHandshake::start_with_key(&config, key, now_unix).map_err(local)?;
        let hello = handshake
            .hello_bytes()
            .map_err(|e| (Cannot::Refused, e.to_string()))?;
        let message = Message::Hello { number, hello }
            .encode()
            .map_err(|why| (Cannot::Refused, why))?;
        Ok((
            Box::new(Pending {
                number,
                suite,
                handshake,
                seen,
            }),
            message,
        ))
    }

    /// Judge the gateway's answer to this end's hello, and hold what the
    /// tunnel's directions take from the handshake.
    fn accept(&self, pending: Pending, answer: &[u8]) -> Result<(), String> {
        let suite = pending.suite;
        let accepted = pending
            .handshake
            .finish(answer)
            .map_err(|refusal| format!("the gateway's answer was refused: {refusal}"))?;
        let serial = accepted.policy_serial();
        let transcript = *accepted.transcript();
        let keys = accepted
            .keys(None)
            .map_err(|e| format!("the keys of the handshake: {e:#}"))?;
        if let Some(path) = self
            .ctx
            .serial_file
            .as_deref()
            .filter(|_| serial > pending.seen)
        {
            client4::write_serial(path, serial).map_err(|e| format!("{e:#}"))?;
        }
        // Held before this end's `DONE` is made. The handshake's two keys
        // are wiped as `keys` drops.
        self.slot.put_for(Side::Device, &keys, &transcript, suite);
        Ok(())
    }
}

// ── Either end ─────────────────────────────────────────────────────────────

/// One end of the switches of a tunnel, as the tunnel drives it
/// (`relay::splice_switching`).
pub enum End {
    Gateway(GatewaySwitch),
    Device(DeviceSwitch),
}

impl End {
    /// Ask the peer to move to `suite`: the gateway's alone. A device asks
    /// for nothing, and says so.
    pub fn ask(&mut self, suite: Suite) -> Step {
        match self {
            End::Gateway(end) => end.ask(suite),
            End::Device(_) => {
                Step::failed(Some(suite), "a device asks for no switch: the gateway does")
            }
        }
    }

    /// Take a message of the switch that the peer sent, and whether its
    /// record was the one after which what this end receives took the
    /// secret of the handshake.
    pub fn on_message(&mut self, bytes: &[u8], with_key: bool, now_unix: u64) -> Step {
        match self {
            End::Gateway(end) => end.on_message(bytes, with_key, now_unix),
            End::Device(end) => end.on_message(bytes, with_key, now_unix),
        }
    }

    /// What the order of the root in force asks of the tunnel at
    /// `now_unix`: the gateway's alone to say. A device follows asks.
    pub fn by_order(&self, now_unix: u64) -> ByOrder {
        match self {
            End::Gateway(end) => end.by_order(now_unix),
            End::Device(_) => ByOrder::Nothing,
        }
    }

    /// The means to learn of what may change [`Self::by_order`], at the
    /// gateway's end.
    pub fn changes(&self) -> Option<Changes> {
        match self {
            End::Gateway(end) => Some(end.changes()),
            End::Device(_) => None,
        }
    }

    /// What is awaited from the peer, if anything is.
    pub fn awaited(&self) -> Option<Awaited> {
        match self {
            End::Gateway(end) => end.awaited(),
            End::Device(end) => end.awaited(),
        }
    }

    /// The peer did not send its next message in the time `after`.
    pub fn give_up(&mut self, after: Duration) -> Step {
        match self {
            End::Gateway(end) => end.give_up(after),
            End::Device(end) => end.give_up(after),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keystore::{KeyAlg, KeyRecord};
    use crate::provider;
    use crate::suite::SigAlg;
    use crate::suite_order;
    use base64::{engine::general_purpose::STANDARD as B64, Engine as _};
    use std::path::{Path, PathBuf};

    const NOW: u64 = 1_795_000_000;
    const SKEW: u64 = 120;
    const MINUTE: Duration = Duration::from_secs(60);
    /// The bindings of two tunnels.
    const A: [u8; 32] = [0xa1; 32];
    const B: [u8; 32] = [0xb2; 32];

    struct TempDir(PathBuf);

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn store(folder: &Path, algorithms: &[KeyAlg], role: Role) -> KeyStore {
        let mut store = KeyStore::create(folder).unwrap();
        for algorithm in algorithms {
            let provider = provider::current();
            let (key, public) = provider
                .generate_signing_key(algorithm.sign_algorithm())
                .unwrap();
            store
                .add(&KeyRecord {
                    algorithm: *algorithm,
                    role,
                    created: NOW - 86_400,
                    not_after: NOW + 365 * 86_400,
                    secret: provider.export_signing_key(&key).unwrap(),
                    public,
                })
                .unwrap();
        }
        store
    }

    /// A gateway with a handshake key of ML-DSA-65 and one of ML-DSA-87,
    /// and a device, `sensor`, with a client key of each, whose two lines
    /// let it have `std-3` and `std-5` and open tunnels. The tunnels of
    /// these tests opened under `std-3`.
    struct Bench {
        _dir: TempDir,
        gateway: GatewayContext,
        device: DeviceContext,
    }

    const BOTH: [KeyAlg; 2] = [KeyAlg::MlDsa65, KeyAlg::MlDsa87];

    impl Bench {
        fn new() -> Bench {
            Bench::with_gateway_keys(&BOTH)
        }

        /// The same, with a gateway that holds a handshake key of each of
        /// `algorithms` alone.
        fn with_gateway_keys(algorithms: &[KeyAlg]) -> Bench {
            let dir = TempDir(
                std::env::temp_dir().join(format!("pqtg-switch-test-{}", uuid::Uuid::new_v4())),
            );
            std::fs::create_dir_all(&dir.0).unwrap();
            let gateway_keys = store(&dir.0.join("gateway"), algorithms, Role::GatewayHandshake);
            let device_keys = store(&dir.0.join("device"), &BOTH, Role::GatewayClient);
            let lines: String = device_keys
                .with_role(Role::GatewayClient)
                .map(|key| {
                    format!(
                        "{} {} client=sensor suites=std-3,std-5 tunnel=yes\n",
                        key.algorithm.name(),
                        B64.encode(&key.public)
                    )
                })
                .collect();
            let registry = ClientRegistry::parse(&lines);
            assert!(registry.refused().is_empty(), "{:?}", registry.refused());
            assert_eq!(registry.key_count(), 2);
            let pins = gateway_keys
                .with_role(Role::GatewayHandshake)
                .map(|key| ServerPin {
                    algorithm: wire4::sig_alg(key.algorithm).unwrap(),
                    fingerprint: key.fingerprint,
                })
                .collect();
            let install_id = *gateway_keys.install_id();
            Bench {
                _dir: dir,
                gateway: GatewayContext {
                    keys: Arc::new(gateway_keys),
                    registry: Arc::new(Live::new(registry)),
                    orders: suite_order::no_orders(),
                    guard: Arc::new(Mutex::new(ReplayGuard::for_skew(SKEW, 1024))),
                    max_skew_secs: SKEW,
                },
                device: DeviceContext {
                    install_id,
                    accepts: vec![Suite::Std3, Suite::Std5],
                    pins,
                    keys: Arc::new(device_keys),
                    serial_file: None,
                },
            }
        }

        fn gateway_end(&self, binding: [u8; 32]) -> GatewaySwitch {
            self.gateway_with(binding, KeySlot::new())
        }

        fn gateway_with(&self, binding: [u8; 32], slot: KeySlot) -> GatewaySwitch {
            GatewaySwitch::new(
                self.gateway.clone(),
                "sensor".to_owned(),
                Suite::Std3,
                binding,
                slot,
            )
        }

        fn device_end(&self, binding: [u8; 32]) -> DeviceSwitch {
            self.device_with(binding, KeySlot::new())
        }

        fn device_with(&self, binding: [u8; 32], slot: KeySlot) -> DeviceSwitch {
            DeviceSwitch::new(self.device.clone(), Suite::Std3, binding, slot)
        }

        /// The two ends of one tunnel.
        fn tunnel(&self, binding: [u8; 32]) -> (GatewaySwitch, DeviceSwitch) {
            (self.gateway_end(binding), self.device_end(binding))
        }
    }

    /// The message a step sends.
    #[track_caller]
    fn sent(step: &Step) -> Message {
        Message::decode(step.send.as_deref().expect("a message to send")).unwrap()
    }

    fn bytes(message: Message) -> Vec<u8> {
        message.encode().unwrap()
    }

    /// Hand what `step` sends to the other end.
    #[track_caller]
    fn pass(step: &Step) -> &[u8] {
        step.send.as_deref().expect("a message to send")
    }

    /// The step said one thing, a failure for `suite` whose reason holds
    /// `with`.
    #[track_caller]
    fn failed(step: &Step, suite: Option<Suite>, with: &str) {
        match step.reports.as_slice() {
            [Report::Failed { suite: s, why }] if *s == suite && why.contains(with) => {}
            other => panic!("expected one failure for {suite:?} with {with:?}, got {other:?}"),
        }
    }

    /// The step sends a refusal of the ask `number` for the reason `why`,
    /// in a record that takes no key.
    #[track_caller]
    fn refuses(step: &Step, number: u32, why: Cannot) {
        assert_eq!(sent(step), Message::Cannot { number, why });
        assert!(!step.with_key);
    }

    /// The gateway asks for `suite`, and the hello and the answer pass:
    /// the gateway's step that sends the answer, and the device's that
    /// sends its `DONE`.
    #[track_caller]
    fn handshake(
        gateway: &mut GatewaySwitch,
        device: &mut DeviceSwitch,
        suite: Suite,
    ) -> (Step, Step) {
        let ask = gateway.ask(suite);
        let hello = device.on_message(pass(&ask), ask.with_key, NOW);
        let answer = gateway.on_message(pass(&hello), hello.with_key, NOW);
        assert_eq!(answer.reports, [Report::Completed(suite)]);
        let done = device.on_message(pass(&answer), answer.with_key, NOW);
        assert_eq!(done.reports, [Report::Completed(suite)]);
        (answer, done)
    }

    #[test]
    fn a_message_reads_back_and_nothing_else_reads() {
        let hello = vec![0x5a; 4627];
        let messages = [
            Message::Ask {
                number: 1,
                suite: Suite::Std5,
            },
            Message::Ask {
                number: u32::MAX,
                suite: Suite::Hash5f,
            },
            Message::Hello {
                number: 2,
                hello: hello.clone(),
            },
            Message::Answer {
                number: 3,
                answer: vec![7],
            },
            Message::Cannot {
                number: 0x0102_0304,
                why: Cannot::TooLate,
            },
            Message::Done { number: 9 },
        ];
        for message in &messages {
            let encoded = message.encode().unwrap();
            assert_eq!(&Message::decode(&encoded).unwrap(), message);
            assert_eq!(encoded[1..5], message.number().to_be_bytes(), "{message:?}");
        }
        // The layout, byte for byte.
        assert_eq!(
            bytes(Message::Ask {
                number: 1,
                suite: Suite::Std5
            }),
            [0x01, 0, 0, 0, 1, 0x10, 0x02]
        );
        assert_eq!(
            bytes(Message::Cannot {
                number: 0x0102_0304,
                why: Cannot::TooLate
            }),
            [0x04, 1, 2, 3, 4, 6]
        );
        let encoded = bytes(messages[2].clone());
        assert_eq!(encoded.len(), 5 + hello.len());
        assert_eq!((encoded[0], &encoded[5..]), (0x02, hello.as_slice()));
        assert_eq!(bytes(messages[3].clone()), [0x03, 0, 0, 0, 3, 7]);
        assert_eq!(bytes(Message::Done { number: 9 }), [0x05, 0, 0, 0, 9]);
        // Every reason has its code, and no two share one.
        for (i, why) in Cannot::ALL.into_iter().enumerate() {
            assert_eq!(usize::from(why.code()), i + 1);
            assert_eq!(Cannot::from_code(why.code()), Some(why));
            assert!(!why.to_string().is_empty());
        }

        // What does not read.
        assert_eq!(Message::decode(&[]), Err(Unreadable::Empty));
        for kind in [0x00u8, 0x06, 0x08, 0x30, 0xff] {
            assert_eq!(
                Message::decode(&[kind, 0, 0, 0, 1, 0x10, 0x02]),
                Err(Unreadable::UnknownKind(kind))
            );
        }
        // An ask, a refusal and a done have one length each: a byte less or
        // more is refused.
        for (kind, name, expected) in [
            (0x01u8, "an ask", 7usize),
            (0x04, "a refusal", 6),
            (0x05, "a done", 5),
        ] {
            for len in (1..12).filter(|len| *len != expected) {
                let mut message = vec![kind, 0, 0, 0, 1, 0x10, 0x02, 0, 0, 0, 0, 0];
                message.truncate(len);
                assert_eq!(
                    Message::decode(&message),
                    Err(Unreadable::Length {
                        kind: name,
                        got: len,
                        expected
                    })
                );
            }
        }
        // A hello and an answer carry one byte of wire 4.0 at least.
        for (kind, name) in [(0x02u8, "a hello"), (0x03, "an answer")] {
            for len in 1..=5 {
                let mut message = vec![kind, 0, 0, 0, 1];
                message.truncate(len);
                assert_eq!(
                    Message::decode(&message),
                    Err(Unreadable::Nothing {
                        kind: name,
                        got: len
                    })
                );
            }
        }
        // The number 0, a suite and a reason nobody knows.
        for zero in [
            &[0x01u8, 0, 0, 0, 0, 0x10, 0x02][..],
            &[0x02, 0, 0, 0, 0, 9],
            &[0x05, 0, 0, 0, 0],
        ] {
            assert_eq!(Message::decode(zero), Err(Unreadable::NumberZero));
        }
        assert_eq!(
            Message::decode(&[0x01, 0, 0, 0, 1, 0x10, 0xff]),
            Err(Unreadable::UnknownSuite(0x10ff))
        );
        for code in [0u8, 7, 0xff] {
            assert_eq!(
                Message::decode(&[0x04, 0, 0, 0, 1, code]),
                Err(Unreadable::UnknownReason(code))
            );
        }
        for unreadable in [
            Unreadable::Empty,
            Unreadable::UnknownKind(9),
            Unreadable::TooLong(70_000),
            Unreadable::NumberZero,
        ] {
            assert!(!unreadable.to_string().is_empty());
        }

        // What is not sent: the number 0, a hello with nothing in it.
        assert!(Message::Ask {
            number: 0,
            suite: Suite::Std5
        }
        .encode()
        .is_err());
        assert!(Message::Done { number: 0 }.encode().is_err());
        assert!(Message::Hello {
            number: 1,
            hello: Vec::new()
        }
        .encode()
        .is_err());
    }

    /// A message is the data of one record: the longest hello that fits is
    /// sent and read, and a byte more is neither.
    #[test]
    fn a_message_fits_one_record_of_the_tunnel() {
        assert_eq!(MAX_MESSAGE_BYTES, crate::relay::MAX_DATA_BYTES);
        let longest = Message::Hello {
            number: 1,
            hello: vec![3; MAX_MESSAGE_BYTES - HEADER_BYTES],
        };
        let encoded = longest.encode().unwrap();
        assert_eq!(encoded.len(), MAX_MESSAGE_BYTES);
        assert_eq!(Message::decode(&encoded).unwrap(), longest);
        let over = Message::Answer {
            number: 1,
            answer: vec![3; MAX_MESSAGE_BYTES - HEADER_BYTES + 1],
        };
        assert!(over
            .encode()
            .unwrap_err()
            .contains("does not fit one record"));
        let mut raw = encoded;
        raw.push(3);
        assert_eq!(
            Message::decode(&raw),
            Err(Unreadable::TooLong(MAX_MESSAGE_BYTES + 1))
        );
    }

    /// The five messages. What each end holds for the tunnel's two
    /// directions is the same as what the other holds for them, and is
    /// held before the message that lets the peer use it leaves. Only the
    /// two `DONE` go in a record that takes a key. The tunnel is on the
    /// new suite once both have passed, and whoever watches what lets the
    /// tunnel in is told the suite and the key that signed for it.
    #[test]
    fn the_five_messages_move_the_tunnel() {
        let bench = Bench::new();
        let (at_gateway, at_device) = (KeySlot::new(), KeySlot::new());
        let moves = Arc::new(Mutex::new(Vec::new()));
        let told = moves.clone();
        let mut gateway =
            bench
                .gateway_with(A, at_gateway.clone())
                .telling_of_moves(move |suite, key| {
                    told.lock()
                        .unwrap()
                        .push((suite, key.client.clone(), key.algorithm));
                });
        let mut device = bench.device_with(A, at_device.clone());
        assert_eq!((gateway.awaited(), device.awaited()), (None, None));
        assert_eq!(
            (gateway.suite(), device.suite()),
            (Suite::Std3, Suite::Std3)
        );

        let ask = gateway.ask(Suite::Std5);
        assert_eq!(
            sent(&ask),
            Message::Ask {
                number: 1,
                suite: Suite::Std5
            }
        );
        assert_eq!(ask.reports, [Report::Asked(Suite::Std5)]);
        assert!(!ask.with_key);
        assert_eq!(gateway.awaited(), Some(Awaited::Handshake(1)));

        let hello = device.on_message(pass(&ask), ask.with_key, NOW);
        assert!(matches!(sent(&hello), Message::Hello { number: 1, .. }));
        assert_eq!(hello.reports, [Report::Asked(Suite::Std5)]);
        assert!(!hello.with_key);
        assert_eq!(device.awaited(), Some(Awaited::Handshake(1)));
        assert!(!at_gateway.holds_sending() && !at_gateway.holds_receiving());

        // The gateway holds both parts before its answer leaves.
        let answer = gateway.on_message(pass(&hello), hello.with_key, NOW);
        assert!(matches!(sent(&answer), Message::Answer { number: 1, .. }));
        assert_eq!(answer.reports, [Report::Completed(Suite::Std5)]);
        assert!(!answer.with_key);
        assert_eq!(gateway.awaited(), Some(Awaited::Done(1)));
        assert_eq!(gateway.completed(), Some(Suite::Std5));
        assert_eq!(gateway.suite(), Suite::Std3);
        assert!(at_gateway.holds_sending() && at_gateway.holds_receiving());
        assert!(!at_device.holds_sending() && !at_device.holds_receiving());

        // The device holds both before its DONE leaves, and its DONE goes
        // in the record that takes its sending part.
        let done = device.on_message(pass(&answer), answer.with_key, NOW);
        assert_eq!(sent(&done), Message::Done { number: 1 });
        assert!(done.with_key);
        assert_eq!(done.reports, [Report::Completed(Suite::Std5)]);
        assert_eq!(device.awaited(), Some(Awaited::Done(1)));
        assert_eq!(device.suite(), Suite::Std3);
        assert!(at_device.holds_sending() && at_device.holds_receiving());

        // The gateway's DONE, in the record that takes its sending part:
        // the tunnel has moved, and the watcher is told.
        assert!(moves.lock().unwrap().is_empty());
        let back = gateway.on_message(pass(&done), done.with_key, NOW);
        assert_eq!(sent(&back), Message::Done { number: 1 });
        assert!(back.with_key);
        assert_eq!(back.reports, [Report::Moved(Suite::Std5)]);
        assert_eq!((gateway.awaited(), gateway.completed()), (None, None));
        assert_eq!(gateway.suite(), Suite::Std5);
        assert_eq!(
            *moves.lock().unwrap(),
            [(Suite::Std5, "sensor".to_owned(), SigAlg::MlDsa87)]
        );

        let end = device.on_message(pass(&back), back.with_key, NOW);
        assert_eq!(end.send, None);
        assert_eq!(end.reports, [Report::Moved(Suite::Std5)]);
        assert_eq!((device.awaited(), device.completed()), (None, None));
        assert_eq!(device.suite(), Suite::Std5);

        // What one end sends under is what the other receives under, each
        // way, and the two ways differ. The ends' steps took nothing: the
        // tunnel's directions do, once each.
        let (up, up_at_gateway) = (at_device.take_sending(), at_gateway.take_receiving());
        let (down, down_at_device) = (at_gateway.take_sending(), at_device.take_receiving());
        assert!(up.is_some() && down.is_some());
        assert_eq!(up, up_at_gateway);
        assert_eq!(down, down_at_device);
        assert_ne!(up, down);
        assert!(at_device.take_sending().is_none() && at_gateway.take_receiving().is_none());

        // The tunnel is on std-5: that suite is asked for no more, and the
        // way back is a switch like another, with the next number.
        failed(
            &gateway.ask(Suite::Std5),
            Some(Suite::Std5),
            "on that suite already",
        );
        let (_, done) = handshake(&mut gateway, &mut device, Suite::Std3);
        assert_eq!(sent(&done), Message::Done { number: 2 });
        let back = gateway.on_message(pass(&done), done.with_key, NOW);
        assert_eq!(back.reports, [Report::Moved(Suite::Std3)]);
        assert_eq!(
            device.on_message(pass(&back), back.with_key, NOW).reports,
            [Report::Moved(Suite::Std3)]
        );
        assert_eq!(
            (gateway.suite(), device.suite()),
            (Suite::Std3, Suite::Std3)
        );
        assert_eq!(moves.lock().unwrap().len(), 2);
        assert_eq!(moves.lock().unwrap()[1].2, SigAlg::MlDsa65);
        // What the second handshake gave replaced what was left of the
        // first, and is not what the first gave.
        assert_ne!(at_device.take_sending(), up);

        assert!(Report::Moved(Suite::Std5)
            .to_string()
            .contains("the tunnel is on std-5 from here on"));
    }

    /// The device and the gateway each have two tunnels open, of bindings A
    /// and B, as they would with someone in the middle who opened one with
    /// each. The device's hello, made in A, is refused in B at the check of
    /// the target, both ends say the switch failed, and neither holds
    /// anything for its tunnel's directions. The same hello is then
    /// admitted in A: nothing but the tunnel was wrong with it.
    #[test]
    fn a_hello_signed_for_one_tunnel_is_refused_in_another() {
        let bench = Bench::new();
        let (slot_a, slot_b) = (KeySlot::new(), KeySlot::new());
        let device_slot = KeySlot::new();
        let mut device_in_a = bench.device_with(A, device_slot.clone());
        let mut gateway_in_b = bench.gateway_with(B, slot_b.clone());
        let mut gateway_in_a = bench.gateway_with(A, slot_a.clone());

        // The one in the middle passes the gateway's ask on: it is under no
        // signature, and each tunnel's encryption is the middle's own.
        let ask = gateway_in_b.ask(Suite::Std5);
        let hello = device_in_a.on_message(pass(&ask), ask.with_key, NOW);
        assert!(matches!(sent(&hello), Message::Hello { number: 1, .. }));

        let refusal = gateway_in_b.on_message(pass(&hello), hello.with_key, NOW);
        refuses(&refusal, 1, Cannot::Refused);
        failed(
            &refusal,
            Some(Suite::Std5),
            "the hello was refused: the hello is addressed to another gateway, or to this one for \
             another purpose",
        );
        assert_eq!(gateway_in_b.completed(), None);
        assert!(!slot_b.holds_sending() && !slot_b.holds_receiving());
        // Refused at the target, the hello left nothing in the replay guard.
        assert_eq!(bench.gateway.guard.lock().unwrap().len(), 0);

        let end = device_in_a.on_message(pass(&refusal), refusal.with_key, NOW);
        failed(&end, Some(Suite::Std5), "the gateway does not go on");
        assert_eq!(end.send, None);
        assert_eq!(
            (device_in_a.awaited(), device_in_a.completed()),
            (None, None)
        );
        assert!(!device_slot.holds_sending() && !device_slot.holds_receiving());
        assert_eq!(device_in_a.suite(), Suite::Std3);

        // In its own tunnel the hello is admitted.
        gateway_in_a.ask(Suite::Std5);
        let answer = gateway_in_a.on_message(pass(&hello), hello.with_key, NOW);
        assert_eq!(answer.reports, [Report::Completed(Suite::Std5)]);
        assert!(slot_a.holds_sending());
    }

    /// The gateway's answer is to one hello: the device refuses the answer
    /// to another hello of the same tunnel and the same ask, holds nothing
    /// of it, and tells the gateway, which no longer awaits its `DONE`.
    #[test]
    fn an_answer_to_another_hello_is_refused() {
        let bench = Bench::new();
        let device_slot = KeySlot::new();
        let mut gateway = bench.gateway_end(A);
        let mut device = bench.device_with(A, device_slot.clone());
        let mut twin = bench.device_end(A);

        let ask = gateway.ask(Suite::Std5);
        let hello = device.on_message(pass(&ask), ask.with_key, NOW);
        let other = twin.on_message(pass(&ask), ask.with_key, NOW);
        assert_ne!(hello.send, other.send);

        let answer = gateway.on_message(pass(&other), other.with_key, NOW);
        assert_eq!(answer.reports, [Report::Completed(Suite::Std5)]);

        let refusal = device.on_message(pass(&answer), answer.with_key, NOW);
        refuses(&refusal, 1, Cannot::Refused);
        failed(
            &refusal,
            Some(Suite::Std5),
            "the gateway's answer was refused",
        );
        assert_eq!((device.awaited(), device.completed()), (None, None));
        assert!(!device_slot.holds_sending() && !device_slot.holds_receiving());

        let end = gateway.on_message(pass(&refusal), refusal.with_key, NOW);
        failed(&end, Some(Suite::Std5), "the device does not go on");
        assert_eq!(end.send, None);
        assert_eq!((gateway.awaited(), gateway.completed()), (None, None));
        assert_eq!(gateway.suite(), Suite::Std3);
    }

    /// A hello is admitted once: sent again for the next ask of the same
    /// tunnel, it is refused by the listener's replay guard.
    #[test]
    fn a_hello_serves_one_ask() {
        let bench = Bench::new();
        let (mut gateway, mut device) = bench.tunnel(A);
        let ask = gateway.ask(Suite::Std5);
        let hello = device.on_message(pass(&ask), ask.with_key, NOW);
        let Message::Hello { hello, .. } = sent(&hello) else {
            panic!("a hello");
        };
        let first = gateway.on_message(
            &bytes(Message::Hello {
                number: 1,
                hello: hello.clone(),
            }),
            false,
            NOW,
        );
        assert_eq!(first.reports, [Report::Completed(Suite::Std5)]);

        // The gateway asks again before the device confirmed: said.
        let again = gateway.ask(Suite::Std5);
        assert_eq!(sent(&again).number(), 2);
        assert!(matches!(
            again.reports.as_slice(),
            [Report::Failed { suite: Some(Suite::Std5), why }, Report::Asked(Suite::Std5)]
                if why.contains("before the device confirmed")
        ));
        let replayed = gateway.on_message(&bytes(Message::Hello { number: 2, hello }), false, NOW);
        refuses(&replayed, 2, Cannot::Refused);
        failed(
            &replayed,
            Some(Suite::Std5),
            "the hello was already admitted",
        );
    }

    /// The gateway judges the suite of the hello against the one it asked
    /// for: a hello for another suite the client may have is refused, and
    /// nothing of it is held.
    #[test]
    fn a_hello_for_another_suite_than_the_one_asked_is_refused() {
        let bench = Bench::new();
        // The tunnel of this test opened under std-5, and the gateway asks
        // for std-3; a device answers with a hello for std-5.
        let slot = KeySlot::new();
        let mut gateway = GatewaySwitch::new(
            bench.gateway.clone(),
            "sensor".to_owned(),
            Suite::Std5,
            A,
            slot.clone(),
        );
        let mut device = bench.device_end(A);
        gateway.ask(Suite::Std3);
        let hello = device.on_message(
            &bytes(Message::Ask {
                number: 1,
                suite: Suite::Std5,
            }),
            false,
            NOW,
        );
        let refusal = gateway.on_message(pass(&hello), hello.with_key, NOW);
        refuses(&refusal, 1, Cannot::Refused);
        failed(
            &refusal,
            Some(Suite::Std3),
            "the hello gives the suite std-5, and std-3 was asked for",
        );
        assert!(!slot.holds_sending() && !slot.holds_receiving());
    }

    /// An ask replaces the one before it, which each end says failed, and
    /// the messages of the first are set aside without touching the second.
    #[test]
    fn an_ask_replaces_the_one_before_it_and_late_messages_are_set_aside() {
        let bench = Bench::new();
        let (mut gateway, mut device) = bench.tunnel(A);

        let first = gateway.ask(Suite::Std5);
        let hello_1 = device.on_message(pass(&first), first.with_key, NOW);

        // The gateway asks again before the first hello reaches it.
        let second = gateway.ask(Suite::Std5);
        assert_eq!(sent(&second).number(), 2);
        assert!(matches!(
            second.reports.as_slice(),
            [Report::Failed { suite: Some(Suite::Std5), why }, Report::Asked(Suite::Std5)]
                if why.contains("before the device's hello came")
        ));
        assert_eq!(gateway.awaited(), Some(Awaited::Handshake(2)));

        // The first hello comes: too late, said to the device and to nobody
        // else, and the second ask is still awaited.
        let late = gateway.on_message(pass(&hello_1), hello_1.with_key, NOW);
        refuses(&late, 1, Cannot::TooLate);
        assert_eq!(late.reports, []);
        assert_eq!(gateway.awaited(), Some(Awaited::Handshake(2)));

        // The device takes the second ask, then the refusal of the first.
        let hello_2 = device.on_message(pass(&second), second.with_key, NOW);
        assert!(matches!(sent(&hello_2), Message::Hello { number: 2, .. }));
        assert!(matches!(
            hello_2.reports.as_slice(),
            [Report::Failed { suite: Some(Suite::Std5), why }, Report::Asked(Suite::Std5)]
                if why.contains("before its answer came")
        ));
        assert_eq!(
            device.on_message(pass(&late), late.with_key, NOW),
            Step::default()
        );
        assert_eq!(device.awaited(), Some(Awaited::Handshake(2)));

        // The second runs to its end.
        let answer = gateway.on_message(pass(&hello_2), hello_2.with_key, NOW);
        assert_eq!(answer.reports, [Report::Completed(Suite::Std5)]);
        let done = device.on_message(pass(&answer), answer.with_key, NOW);
        assert_eq!(sent(&done), Message::Done { number: 2 });
        let back = gateway.on_message(pass(&done), done.with_key, NOW);
        assert_eq!(back.reports, [Report::Moved(Suite::Std5)]);
        assert_eq!(
            device.on_message(pass(&back), back.with_key, NOW).reports,
            [Report::Moved(Suite::Std5)]
        );

        // A refusal and a confirmation of the first, come later still,
        // change nothing at the gateway: the second is told it is too late.
        assert_eq!(
            gateway.on_message(
                &bytes(Message::Cannot {
                    number: 1,
                    why: Cannot::Refused
                }),
                false,
                NOW
            ),
            Step::default()
        );
        let late = gateway.on_message(&bytes(Message::Done { number: 1 }), true, NOW);
        refuses(&late, 1, Cannot::TooLate);
        assert_eq!(late.reports, []);
        assert_eq!(gateway.suite(), Suite::Std5);
    }

    /// The device confirmed, and the gateway asks again before that
    /// confirmation reaches it: the first handshake is said to have failed
    /// at both ends, the tunnel stays on its suite, and the second ask runs.
    #[test]
    fn an_ask_made_while_a_confirmation_is_on_its_way_replaces_it() {
        let bench = Bench::new();
        let (mut gateway, mut device) = bench.tunnel(A);
        let (_, done_1) = handshake(&mut gateway, &mut device, Suite::Std5);
        let second = gateway.ask(Suite::Std5);
        assert!(matches!(
            second.reports.as_slice(),
            [Report::Failed { suite: Some(Suite::Std5), why }, Report::Asked(Suite::Std5)]
                if why.contains("before the device confirmed")
        ));
        // The first confirmation comes: too late.
        let late = gateway.on_message(pass(&done_1), done_1.with_key, NOW);
        refuses(&late, 1, Cannot::TooLate);
        assert_eq!(late.reports, []);
        assert_eq!(gateway.suite(), Suite::Std3);

        let hello_2 = device.on_message(pass(&second), second.with_key, NOW);
        assert!(matches!(
            hello_2.reports.as_slice(),
            [Report::Failed { suite: Some(Suite::Std5), why }, Report::Asked(Suite::Std5)]
                if why.contains("before it confirmed")
        ));
        assert_eq!(
            device.on_message(pass(&late), late.with_key, NOW),
            Step::default()
        );
        assert_eq!(device.suite(), Suite::Std3);

        let answer = gateway.on_message(pass(&hello_2), hello_2.with_key, NOW);
        // The first confirmation again, while the second is awaited: it is
        // not taken for the second, at either end.
        let late = gateway.on_message(pass(&done_1), done_1.with_key, NOW);
        refuses(&late, 1, Cannot::TooLate);
        assert_eq!(late.reports, []);
        assert_eq!(gateway.awaited(), Some(Awaited::Done(2)));
        assert_eq!(gateway.suite(), Suite::Std3);
        let done = device.on_message(pass(&answer), answer.with_key, NOW);
        let late = device.on_message(&bytes(Message::Done { number: 1 }), true, NOW);
        refuses(&late, 1, Cannot::TooLate);
        assert_eq!(late.reports, []);
        assert_eq!(device.awaited(), Some(Awaited::Done(2)));
        assert_eq!(device.suite(), Suite::Std3);

        let back = gateway.on_message(pass(&done), done.with_key, NOW);
        assert_eq!(back.reports, [Report::Moved(Suite::Std5)]);
        assert_eq!(
            device.on_message(pass(&back), back.with_key, NOW).reports,
            [Report::Moved(Suite::Std5)]
        );
    }

    /// An end that waited too long gives its part up, and the message that
    /// comes after is answered "too late", so that the other end stops
    /// waiting.
    #[test]
    fn an_end_that_gave_up_says_too_late_to_what_comes_after() {
        let bench = Bench::new();

        // The gateway gives up before the hello comes.
        let (mut gateway, mut device) = bench.tunnel(A);
        assert_eq!(gateway.give_up(MINUTE), Step::default());
        let ask = gateway.ask(Suite::Std5);
        let hello = device.on_message(pass(&ask), ask.with_key, NOW);
        let gave_up = gateway.give_up(MINUTE);
        failed(
            &gave_up,
            Some(Suite::Std5),
            "the device sent no hello in 60s",
        );
        assert_eq!(gave_up.send, None);
        assert_eq!(gateway.awaited(), None);
        let late = gateway.on_message(pass(&hello), hello.with_key, NOW);
        refuses(&late, 1, Cannot::TooLate);
        assert_eq!(late.reports, []);
        assert_eq!(gateway.completed(), None);
        let end = device.on_message(pass(&late), late.with_key, NOW);
        failed(
            &end,
            Some(Suite::Std5),
            "the gateway does not go on: the message came after it gave that switch up",
        );
        assert_eq!(device.awaited(), None);

        // The device gives up before the answer comes.
        let (mut gateway, mut device) = bench.tunnel(B);
        assert_eq!(device.give_up(MINUTE), Step::default());
        let ask = gateway.ask(Suite::Std5);
        let hello = device.on_message(pass(&ask), ask.with_key, NOW);
        let answer = gateway.on_message(pass(&hello), hello.with_key, NOW);
        assert_eq!(gateway.completed(), Some(Suite::Std5));
        let gave_up = device.give_up(MINUTE);
        failed(
            &gave_up,
            Some(Suite::Std5),
            "the gateway sent no answer in 60s",
        );
        assert_eq!(gave_up.send, None);
        let late = device.on_message(pass(&answer), answer.with_key, NOW);
        refuses(&late, 1, Cannot::TooLate);
        assert_eq!(late.reports, []);
        assert_eq!(device.completed(), None);
        let end = gateway.on_message(pass(&late), late.with_key, NOW);
        failed(&end, Some(Suite::Std5), "the device does not go on");
        assert_eq!((gateway.awaited(), gateway.completed()), (None, None));
    }

    /// The gateway waited too long for the device's `DONE`: it says so, the
    /// `DONE` that comes after is told it is too late, and both ends say
    /// the switch failed. The tunnel stays on its suite at both ends.
    #[test]
    fn a_gateway_that_gave_up_awaiting_the_confirmation_refuses_it_after() {
        let bench = Bench::new();
        let (mut gateway, mut device) = bench.tunnel(A);
        let (_, done) = handshake(&mut gateway, &mut device, Suite::Std5);
        assert_eq!(gateway.awaited(), Some(Awaited::Done(1)));
        let gave_up = gateway.give_up(MINUTE);
        failed(
            &gave_up,
            Some(Suite::Std5),
            "the device did not confirm the handshake in 60s",
        );
        assert_eq!(gave_up.send, None);
        assert_eq!((gateway.awaited(), gateway.completed()), (None, None));

        let late = gateway.on_message(pass(&done), done.with_key, NOW);
        refuses(&late, 1, Cannot::TooLate);
        assert_eq!(late.reports, []);
        assert_eq!(gateway.suite(), Suite::Std3);

        let end = device.on_message(pass(&late), late.with_key, NOW);
        failed(&end, Some(Suite::Std5), "the gateway does not go on");
        assert_eq!((device.awaited(), device.suite()), (None, Suite::Std3));
    }

    /// The device waited too long for the gateway's `DONE`: it says the
    /// switch failed, and that one direction took the secret. If the
    /// gateway's `DONE` then comes, both directions have: the tunnel has
    /// moved, and the device says so. If a refusal comes in its place,
    /// nothing more is said, and a `DONE` after that has no place.
    #[test]
    fn a_device_that_gave_up_awaiting_the_confirmation_still_moves_if_it_comes() {
        let bench = Bench::new();
        let (mut gateway, mut device) = bench.tunnel(A);
        let (_, done) = handshake(&mut gateway, &mut device, Suite::Std5);
        assert_eq!(device.awaited(), Some(Awaited::Done(1)));
        let gave_up = device.give_up(MINUTE);
        failed(
            &gave_up,
            Some(Suite::Std5),
            "the gateway did not confirm the handshake in 60s: what this device sends has taken \
             its secret, what it receives has not",
        );
        assert_eq!(gave_up.send, None);
        assert_eq!((device.awaited(), device.suite()), (None, Suite::Std3));
        assert_eq!(device.give_up(MINUTE), Step::default());

        let back = gateway.on_message(pass(&done), done.with_key, NOW);
        assert_eq!(back.reports, [Report::Moved(Suite::Std5)]);
        let end = device.on_message(pass(&back), back.with_key, NOW);
        assert_eq!(end.send, None);
        assert_eq!(end.reports, [Report::Moved(Suite::Std5)]);
        assert_eq!(device.suite(), Suite::Std5);

        // The other way: the gateway had given up too, and refuses.
        let (mut gateway, mut device) = bench.tunnel(B);
        let (_, done) = handshake(&mut gateway, &mut device, Suite::Std5);
        device.give_up(MINUTE);
        gateway.give_up(MINUTE);
        let late = gateway.on_message(pass(&done), done.with_key, NOW);
        refuses(&late, 1, Cannot::TooLate);
        assert_eq!(
            device.on_message(pass(&late), late.with_key, NOW),
            Step::default()
        );
        let stray = device.on_message(&bytes(Message::Done { number: 1 }), true, NOW);
        refuses(&stray, 1, Cannot::TooLate);
        assert_eq!(stray.reports, []);
        assert_eq!(device.suite(), Suite::Std3);
    }

    /// The two ends and the tunnel's own records, with no socket between:
    /// each message is sealed and opened as the tunnel's tasks do it, in
    /// the kind of record its step asks for. The hello and the answer
    /// change no key. The device's `DONE` is the record at which what the
    /// device sends changes key at both ends, and that direction alone;
    /// the gateway's is the same for the other direction. After them both
    /// directions carry data, which they could not if a key differed at
    /// one end, and nothing is left held at either end.
    #[test]
    fn the_two_ends_and_the_records_of_their_tunnel_move_together() {
        use crate::crypto::Role as HandshakeEnd;
        use crate::relay::{DirectionalCipher, OpenedRecord, RelaySession};

        /// Seal what `step` sends as its step asks, and open it at the
        /// other end: the message, and whether its record took a key.
        #[track_caller]
        fn carry(
            from: &mut DirectionalCipher,
            to: &mut DirectionalCipher,
            step: &Step,
        ) -> (Vec<u8>, bool) {
            let message = step.send.as_deref().expect("a message to send");
            let record = if step.with_key {
                from.seal_switch_commit(message)
            } else {
                from.seal_switch(message)
            }
            .expect("seal");
            match to.open_any(&record).expect("open") {
                OpenedRecord::Switch(message) => (message, false),
                OpenedRecord::SwitchWithKey(message) => (message, true),
                OpenedRecord::Data(_) => panic!("a message of the switch"),
            }
        }

        let bench = Bench::new();
        // The tunnel, as its opening handshake left it at each end.
        let opening = DirectionKeys {
            c2s: [3; 32],
            s2c: [4; 32],
        };
        let transcript = [5; 32];
        let mut client = RelaySession::from_wire4_switching(
            &opening,
            &transcript,
            HandshakeEnd::Client,
            Suite::Std3,
        )
        .unwrap();
        let mut server = RelaySession::from_wire4_switching(
            &opening,
            &transcript,
            HandshakeEnd::Server,
            Suite::Std3,
        )
        .unwrap();
        let up = client.send.seal_opening_commit().unwrap();
        server.recv.open_any(&up).unwrap();
        let down = server.send.seal_opening_commit().unwrap();
        client.recv.open_any(&down).unwrap();

        let bound = client.switch_binding().unwrap();
        assert_eq!(server.switch_binding(), Some(bound));
        let (at_gateway, at_device) =
            (server.switch_keys().unwrap(), client.switch_keys().unwrap());
        let mut gateway = bench.gateway_with(bound, at_gateway.clone());
        let mut device = bench.device_with(bound, at_device.clone());
        let counts = |client: &RelaySession, server: &RelaySession| {
            [
                client.send.switch_ratchets(),
                server.recv.switch_ratchets(),
                server.send.switch_ratchets(),
                client.recv.switch_ratchets(),
            ]
        };

        // The ask, the hello and the answer: ordinary records, no key.
        let ask = gateway.ask(Suite::Std5);
        let (bytes, with_key) = carry(&mut server.send, &mut client.recv, &ask);
        assert!(!with_key);
        let hello = device.on_message(&bytes, with_key, NOW);
        let (bytes, with_key) = carry(&mut client.send, &mut server.recv, &hello);
        assert!(!with_key);
        let answer = gateway.on_message(&bytes, with_key, NOW);
        let (bytes, with_key) = carry(&mut server.send, &mut client.recv, &answer);
        assert!(!with_key);
        assert_eq!(counts(&client, &server), [0, 0, 0, 0]);
        let epochs = (client.send.epoch(), server.send.epoch());

        // The device's DONE: what the device sends changes key, at both
        // ends, at that record.
        let done = device.on_message(&bytes, with_key, NOW);
        let (bytes, with_key) = carry(&mut client.send, &mut server.recv, &done);
        assert!(with_key);
        assert_eq!(counts(&client, &server), [1, 1, 0, 0]);
        assert_eq!(client.send.epoch(), epochs.0 + 1);
        assert_eq!(server.recv.epoch(), epochs.0 + 1);
        assert_eq!(server.send.epoch(), epochs.1);

        // The gateway's DONE: the same for what the gateway sends.
        let back = gateway.on_message(&bytes, with_key, NOW);
        assert_eq!(back.reports, [Report::Moved(Suite::Std5)]);
        let (bytes, with_key) = carry(&mut server.send, &mut client.recv, &back);
        assert!(with_key);
        assert_eq!(counts(&client, &server), [1, 1, 1, 1]);
        assert_eq!(server.send.epoch(), epochs.1 + 1);
        assert_eq!(client.recv.epoch(), epochs.1 + 1);
        let end = device.on_message(&bytes, with_key, NOW);
        assert_eq!(end.reports, [Report::Moved(Suite::Std5)]);
        assert_eq!(end.send, None);

        // Both directions carry data under the keys they stand on.
        for i in 0..3u8 {
            let up = client.send.seal(&[i; 100]).unwrap();
            assert_eq!(
                server.recv.open_any(&up).unwrap(),
                OpenedRecord::Data(vec![i; 100])
            );
            let down = server.send.seal(&[i; 200]).unwrap();
            assert_eq!(
                client.recv.open_any(&down).unwrap(),
                OpenedRecord::Data(vec![i; 200])
            );
        }
        // Each part was taken, once.
        for slot in [&at_gateway, &at_device] {
            assert!(!slot.holds_sending() && !slot.holds_receiving());
        }
        assert_eq!(counts(&client, &server), [1, 1, 1, 1]);
        // The tunnel opened under std-3 and is on std-5: each direction
        // now makes the offers of its key changes with ML-KEM-1024.
        let key_encapsulations = |client: &RelaySession, server: &RelaySession| {
            [&client.send, &server.recv, &server.send, &client.recv]
                .map(DirectionalCipher::key_encapsulation)
        };
        assert_eq!(key_encapsulations(&client, &server), [KemAlg::MlKem1024; 4]);

        // The way back. While the gateway's answer has not reached the
        // device, the device holds nothing of that handshake: a record
        // that would take a key cannot be sealed there.
        let ask = gateway.ask(Suite::Std3);
        let (bytes, _) = carry(&mut server.send, &mut client.recv, &ask);
        let hello = device.on_message(&bytes, false, NOW);
        let (bytes, _) = carry(&mut client.send, &mut server.recv, &hello);
        let answer = gateway.on_message(&bytes, false, NOW);
        assert!(at_gateway.holds_receiving() && !at_device.holds_sending());
        let err = client.send.seal_switch_commit(b"done").unwrap_err();
        assert!(err.to_string().contains("no secret of a switch"), "{err}");
        // The answer passes after all: the switch runs to its end.
        let (bytes, _) = carry(&mut server.send, &mut client.recv, &answer);
        let done = device.on_message(&bytes, false, NOW);
        let (bytes, with_key) = carry(&mut client.send, &mut server.recv, &done);
        let back = gateway.on_message(&bytes, with_key, NOW);
        let (bytes, with_key) = carry(&mut server.send, &mut client.recv, &back);
        assert_eq!(
            device.on_message(&bytes, with_key, NOW).reports,
            [Report::Moved(Suite::Std3)]
        );
        assert_eq!(counts(&client, &server), [2, 2, 2, 2]);
        // Back on std-3: ML-KEM-768 again.
        assert_eq!(key_encapsulations(&client, &server), [KemAlg::MlKem768; 4]);
    }

    /// A confirmation counts only if it came in the record after which its
    /// direction took the secret, and nothing else may come in that record.
    /// So an end says the tunnel moved only when the keys did: a `DONE` in
    /// an ordinary record moves nothing, at either end.
    #[test]
    fn a_confirmation_counts_only_in_the_record_that_took_the_key() {
        let bench = Bench::new();

        // The device's DONE reaches the gateway in an ordinary record.
        let (mut gateway, mut device) = bench.tunnel(A);
        let (_, done) = handshake(&mut gateway, &mut device, Suite::Std5);
        assert!(done.with_key);
        let step = gateway.on_message(pass(&done), false, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(
            &step,
            Some(Suite::Std5),
            "the confirmation of a switch in a record after which its direction took no secret",
        );
        assert_eq!((gateway.awaited(), gateway.suite()), (None, Suite::Std3));
        let end = device.on_message(pass(&step), false, NOW);
        failed(&end, Some(Suite::Std5), "the gateway does not go on");
        assert_eq!(device.suite(), Suite::Std3);

        // The gateway's DONE reaches the device in an ordinary record.
        let (mut gateway, mut device) = bench.tunnel(B);
        let (_, done) = handshake(&mut gateway, &mut device, Suite::Std5);
        let back = gateway.on_message(pass(&done), true, NOW);
        assert!(back.with_key);
        let step = device.on_message(pass(&back), false, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(&step, Some(Suite::Std5), "took no secret");
        assert_eq!((device.awaited(), device.suite()), (None, Suite::Std3));

        // A hello, an answer, an ask and a refusal in the record that took
        // a key: each has no place there.
        let (mut gateway, mut device) = bench.tunnel(A);
        let ask = gateway.ask(Suite::Std5);
        let step = device.on_message(pass(&ask), true, NOW);
        assert_eq!(step.send, None);
        failed(&step, None, "is no confirmation in the record");
        let hello = device.on_message(pass(&ask), false, NOW);
        let step = gateway.on_message(pass(&hello), true, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(&step, Some(Suite::Std5), "is no confirmation in the record");
        let (mut gateway, mut device) = bench.tunnel(B);
        let ask = gateway.ask(Suite::Std5);
        let hello = device.on_message(pass(&ask), false, NOW);
        let answer = gateway.on_message(pass(&hello), false, NOW);
        let step = device.on_message(pass(&answer), true, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(&step, Some(Suite::Std5), "is no confirmation in the record");
        let step = gateway.on_message(
            &bytes(Message::Cannot {
                number: 1,
                why: Cannot::Refused,
            }),
            true,
            NOW,
        );
        refuses(&step, 1, Cannot::Refused);
        failed(&step, Some(Suite::Std5), "is no confirmation in the record");
    }

    #[test]
    fn the_gateway_sets_right_what_has_no_place() {
        let bench = Bench::new();
        let hello = |number| {
            bytes(Message::Hello {
                number,
                hello: vec![1, 2, 3],
            })
        };
        let done = |number| bytes(Message::Done { number });

        // Nothing asked: a hello, a confirmation and a refusal of an ask
        // that never was.
        let mut gateway = bench.gateway_end(A);
        let step = gateway.on_message(&hello(1), false, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(&step, None, "the hello of a switch that was not asked for");
        let step = gateway.on_message(&done(1), true, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(
            &step,
            None,
            "the confirmation of a switch that was not asked for",
        );
        let step = gateway.on_message(
            &bytes(Message::Cannot {
                number: 4,
                why: Cannot::NoKey,
            }),
            false,
            NOW,
        );
        assert_eq!(step.send, None);
        failed(&step, None, "refused a switch that was not asked for");
        // Bytes that do not read, with nothing awaited: said, nothing sent.
        let step = gateway.on_message(&[0x09, 0, 0, 0, 1], false, NOW);
        assert_eq!(step.send, None);
        failed(&step, None, "does not read: its kind, 0x09, is not known");

        // The tunnel's own suite is not asked for, and nothing is sent.
        let step = gateway.ask(Suite::Std3);
        assert_eq!(step.send, None);
        failed(&step, Some(Suite::Std3), "on that suite already");
        assert_eq!(gateway.awaited(), None);

        // While a hello is awaited: bytes that do not read, a message only
        // a gateway sends and a confirmation before its hello each end the
        // ask and tell the device.
        for stray in [
            vec![0x02, 0, 0, 0, 1],
            bytes(Message::Ask {
                number: 1,
                suite: Suite::Std5,
            }),
            bytes(Message::Answer {
                number: 1,
                answer: vec![1],
            }),
        ] {
            let mut gateway = bench.gateway_end(A);
            gateway.ask(Suite::Std5);
            let step = gateway.on_message(&stray, false, NOW);
            refuses(&step, 1, Cannot::Refused);
            assert!(matches!(
                step.reports.as_slice(),
                [Report::Failed {
                    suite: Some(Suite::Std5),
                    ..
                }]
            ));
            assert_eq!(gateway.awaited(), None);
        }
        // So does a confirmation before its hello.
        let mut gateway = bench.gateway_end(A);
        gateway.ask(Suite::Std5);
        let step = gateway.on_message(&done(1), true, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(
            &step,
            Some(Suite::Std5),
            "at a moment that has no place for it",
        );
        assert_eq!(gateway.awaited(), None);

        // A hello that is no wire 4.0 hello, for the ask awaited.
        let mut gateway = bench.gateway_end(A);
        gateway.ask(Suite::Std5);
        let step = gateway.on_message(&hello(1), false, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(
            &step,
            Some(Suite::Std5),
            "the hello was refused: malformed hello",
        );

        // A hello and a confirmation for a number above the last ask, while
        // one is awaited: refused, and the ask awaited is still awaited.
        let mut gateway = bench.gateway_end(A);
        gateway.ask(Suite::Std5);
        for (stray, with_key) in [(hello(2), false), (done(2), true)] {
            let step = gateway.on_message(&stray, with_key, NOW);
            refuses(&step, 2, Cannot::Refused);
            failed(&step, None, "a switch that was not asked for");
            assert_eq!(gateway.awaited(), Some(Awaited::Handshake(1)));
        }

        // A second hello where the confirmation is awaited: the gateway no
        // longer awaits it, the device is told, and the tunnel has not
        // moved.
        let (mut gateway, mut device) = bench.tunnel(B);
        handshake(&mut gateway, &mut device, Suite::Std5);
        let step = gateway.on_message(&hello(1), false, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(
            &step,
            Some(Suite::Std5),
            "at a moment that has no place for it",
        );
        assert_eq!((gateway.awaited(), gateway.suite()), (None, Suite::Std3));
    }

    #[test]
    fn the_device_sets_right_what_has_no_place() {
        let bench = Bench::new();
        let answer = |number| {
            bytes(Message::Answer {
                number,
                answer: vec![1, 2, 3],
            })
        };
        let ask = |number, suite| bytes(Message::Ask { number, suite });
        let done = |number| bytes(Message::Done { number });

        // Nothing asked: an answer, a confirmation and a refusal of an ask
        // that never was.
        let mut device = bench.device_end(A);
        let step = device.on_message(&answer(1), false, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(&step, None, "the answer of a switch it did not ask for");
        let step = device.on_message(&done(1), true, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(
            &step,
            None,
            "the confirmation of a switch it did not ask for",
        );
        let step = device.on_message(
            &bytes(Message::Cannot {
                number: 1,
                why: Cannot::Refused,
            }),
            false,
            NOW,
        );
        assert_eq!(step.send, None);
        failed(&step, None, "refused a switch that it did not ask for");
        // A hello, which only a device sends, and bytes that do not read.
        for stray in [
            bytes(Message::Hello {
                number: 1,
                hello: vec![1],
            }),
            vec![0x01, 0, 0, 0, 1, 0x10],
        ] {
            let step = device.on_message(&stray, false, NOW);
            assert_eq!(step.send, None);
            assert!(matches!(
                step.reports.as_slice(),
                [Report::Failed { suite: None, .. }]
            ));
        }
        // The same while an answer is awaited end the ask, and the gateway
        // is told; so do a confirmation before the answer and an ask whose
        // number is not above the last.
        for stray in [
            bytes(Message::Hello {
                number: 1,
                hello: vec![1],
            }),
            vec![0x03, 0, 0, 0, 1],
            ask(1, Suite::Std5),
        ] {
            let mut device = bench.device_end(A);
            device.on_message(&ask(1, Suite::Std5), false, NOW);
            assert_eq!(device.awaited(), Some(Awaited::Handshake(1)));
            let step = device.on_message(&stray, false, NOW);
            refuses(&step, 1, Cannot::Refused);
            assert!(matches!(
                step.reports.as_slice(),
                [Report::Failed {
                    suite: Some(Suite::Std5),
                    ..
                }]
            ));
            assert_eq!(device.awaited(), None);
        }
        // So does a confirmation before the answer.
        let mut device = bench.device_end(A);
        device.on_message(&ask(1, Suite::Std5), false, NOW);
        let step = device.on_message(&done(1), true, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(
            &step,
            Some(Suite::Std5),
            "at a moment that has no place for it",
        );
        assert_eq!(device.awaited(), None);

        // An answer that is no wire 4.0 answer, for the hello sent.
        let slot = KeySlot::new();
        let mut device = bench.device_with(A, slot.clone());
        device.on_message(&ask(7, Suite::Std5), false, NOW);
        let step = device.on_message(&answer(7), false, NOW);
        refuses(&step, 7, Cannot::Refused);
        failed(
            &step,
            Some(Suite::Std5),
            "the gateway's answer was refused: malformed server hello",
        );
        assert!(!slot.holds_sending() && !slot.holds_receiving());
        // An ask numbered below the last, with nothing awaited: said, and
        // nothing is sent for it.
        let step = device.on_message(&ask(6, Suite::Std5), false, NOW);
        assert_eq!(step.send, None);
        failed(&step, None, "numbered an ask 6, which is not above 7");

        // An answer and a confirmation for a number above the last ask,
        // while one is awaited: refused, and what is awaited still is.
        let mut device = bench.device_end(A);
        device.on_message(&ask(1, Suite::Std5), false, NOW);
        for (stray, with_key) in [(answer(2), false), (done(2), true)] {
            let step = device.on_message(&stray, with_key, NOW);
            refuses(&step, 2, Cannot::Refused);
            failed(&step, None, "a switch it did not ask for");
            assert_eq!(device.awaited(), Some(Awaited::Handshake(1)));
        }

        // A second answer where the gateway's confirmation is awaited: the
        // device no longer awaits it, the gateway is told, and the tunnel
        // has not moved.
        let (mut gateway, mut device) = bench.tunnel(B);
        let (first, _) = handshake(&mut gateway, &mut device, Suite::Std5);
        let step = device.on_message(pass(&first), first.with_key, NOW);
        refuses(&step, 1, Cannot::Refused);
        failed(
            &step,
            Some(Suite::Std5),
            "at a moment that has no place for it",
        );
        assert_eq!((device.awaited(), device.suite()), (None, Suite::Std3));
    }

    /// The device's own reasons, each with its code: the suite the tunnel
    /// is on, a suite its settings do not list, no key, no pin.
    #[test]
    fn the_device_says_why_it_cannot_move() {
        let bench = Bench::new();
        let ask = |number, suite| bytes(Message::Ask { number, suite });

        let mut device = bench.device_end(A);
        let step = device.on_message(&ask(1, Suite::Std3), false, NOW);
        refuses(&step, 1, Cannot::AlreadyOn);
        failed(&step, Some(Suite::Std3), "the suite the tunnel is on");

        let step = device.on_message(&ask(2, Suite::Compact), false, NOW);
        refuses(&step, 2, Cannot::NotListed);
        failed(&step, Some(Suite::Compact), "do not list that suite");
        assert_eq!(device.awaited(), None);

        // Its settings list the compact suite, and it holds no Falcon key.
        let mut ctx = bench.device.clone();
        ctx.accepts.push(Suite::Compact);
        let mut device = DeviceSwitch::new(ctx, Suite::Std3, A, KeySlot::new());
        let step = device.on_message(&ask(1, Suite::Compact), false, NOW);
        refuses(&step, 1, Cannot::NoKey);
        failed(
            &step,
            Some(Suite::Compact),
            "no gateway-client key of Falcon-512",
        );

        // It pins the gateway's ML-DSA-65 key alone.
        let mut ctx = bench.device.clone();
        ctx.pins.retain(|pin| pin.algorithm == SigAlg::MlDsa65);
        let mut device = DeviceSwitch::new(ctx, Suite::Std3, A, KeySlot::new());
        let step = device.on_message(&ask(1, Suite::Std5), false, NOW);
        refuses(&step, 1, Cannot::NoPin);
        failed(
            &step,
            Some(Suite::Std5),
            "pins no key of the gateway of ML-DSA-87",
        );

        // Its keys are past their end.
        let mut device = bench.device_end(A);
        let step = device.on_message(&ask(1, Suite::Std5), false, NOW + 366 * 86_400);
        refuses(&step, 1, Cannot::NoKey);

        // The gateway takes each refusal as the end of its ask.
        let mut gateway = bench.gateway_end(A);
        gateway.ask(Suite::Std5);
        let end = gateway.on_message(pass(&step), step.with_key, NOW);
        failed(
            &end,
            Some(Suite::Std5),
            "the device does not go on: it holds no key that signs for the suite",
        );
        assert_eq!(end.send, None);
        assert_eq!(gateway.awaited(), None);
    }

    /// What the order of the root in force asks of a tunnel: nothing while
    /// no order retires its suite; nothing before the order's first
    /// moment; then a move to the suite adopted if the client's line has
    /// it and the gateway holds a key for it, otherwise to the first suite
    /// of the line the order leaves; and nowhere when there is none, which
    /// the tunnel's task says in place of asking. A tunnel that moved is
    /// asked nothing more, and neither is one whose client the file no
    /// longer lists.
    #[test]
    fn what_the_order_in_force_asks_of_a_tunnel() {
        use crate::suite_order::{SuiteOrder, EVERY_GATEWAY};
        let leave = |retire: &[Suite], adopt: Suite| SuiteOrder {
            scope: EVERY_GATEWAY,
            serial: 9,
            issued: NOW - 10,
            adopt,
            adopt_from: NOW,
            retire: retire.to_vec(),
            refuse_after: NOW + 600,
        };
        let bench = Bench::new();
        let (mut gateway, mut device) = bench.tunnel(A);

        // No order.
        assert_eq!(gateway.by_order(NOW), ByOrder::Nothing);
        // An order that retires another suite than the tunnel's.
        bench
            .gateway
            .orders
            .replace(Some(leave(&[Suite::Std5], Suite::Std3)));
        assert_eq!(gateway.by_order(NOW), ByOrder::Nothing);

        // The order that retires the tunnel's suite: not before its first
        // moment, and from that very second on.
        bench
            .gateway
            .orders
            .replace(Some(leave(&[Suite::Std3], Suite::Std5)));
        assert_eq!(
            gateway.by_order(NOW - 1),
            ByOrder::NotBefore { at: NOW, order: 9 }
        );
        let to_std5 = ByOrder::Move {
            suite: Suite::Std5,
            order: 9,
        };
        assert_eq!(gateway.by_order(NOW), to_std5);
        assert_eq!(gateway.by_order(NOW + 599), to_std5);

        // The suite adopted is not of the client's line: the first suite of
        // the line that the order leaves.
        bench
            .gateway
            .orders
            .replace(Some(leave(&[Suite::Std3], Suite::Hash5f)));
        assert_eq!(gateway.by_order(NOW), to_std5);

        // The order retires every suite of the line: nowhere to move.
        bench
            .gateway
            .orders
            .replace(Some(leave(&[Suite::Std3, Suite::Std5], Suite::Hash5f)));
        assert_eq!(
            gateway.by_order(NOW),
            ByOrder::Nowhere {
                order: 9,
                closes_at: NOW + 600
            }
        );

        // The line has the suite adopted and this gateway holds no key
        // that signs for it: nowhere to move either.
        let lighter = Bench::with_gateway_keys(&[KeyAlg::MlDsa65]);
        lighter.gateway.registry.replace(
            // The lighter gateway judges the first bench's device.
            (*bench.gateway.registry.now()).clone(),
        );
        lighter
            .gateway
            .orders
            .replace(Some(leave(&[Suite::Std3], Suite::Std5)));
        assert_eq!(
            lighter.gateway_end(A).by_order(NOW),
            ByOrder::Nowhere {
                order: 9,
                closes_at: NOW + 600
            }
        );

        // The tunnel moves, as the order asks: nothing more is asked of it.
        bench
            .gateway
            .orders
            .replace(Some(leave(&[Suite::Std3], Suite::Std5)));
        let (_, done) = handshake(&mut gateway, &mut device, Suite::Std5);
        assert_eq!(gateway.by_order(NOW), to_std5, "not moved yet");
        gateway.on_message(pass(&done), done.with_key, NOW);
        assert_eq!(gateway.suite(), Suite::Std5);
        assert_eq!(gateway.by_order(NOW), ByOrder::Nothing);

        // A client the file no longer lists is asked nothing: its tunnel
        // is closed at that reload.
        let other = bench.gateway_end(B);
        assert_eq!(other.by_order(NOW), to_std5);
        bench.gateway.registry.replace(ClientRegistry::parse(""));
        assert_eq!(other.by_order(NOW), ByOrder::Nothing);

        // Either end, as the tunnel drives it: the order is the gateway's
        // to follow.
        let lighter_end = End::Gateway(lighter.gateway_end(A));
        assert!(matches!(lighter_end.by_order(NOW), ByOrder::Nowhere { .. }));
        assert!(lighter_end.changes().is_some());
        let device_end = End::Device(lighter.device_end(A));
        assert_eq!(device_end.by_order(NOW), ByOrder::Nothing);
        assert!(device_end.changes().is_none());
    }

    /// Either end, as the tunnel drives it: a device asks for nothing.
    #[test]
    fn a_device_asks_for_nothing() {
        let bench = Bench::new();
        let mut end = End::Device(bench.device_end(A));
        let step = end.ask(Suite::Std5);
        assert_eq!(step.send, None);
        failed(&step, Some(Suite::Std5), "a device asks for no switch");
        assert_eq!(end.awaited(), None);
        assert_eq!(end.give_up(MINUTE), Step::default());

        let mut end = End::Gateway(bench.gateway_end(A));
        assert_eq!(end.ask(Suite::Std5).reports, [Report::Asked(Suite::Std5)]);
        assert_eq!(end.awaited(), Some(Awaited::Handshake(1)));
        assert_eq!(Awaited::Done(3).number(), 3);
        failed(
            &end.give_up(Duration::from_millis(250)),
            Some(Suite::Std5),
            "no hello in 250ms",
        );
        assert_eq!(end.awaited(), None);
    }

    /// The binding is of one tunnel: another key or another transcript
    /// gives another, and the server's key has no part in it.
    #[test]
    fn the_binding_changes_with_the_key_and_with_the_transcript() {
        let keys = |c2s: u8, s2c: u8| DirectionKeys {
            c2s: [c2s; 32],
            s2c: [s2c; 32],
        };
        let transcript = [0x33; 32];
        let b = binding(&keys(1, 2), &transcript);
        assert_eq!(b, binding(&keys(1, 9), &transcript));
        assert_ne!(b, binding(&keys(3, 2), &transcript));
        assert_ne!(b, binding(&keys(1, 2), &[0x34; 32]));
        assert_ne!(b, transcript);
    }

    /// What each direction takes from a handshake: its own, from that
    /// handshake's key of the direction and from the transcript, and
    /// neither the key itself nor what the binding rule would give.
    #[test]
    fn each_direction_takes_its_own_from_the_handshake() {
        let keys = |c2s: u8, s2c: u8| DirectionKeys {
            c2s: [c2s; 32],
            s2c: [s2c; 32],
        };
        let transcript = [0x33; 32];
        let taken = switch_keys(&keys(1, 2), &transcript);
        assert_ne!(taken.c2s, taken.s2c);
        // Each depends on its direction's key alone, and on the transcript.
        assert_eq!(switch_keys(&keys(1, 9), &transcript).c2s, taken.c2s);
        assert_ne!(switch_keys(&keys(1, 9), &transcript).s2c, taken.s2c);
        assert_eq!(switch_keys(&keys(9, 2), &transcript).s2c, taken.s2c);
        assert_ne!(switch_keys(&keys(9, 2), &transcript).c2s, taken.c2s);
        let other = switch_keys(&keys(1, 2), &[0x34; 32]);
        assert_ne!((other.c2s, other.s2c), (taken.c2s, taken.s2c));
        assert_ne!(other.c2s, taken.c2s);
        assert_ne!(other.s2c, taken.s2c);
        // The same key in both directions still gives two values.
        let same = switch_keys(&keys(5, 5), &transcript);
        assert_ne!(same.c2s, same.s2c);
        assert_ne!(taken.c2s, [1; 32]);
        assert_ne!(taken.c2s, binding(&keys(1, 2), &transcript));
    }

    /// Where an end leaves what its directions take: what is put replaces
    /// what was held, each direction takes its part once, the two parts
    /// are apart, and both directions of the end see the same place.
    #[test]
    fn what_an_end_holds_for_its_directions_is_taken_once_each() {
        let slot = KeySlot::new();
        assert!(!slot.holds_sending() && !slot.holds_receiving());
        assert!(slot.take_sending().is_none() && slot.take_receiving().is_none());

        let shared = slot.clone();
        slot.put(&[1; 32], &[2; 32], KemAlg::MlKem768);
        assert!(shared.holds_sending() && shared.holds_receiving());
        assert_eq!(shared.take_sending().as_deref(), Some(&[1; 32]));
        assert!(!slot.holds_sending() && slot.holds_receiving());
        assert!(slot.take_sending().is_none());

        // What a second handshake gives replaces both parts, the one that
        // was taken and the one that was not.
        slot.put(&[3; 32], &[4; 32], KemAlg::MlKem1024);
        assert_eq!(slot.take_receiving().as_deref(), Some(&[4; 32]));
        assert_eq!(slot.take_sending().as_deref(), Some(&[3; 32]));
        assert!(slot.take_receiving().is_none());

        // The device sends client to server, the gateway server to client.
        let keys = DirectionKeys {
            c2s: [7; 32],
            s2c: [8; 32],
        };
        let transcript = [9; 32];
        let taken = switch_keys(&keys, &transcript);
        let (device, gateway) = (KeySlot::new(), KeySlot::new());
        device.put_for(Side::Device, &keys, &transcript, Suite::Std5);
        gateway.put_for(Side::Gateway, &keys, &transcript, Suite::Std5);
        assert_eq!(device.take_sending().as_deref(), Some(&taken.c2s));
        assert_eq!(gateway.take_receiving().as_deref(), Some(&taken.c2s));
        assert_eq!(gateway.take_sending().as_deref(), Some(&taken.s2c));
        assert_eq!(device.take_receiving().as_deref(), Some(&taken.s2c));
    }
}
