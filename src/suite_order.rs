//! An order to change suites, signed by the root key.
//!
//! A gateway chooses, with each client, one suite among those the client's
//! line allows (`src/suite.rs`, `src/policy.rs`). When an algorithm has to be
//! left, somebody must tell every gateway so, and a gateway must be able to
//! tell that word from a forgery. That word is a **suite order**:
//!
//! > move to suite X from the moment A; refuse the suites Y after the moment R
//!
//! # Who signs it, and why with LMS
//!
//! The order is signed by the **root key** with HSS, the multi-tree form of
//! LMS (RFC 8554, RFC 9858, NIST SP 800-208). LMS rests on a hash function
//! and on nothing else. The order to leave an algorithm must not rest on
//! that algorithm: if the order to leave ML-DSA were signed with ML-DSA,
//! whoever broke ML-DSA could write the order to stay, or to go anywhere.
//!
//! LMS is stateful: each signature uses up a one-time key, and signing twice
//! with one of them lets anyone forge. So the root key and its count live in
//! a module that never exports them, and the gateway holds the root's
//! **public** key only. This file verifies; nothing in the gateway signs with
//! LMS, and nothing will. The signer of the tests and of the bench
//! (`examples/bench_order_signer.rs`) is a stand-in for that module.
//!
//! # What an order is, byte for byte
//!
//! Every number has its most significant byte first.
//!
//! ```text
//! magic         16 bytes   "PQTG-SUITE-ORDER"
//! version        1 byte    1
//! scope         32 bytes   the install identifier of the one gateway the
//!                          order is for, or 32 zero bytes: every gateway
//!                          that trusts this root
//! serial         8 bytes   goes up with every order of a root
//! issued         8 bytes   when it was signed, seconds since 1970 (UTC)
//! adopt          2 bytes   the suite to move to
//! adopt_from     8 bytes   from when, seconds since 1970 (UTC)
//! retired        1 byte    how many suites are retired, 0 to 5
//! retire         2 bytes   each retired suite
//! refuse_after   8 bytes   from when a retired suite is refused
//! ```
//!
//! The signature is over exactly those bytes. The magic keeps an order apart
//! from anything else the root may sign.
//!
//! # What a gateway does with one
//!
//! In this order, and it stops at the first refusal:
//!
//! 1. the signature verifies under the root's public key, over the bytes as
//!    they came;
//! 2. the bytes read as an order, strictly: the right length to the byte, a
//!    version and suites this build knows, no suite retired twice, the suite
//!    to adopt not among the retired, `refuse_after` not before `adopt_from`;
//! 3. the scope is this gateway, or every gateway;
//! 4. the serial is above the last one obeyed. The same order read again
//!    changes nothing; another order under a serial already seen is refused,
//!    and so is a lower serial, which would put an older order back.
//!
//! A refused order changes nothing: the order in force stays.
//!
//! An order that names a suite this build does not know is refused whole,
//! not obeyed in part: a gateway does not act on a word it half understands.
//!
//! # What an order does not do
//!
//! It does not add a suite to a client's line: a client that is to move to
//! the suite adopted must be allowed that suite, and hold a key for its
//! signature. It says nothing of the key exchange inside a running tunnel,
//! which is ML-KEM-768 under every suite today. It is not a release of
//! software.

use crate::live::Live;
use crate::provider;
use crate::suite::Suite;
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use tracing::{error, info, warn};

/// The first bytes of every order.
pub const MAGIC: &[u8; 16] = b"PQTG-SUITE-ORDER";

/// The one version of the format.
pub const VERSION: u8 = 1;

/// The scope of an order for every gateway that trusts the root.
pub const EVERY_GATEWAY: [u8; 32] = [0; 32];

/// An order retires at most every suite but the one it adopts.
pub const MAX_RETIRED: usize = Suite::ALL.len() - 1;

/// Bytes of an order before its list of retired suites.
const HEAD_LEN: usize = 16 + 1 + 32 + 8 + 8 + 2 + 8 + 1;

/// An order, read and checked for sense. Whether it is signed by the root is
/// [`judge`]'s business: a `SuiteOrder` alone proves nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuiteOrder {
    /// The gateway the order is for, or [`EVERY_GATEWAY`].
    pub scope: [u8; 32],
    pub serial: u64,
    /// When it was signed, seconds since 1970 (UTC). For the record only.
    pub issued: u64,
    /// The suite to move to.
    pub adopt: Suite,
    /// From when a session on a retired suite is asked to move.
    pub adopt_from: u64,
    /// The suites being left, in the order's own order.
    pub retire: Vec<Suite>,
    /// From when a retired suite is refused.
    pub refuse_after: u64,
}

/// Why an order is refused. Each is said in the log and in the audit log as
/// written here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OrderRefused {
    /// The file does not read as `order = ...` and `signature = ...`.
    File(String),
    /// The root's public key does not read.
    Root(String),
    /// The signature does not verify under the root's public key.
    Signature,
    /// The bytes are signed by the root and do not read as an order.
    Malformed(String),
    /// The order is for another gateway.
    OtherGateway,
    /// An order with a higher serial was already obeyed.
    Older { serial: u64, last: u64 },
    /// Another order was already obeyed under this serial.
    SerialUsedTwice { serial: u64 },
}

impl fmt::Display for OrderRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OrderRefused::File(why) => write!(f, "the order file does not read: {why}"),
            OrderRefused::Root(why) => write!(f, "the root's public key does not read: {why}"),
            OrderRefused::Signature => write!(
                f,
                "the signature of the order does not verify under the root's public key"
            ),
            OrderRefused::Malformed(why) => write!(
                f,
                "the root signed bytes that do not read as an order: {why}"
            ),
            OrderRefused::OtherGateway => write!(f, "the order is for another gateway"),
            OrderRefused::Older { serial, last } => write!(
                f,
                "the order has serial {serial}, and an order with serial {last} was already \
                 obeyed: an older order is not put back"
            ),
            OrderRefused::SerialUsedTwice { serial } => write!(
                f,
                "another order was already obeyed under serial {serial}: one serial, one order"
            ),
        }
    }
}

impl std::error::Error for OrderRefused {}

impl SuiteOrder {
    /// The bytes that are signed.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(HEAD_LEN + 2 * self.retire.len() + 8);
        out.extend_from_slice(MAGIC);
        out.push(VERSION);
        out.extend_from_slice(&self.scope);
        out.extend_from_slice(&self.serial.to_be_bytes());
        out.extend_from_slice(&self.issued.to_be_bytes());
        out.extend_from_slice(&self.adopt.id().to_be_bytes());
        out.extend_from_slice(&self.adopt_from.to_be_bytes());
        // At most five, by `check`: an order that could not be read back is
        // never written.
        out.push(self.retire.len() as u8);
        for suite in &self.retire {
            out.extend_from_slice(&suite.id().to_be_bytes());
        }
        out.extend_from_slice(&self.refuse_after.to_be_bytes());
        out
    }

    /// Read an order, strictly (the module's documentation, step 2).
    pub fn parse(bytes: &[u8]) -> Result<SuiteOrder, OrderRefused> {
        let bad = |why: String| OrderRefused::Malformed(why);
        if bytes.len() < HEAD_LEN {
            return Err(bad(format!(
                "{} bytes, and an order has at least {}",
                bytes.len(),
                HEAD_LEN + 8
            )));
        }
        let mut at = 0usize;
        let mut take = |n: usize| {
            let part = &bytes[at..at + n];
            at += n;
            part
        };
        if take(16) != MAGIC {
            return Err(bad("it does not start as an order does".to_string()));
        }
        let version = take(1)[0];
        if version != VERSION {
            return Err(bad(format!(
                "version {version}, and this build reads version {VERSION}"
            )));
        }
        let mut scope = [0u8; 32];
        scope.copy_from_slice(take(32));
        let serial = be_u64(take(8));
        let issued = be_u64(take(8));
        let adopt_id = be_u16(take(2));
        let adopt_from = be_u64(take(8));
        let retired = usize::from(take(1)[0]);
        if retired > MAX_RETIRED {
            return Err(bad(format!(
                "it retires {retired} suites, and at most {MAX_RETIRED} can be"
            )));
        }
        let expected = HEAD_LEN + 2 * retired + 8;
        if bytes.len() != expected {
            return Err(bad(format!(
                "{} bytes, and an order that retires {retired} suite(s) has {expected}",
                bytes.len()
            )));
        }
        let suite = |id: u16| {
            Suite::from_id(id).ok_or_else(|| {
                OrderRefused::Malformed(format!(
                    "it names the suite 0x{id:04x}, which this build does not know"
                ))
            })
        };
        let adopt = suite(adopt_id)?;
        let mut retire = Vec::with_capacity(retired);
        for _ in 0..retired {
            retire.push(suite(be_u16(take(2)))?);
        }
        let refuse_after = be_u64(take(8));
        let order = SuiteOrder {
            scope,
            serial,
            issued,
            adopt,
            adopt_from,
            retire,
            refuse_after,
        };
        order.check().map_err(bad)?;
        Ok(order)
    }

    /// The rules an order keeps whatever its bytes: said once, for the
    /// reader and for whoever builds an order to sign.
    pub fn check(&self) -> Result<(), String> {
        if self.retire.len() > MAX_RETIRED {
            return Err(format!(
                "it retires {} suites, and at most {MAX_RETIRED} can be",
                self.retire.len()
            ));
        }
        for (i, suite) in self.retire.iter().enumerate() {
            if self.retire[..i].contains(suite) {
                return Err(format!("it retires {} twice", suite.name()));
            }
        }
        if self.retire.contains(&self.adopt) {
            return Err(format!(
                "it adopts {} and retires it too",
                self.adopt.name()
            ));
        }
        if self.refuse_after < self.adopt_from {
            return Err(
                "it refuses the retired suites before the moment it asks to move from them"
                    .to_string(),
            );
        }
        Ok(())
    }

    /// Is the order for the gateway whose install identifier is
    /// `install_id`?
    pub fn is_for(&self, install_id: &[u8; 32]) -> bool {
        self.scope == EVERY_GATEWAY || self.scope == *install_id
    }

    /// Is `suite` refused at `now_unix`? A retired suite, from
    /// `refuse_after` on. A hello that asks for it is turned away, and a
    /// session that still runs on it is closed.
    pub fn refuses(&self, suite: Suite, now_unix: u64) -> bool {
        now_unix >= self.refuse_after && self.retire.contains(&suite)
    }

    /// Is a session on `suite` asked, at `now_unix`, to move to the suite
    /// adopted? A session on a retired suite, from `adopt_from` on.
    pub fn asks_to_move(&self, suite: Suite, now_unix: u64) -> bool {
        now_unix >= self.adopt_from && self.retire.contains(&suite)
    }

    /// The suite a hello gets while this order is in force. `chosen` is what
    /// the client's line and its offer give without the order; `usable` is
    /// every suite of the client's line that this hello could have, in the
    /// line's order.
    ///
    /// A suite that is not retired is left alone: an order to leave one
    /// suite does not disturb a client on another. A retired suite, from
    /// `adopt_from` on, gives way to the suite adopted if the hello can have
    /// it, otherwise to the first usable suite that is not retired. If there
    /// is none, the retired suite is still served until `refuse_after`, and
    /// refused from then on: the error is that suite.
    pub fn choose_under(
        &self,
        chosen: Suite,
        usable: &[Suite],
        now_unix: u64,
    ) -> Result<Suite, Suite> {
        if !self.asks_to_move(chosen, now_unix) {
            return Ok(chosen);
        }
        if usable.contains(&self.adopt) {
            return Ok(self.adopt);
        }
        if let Some(other) = usable.iter().copied().find(|s| !self.retire.contains(s)) {
            return Ok(other);
        }
        if self.refuses(chosen, now_unix) {
            Err(chosen)
        } else {
            Ok(chosen)
        }
    }

    /// The order in a sentence, for the log and the audit log.
    pub fn sentence(&self) -> String {
        let retired = if self.retire.is_empty() {
            "no suite retired".to_string()
        } else {
            format!(
                "{} refused from {}",
                self.retire
                    .iter()
                    .map(|s| s.name())
                    .collect::<Vec<_>>()
                    .join(", "),
                self.refuse_after
            )
        };
        format!(
            "order {} ({}): move to {} from {}; {} (moments in seconds since 1970, UTC)",
            self.serial,
            if self.scope == EVERY_GATEWAY {
                "for every gateway of this root"
            } else {
                "for this gateway"
            },
            self.adopt.name(),
            self.adopt_from,
            retired
        )
    }
}

fn be_u16(two: &[u8]) -> u16 {
    u16::from_be_bytes([two[0], two[1]])
}

fn be_u64(eight: &[u8]) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(eight);
    u64::from_be_bytes(b)
}

/// The root's public key: an HSS public key (`u32 L || LMS public key`), as
/// the module that holds the root gives it.
#[derive(Clone, PartialEq, Eq)]
pub struct RootKey {
    bytes: Vec<u8>,
}

impl RootKey {
    /// Read the key from its file: the key in hexadecimal on one line.
    /// Empty lines and lines that start with `#` are passed over.
    pub fn read(text: &str) -> Result<RootKey, OrderRefused> {
        let lines: Vec<&str> = meaningful_lines(text).collect();
        let [line] = lines.as_slice() else {
            return Err(OrderRefused::Root(format!(
                "{} line(s) with something on them, and the key is on one",
                lines.len()
            )));
        };
        let bytes = from_hex(line).map_err(OrderRefused::Root)?;
        // `u32 L`, two types, a 16-byte identifier and a root of 24 or 32
        // bytes: nothing shorter or longer is an HSS public key. Whether the
        // types are known is the verifier's to say, at the first order.
        if bytes.len() != 52 && bytes.len() != 60 {
            return Err(OrderRefused::Root(format!(
                "{} bytes, and an HSS public key has 52 or 60",
                bytes.len()
            )));
        }
        Ok(RootKey { bytes })
    }

    pub fn from_bytes(bytes: Vec<u8>) -> RootKey {
        RootKey { bytes }
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// A short name for the key in a log: the first eight bytes of its
    /// SHA3-256, in hexadecimal. The key is public; the name is only shorter.
    pub fn fingerprint(&self) -> String {
        let digest = provider::current().sha3_256(&[b"pqtg/suite-order/root", &self.bytes]);
        to_hex(&digest[..8])
    }
}

impl fmt::Debug for RootKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RootKey({})", self.fingerprint())
    }
}

/// An order with its signature, as the file carries them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedOrder {
    pub order: Vec<u8>,
    pub signature: Vec<u8>,
}

impl SignedOrder {
    /// Read the file: one line `order = <hexadecimal>`, one line
    /// `signature = <hexadecimal>`, in either order, and nothing else but
    /// empty lines and lines that start with `#`.
    pub fn read(text: &str) -> Result<SignedOrder, OrderRefused> {
        let mut order = None;
        let mut signature = None;
        for line in meaningful_lines(text) {
            let Some((name, value)) = line.split_once('=') else {
                return Err(OrderRefused::File(format!(
                    "a line is neither `order = ...` nor `signature = ...`: {:?}",
                    shortened(line)
                )));
            };
            let slot = match name.trim() {
                "order" => &mut order,
                "signature" => &mut signature,
                other => {
                    return Err(OrderRefused::File(format!(
                        "a line names {:?}, and the file has `order` and `signature`",
                        shortened(other)
                    )))
                }
            };
            if slot.is_some() {
                return Err(OrderRefused::File(format!(
                    "`{}` is there twice",
                    name.trim()
                )));
            }
            *slot = Some(from_hex(value.trim()).map_err(OrderRefused::File)?);
        }
        match (order, signature) {
            (Some(order), Some(signature)) => Ok(SignedOrder { order, signature }),
            (None, _) => Err(OrderRefused::File("no `order` line".to_string())),
            (_, None) => Err(OrderRefused::File("no `signature` line".to_string())),
        }
    }

    /// The file's text.
    pub fn to_text(&self) -> String {
        format!(
            "# A suite order for PQTG, signed by the root key (src/suite_order.rs).\n\
             order = {}\nsignature = {}\n",
            to_hex(&self.order),
            to_hex(&self.signature)
        )
    }
}

/// What a gateway remembers of the last order it obeyed, across restarts: so
/// that an older order, though signed by the root, is not put back.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obeyed {
    pub serial: u64,
    /// SHA3-256 of the order's bytes.
    pub digest: [u8; 32],
}

impl Obeyed {
    pub fn of(order_bytes: &[u8], serial: u64) -> Obeyed {
        Obeyed {
            serial,
            digest: provider::current().sha3_256(&[b"pqtg/suite-order/obeyed", order_bytes]),
        }
    }

    /// Read what [`Obeyed::to_text`] wrote.
    pub fn read(text: &str) -> Result<Obeyed, String> {
        let mut serial = None;
        let mut digest = None;
        for line in meaningful_lines(text) {
            let (name, value) = line
                .split_once('=')
                .ok_or_else(|| format!("a line without `=`: {:?}", shortened(line)))?;
            match name.trim() {
                "serial" => {
                    serial = Some(
                        value
                            .trim()
                            .parse::<u64>()
                            .map_err(|_| "the serial is not a number".to_string())?,
                    )
                }
                "digest" => {
                    let bytes = from_hex(value.trim())?;
                    let array: [u8; 32] = bytes
                        .try_into()
                        .map_err(|_| "the digest is not 32 bytes".to_string())?;
                    digest = Some(array);
                }
                other => return Err(format!("a line names {:?}", shortened(other))),
            }
        }
        match (serial, digest) {
            (Some(serial), Some(digest)) => Ok(Obeyed { serial, digest }),
            _ => Err("it has not both `serial` and `digest`".to_string()),
        }
    }

    pub fn to_text(&self) -> String {
        format!(
            "# The last suite order this gateway obeyed (src/suite_order.rs). Do not edit:\n\
             # without it, an older order signed by the root could be put back.\n\
             serial = {}\ndigest = {}\n",
            self.serial,
            to_hex(&self.digest)
        )
    }
}

/// How an accepted order stands to the last one obeyed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// A new order: it replaces the one in force.
    New,
    /// The order already obeyed, read again: nothing changes.
    Same,
}

/// Judge an order as it came (the module's documentation, steps 1 to 4).
/// On success: the order, how it stands to the last one obeyed, and what to
/// remember of it.
pub fn judge(
    root: &RootKey,
    signed: &SignedOrder,
    install_id: &[u8; 32],
    last: Option<&Obeyed>,
) -> Result<(SuiteOrder, Step, Obeyed), OrderRefused> {
    // The signature first, over the bytes as they came: nothing that the
    // root did not sign is read as an order.
    if !provider::current().verify_hss(root.as_bytes(), &signed.order, &signed.signature) {
        return Err(OrderRefused::Signature);
    }
    let order = SuiteOrder::parse(&signed.order)?;
    if !order.is_for(install_id) {
        return Err(OrderRefused::OtherGateway);
    }
    let obeyed = Obeyed::of(&signed.order, order.serial);
    let step = match last {
        None => Step::New,
        Some(last) if order.serial > last.serial => Step::New,
        Some(last) if order.serial < last.serial => {
            return Err(OrderRefused::Older {
                serial: order.serial,
                last: last.serial,
            })
        }
        Some(last) if last.digest == obeyed.digest => Step::Same,
        Some(_) => {
            return Err(OrderRefused::SerialUsedTwice {
                serial: order.serial,
            })
        }
    };
    Ok((order, step, obeyed))
}

/// The order in force in a running gateway, or none: what a hello is judged
/// under, and what an open tunnel watches (`src/live.rs`).
pub type Orders = Live<Option<SuiteOrder>>;

/// No order, and no means to get one: a gateway that trusts no root.
pub fn no_orders() -> Arc<Orders> {
    Arc::new(Live::new(None))
}

/// The orders of a running gateway: the root it trusts, the file an order
/// arrives in, what it remembers of the last one it obeyed, and the order in
/// force.
pub struct OrderBook {
    root: RootKey,
    order_path: PathBuf,
    obeyed_path: PathBuf,
    install_id: [u8; 32],
    in_force: Arc<Orders>,
    last: Mutex<Option<Obeyed>>,
}

/// What reading the order file did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReadOrder {
    /// No file, and no order was ever obeyed: none is in force.
    NoOrder,
    /// The order already in force, read again.
    Unchanged { serial: u64 },
    /// A new order, now in force.
    InForce(SuiteOrder),
}

impl OrderBook {
    /// Open the book at the start of the gateway. An error stops the start.
    ///
    /// The start is refused, and not made without an order, when the root's
    /// key does not read, when what was remembered does not read, when the
    /// order file is refused, and when an order was obeyed before and its
    /// file is gone: otherwise an order could be taken back by removing a
    /// file and restarting.
    pub fn open(
        root_path: &Path,
        order_path: &Path,
        obeyed_path: &Path,
        install_id: &[u8; 32],
    ) -> Result<(OrderBook, ReadOrder), String> {
        let root_text = std::fs::read_to_string(root_path)
            .map_err(|e| format!("reading the root's public key {}: {e}", root_path.display()))?;
        let root =
            RootKey::read(&root_text).map_err(|e| format!("{} ({})", e, root_path.display()))?;
        let last = if obeyed_path.exists() {
            let text = std::fs::read_to_string(obeyed_path).map_err(|e| {
                format!(
                    "reading what this gateway remembers of the last order it obeyed, {}: {e}",
                    obeyed_path.display()
                )
            })?;
            Some(Obeyed::read(&text).map_err(|e| {
                format!(
                    "what this gateway remembers of the last order it obeyed does not read \
                     ({}): {e}",
                    obeyed_path.display()
                )
            })?)
        } else {
            None
        };
        let book = OrderBook {
            root,
            order_path: order_path.to_path_buf(),
            obeyed_path: obeyed_path.to_path_buf(),
            install_id: *install_id,
            in_force: no_orders(),
            last: Mutex::new(last),
        };
        let at_start = book
            .read_file(true)
            .map_err(|e| format!("{} ({})", e, book.order_path.display()))?;
        Ok((book, at_start))
    }

    /// The root this gateway trusts.
    pub fn root(&self) -> &RootKey {
        &self.root
    }

    /// The order in force, and each one after it.
    pub fn in_force(&self) -> Arc<Orders> {
        self.in_force.clone()
    }

    /// Read the order file again in a running gateway. A refused file
    /// changes nothing: the order in force stays.
    pub fn read_again(&self) -> Result<ReadOrder, String> {
        self.read_file(false)
    }

    fn read_file(&self, at_start: bool) -> Result<ReadOrder, String> {
        let mut last = self.last.lock().unwrap_or_else(|p| p.into_inner());
        if !self.order_path.exists() {
            return match last.as_ref() {
                None => Ok(ReadOrder::NoOrder),
                Some(obeyed) => Err(format!(
                    "this gateway obeyed order {}, and the order file is not there: an order \
                     is not taken back by removing its file",
                    obeyed.serial
                )),
            };
        }
        let text = std::fs::read_to_string(&self.order_path)
            .map_err(|e| format!("reading the order file: {e}"))?;
        let signed = SignedOrder::read(&text).map_err(|e| e.to_string())?;
        let (order, step, obeyed) = judge(&self.root, &signed, &self.install_id, last.as_ref())
            .map_err(|e| e.to_string())?;
        match step {
            // At the start nothing is in force yet: the order already obeyed
            // is put in force again.
            Step::Same if !at_start => Ok(ReadOrder::Unchanged {
                serial: order.serial,
            }),
            _ => {
                // Remembered before it is obeyed: a gateway that stops
                // between the two has remembered an order it will read
                // again at its next start, never obeyed one it forgot.
                write_whole(&self.obeyed_path, &obeyed.to_text()).map_err(|e| {
                    format!(
                        "the order is not put in force: what to remember of it could not be \
                         written to {}: {e}",
                        self.obeyed_path.display()
                    )
                })?;
                *last = Some(obeyed);
                self.in_force.replace(Some(order.clone()));
                Ok(ReadOrder::InForce(order))
            }
        }
    }

    /// [`OrderBook::read_again`], said in the log and in the audit log: a
    /// `suite_order` line when an order is put in force, an alarm when the
    /// file is refused.
    pub fn read_again_and_say(&self) {
        let outcome = self.read_again();
        self.say(&outcome);
    }

    /// Say what a reading of the order file did.
    pub fn say(&self, outcome: &Result<ReadOrder, String>) {
        let root = self.root.fingerprint();
        match outcome {
            Ok(ReadOrder::NoOrder) => info!(
                "Suite order: none in force (no file {}); orders of the root {root} are obeyed",
                self.order_path.display()
            ),
            Ok(ReadOrder::Unchanged { serial }) => {
                info!("Suite order: order {serial} is in force, unchanged")
            }
            Ok(ReadOrder::InForce(order)) => {
                info!(
                    "Suite order in force, signed by the root {root}: {}",
                    order.sentence()
                );
                crate::audit::log_suite_order(serde_json::json!({
                    "root": root,
                    "serial": order.serial,
                    "for_every_gateway": order.scope == EVERY_GATEWAY,
                    "issued": order.issued,
                    "adopt": order.adopt.name(),
                    "adopt_from": order.adopt_from,
                    "retire": order.retire.iter().map(|s| s.name()).collect::<Vec<_>>(),
                    "refuse_after": order.refuse_after,
                }));
            }
            Err(why) => {
                error!(
                    "Suite order REFUSED, the order in force stays ({}): {why}",
                    self.order_path.display()
                );
                crate::audit::log_alarm(
                    "suite_order_refused",
                    serde_json::json!({ "root": root, "reason": why }),
                );
            }
        }
        if let Some(order) = self.in_force.now().as_ref() {
            if order.retire.is_empty() {
                warn!(
                    "Suite order {}: it retires no suite, so it refuses nothing",
                    order.serial
                );
            }
        }
    }
}

/// Write a small file whole: beside it first, then moved over it, so that a
/// reader finds the text before or the text after.
fn write_whole(path: &Path, text: &str) -> std::io::Result<()> {
    let mut beside = path.as_os_str().to_owned();
    beside.push(".new");
    let beside = PathBuf::from(beside);
    std::fs::write(&beside, text)?;
    std::fs::rename(&beside, path)
}

fn meaningful_lines(text: &str) -> impl Iterator<Item = &str> {
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
}

/// At most forty characters of what a refusal quotes from a file.
fn shortened(s: &str) -> String {
    s.chars().take(40).collect()
}

pub fn to_hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

pub fn from_hex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 == 1 {
        return Err("an odd number of hexadecimal digits".to_string());
    }
    let digit = |c: u8| match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        b'A'..=b'F' => Ok(c - b'A' + 10),
        _ => Err("a character that is not a hexadecimal digit".to_string()),
    };
    s.as_bytes()
        .chunks(2)
        .map(|pair| Ok(digit(pair[0])? << 4 | digit(pair[1])?))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const INSTALL: [u8; 32] = [0x11; 32];

    fn order(serial: u64) -> SuiteOrder {
        SuiteOrder {
            scope: EVERY_GATEWAY,
            serial,
            issued: 1_800_000_000,
            adopt: Suite::Hash5f,
            adopt_from: 1_800_000_600,
            retire: vec![Suite::Std5, Suite::Std3],
            refuse_after: 1_800_086_400,
        }
    }

    #[test]
    fn an_order_is_these_bytes() {
        // Written out by hand from the layout in the module's documentation.
        let mut expected = Vec::new();
        expected.extend_from_slice(b"PQTG-SUITE-ORDER");
        expected.push(1);
        expected.extend_from_slice(&[0u8; 32]);
        expected.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 7]); // serial 7
        expected.extend_from_slice(&[0, 0, 0, 0, 0x6b, 0x49, 0xd2, 0x00]); // 1,800,000,000
        expected.extend_from_slice(&[0x12, 0x03]); // hash-5f
        expected.extend_from_slice(&[0, 0, 0, 0, 0x6b, 0x49, 0xd4, 0x58]); // + 600
        expected.push(2);
        expected.extend_from_slice(&[0x10, 0x02]); // std-5
        expected.extend_from_slice(&[0x10, 0x01]); // std-3
        expected.extend_from_slice(&[0, 0, 0, 0, 0x6b, 0x4b, 0x23, 0x80]); // + 86,400
        let o = order(7);
        assert_eq!(o.encode(), expected);
        assert_eq!(expected.len(), HEAD_LEN + 4 + 8);
        assert_eq!(SuiteOrder::parse(&expected).unwrap(), o);
    }

    #[test]
    fn every_order_that_can_be_written_reads_back() {
        for retire in [
            vec![],
            vec![Suite::Std3],
            vec![
                Suite::Std5,
                Suite::Std3,
                Suite::Compact,
                Suite::Hash5,
                Suite::Hash1,
            ],
        ] {
            for scope in [EVERY_GATEWAY, INSTALL] {
                let o = SuiteOrder {
                    scope,
                    retire: retire.clone(),
                    ..order(u64::MAX)
                };
                o.check().unwrap();
                assert_eq!(SuiteOrder::parse(&o.encode()).unwrap(), o);
            }
        }
    }

    fn refused_as_malformed(bytes: &[u8], needle: &str) {
        match SuiteOrder::parse(bytes) {
            Err(OrderRefused::Malformed(why)) => {
                assert!(why.contains(needle), "{why:?} does not say {needle:?}")
            }
            other => panic!("expected a malformed order saying {needle:?}, got {other:?}"),
        }
    }

    #[test]
    fn an_order_is_read_strictly() {
        let good = order(1).encode();
        SuiteOrder::parse(&good).unwrap();

        // Every shorter length, and one byte more.
        for len in 0..good.len() {
            assert!(
                matches!(
                    SuiteOrder::parse(&good[..len]),
                    Err(OrderRefused::Malformed(_))
                ),
                "{len} bytes"
            );
        }
        let mut longer = good.clone();
        longer.push(0);
        refused_as_malformed(&longer, "bytes");

        let mut b = good.clone();
        b[0] ^= 1;
        refused_as_malformed(&b, "does not start as an order");

        let mut b = good.clone();
        b[16] = 2;
        refused_as_malformed(&b, "version 2");

        // The suite to adopt, then a retired one, made unknown.
        let adopt_at = 16 + 1 + 32 + 8 + 8;
        let mut b = good.clone();
        b[adopt_at..adopt_at + 2].copy_from_slice(&0x1fffu16.to_be_bytes());
        refused_as_malformed(&b, "0x1fff");
        let retire_at = HEAD_LEN;
        let mut b = good.clone();
        b[retire_at..retire_at + 2].copy_from_slice(&0x0212u16.to_be_bytes());
        refused_as_malformed(&b, "0x0212");

        // Six retired suites: one more than can be.
        let mut b = good.clone();
        b[HEAD_LEN - 1] = 6;
        refused_as_malformed(&b, "retires 6");
    }

    #[test]
    fn an_order_without_sense_is_refused() {
        let twice = SuiteOrder {
            retire: vec![Suite::Std3, Suite::Std5, Suite::Std3],
            ..order(1)
        };
        refused_as_malformed(&twice.encode(), "retires std-3 twice");

        let both = SuiteOrder {
            retire: vec![Suite::Std5, Suite::Hash5f],
            ..order(1)
        };
        refused_as_malformed(&both.encode(), "adopts hash-5f and retires it too");

        let backwards = SuiteOrder {
            adopt_from: 200,
            refuse_after: 199,
            ..order(1)
        };
        refused_as_malformed(&backwards.encode(), "before the moment");

        let at_once = SuiteOrder {
            adopt_from: 200,
            refuse_after: 200,
            ..order(1)
        };
        SuiteOrder::parse(&at_once.encode()).unwrap();
    }

    #[test]
    fn what_an_order_refuses_and_when() {
        let o = order(1);
        let (a, r) = (o.adopt_from, o.refuse_after);
        for suite in Suite::ALL {
            let retired = o.retire.contains(&suite);
            // Before the first moment: nothing moves and nothing is refused.
            assert!(!o.asks_to_move(suite, a - 1));
            assert!(!o.refuses(suite, a - 1));
            // Between the two: a retired suite is asked to move, still served.
            assert_eq!(o.asks_to_move(suite, a), retired, "{}", suite.name());
            assert_eq!(o.asks_to_move(suite, r - 1), retired);
            assert!(!o.refuses(suite, r - 1));
            // From the second on: a retired suite is refused.
            assert_eq!(o.refuses(suite, r), retired, "{}", suite.name());
            assert_eq!(o.refuses(suite, u64::MAX), retired);
        }
        // The suite adopted is never refused and never asked to move.
        assert!(!o.refuses(o.adopt, u64::MAX));
        assert!(!o.asks_to_move(o.adopt, u64::MAX));
    }

    #[test]
    fn the_sentence_names_the_suites_and_the_moments() {
        let s = order(3).sentence();
        for part in [
            "order 3",
            "every gateway",
            "hash-5f",
            "1800000600",
            "std-5, std-3",
            "1800086400",
        ] {
            assert!(s.contains(part), "{s:?} lacks {part:?}");
        }
        let none = SuiteOrder {
            retire: vec![],
            scope: INSTALL,
            ..order(3)
        };
        assert!(none.sentence().contains("no suite retired"));
        assert!(none.sentence().contains("for this gateway"));
    }

    #[test]
    fn a_retired_suite_gives_way_and_then_is_refused() {
        let o = order(1); // adopts hash-5f, retires std-5 and std-3
        let (a, r) = (o.adopt_from, o.refuse_after);
        // Not retired: left alone, whatever else the hello could have.
        for now in [a - 1, a, r, u64::MAX] {
            assert_eq!(
                o.choose_under(Suite::Compact, &[Suite::Compact, Suite::Hash5f], now),
                Ok(Suite::Compact)
            );
        }
        // Retired, before the first moment: left alone.
        assert_eq!(
            o.choose_under(Suite::Std5, &[Suite::Std5, Suite::Hash5f], a - 1),
            Ok(Suite::Std5)
        );
        // From the first moment: the suite adopted when the hello can have it,
        assert_eq!(
            o.choose_under(Suite::Std5, &[Suite::Std5, Suite::Hash5, Suite::Hash5f], a),
            Ok(Suite::Hash5f)
        );
        // otherwise the first usable suite that is not retired,
        assert_eq!(
            o.choose_under(Suite::Std5, &[Suite::Std5, Suite::Std3, Suite::Hash1], a),
            Ok(Suite::Hash1)
        );
        // otherwise the retired one, until the second moment.
        assert_eq!(
            o.choose_under(Suite::Std5, &[Suite::Std5, Suite::Std3], r - 1),
            Ok(Suite::Std5)
        );
        assert_eq!(
            o.choose_under(Suite::Std5, &[Suite::Std5, Suite::Std3], r),
            Err(Suite::Std5)
        );
        // After the second moment a way out is still taken.
        assert_eq!(
            o.choose_under(Suite::Std3, &[Suite::Std3, Suite::Hash5f], u64::MAX),
            Ok(Suite::Hash5f)
        );
        // Whatever the inputs, the answer is never a refused suite.
        for chosen in Suite::ALL {
            for now in [0, a - 1, a, r - 1, r, u64::MAX] {
                if let Ok(suite) = o.choose_under(chosen, &Suite::ALL, now) {
                    assert!(!o.refuses(suite, now), "{} at {now}", suite.name());
                }
            }
        }
    }

    #[test]
    fn hexadecimal_goes_both_ways() {
        let bytes: Vec<u8> = (0..=255).collect();
        assert_eq!(from_hex(&to_hex(&bytes)).unwrap(), bytes);
        assert_eq!(from_hex("").unwrap(), Vec::<u8>::new());
        assert!(from_hex("0").is_err());
        assert!(from_hex("0g").is_err());
    }
}
