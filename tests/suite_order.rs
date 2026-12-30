//! The orders of the root (`src/suite_order.rs`), with a root that signs.
//!
//! The gateway verifies an order and never signs one, so nothing in `src/`
//! can make a signed order: the tests that need one are here, with a signer
//! of another implementation (`lms-signature`, a test dependency that shares
//! no code with the verifier). What needs no signature (the bytes of an
//! order, its strict reading, what it refuses and when, the suite a hello
//! gets under it) is tested in `src/suite_order.rs` and `src/handshake4.rs`;
//! what an order does to a running gateway in `tests/tunnel_v4.rs`,
//! `tests/gateway_v4.rs` and `tests/reload_cli.rs`.
//!
//! [`StandInRoot`] is a STAND-IN for the module that holds the root key. Its
//! private key is in memory, which is exactly what a root key must never be.

use lms_signature::lms::{LmsSha256M32H5, SigningKey};
use lms_signature::ots::LmsOtsSha256N32W4;
use pq_qkd_proxy::suite::Suite;
use pq_qkd_proxy::suite_order::{
    judge, to_hex, Obeyed, OrderBook, OrderRefused, ReadOrder, RootKey, SignedOrder, Step,
    SuiteOrder, EVERY_GATEWAY,
};
use signature::RandomizedSignerMut;
use std::path::PathBuf;

const INSTALL: [u8; 32] = [0x11; 32];
const OTHER_INSTALL: [u8; 32] = [0x22; 32];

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

type Mode = LmsSha256M32H5<LmsOtsSha256N32W4>;

/// Bytes for the signer's randomizer. A fixture, not randomness.
struct CountingRng(pub u8);

impl rand_core::TryRng for CountingRng {
    type Error = rand_core::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        let mut b = [0u8; 4];
        self.try_fill_bytes(&mut b)?;
        Ok(u32::from_le_bytes(b))
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        let mut b = [0u8; 8];
        self.try_fill_bytes(&mut b)?;
        Ok(u64::from_le_bytes(b))
    }
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Self::Error> {
        for byte in dst {
            self.0 = self.0.wrapping_mul(37).wrapping_add(11);
            *byte = self.0;
        }
        Ok(())
    }
}
impl rand_core::TryCryptoRng for CountingRng {}

/// A one-tree root (HSS with one level, height 5: 32 signatures).
struct StandInRoot {
    key: SigningKey<Mode>,
    rng: CountingRng,
}

impl StandInRoot {
    fn new(seed: u8) -> StandInRoot {
        StandInRoot {
            key: SigningKey::<Mode>::new_from_seed([seed; 16], [seed ^ 0x5a; 32]).unwrap(),
            rng: CountingRng(seed),
        }
    }

    /// The root's public key as the gateway's file holds it.
    fn public(&self) -> RootKey {
        let vk = self.key.public();
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&1u32.to_be_bytes()); // HSS: one level
        bytes.extend_from_slice(&5u32.to_be_bytes()); // LMS_SHA256_M32_H5
        bytes.extend_from_slice(&3u32.to_be_bytes()); // LMOTS_SHA256_N32_W4
        bytes.extend_from_slice(vk.id().as_ref());
        bytes.extend_from_slice(vk.k());
        RootKey::from_bytes(bytes)
    }

    /// Sign bytes, using up the next one-time key.
    fn sign_bytes(&mut self, message: &[u8]) -> Vec<u8> {
        let lms = Vec::from(self.key.try_sign_with_rng(&mut self.rng, message).unwrap());
        // HSS with one level: no signed public key before the signature.
        [&0u32.to_be_bytes()[..], &lms].concat()
    }

    fn sign(&mut self, order: &SuiteOrder) -> SignedOrder {
        let bytes = order.encode();
        let signature = self.sign_bytes(&bytes);
        SignedOrder {
            order: bytes,
            signature,
        }
    }
}

#[test]
fn an_order_signed_by_the_root_is_accepted() {
    let mut root = StandInRoot::new(1);
    let signed = root.sign(&order(1));
    let (read, step, obeyed) = judge(&root.public(), &signed, &INSTALL, None).unwrap();
    assert_eq!(read, order(1));
    assert_eq!(step, Step::New);
    assert_eq!(obeyed.serial, 1);

    // Through the file's text too.
    let again = SignedOrder::read(&signed.to_text()).unwrap();
    assert_eq!(again, signed);
    judge(&root.public(), &again, &INSTALL, None).unwrap();
}

#[test]
fn a_changed_order_or_signature_is_refused() {
    let mut root = StandInRoot::new(2);
    let signed = root.sign(&order(1));
    let public = root.public();
    judge(&public, &signed, &INSTALL, None).unwrap();

    // Any one bit of the order.
    for at in 0..signed.order.len() {
        let mut changed = signed.clone();
        changed.order[at] ^= 0x04;
        assert_eq!(
            judge(&public, &changed, &INSTALL, None),
            Err(OrderRefused::Signature),
            "order byte {at}"
        );
    }
    // Bytes of the signature, spread over its parts.
    for at in (0..signed.signature.len()).step_by(41) {
        let mut changed = signed.clone();
        changed.signature[at] ^= 0x04;
        assert_eq!(
            judge(&public, &changed, &INSTALL, None),
            Err(OrderRefused::Signature),
            "signature byte {at}"
        );
    }
    // A byte less, a byte more.
    let mut shorter = signed.clone();
    shorter.signature.pop();
    assert_eq!(
        judge(&public, &shorter, &INSTALL, None),
        Err(OrderRefused::Signature)
    );
    let mut longer = signed.clone();
    longer.signature.push(0);
    assert_eq!(
        judge(&public, &longer, &INSTALL, None),
        Err(OrderRefused::Signature)
    );
}

#[test]
fn an_order_signed_by_another_root_is_refused() {
    let mut root = StandInRoot::new(3);
    let mut other = StandInRoot::new(4);
    let by_other = other.sign(&order(1));
    assert_eq!(
        judge(&root.public(), &by_other, &INSTALL, None),
        Err(OrderRefused::Signature)
    );
    // And the root's own signature of another order does not carry over.
    let mine = root.sign(&order(1));
    let spliced = SignedOrder {
        order: order(2).encode(),
        signature: mine.signature,
    };
    assert_eq!(
        judge(&root.public(), &spliced, &INSTALL, None),
        Err(OrderRefused::Signature)
    );
}

#[test]
fn what_the_root_signed_and_is_not_an_order_is_refused_as_such() {
    // The signature is good; the bytes are not an order. The refusal
    // says so, and not "bad signature".
    let mut root = StandInRoot::new(5);
    let mut bytes = order(1).encode();
    bytes.push(0);
    let signed = SignedOrder {
        signature: root.sign_bytes(&bytes),
        order: bytes,
    };
    assert!(matches!(
        judge(&root.public(), &signed, &INSTALL, None),
        Err(OrderRefused::Malformed(_))
    ));
}

#[test]
fn an_order_for_another_gateway_is_refused() {
    let mut root = StandInRoot::new(6);
    let for_other = root.sign(&SuiteOrder {
        scope: OTHER_INSTALL,
        ..order(1)
    });
    assert_eq!(
        judge(&root.public(), &for_other, &INSTALL, None),
        Err(OrderRefused::OtherGateway)
    );
    judge(&root.public(), &for_other, &OTHER_INSTALL, None).unwrap();

    let for_this = root.sign(&SuiteOrder {
        scope: INSTALL,
        ..order(2)
    });
    judge(&root.public(), &for_this, &INSTALL, None).unwrap();
}

#[test]
fn an_older_order_is_not_put_back() {
    let mut root = StandInRoot::new(7);
    let public = root.public();
    let first = root.sign(&order(5));
    let (_, _, obeyed) = judge(&public, &first, &INSTALL, None).unwrap();

    // The same order again: nothing changes.
    let (_, step, _) = judge(&public, &first, &INSTALL, Some(&obeyed)).unwrap();
    assert_eq!(step, Step::Same);

    // A lower serial, though signed by the root.
    let older = root.sign(&order(4));
    assert_eq!(
        judge(&public, &older, &INSTALL, Some(&obeyed)),
        Err(OrderRefused::Older { serial: 4, last: 5 })
    );

    // The same serial on another order.
    let other = root.sign(&SuiteOrder {
        retire: vec![],
        ..order(5)
    });
    assert_eq!(
        judge(&public, &other, &INSTALL, Some(&obeyed)),
        Err(OrderRefused::SerialUsedTwice { serial: 5 })
    );

    // A higher serial replaces it.
    let next = root.sign(&order(6));
    let (_, step, obeyed) = judge(&public, &next, &INSTALL, Some(&obeyed)).unwrap();
    assert_eq!(step, Step::New);
    assert_eq!(obeyed.serial, 6);

    // What is remembered survives its own file.
    assert_eq!(Obeyed::read(&obeyed.to_text()).unwrap(), obeyed);
}

#[test]
fn the_order_file_is_read_strictly() {
    let mut root = StandInRoot::new(8);
    let signed = root.sign(&order(1));
    let text = signed.to_text();
    SignedOrder::read(&text).unwrap();

    let refused = |text: &str, needle: &str| match SignedOrder::read(text) {
        Err(OrderRefused::File(why)) => {
            assert!(why.contains(needle), "{why:?} does not say {needle:?}")
        }
        other => panic!("expected a refusal saying {needle:?}, got {other:?}"),
    };
    refused("", "no `order` line");
    refused("order = 00\n", "no `signature` line");
    refused("signature = 00\n", "no `order` line");
    refused("order = 00\norder = 00\nsignature = 00\n", "twice");
    refused("order = 00\nsignature = 00\nextra = 00\n", "names");
    refused("order = 00\nsignature = 00\nsomething\n", "neither");
    refused("order = 0\nsignature = 00\n", "odd number");
    refused("order = zz\nsignature = 00\n", "not a hexadecimal digit");

    // Comments, empty lines, spaces and capital digits are passed.
    let spaced = text.replace("order = ", "\n  # a note\n\n  order   =   ");
    assert_eq!(SignedOrder::read(&spaced).unwrap(), signed);
    let capitals = text
        .to_uppercase()
        .replace("ORDER = ", "order = ")
        .replace("SIGNATURE = ", "signature = ");
    assert_eq!(SignedOrder::read(&capitals).unwrap(), signed);
}

#[test]
fn the_root_key_file_is_read_strictly() {
    let root = StandInRoot::new(9);
    let public = root.public();
    let text = format!("# the root of the bench\n{}\n", to_hex(public.as_bytes()));
    assert_eq!(RootKey::read(&text).unwrap(), public);
    assert_eq!(public.as_bytes().len(), 60);

    for (text, needle) in [
        ("".to_string(), "0 line(s)"),
        (
            format!("{0}\n{0}\n", to_hex(public.as_bytes())),
            "2 line(s)",
        ),
        ("00".repeat(59), "59 bytes"),
        ("00".repeat(61), "61 bytes"),
        ("zz".repeat(60), "not a hexadecimal digit"),
    ] {
        match RootKey::read(&text) {
            Err(OrderRefused::Root(why)) => {
                assert!(why.contains(needle), "{why:?} does not say {needle:?}")
            }
            other => panic!("expected a refusal saying {needle:?}, got {other:?}"),
        }
    }
    // A key of the shorter hash has 52 bytes: its length is accepted
    // here, and an order under it is the verifier's to judge.
    RootKey::read(&"00".repeat(52)).unwrap();
    // The log shows a short name of the key, not the key.
    assert_eq!(public.fingerprint().len(), 16);
    assert!(format!("{public:?}").starts_with("RootKey("));
}

#[test]
fn a_root_of_two_trees_signs_an_order() {
    // The root tree signs the public key of a second tree, which signs
    // the order: HSS with two levels, as a module with several signing
    // trees under one root would give it.
    use lms_signature::lms::{LmsSha256M32H5, SigningKey};
    use lms_signature::ots::LmsOtsSha256N32W4;
    use signature::RandomizedSignerMut;
    type Mode = LmsSha256M32H5<LmsOtsSha256N32W4>;
    let lms_public = |key: &SigningKey<Mode>| {
        let vk = key.public();
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&5u32.to_be_bytes());
        bytes.extend_from_slice(&3u32.to_be_bytes());
        bytes.extend_from_slice(vk.id().as_ref());
        bytes.extend_from_slice(vk.k());
        bytes
    };
    let mut rng = CountingRng(10);
    let mut top = SigningKey::<Mode>::new_from_seed([10; 16], [11; 32]).unwrap();
    let mut bottom = SigningKey::<Mode>::new_from_seed([12; 16], [13; 32]).unwrap();
    let bottom_public = lms_public(&bottom);
    let over_bottom = Vec::from(top.try_sign_with_rng(&mut rng, &bottom_public).unwrap());
    let bytes = order(1).encode();
    let over_order = Vec::from(bottom.try_sign_with_rng(&mut rng, &bytes).unwrap());

    let root = RootKey::from_bytes([&2u32.to_be_bytes()[..], &lms_public(&top)].concat());
    let signed = SignedOrder {
        order: bytes,
        signature: [
            &1u32.to_be_bytes()[..],
            &over_bottom,
            &bottom_public,
            &over_order,
        ]
        .concat(),
    };
    let (read, _, _) = judge(&root, &signed, &INSTALL, None).unwrap();
    assert_eq!(read, order(1));

    // The second tree alone is not the root.
    let bottom_as_root = RootKey::from_bytes([&1u32.to_be_bytes()[..], &bottom_public].concat());
    assert_eq!(
        judge(&bottom_as_root, &signed, &INSTALL, None),
        Err(OrderRefused::Signature)
    );
}

/// A folder of this test's own, removed at the end.
struct Folder(PathBuf);

impl Folder {
    fn new() -> Folder {
        let path = std::env::temp_dir().join(format!("pqtg-suite-order-{}", uuid::Uuid::new_v4()));
        std::fs::create_dir_all(&path).unwrap();
        Folder(path)
    }
    fn root(&self) -> PathBuf {
        self.0.join("root.hss.pub")
    }
    fn order(&self) -> PathBuf {
        self.0.join("suite-order")
    }
    fn obeyed(&self) -> PathBuf {
        self.0.join("suite-order.obeyed")
    }
    fn open(&self) -> Result<(OrderBook, ReadOrder), String> {
        OrderBook::open(&self.root(), &self.order(), &self.obeyed(), &INSTALL)
    }
    fn put(&self, signed: &SignedOrder) {
        std::fs::write(self.order(), signed.to_text()).unwrap();
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn the_order_book_of_a_running_gateway() {
    let mut root = StandInRoot::new(20);
    let folder = Folder::new();
    std::fs::write(folder.root(), to_hex(root.public().as_bytes())).unwrap();

    // No order yet: the gateway starts, and none is in force.
    let (book, at_start) = folder.open().unwrap();
    assert_eq!(at_start, ReadOrder::NoOrder);
    assert_eq!(*book.in_force().now(), None);
    assert_eq!(book.read_again().unwrap(), ReadOrder::NoOrder);
    assert!(!folder.obeyed().exists());

    // The first order arrives and is put in force at a reload.
    let first = root.sign(&order(5));
    folder.put(&first);
    let (_, mut later) = book.in_force().changes();
    assert_eq!(book.read_again().unwrap(), ReadOrder::InForce(order(5)));
    assert_eq!(*book.in_force().now(), Some(order(5)));
    assert!(
        later.has_changed().unwrap(),
        "who watches the orders is told"
    );
    later.borrow_and_update();
    assert_eq!(
        Obeyed::read(&std::fs::read_to_string(folder.obeyed()).unwrap())
            .unwrap()
            .serial,
        5
    );
    // Read again: nothing changes, and nobody is told.
    assert_eq!(
        book.read_again().unwrap(),
        ReadOrder::Unchanged { serial: 5 }
    );
    assert!(!later.has_changed().unwrap());

    // An older order, a changed one and a missing file are refused, and
    // the order in force stays.
    folder.put(&root.sign(&order(4)));
    assert!(book
        .read_again()
        .unwrap_err()
        .contains("older order is not put back"));
    let mut changed = first.clone();
    changed.order[60] ^= 1;
    folder.put(&changed);
    assert!(book.read_again().unwrap_err().contains("does not verify"));
    std::fs::remove_file(folder.order()).unwrap();
    assert!(book
        .read_again()
        .unwrap_err()
        .contains("not taken back by removing"));
    std::fs::write(folder.order(), "not an order\n").unwrap();
    assert!(book.read_again().unwrap_err().contains("does not read"));
    assert_eq!(*book.in_force().now(), Some(order(5)));
    assert!(!later.has_changed().unwrap());

    // A newer order replaces it.
    let second = SuiteOrder {
        retire: vec![Suite::Std5],
        ..order(6)
    };
    folder.put(&root.sign(&second));
    assert_eq!(
        book.read_again().unwrap(),
        ReadOrder::InForce(second.clone())
    );
    assert_eq!(*book.in_force().now(), Some(second.clone()));

    // A restart puts the same order in force again.
    drop(book);
    let (book, at_start) = folder.open().unwrap();
    assert_eq!(at_start, ReadOrder::InForce(second.clone()));
    assert_eq!(*book.in_force().now(), Some(second));
    drop(book);

    // A restart with the older order's file, with no file, or with what
    // was remembered made unreadable, is refused: the gateway does not
    // start without the order it obeyed.
    folder.put(&first);
    assert!(folder
        .open()
        .err()
        .unwrap()
        .contains("older order is not put back"));
    std::fs::remove_file(folder.order()).unwrap();
    assert!(folder
        .open()
        .err()
        .unwrap()
        .contains("not taken back by removing"));
    std::fs::write(folder.obeyed(), "serial = six\n").unwrap();
    assert!(folder.open().err().unwrap().contains("does not read"));
}

#[test]
fn a_gateway_does_not_start_on_a_root_key_or_an_order_it_cannot_read() {
    let mut root = StandInRoot::new(21);
    let folder = Folder::new();
    // No root key file.
    assert!(folder
        .open()
        .err()
        .unwrap()
        .contains("reading the root's public key"));
    std::fs::write(folder.root(), "zz").unwrap();
    assert!(folder
        .open()
        .err()
        .unwrap()
        .contains("root's public key does not read"));
    std::fs::write(folder.root(), to_hex(root.public().as_bytes())).unwrap();
    // An order signed by another root.
    let mut other = StandInRoot::new(22);
    folder.put(&other.sign(&order(1)));
    assert!(folder.open().err().unwrap().contains("does not verify"));
    assert!(
        !folder.obeyed().exists(),
        "a refused order is not remembered"
    );
    // An order for another gateway.
    folder.put(&root.sign(&SuiteOrder {
        scope: OTHER_INSTALL,
        ..order(1)
    }));
    assert!(folder.open().err().unwrap().contains("for another gateway"));
    // The root's own order, for every gateway: it starts.
    folder.put(&root.sign(&order(1)));
    let (book, at_start) = folder.open().unwrap();
    assert_eq!(at_start, ReadOrder::InForce(order(1)));
    assert_eq!(book.root(), &root.public());
}
