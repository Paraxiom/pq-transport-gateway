//! A root that signs suite orders, FOR THE BENCH ONLY.
//!
//! A STAND-IN for the module that holds the root key (`src/suite_order.rs`).
//! It keeps the LMS private key, and the count of one-time keys used, in a
//! plain file. That is what a root key must never be: whoever reads the file
//! signs orders, and a copy of the file put back signs twice with one
//! one-time key, after which anyone can forge. Nothing here is for a
//! gateway that carries real traffic. It exists so that the bench can be
//! given an order and its two boards watched obeying it.
//!
//! ```text
//! cargo run --example bench_order_signer -- new-root <folder>
//! cargo run --example bench_order_signer -- sign <folder> \
//!     --serial 1 --adopt hash-5f --retire std-5,std-3 \
//!     --adopt-in 0 --refuse-in 600 [--for <install identifier>] --out <order file>
//! ```
//!
//! `new-root` writes `root.key` (the stand-in's private key and count) and
//! `root.hss.pub` (what `security.suite_order_root` names). `sign` writes an
//! order file (what `security.suite_order` names); `--adopt-in` and
//! `--refuse-in` are seconds from now. One LMS tree of height 10: 1,024
//! orders, then a new root.

use lms_signature::lms::{LmsSha256M32H10, SigningKey};
use lms_signature::ots::LmsOtsSha256N32W4;
use pq_qkd_proxy::provider;
use pq_qkd_proxy::suite::Suite;
use pq_qkd_proxy::suite_order::{self, SignedOrder, SuiteOrder};
use signature::RandomizedSignerMut;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

type Mode = LmsSha256M32H10<LmsOtsSha256N32W4>;
const LMS_TYPE: u32 = 6; // LMS_SHA256_M32_H10
const OTS_TYPE: u32 = 3; // LMOTS_SHA256_N32_W4
const ORDERS: u32 = 1 << 10;

/// The gateway's own random source, for the signer's randomizer.
struct ProviderRng;

impl rand_core::TryRng for ProviderRng {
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
        provider::current()
            .fill_random(dst)
            .expect("the provider gives random bytes");
        Ok(())
    }
}
impl rand_core::TryCryptoRng for ProviderRng {}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.first().map(String::as_str) {
        Some("new-root") if args.len() == 2 => new_root(Path::new(&args[1])),
        Some("sign") if args.len() >= 2 => sign(Path::new(&args[1]), &args[2..]),
        _ => Err(
            "usage: bench_order_signer new-root <folder>\n       bench_order_signer sign \
             <folder> --serial N --adopt SUITE [--retire SUITE,SUITE] --adopt-in SECONDS \
             --refuse-in SECONDS [--for INSTALL_ID] --out FILE"
                .to_string(),
        ),
    };
    if let Err(why) = result {
        eprintln!("bench_order_signer (a STAND-IN, for the bench only): {why}");
        std::process::exit(1);
    }
}

fn key_file(folder: &Path) -> PathBuf {
    folder.join("root.key")
}

fn public_bytes(key: &SigningKey<Mode>) -> Vec<u8> {
    let vk = key.public();
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&1u32.to_be_bytes()); // HSS: one level
    bytes.extend_from_slice(&LMS_TYPE.to_be_bytes());
    bytes.extend_from_slice(&OTS_TYPE.to_be_bytes());
    bytes.extend_from_slice(vk.id().as_ref());
    bytes.extend_from_slice(vk.k());
    bytes
}

/// The private key with its count, as the stand-in keeps it: the LMS type,
/// the LM-OTS type, the count, the tree identifier and the seed.
fn stored(q: u32, id: &[u8; 16], seed: &[u8; 32]) -> Vec<u8> {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&LMS_TYPE.to_be_bytes());
    bytes.extend_from_slice(&OTS_TYPE.to_be_bytes());
    bytes.extend_from_slice(&q.to_be_bytes());
    bytes.extend_from_slice(id);
    bytes.extend_from_slice(seed);
    bytes
}

fn new_root(folder: &Path) -> Result<(), String> {
    std::fs::create_dir_all(folder).map_err(|e| format!("making {}: {e}", folder.display()))?;
    let file = key_file(folder);
    if file.exists() {
        return Err(format!(
            "{} is there already: a root is not made twice in one folder",
            file.display()
        ));
    }
    let mut id = [0u8; 16];
    let mut seed = [0u8; 32];
    let provider = provider::current();
    provider.fill_random(&mut id).map_err(|e| e.to_string())?;
    provider.fill_random(&mut seed).map_err(|e| e.to_string())?;
    let key = SigningKey::<Mode>::new_from_seed(id, seed).map_err(|e| e.to_string())?;
    std::fs::write(&file, suite_order::to_hex(&stored(0, &id, &seed)))
        .map_err(|e| format!("writing {}: {e}", file.display()))?;
    let public = folder.join("root.hss.pub");
    std::fs::write(
        &public,
        format!(
            "# The public key of a STAND-IN root, for the bench only (bench_order_signer).\n{}\n",
            suite_order::to_hex(&public_bytes(&key))
        ),
    )
    .map_err(|e| format!("writing {}: {e}", public.display()))?;
    println!(
        "A stand-in root, for the bench only.\n  private key and count: {}\n  public key, for \
         security.suite_order_root: {}\n  orders it can sign: {ORDERS}",
        file.display(),
        public.display()
    );
    Ok(())
}

fn sign(folder: &Path, args: &[String]) -> Result<(), String> {
    let mut serial = None;
    let mut adopt = None;
    let mut retire = Vec::new();
    let mut adopt_in = None;
    let mut refuse_in = None;
    let mut scope = suite_order::EVERY_GATEWAY;
    let mut out = None;
    let mut it = args.iter();
    while let Some(name) = it.next() {
        let value = it
            .next()
            .ok_or_else(|| format!("{name} is not followed by a value"))?;
        let number = |v: &str| {
            v.parse::<u64>()
                .map_err(|_| format!("{name} {v}: not a number"))
        };
        match name.as_str() {
            "--serial" => serial = Some(number(value)?),
            "--adopt" => adopt = Some(Suite::from_name(value).map_err(|e| e.to_string())?),
            "--retire" => {
                for one in value.split(',').filter(|s| !s.is_empty()) {
                    retire.push(Suite::from_name(one).map_err(|e| e.to_string())?);
                }
            }
            "--adopt-in" => adopt_in = Some(number(value)?),
            "--refuse-in" => refuse_in = Some(number(value)?),
            "--for" => {
                let bytes = suite_order::from_hex(value)?;
                scope = bytes
                    .try_into()
                    .map_err(|_| "--for: an install identifier has 32 bytes".to_string())?;
            }
            "--out" => out = Some(PathBuf::from(value)),
            other => return Err(format!("{other}: not an option of sign")),
        }
    }
    let missing = |what: &str| format!("{what} is not given");
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_secs();
    let order = SuiteOrder {
        scope,
        serial: serial.ok_or_else(|| missing("--serial"))?,
        issued: now,
        adopt: adopt.ok_or_else(|| missing("--adopt"))?,
        adopt_from: now + adopt_in.ok_or_else(|| missing("--adopt-in"))?,
        retire,
        refuse_after: now + refuse_in.ok_or_else(|| missing("--refuse-in"))?,
    };
    order.check()?;
    let out = out.ok_or_else(|| missing("--out"))?;

    // The key as it was stored, with its count.
    let file = key_file(folder);
    let text =
        std::fs::read_to_string(&file).map_err(|e| format!("reading {}: {e}", file.display()))?;
    let bytes = suite_order::from_hex(text.trim())?;
    if bytes.len() != 60 {
        return Err(format!(
            "{} is not a key this stand-in wrote",
            file.display()
        ));
    }
    let q = u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    if q >= ORDERS {
        return Err(format!(
            "this root has signed its {ORDERS} orders: make a new root, and give its public \
             key to the gateways"
        ));
    }
    let mut id = [0u8; 16];
    id.copy_from_slice(&bytes[12..28]);
    let mut seed = [0u8; 32];
    seed.copy_from_slice(&bytes[28..60]);
    let mut key = SigningKey::<Mode>::try_from(bytes.as_slice())
        .map_err(|e| format!("{}: {e:?}", file.display()))?;

    // The count goes up on disk BEFORE the signature exists: if this stops
    // between the two, a one-time key is lost, never used twice.
    std::fs::write(&file, suite_order::to_hex(&stored(q + 1, &id, &seed)))
        .map_err(|e| format!("writing {}: {e}", file.display()))?;
    let message = order.encode();
    let lms = Vec::from(
        key.try_sign_with_rng(&mut ProviderRng, &message)
            .map_err(|e| e.to_string())?,
    );
    let signed = SignedOrder {
        order: message,
        signature: [&0u32.to_be_bytes()[..], &lms].concat(),
    };
    // What a gateway will do with it, checked here first.
    let root = suite_order::RootKey::from_bytes(public_bytes(&key));
    suite_order::judge(&root, &signed, &order.scope, None).map_err(|e| e.to_string())?;
    std::fs::write(&out, signed.to_text())
        .map_err(|e| format!("writing {}: {e}", out.display()))?;
    println!(
        "Signed by the STAND-IN root (one-time key {q} of {ORDERS}), for the bench only:\n  \
         {}\n  written to {}",
        order.sentence(),
        out.display()
    );
    Ok(())
}
