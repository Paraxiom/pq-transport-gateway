//! The status log: an append-only, witnessed list of identities and
//! revocations. Phase 4 of the work plan, "Identity and revocation".
//!
//! **This folder holds eight parts: the tree** ([`merkle`]), **the signed
//! heads** ([`head`]), **the witness's own rules and memory** ([`witness`]),
//! **the log's configuration** ([`config`]), the one file its nodes share,
//! **the writer's two files** ([`store`]), the entries and the chain of
//! heads, **the writer** ([`writer`]), without a network, **what an
//! entry says** ([`entry`]): a record listed, or taken back by the
//! organization that signed it, **and the check** ([`check`]) a gateway or
//! a relay makes against a log, without a network. All but the last two come
//! from the demo of 9 November 2026
//! (branch `feat/status-log-2026-11-09`, built on the 3.0.0 line), brought
//! onto this line file by file and held to this line's rules: every hash
//! through the cryptographic provider, every signature through
//! `src/signing.rs`, every signing key in the key store with a role of its
//! own.
//!
//! Not here yet: the socket in front of the writer, the witness and the
//! checker that ask it over the network, and the place in a relay's or a
//! gateway's handshake where the check is made. Nothing in the gateway or
//! the relay uses this module.

/// A SHA3-256 output.
pub type Hash = [u8; 32];

pub mod check;
pub mod config;
pub mod entry;
pub mod head;
pub mod merkle;
pub mod store;
pub mod witness;
pub mod writer;

use anyhow::{anyhow, Context, Result};
use std::io::Write;
use std::path::{Path, PathBuf};

/// `<path>.tmp`, next to the file it will replace.
fn tmp_path(path: &Path) -> Result<PathBuf> {
    let name = path
        .file_name()
        .ok_or_else(|| anyhow!("{} has no file name", path.display()))?;
    let mut tmp = name.to_os_string();
    tmp.push(".tmp");
    Ok(path.with_file_name(tmp))
}

/// Write `bytes` to `path` in one step, as seen by a reader and by a crash:
/// a temporary file next to it, made with mode 0600 on Unix before any byte
/// is written, synced, renamed into place, then the folder synced (best
/// effort). After a crash the path holds the old bytes or the new ones.
pub(crate) fn write_atomic(path: &Path, bytes: &[u8]) -> Result<()> {
    let tmp = tmp_path(path)?;
    let _ = std::fs::remove_file(&tmp);
    let mut opts = std::fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut f = opts
        .open(&tmp)
        .with_context(|| format!("could not create {}", tmp.display()))?;
    f.write_all(bytes)
        .and_then(|()| f.sync_all())
        .with_context(|| format!("could not write {}", tmp.display()))?;
    drop(f);
    std::fs::rename(&tmp, path)
        .with_context(|| format!("could not rename {} into place", tmp.display()))?;
    sync_parent(path);
    Ok(())
}

/// Sync the folder that holds `path`, so a rename, or a file just made,
/// survives a crash. Best effort: not every platform lets a folder be
/// opened.
pub(crate) fn sync_parent(path: &Path) {
    let dir = match path.parent() {
        Some(d) if !d.as_os_str().is_empty() => d,
        _ => Path::new("."),
    };
    if let Ok(d) = std::fs::File::open(dir) {
        let _ = d.sync_all();
    }
}

/// Lowercase hex.
pub(crate) fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push(DIGITS[(b >> 4) as usize] as char);
        out.push(DIGITS[(b & 0x0f) as usize] as char);
    }
    out
}

/// Exactly 64 lowercase hex digits into 32 bytes. Capitals are refused: a
/// 32-byte value is written one way.
pub(crate) fn unhex32(s: &str) -> Option<[u8; 32]> {
    let s = s.as_bytes();
    if s.len() != 64 {
        return None;
    }
    let digit = |c: u8| -> Option<u8> {
        match c {
            b'0'..=b'9' => Some(c - b'0'),
            b'a'..=b'f' => Some(c - b'a' + 10),
            _ => None,
        }
    };
    let mut out = [0u8; 32];
    for (i, pair) in s.as_chunks::<2>().0.iter().enumerate() {
        out[i] = digit(pair[0])? * 16 + digit(pair[1])?;
    }
    Some(out)
}

/// Exactly `2 * len` lowercase hex digits into `len` bytes. Capitals are
/// refused, as for [`unhex32`].
pub(crate) fn unhex(s: &str, len: usize) -> Option<Vec<u8>> {
    let s = s.as_bytes();
    if s.len() != 2 * len {
        return None;
    }
    let digit = |c: u8| -> Option<u8> {
        match c {
            b'0'..=b'9' => Some(c - b'0'),
            b'a'..=b'f' => Some(c - b'a' + 10),
            _ => None,
        }
    };
    s.as_chunks::<2>()
        .0
        .iter()
        .map(|pair| Some(digit(pair[0])? * 16 + digit(pair[1])?))
        .collect()
}

/// Serde helper: a 32-byte value as 64 lowercase hex digits.
pub(crate) mod serde_hex32 {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(v: &[u8; 32], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&super::hex(v))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<[u8; 32], D::Error> {
        let s = String::deserialize(d)?;
        super::unhex32(&s)
            .ok_or_else(|| serde::de::Error::custom("expected 64 lowercase hex digits"))
    }
}

/// Serde helper: bytes as standard base64 with padding.
pub(crate) mod serde_b64 {
    use base64::engine::general_purpose::STANDARD;
    use base64::Engine as _;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(v: &[u8], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&STANDARD.encode(v))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u8>, D::Error> {
        let s = String::deserialize(d)?;
        STANDARD
            .decode(s.as_bytes())
            .map_err(|e| serde::de::Error::custom(format!("invalid base64: {e}")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hex_round_trips_and_refuses_bad_input() {
        let v: [u8; 32] = std::array::from_fn(|i| (i * 7 + 3) as u8);
        assert_eq!(unhex32(&hex(&v)), Some(v));
        assert_eq!(hex(&[0x00, 0x0f, 0xa0, 0xff]), "000fa0ff");
        // Written one way: capitals are not that way.
        assert_eq!(unhex32(&hex(&v).to_uppercase()), None);
        assert_eq!(unhex32(""), None);
        assert_eq!(unhex32(&"0".repeat(63)), None);
        assert_eq!(unhex32(&"0".repeat(65)), None);
        assert_eq!(unhex32(&format!("{}zz", "0".repeat(62))), None);
        assert_eq!(unhex32(&format!("{}+1", "0".repeat(62))), None);
        // Multi-byte UTF-8 of the right byte length must not panic.
        assert_eq!(unhex32(&"é".repeat(32)), None);
        // The same rules at any length.
        let long: Vec<u8> = (0..64u8).map(|i| i.wrapping_mul(5) ^ 0xa5).collect();
        assert_eq!(unhex(&hex(&long), 64), Some(long.clone()));
        assert_eq!(unhex(&hex(&long), 63), None);
        assert_eq!(unhex(&hex(&long).to_uppercase(), 64), None);
        assert_eq!(unhex(&hex(&long)[1..], 64), None);
        assert_eq!(unhex("", 0), Some(Vec::new()));
        assert_eq!(unhex(&"é".repeat(64), 64), None);
    }

    #[test]
    fn a_file_is_replaced_in_one_step_and_nothing_is_left_beside_it() {
        let dir = std::env::temp_dir().join(format!(
            "pqtg-statuslog-write-test-{}",
            uuid::Uuid::new_v4()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.json");
        write_atomic(&path, b"one").unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"one");
        // A temporary file left by a run that was cut short does not stop
        // the next write, and is not what ends up in place.
        std::fs::write(dir.join("state.json.tmp"), b"cut short").unwrap();
        write_atomic(&path, b"two").unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"two");
        let names: Vec<String> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        assert_eq!(names, ["state.json"]);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&path).unwrap().permissions().mode();
            assert_eq!(mode & 0o777, 0o600);
        }
        // A write that cannot be made leaves the file as it was.
        let nowhere = dir.join("missing").join("state.json");
        assert!(write_atomic(&nowhere, b"three").is_err());
        assert!(write_atomic(Path::new("/"), b"three").is_err());
        assert_eq!(std::fs::read(&path).unwrap(), b"two");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// No test can see a sync: a test machine does not lose power. So this
    /// one reads the code of [`write_atomic`]: the bytes are synced before
    /// the rename, and the folder after it.
    #[test]
    fn the_write_syncs_the_file_before_the_rename_and_the_folder_after() {
        let source = include_str!("mod.rs");
        let start = source
            .find("pub(crate) fn write_atomic(")
            .expect("write_atomic");
        let body = &source[start..];
        let body = &body[..body.find("\n}\n").expect("its end")];
        let at = |what: &str| {
            let places: Vec<usize> = body.match_indices(what).map(|(i, _)| i).collect();
            assert_eq!(places.len(), 1, "{what} is there {} times", places.len());
            places[0]
        };
        let write = at("f.write_all(bytes)");
        let sync = at("f.sync_all()");
        let rename = at("std::fs::rename(&tmp, path)");
        let folder = at("sync_parent(path)");
        assert!(write < sync && sync < rename && rename < folder);
        // The sync's result is not dropped: it is part of what `?` checks.
        assert!(body.contains(".and_then(|()| f.sync_all())"));
    }
}
