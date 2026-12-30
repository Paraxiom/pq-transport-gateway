//! Pad file: a bench stand-in for a physical link.
//!
//! The relay ratchet (`relay-5`) can absorb, at each epoch boundary, a
//! 32-byte key that both ends of a physical link hold
//! ([`PhysicalKeySource`]). A pad lets two relays run that path before any
//! link is wired in: a file of random keys, written once by
//! `pq-qkd-proxy --generate-pad` and copied to both ends. **A pad is not a
//! physical link.** Its keys come from the operating system's random source
//! on the machine that wrote it, and they are only as secret as the file and
//! every copy of it: whoever reads a copy before a key is used knows that
//! key. `docs/PHYSICAL-PAD.md` has the format, the crash argument, the limits
//! and the bench procedure.
//!
//! # Format, version 1
//!
//! ```text
//! offset      length  field
//! 0           8       magic, the eight characters "PQTG-PAD"
//! 8           4       format version, big-endian, 1
//! 12          16      pad id, random, never all zero
//! 28          4       n, keys per side, big-endian, at least 1
//! 32          32 n    side a's keys, key i at 32 + 32 i
//! 32 + 32 n   32 n    side b's keys, key i at 32 + 32 n + 32 i
//! ```
//!
//! The file is exactly `32 + 64 n` bytes, so every key slot is 32-byte
//! aligned. A slot of 32 zero bytes is a used key; the generator never writes
//! one.
//!
//! # Key ids
//!
//! ```text
//! bytes 0..11   the first 11 bytes of the pad id
//! byte  11      the side whose stream holds the key: 0x61 ('a') or 0x62 ('b')
//! bytes 12..16  the key's index in that stream, big-endian, from 0
//! ```
//!
//! Each end of the link is one side and sends from that side's stream. An end
//! refuses an id from another pad (two random pad ids share their first 11
//! bytes with probability 2^-88), an id naming its own stream (so no key ever
//! serves both directions), an index past `n`, and a used key.
//!
//! # Single use, across restarts and crashes
//!
//! Every key taken from the file, by a draw from this side's stream or by
//! `take_key`, is taken under the pad's disk lock in this order: read the
//! slot; if it is all zero the key was used, so skip it (a draw) or refuse it
//! (`take_key`); overwrite the slot with zeros; `fsync`; and only when the
//! write and the `fsync` both succeeded, let the key read first go on. A key
//! therefore leaves the file only once its slot is zero on stable storage,
//! and every later read of that slot, in this process or after a restart or
//! a crash, sees zeros and hands nothing out. A crash before the `fsync`
//! completes means the key never left the file, so nothing used it; a crash
//! after it loses the key unused, and never reuses it. The sending cursor
//! only moves forward; on open it resumes at the first non-zero slot of this
//! side, though correctness does not depend on where it starts. An exclusive
//! lock on the file keeps out a second relay process using the same copy,
//! which could otherwise read a slot before this one erased it. The lock is
//! advisory (`flock`): it binds only programs that take it too, so other
//! programs can still read or write the file. After a read, write or sync
//! error the pad hands out nothing until the relay restarts. Two
//! assumptions: `fsync` returns only once the data is on stable storage, and
//! an aligned 32-byte write lands whole or not at all. The tests check the
//! order of the steps with a stand-in for the file; what a disk does across a
//! power cut is argued here, not tested.
//!
//! # Keys drawn ahead
//!
//! With `ready_keys` above 0 ([`PhysicalPad::with_ready_keys`]) the pad keeps
//! a pool of up to that many keys of its own stream, so that a `next_key` that
//! finds a key in the pool, at a COMMIT on the relay's record path, does no
//! disk work. The first `next_key` draws its key from the file itself (a read,
//! a write and an `fsync`) and starts a thread that fills the pool, one key at
//! a time, each erased on disk and flushed before it enters the pool and held
//! in memory (`Zeroizing`) until it is handed out. `next_key` takes from the
//! pool without waiting on that thread; with the pool empty it draws from the
//! file, as a pad without a pool does. `take_key` always reads, erases and
//! flushes its slot before it returns. Neither waits on the thread for longer
//! than one of its disk operations: the pool lock is never held during disk
//! work, the disk lock is held for one slot at a time, and the thread starts
//! no draw while a caller waits for the disk. So while callers keep the disk
//! busy (a burst of sessions opening at once, each taking the peer's key), the
//! thread refills nothing, and once the pool is empty every draw goes to the
//! file. The thread ends once the pad has failed or its side is used up, and
//! is stopped and joined when the pad is dropped. Keys still in the pool when
//! the pad is dropped are lost: erased on disk, never handed out, so never
//! reused. The peer keeps its copies of them, unused.
//!
//! The pool is a ring of slots allocated once, at its full size: a key is
//! copied into a slot when it enters and copied out when it leaves, and the
//! slot is wiped then, so the pool keeps no copy of a key it handed out. When
//! the pad fails or is dropped, every slot is wiped.
//!
//! Erasing on use also gives the pad forward secrecy at the level of the
//! file: once both ends have used a key, neither copy holds it. What the
//! storage keeps underneath (flash wear levelling, copy-on-write file
//! systems, snapshots, backups) is outside that; see the document.

use crate::relay::{PhysicalKey, PhysicalKeySource, PHYSICAL_KEY_ID_LEN};
use anyhow::{anyhow, bail, Context, Result};
use std::fs::{File, OpenOptions, TryLockError};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;
use tracing::{error, warn};
use zeroize::{Zeroize, Zeroizing};

/// The first eight bytes of every pad file.
pub const PAD_MAGIC: [u8; 8] = *b"PQTG-PAD";

/// The format version this module reads and writes.
pub const PAD_VERSION: u32 = 1;

/// Length of the pad id in the header.
pub const PAD_ID_LEN: usize = 16;

/// Length of the header; the keys start right after it.
pub const PAD_HEADER_LEN: usize = 32;

/// Length of one key, and of its slot in the file.
pub const PAD_KEY_LEN: usize = 32;

/// How many bytes of the pad id a key id carries.
const ID_PAD_BYTES: usize = 11;

/// Keys read or written at a time when a pad is scanned or generated.
const CHUNK_KEYS: usize = 2048;

/// How many of this side's keys a pad draws ahead of need when the
/// configuration does not say (`[relay.physical] ready_keys`).
pub const DEFAULT_READY_KEYS: usize = 4;

/// Most keys a pad may hold drawn ahead. Each is erased on disk and held in
/// memory until it is used, and lost if the relay stops first, so the pool
/// stays small.
pub const MAX_READY_KEYS: usize = 64;

/// Name of the thread that keeps a pad's pool filled.
const REFILL_THREAD: &str = "pqtg-pad-refill";

/// Length of a pad of `keys_per_side` keys per side.
pub fn pad_file_len(keys_per_side: u32) -> u64 {
    PAD_HEADER_LEN as u64 + 2 * u64::from(keys_per_side) * PAD_KEY_LEN as u64
}

/// Offset of key `index` of `side`'s stream, in a pad of `keys_per_side`
/// keys per side.
fn slot_offset(keys_per_side: u32, side: PadSide, index: u64) -> u64 {
    PAD_HEADER_LEN as u64 + (side.stream() * u64::from(keys_per_side) + index) * PAD_KEY_LEN as u64
}

/// Whether every byte is zero. Reads every byte, so the time it takes says
/// nothing about where a key's first non-zero byte is.
fn is_zero(bytes: &[u8]) -> bool {
    bytes.iter().fold(0u8, |acc, &b| acc | b) == 0
}

/// Lowercase hexadecimal, for pad ids and key ids in logs and output.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// One end of a pad's link, and the stream of keys that end sends from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PadSide {
    A,
    B,
}

impl PadSide {
    /// `"a"` or `"b"`, as `[relay.physical] side` spells it.
    pub fn parse(s: &str) -> Result<Self> {
        match s {
            "a" => Ok(Self::A),
            "b" => Ok(Self::B),
            other => bail!("a pad side is \"a\" or \"b\", got {other:?}"),
        }
    }

    /// The other end of the link.
    pub fn peer(self) -> Self {
        match self {
            Self::A => Self::B,
            Self::B => Self::A,
        }
    }

    /// The byte that names this side in a key id.
    fn id_byte(self) -> u8 {
        match self {
            Self::A => b'a',
            Self::B => b'b',
        }
    }

    fn from_id_byte(b: u8) -> Option<Self> {
        match b {
            b'a' => Some(Self::A),
            b'b' => Some(Self::B),
            _ => None,
        }
    }

    /// Where this side's stream sits in the file: side a's first.
    fn stream(self) -> u64 {
        match self {
            Self::A => 0,
            Self::B => 1,
        }
    }
}

impl std::fmt::Display for PadSide {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::A => "a",
            Self::B => "b",
        })
    }
}

/// This end's copy of a pad: a [`PhysicalKeySource`] that sends from this
/// side's stream, takes the peer side's keys by id, and erases each key from
/// the file before it hands the key out, or, for its own keys, before it puts
/// the key in its pool (see "Keys drawn ahead" in the module docs). One per
/// copy and per process; share it, in an `Arc`, between every session with
/// the peer.
pub struct PhysicalPad {
    shared: Arc<Shared>,
    /// The thread that keeps the pool filled: started by the first
    /// `next_key` of a pad with a pool, stopped and joined when the pad is
    /// dropped.
    refill: Mutex<Option<JoinHandle<()>>>,
}

/// What the pad's callers and its refill thread share.
struct Shared {
    path: PathBuf,
    pad_id: [u8; PAD_ID_LEN],
    keys_per_side: u32,
    side: PadSide,
    /// The disk lock. The file, open for reading and writing, and locked
    /// (advisory) against other relay processes for as long as it stays
    /// open. Held for one slot's read, erasure and `fsync` at a time, never
    /// longer.
    disk: Mutex<Box<dyn SlotFile>>,
    /// The pool lock, never held during disk work. A holder of the disk lock
    /// takes it for a moment; nothing takes the disk lock while holding it.
    pool: Mutex<Pool>,
    /// Wakes the refill thread: a key left the pool, a caller let go of the
    /// disk, or the pad is closing.
    wake: Condvar,
}

/// What the pool lock guards.
struct Pool {
    /// Keys of this side's stream, oldest first, each erased on disk and
    /// flushed before it was put here. Its capacity is `ready_keys`; 0 for no
    /// pool and no refill thread.
    ready: Ready,
    /// Index of the next slot of this side's stream to draw from the file.
    /// Only moves forward. A drawer, holding the disk lock, reads it here,
    /// works on that slot with the disk lock alone, and moves it here.
    cursor: u64,
    /// Callers waiting for the disk, or using it, for a key of their own
    /// (`take_key`, or `next_key` with the pool empty). The refill thread
    /// starts no draw while any are, so none of them waits for more than the
    /// one draw it may already have under way.
    foreground: usize,
    /// Set by a read, write or sync error: no key is handed out after one,
    /// and the pool is emptied.
    failed: bool,
    /// Set when the pad is dropped: the refill thread stops.
    closing: bool,
    warned_low: bool,
    warned_exhausted: bool,
}

/// The keys a pad holds drawn ahead: a ring of slots, allocated once at its
/// full size, oldest key first. A key is copied into a slot when it enters
/// and copied out when it leaves, and the slot is wiped then; the ring never
/// moves or reallocates a key, so it leaves no copy of one behind in memory
/// it no longer uses. Every slot is wiped by [`Self::clear`] and on drop.
struct Ready {
    slots: Box<[ReadySlot]>,
    /// Where the oldest key sits.
    head: usize,
    /// How many keys the ring holds.
    len: usize,
}

/// One slot of [`Ready`]: all zero when it holds no key.
struct ReadySlot {
    id: [u8; PHYSICAL_KEY_ID_LEN],
    key: Zeroizing<[u8; PAD_KEY_LEN]>,
}

impl Ready {
    /// An empty ring of `capacity` slots.
    fn new(capacity: usize) -> Self {
        Self {
            slots: (0..capacity)
                .map(|_| ReadySlot {
                    id: [0u8; PHYSICAL_KEY_ID_LEN],
                    key: Zeroizing::new([0u8; PAD_KEY_LEN]),
                })
                .collect(),
            head: 0,
            len: 0,
        }
    }

    fn capacity(&self) -> usize {
        self.slots.len()
    }

    fn len(&self) -> usize {
        self.len
    }

    /// Copy `key` into the next free slot. When the ring is full, which the
    /// refill thread never lets happen, `key` is dropped (and wiped) instead:
    /// erased on disk and never handed out, it is lost, never reused.
    fn push(&mut self, key: PhysicalKey) {
        if self.len == self.slots.len() {
            return;
        }
        let at = (self.head + self.len) % self.slots.len();
        let slot = &mut self.slots[at];
        slot.id = key.id;
        slot.key.copy_from_slice(&key.key[..]);
        self.len += 1;
    }

    /// The oldest key, copied out; the slot it sat in is wiped.
    fn pop(&mut self) -> Option<PhysicalKey> {
        if self.len == 0 {
            return None;
        }
        let slot = &mut self.slots[self.head];
        let key = PhysicalKey {
            id: slot.id,
            key: Zeroizing::new(*slot.key),
        };
        slot.key.zeroize();
        slot.id = [0u8; PHYSICAL_KEY_ID_LEN];
        self.head = (self.head + 1) % self.slots.len();
        self.len -= 1;
        Some(key)
    }

    /// Wipe every slot: the ring holds no key afterwards.
    fn clear(&mut self) {
        for slot in self.slots.iter_mut() {
            slot.key.zeroize();
            slot.id = [0u8; PHYSICAL_KEY_ID_LEN];
        }
        self.head = 0;
        self.len = 0;
    }
}

/// One draw from the file, to be committed under the pool lock.
struct Drawn {
    /// Where the cursor goes: past the key drawn, or past the slots found
    /// used.
    next: u64,
    key: Option<PhysicalKey>,
    error: Option<io::Error>,
}

// No key material in here, so Debug can show everything it holds.
impl std::fmt::Debug for PhysicalPad {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PhysicalPad")
            .field("path", &self.shared.path)
            .field("pad_id", &hex(&self.shared.pad_id))
            .field("keys_per_side", &self.shared.keys_per_side)
            .field("side", &self.shared.side)
            .field("ready_keys", &self.ready_keys())
            .finish_non_exhaustive()
    }
}

impl Shared {
    fn lock_disk(&self) -> MutexGuard<'_, Box<dyn SlotFile>> {
        self.disk.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn lock_pool(&self) -> MutexGuard<'_, Pool> {
        self.pool.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The id of key `index` of `side`'s stream (layout in the module docs).
    fn key_id(&self, side: PadSide, index: u64) -> [u8; PHYSICAL_KEY_ID_LEN] {
        let index = u32::try_from(index).expect("a key index fits in 32 bits");
        let mut id = [0u8; PHYSICAL_KEY_ID_LEN];
        id[..ID_PAD_BYTES].copy_from_slice(&self.pad_id[..ID_PAD_BYTES]);
        id[ID_PAD_BYTES] = side.id_byte();
        id[ID_PAD_BYTES + 1..].copy_from_slice(&index.to_be_bytes());
        id
    }

    /// The index, in the peer's stream, of the key `id` names, or why `id`
    /// names no key this end may take.
    fn peer_index(&self, id: &[u8; PHYSICAL_KEY_ID_LEN]) -> std::result::Result<u64, String> {
        if id[..ID_PAD_BYTES] != self.pad_id[..ID_PAD_BYTES] {
            return Err(format!(
                "it belongs to another pad (pad id starting {}, this pad's starts {})",
                hex(&id[..ID_PAD_BYTES]),
                hex(&self.pad_id[..ID_PAD_BYTES])
            ));
        }
        match PadSide::from_id_byte(id[ID_PAD_BYTES]) {
            Some(side) if side == self.side.peer() => {}
            Some(side) => {
                return Err(format!(
                    "it names side {side}, this end's own sending stream; is the other end also \
                     configured as side {side}?"
                ))
            }
            None => {
                return Err(format!(
                    "its side byte {:#04x} names no side",
                    id[ID_PAD_BYTES]
                ))
            }
        }
        let index = u32::from_be_bytes(
            id[ID_PAD_BYTES + 1..]
                .try_into()
                .expect("four bytes after the side byte"),
        );
        if index >= self.keys_per_side {
            return Err(format!(
                "its index {index} is past the end of the pad ({} keys per side)",
                self.keys_per_side
            ));
        }
        Ok(u64::from(index))
    }

    /// Stop handing out keys after a read, write or sync error. The state of
    /// the slot on disk is then unknown, and a key whose erasure is in doubt
    /// must not be used. The keys in the pool were erased and flushed before
    /// they entered it, but the pad hands out nothing more at all: they are
    /// wiped and lost. Logged once: nothing touches the file afterwards.
    fn fail(&self, pool: &mut Pool, e: io::Error) {
        pool.failed = true;
        pool.ready.clear();
        // The refill thread ends once it sees `failed`.
        self.wake.notify_all();
        error!(
            "physical pad {}: read, write or sync failed: {e}; it hands out no more keys until \
             the relay restarts",
            self.path.display()
        );
    }

    /// Warn once when fewer than one key in ten is left on this side, and
    /// once when none is. A key in the pool is still left: it has not been
    /// handed out.
    fn note_remaining(&self, pool: &mut Pool) {
        let n = u64::from(self.keys_per_side);
        let left = n - pool.cursor + pool.ready.len() as u64;
        if left == 0 {
            if !pool.warned_exhausted {
                pool.warned_exhausted = true;
                warn!(
                    "physical pad {} (pad id {}): side {} has no keys left; a session that needs \
                     one now fails under the Required policy and goes without one under \
                     Preferred; generate a new pad",
                    self.path.display(),
                    hex(&self.pad_id),
                    self.side
                );
            }
        } else if left * 10 < n && !pool.warned_low {
            pool.warned_low = true;
            warn!(
                "physical pad {} (pad id {}): side {} has {left} of {n} keys left, fewer than \
                 10%; generate a new pad before it runs out",
                self.path.display(),
                hex(&self.pad_id),
                self.side
            );
        }
    }

    /// Run `f` with the disk lock, as a caller that needs a key now. The
    /// refill thread starts no draw while such a caller waits, so `f` waits
    /// for at most the one draw it may already have under way.
    fn with_disk_now<T>(&self, f: impl FnOnce(&mut dyn SlotFile) -> T) -> T {
        /// Counts the caller out again however `f` ends, and wakes the
        /// refill thread.
        struct Waiting<'a>(&'a Shared);
        impl Drop for Waiting<'_> {
            fn drop(&mut self) {
                self.0.lock_pool().foreground -= 1;
                self.0.wake.notify_all();
            }
        }
        self.lock_pool().foreground += 1;
        let _waiting = Waiting(self);
        let mut disk = self.lock_disk();
        f(&mut **disk)
    }

    /// Draw this side's next unused key from the file. Called with the disk
    /// lock held (`file`) and the pool lock not held: the slot's read,
    /// erasure and `fsync` run under the disk lock alone. Skips slots already
    /// zero. The caller commits the result under the pool lock
    /// ([`Self::commit`]).
    fn draw(&self, file: &mut dyn SlotFile) -> Drawn {
        let n = u64::from(self.keys_per_side);
        let mut index = {
            let pool = self.lock_pool();
            if pool.failed {
                return Drawn {
                    next: pool.cursor,
                    key: None,
                    error: None,
                };
            }
            pool.cursor
        };
        while index < n {
            let offset = slot_offset(self.keys_per_side, self.side, index);
            match take_slot(file, offset) {
                Ok(Some(key)) => {
                    return Drawn {
                        next: index + 1,
                        key: Some(PhysicalKey {
                            id: self.key_id(self.side, index),
                            key,
                        }),
                        error: None,
                    }
                }
                // Already used. The cursor starts at the first non-zero slot
                // and moves past every slot it erases, so it meets one only
                // if something else zeroed the slot; skipping it is safe.
                Ok(None) => index += 1,
                Err(e) => {
                    return Drawn {
                        next: index,
                        key: None,
                        error: Some(e),
                    }
                }
            }
        }
        Drawn {
            next: n,
            key: None,
            error: None,
        }
    }

    /// Commit a draw under the pool lock, with the disk lock still held:
    /// move the cursor, stop the pad after an error, and return the key
    /// drawn, if any.
    fn commit(&self, pool: &mut Pool, drawn: Drawn) -> Option<PhysicalKey> {
        pool.cursor = pool.cursor.max(drawn.next);
        if let Some(e) = drawn.error {
            self.fail(pool, e);
            return None;
        }
        if pool.failed {
            return None;
        }
        drawn.key
    }
}

/// The oldest key in the pool. Its bytes are copied out and wiped where they
/// sat before it leaves, so the pool keeps no copy of a key it handed out.
fn take_ready(pool: &mut Pool) -> Option<PhysicalKey> {
    pool.ready.pop()
}

/// The refill thread: keep the pool filled, one key at a time, until the
/// pad closes, fails or runs out. Waits, without the disk lock, while the
/// pool is full or a caller needs the disk.
fn refill_pool(shared: Arc<Shared>) {
    let n = u64::from(shared.keys_per_side);
    loop {
        {
            let mut pool = shared.lock_pool();
            loop {
                if pool.closing || pool.failed || pool.cursor >= n {
                    return;
                }
                if pool.foreground == 0 && pool.ready.len() < pool.ready.capacity() {
                    break;
                }
                pool = shared
                    .wake
                    .wait(pool)
                    .unwrap_or_else(PoisonError::into_inner);
            }
        }
        let mut disk = shared.lock_disk();
        // Erased on disk and flushed before it goes any further.
        let drawn = shared.draw(&mut **disk);
        let mut pool = shared.lock_pool();
        if let Some(key) = shared.commit(&mut pool, drawn) {
            if !pool.closing {
                pool.ready.push(key);
            }
            // Closing: the key is dropped and wiped here. It is erased on
            // disk and was never handed out, so it is lost, never reused,
            // like every key left in the pool when the pad closes.
        }
        drop(pool);
        drop(disk);
    }
}

impl PhysicalPad {
    /// Open this end's copy of a pad, as side `side`. Refuses a file that is
    /// not exactly a version 1 pad, one that gives its group or others any
    /// permission (on Unix), and one that another process holds locked
    /// (another relay using the same copy). The lock is advisory: it does not
    /// stop other programs from opening the file. The sending cursor starts
    /// at the first non-zero slot of `side`'s stream. No pool: each key is
    /// drawn when it is needed, until [`Self::with_ready_keys`] says
    /// otherwise.
    pub fn open(path: impl AsRef<Path>, side: PadSide) -> Result<Self> {
        let path = path.as_ref();
        let shown = path.display();
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .with_context(|| {
                format!("physical pad {shown}: cannot open it for reading and writing")
            })?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = file
                .metadata()
                .with_context(|| format!("physical pad {shown}"))?
                .permissions()
                .mode()
                & 0o777;
            if mode & 0o077 != 0 {
                bail!(
                    "physical pad {shown} has permissions {mode:#o}; it holds secret keys, so \
                     only its owner may read or write it (chmod 600)"
                );
            }
        }
        match file.try_lock() {
            Ok(()) => {}
            Err(TryLockError::WouldBlock) => bail!(
                "physical pad {shown} is already open in another process (or elsewhere in this \
                 one); each copy of a pad serves one relay process"
            ),
            Err(TryLockError::Error(e)) => {
                return Err(anyhow!(e).context(format!("physical pad {shown}: cannot lock it")))
            }
        }
        let (pad_id, keys_per_side) =
            read_header(&mut file).with_context(|| format!("physical pad {shown}"))?;
        let cursor = first_unused(&mut file, side, keys_per_side)
            .with_context(|| format!("physical pad {shown}: cannot read side {side}'s keys"))?;
        Ok(Self::over(
            Box::new(file),
            path.to_path_buf(),
            pad_id,
            keys_per_side,
            side,
            cursor,
        ))
    }

    /// A pad over `file`, whose header has been checked, with no pool.
    fn over(
        file: Box<dyn SlotFile>,
        path: PathBuf,
        pad_id: [u8; PAD_ID_LEN],
        keys_per_side: u32,
        side: PadSide,
        cursor: u64,
    ) -> Self {
        Self {
            shared: Arc::new(Shared {
                path,
                pad_id,
                keys_per_side,
                side,
                disk: Mutex::new(file),
                pool: Mutex::new(Pool {
                    ready: Ready::new(0),
                    cursor,
                    foreground: 0,
                    failed: false,
                    closing: false,
                    warned_low: false,
                    warned_exhausted: false,
                }),
                wake: Condvar::new(),
            }),
            refill: Mutex::new(None),
        }
    }

    /// Keep up to `ready_keys` of this side's keys drawn ahead, erased on
    /// disk and held in memory, so that a `next_key` that finds one in the
    /// pool does no disk work (module docs, "Keys drawn ahead"); the first
    /// `next_key`, and any while the pool is empty, still draws from the file.
    /// 0 keeps no pool. Nothing is drawn until the first `next_key`, so a pad
    /// that is opened and closed again, as the relay's configuration check
    /// does, erases nothing. Refuses more than [`MAX_READY_KEYS`], and a
    /// change once a key has been drawn.
    pub fn with_ready_keys(self, ready_keys: usize) -> Result<Self> {
        if ready_keys > MAX_READY_KEYS {
            bail!(
                "physical pad {}: {ready_keys} keys drawn ahead is more than the {MAX_READY_KEYS} \
                 allowed; every one is held in memory and lost when the relay stops",
                self.shared.path.display()
            );
        }
        if self
            .refill
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .is_some()
        {
            bail!(
                "physical pad {}: the number of keys drawn ahead is set before the first key is \
                 drawn",
                self.shared.path.display()
            );
        }
        // Every slot up front, so the pool never moves its keys to a larger
        // buffer and leaves copies behind.
        self.shared.lock_pool().ready = Ready::new(ready_keys);
        Ok(self)
    }

    pub fn path(&self) -> &Path {
        &self.shared.path
    }

    pub fn pad_id(&self) -> [u8; PAD_ID_LEN] {
        self.shared.pad_id
    }

    pub fn keys_per_side(&self) -> u32 {
        self.shared.keys_per_side
    }

    /// The side this end sends from.
    pub fn side(&self) -> PadSide {
        self.shared.side
    }

    /// Most keys this pad holds drawn ahead (`ready_keys`); 0 for none.
    pub fn ready_keys(&self) -> usize {
        self.shared.lock_pool().ready.capacity()
    }

    /// Keys drawn ahead and not yet handed out: erased on disk, held in
    /// memory, and lost if the pad is dropped before they are used. Library
    /// API and tests, hence the bin-side allow.
    #[allow(dead_code)]
    pub fn pooled(&self) -> usize {
        self.shared.lock_pool().ready.len()
    }

    /// Keys this end can still send: those in its pool and the slots from
    /// the cursor on. A slot found already zero when the cursor reaches it
    /// is skipped, so this is an upper bound.
    pub fn remaining(&self) -> u64 {
        let pool = self.shared.lock_pool();
        u64::from(self.shared.keys_per_side) - pool.cursor + pool.ready.len() as u64
    }

    /// The id of key `index` of `side`'s stream.
    #[cfg(test)]
    fn key_id(&self, side: PadSide, index: u64) -> [u8; PHYSICAL_KEY_ID_LEN] {
        self.shared.key_id(side, index)
    }

    /// Start the refill thread, once, if the pad keeps a pool. A pad whose
    /// thread cannot be started goes on without a pool.
    fn start_refill(&self) {
        if self.shared.lock_pool().ready.capacity() == 0 {
            return;
        }
        let mut refill = self.refill.lock().unwrap_or_else(PoisonError::into_inner);
        if refill.is_some() {
            return;
        }
        let shared = self.shared.clone();
        match std::thread::Builder::new()
            .name(REFILL_THREAD.to_string())
            .spawn(move || refill_pool(shared))
        {
            Ok(handle) => *refill = Some(handle),
            Err(e) => {
                // No thread put anything in the pool, so this drops no key.
                self.shared.lock_pool().ready = Ready::new(0);
                warn!(
                    "physical pad {}: cannot start the thread that draws keys ahead ({e}); each \
                     key is drawn when it is needed",
                    self.shared.path.display()
                );
            }
        }
    }
}

impl Drop for PhysicalPad {
    /// Stop the refill thread and wait for it. A draw it has under way
    /// finishes first, so this waits for at most one write and `fsync`. The
    /// keys in the pool are wiped: erased on disk and never handed out, they
    /// are lost, and never reused. The file closes, and its lock goes, once
    /// the thread has let go of it.
    fn drop(&mut self) {
        {
            let mut pool = self.shared.lock_pool();
            pool.closing = true;
            pool.ready.clear();
        }
        self.shared.wake.notify_all();
        let handle = self
            .refill
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        if let Some(handle) = handle {
            let _ = handle.join();
        }
    }
}

impl PhysicalKeySource for PhysicalPad {
    /// The next unused key of this side's stream, erased from the file
    /// before it is returned (or before it entered the pool); `None` once the
    /// stream is used up or after a read, write or sync error.
    ///
    /// From the pool, this does no disk work and never waits on the refill
    /// thread's: the pool lock is never held during any. With the pool empty
    /// (always, for a pad without one) it draws from the file, as a pad
    /// without a pool does, waiting for at most the one draw the refill
    /// thread may have under way. The first call starts the refill thread.
    fn next_key(&self) -> Option<PhysicalKey> {
        let shared = &self.shared;
        {
            let mut pool = shared.lock_pool();
            if pool.failed {
                return None;
            }
            if let Some(key) = take_ready(&mut pool) {
                shared.note_remaining(&mut pool);
                drop(pool);
                shared.wake.notify_all();
                return Some(key);
            }
        }
        let key = shared.with_disk_now(|file| {
            // The refill thread may have filled the pool meanwhile.
            {
                let mut pool = shared.lock_pool();
                if pool.failed {
                    return None;
                }
                if let Some(key) = take_ready(&mut pool) {
                    shared.note_remaining(&mut pool);
                    return Some(key);
                }
            }
            let drawn = shared.draw(file);
            let mut pool = shared.lock_pool();
            let key = shared.commit(&mut pool, drawn);
            shared.note_remaining(&mut pool);
            key
        });
        self.start_refill();
        key
    }

    /// The peer's key that `id` names, erased from the file before it is
    /// returned; `None`, logged at WARN with the reason, for an id this end
    /// may not take, and for a key already used. Waits for at most the one
    /// draw the refill thread may have under way.
    fn take_key(&self, id: &[u8; PHYSICAL_KEY_ID_LEN]) -> Option<Zeroizing<[u8; 32]>> {
        let shared = &self.shared;
        let index = match shared.peer_index(id) {
            Ok(index) => index,
            Err(why) => {
                warn!(
                    "physical pad {}: refusing key id {}: {why}",
                    shared.path.display(),
                    hex(id)
                );
                return None;
            }
        };
        shared.with_disk_now(|file| {
            if shared.lock_pool().failed {
                return None;
            }
            let offset = slot_offset(shared.keys_per_side, shared.side.peer(), index);
            match take_slot(file, offset) {
                Ok(Some(key)) => Some(key),
                Ok(None) => {
                    warn!(
                        "physical pad {}: refusing key id {}: that key was already used",
                        shared.path.display(),
                        hex(id)
                    );
                    None
                }
                Err(e) => {
                    shared.fail(&mut shared.lock_pool(), e);
                    None
                }
            }
        })
    }
}

/// What [`take_slot`] needs from the pad file: reads and writes at an offset,
/// and a sync to stable storage. A trait so that a test can stand in for the
/// file and check what was on stable storage when a key was returned, which
/// a real file on a running machine cannot show.
trait SlotFile: Read + Write + Seek + Send {
    /// `fsync`: returns only once everything written is on stable storage.
    fn sync(&mut self) -> io::Result<()>;
}

impl SlotFile for File {
    fn sync(&mut self) -> io::Result<()> {
        self.sync_all()
    }
}

/// Read the slot at `offset`; if it holds a key, erase it on disk and return
/// it, and if it is all zero (used), return `Ok(None)`. The key leaves this
/// function only after its slot is zero on stable storage: the zeros are
/// written, then `fsync` returns, then the key is returned. Single use rests
/// on that order.
fn take_slot(
    file: &mut dyn SlotFile,
    offset: u64,
) -> io::Result<Option<Zeroizing<[u8; PAD_KEY_LEN]>>> {
    let mut key = Zeroizing::new([0u8; PAD_KEY_LEN]);
    file.seek(SeekFrom::Start(offset))?;
    file.read_exact(&mut key[..])?;
    if is_zero(&key[..]) {
        return Ok(None);
    }
    file.seek(SeekFrom::Start(offset))?;
    file.write_all(&[0u8; PAD_KEY_LEN])?;
    file.sync()?;
    Ok(Some(key))
}

/// Check the header and the file's length; return the pad id and n.
fn read_header(file: &mut File) -> Result<([u8; PAD_ID_LEN], u32)> {
    let len = file.metadata()?.len();
    if len < PAD_HEADER_LEN as u64 {
        bail!("is {len} bytes, shorter than a pad header ({PAD_HEADER_LEN} bytes)");
    }
    let mut header = [0u8; PAD_HEADER_LEN];
    file.seek(SeekFrom::Start(0))?;
    file.read_exact(&mut header)?;
    if header[..8] != PAD_MAGIC {
        bail!("is not a pad file (its first bytes are not the pad magic)");
    }
    let version = u32::from_be_bytes(header[8..12].try_into().expect("four bytes"));
    if version != PAD_VERSION {
        bail!("has format version {version}; this build reads version {PAD_VERSION}");
    }
    let mut pad_id = [0u8; PAD_ID_LEN];
    pad_id.copy_from_slice(&header[12..28]);
    if is_zero(&pad_id) {
        bail!("has an all-zero pad id; the header is damaged");
    }
    let keys_per_side = u32::from_be_bytes(header[28..32].try_into().expect("four bytes"));
    if keys_per_side == 0 {
        bail!("holds no keys (its header says 0 keys per side)");
    }
    let expected = pad_file_len(keys_per_side);
    if len != expected {
        bail!(
            "is {len} bytes, but a pad of {keys_per_side} keys per side is {expected} bytes: \
             truncated or damaged"
        );
    }
    Ok((pad_id, keys_per_side))
}

/// Index of the first slot of `side`'s stream that is not all zero, or `n`
/// when every slot is used.
fn first_unused(file: &mut File, side: PadSide, keys_per_side: u32) -> io::Result<u64> {
    let n = u64::from(keys_per_side);
    let mut buf = Zeroizing::new(vec![0u8; CHUNK_KEYS * PAD_KEY_LEN]);
    file.seek(SeekFrom::Start(slot_offset(keys_per_side, side, 0)))?;
    let mut index = 0u64;
    while index < n {
        let count = (n - index).min(CHUNK_KEYS as u64) as usize;
        let chunk = &mut buf[..count * PAD_KEY_LEN];
        file.read_exact(chunk)?;
        if let Some(at) = chunk
            .as_chunks::<PAD_KEY_LEN>()
            .0
            .iter()
            .position(|slot| !is_zero(slot))
        {
            return Ok(index + at as u64);
        }
        index += count as u64;
    }
    Ok(n)
}

/// Write a new pad of `keys_per_side` keys per side at `path`, from the
/// operating system's random source, created with mode 0o600 on Unix.
/// Refuses to overwrite anything, and removes what it wrote if it fails.
/// Returns the pad id.
pub fn generate(path: impl AsRef<Path>, keys_per_side: u32) -> Result<[u8; PAD_ID_LEN]> {
    let path = path.as_ref();
    let shown = path.display();
    if keys_per_side == 0 {
        bail!("a pad needs at least one key per side");
    }
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let file = options.open(path).map_err(|e| {
        if e.kind() == io::ErrorKind::AlreadyExists {
            anyhow!("{shown} already exists; refusing to overwrite it")
        } else {
            anyhow!(e).context(format!("cannot create the pad {shown}"))
        }
    })?;
    match write_pad(file, keys_per_side) {
        Ok(pad_id) => {
            sync_parent_dir(path);
            Ok(pad_id)
        }
        Err(e) => {
            let _ = std::fs::remove_file(path);
            Err(e.context(format!(
                "writing the pad {shown} failed; the partial file was removed"
            )))
        }
    }
}

fn write_pad(mut file: File, keys_per_side: u32) -> Result<[u8; PAD_ID_LEN]> {
    // The pad's identifier and its keys come from the provider's random
    // source (`src/provider.rs`).
    let provider = crate::provider::current();
    let mut pad_id = [0u8; PAD_ID_LEN];
    while is_zero(&pad_id) {
        provider.fill_random(&mut pad_id)?;
    }
    let mut header = [0u8; PAD_HEADER_LEN];
    header[..8].copy_from_slice(&PAD_MAGIC);
    header[8..12].copy_from_slice(&PAD_VERSION.to_be_bytes());
    header[12..28].copy_from_slice(&pad_id);
    header[28..32].copy_from_slice(&keys_per_side.to_be_bytes());
    file.write_all(&header)?;

    // Straight from a wiped buffer to the file: no buffered writer keeps a
    // copy of the keys behind.
    let mut buf = Zeroizing::new(vec![0u8; CHUNK_KEYS * PAD_KEY_LEN]);
    let mut left = 2 * u64::from(keys_per_side);
    while left > 0 {
        let count = left.min(CHUNK_KEYS as u64) as usize;
        let chunk = &mut buf[..count * PAD_KEY_LEN];
        provider.fill_random(chunk)?;
        // A zero slot means a used key, so a key of 32 zero bytes (one chance
        // in 2^256) is drawn again rather than written.
        for key in chunk.as_chunks_mut::<PAD_KEY_LEN>().0 {
            while is_zero(key) {
                provider.fill_random(key)?;
            }
        }
        file.write_all(chunk)?;
        left -= count as u64;
    }
    file.sync_all()?;
    Ok(pad_id)
}

/// Make the new file's directory entry durable as well. Best effort: the
/// pad's contents are already synced, and an entry lost to a power cut shows
/// up as a missing file, never as a damaged pad.
fn sync_parent_dir(path: &Path) {
    #[cfg(unix)]
    {
        let parent = match path.parent() {
            Some(p) if !p.as_os_str().is_empty() => p,
            _ => Path::new("."),
        };
        if let Ok(dir) = File::open(parent) {
            let _ = dir.sync_all();
        }
    }
    #[cfg(not(unix))]
    let _ = path;
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::sync::Arc;

    /// A directory under the system temporary directory, removed on drop.
    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            let dir = std::env::temp_dir().join(format!("pqtg-pad-test-{}", uuid::Uuid::new_v4()));
            std::fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }

        fn join(&self, name: &str) -> PathBuf {
            self.0.join(name)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// A new pad of `n` keys per side, copied to the two ends of its link.
    /// Returns the directory, the pad's bytes as generated, and the paths of
    /// the copies for side a and side b.
    fn link(n: u32) -> (TempDir, Vec<u8>, PathBuf, PathBuf) {
        let dir = TempDir::new();
        let original = dir.join("original.pad");
        generate(&original, n).unwrap();
        let (a, b) = (dir.join("a.pad"), dir.join("b.pad"));
        std::fs::copy(&original, &a).unwrap();
        std::fs::copy(&original, &b).unwrap();
        let bytes = std::fs::read(&original).unwrap();
        (dir, bytes, a, b)
    }

    /// Key `index` of `side`'s stream in a pad's bytes.
    fn key_in(bytes: &[u8], side: PadSide, index: u64) -> [u8; PAD_KEY_LEN] {
        let n = u32::from_be_bytes(bytes[28..32].try_into().unwrap());
        let at = slot_offset(n, side, index) as usize;
        bytes[at..at + PAD_KEY_LEN].try_into().unwrap()
    }

    fn index_of(id: &[u8; PHYSICAL_KEY_ID_LEN]) -> u32 {
        u32::from_be_bytes(id[12..16].try_into().unwrap())
    }

    /// Zero one slot behind the pad's back, as a crash after an erasure
    /// reached the disk would leave it.
    fn zero_slot(path: &Path, side: PadSide, index: u64) {
        let n = u32::from_be_bytes(std::fs::read(path).unwrap()[28..32].try_into().unwrap());
        let mut f = OpenOptions::new().write(true).open(path).unwrap();
        f.seek(SeekFrom::Start(slot_offset(n, side, index)))
            .unwrap();
        f.write_all(&[0u8; PAD_KEY_LEN]).unwrap();
    }

    /// Write `bytes` to a new file only its owner may read.
    fn write_private(path: &Path, bytes: &[u8]) {
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        options.open(path).unwrap().write_all(bytes).unwrap();
    }

    #[test]
    fn a_side_is_a_or_b() {
        assert_eq!(PadSide::parse("a").unwrap(), PadSide::A);
        assert_eq!(PadSide::parse("b").unwrap(), PadSide::B);
        for bad in ["", "A", "c", " a", "ab"] {
            assert!(PadSide::parse(bad).is_err(), "{bad:?}");
        }
        assert_eq!(PadSide::A.peer(), PadSide::B);
        assert_eq!(PadSide::B.peer(), PadSide::A);
    }

    #[test]
    fn a_key_id_is_the_pad_id_prefix_the_side_and_the_index() {
        let (_dir, original, a_path, _) = link(2);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        let id = a.key_id(PadSide::B, 258);
        assert_eq!(&id[..11], &original[12..23], "the pad id's first 11 bytes");
        assert_eq!(id[11], b'b', "the side whose stream holds the key");
        assert_eq!(&id[12..], &[0, 0, 1, 2], "the index, big-endian");
    }

    #[test]
    fn both_ends_hand_out_and_take_the_same_keys() {
        let (_dir, original, a_path, b_path) = link(8);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        let b = PhysicalPad::open(&b_path, PadSide::B).unwrap();
        assert_eq!(a.pad_id(), b.pad_id());
        for i in 0..3u64 {
            let sent = a.next_key().expect("a has keys");
            assert_eq!(u64::from(index_of(&sent.id)), i, "a sends in order");
            assert_eq!(*sent.key, key_in(&original, PadSide::A, i));
            let got = b.take_key(&sent.id).expect("b holds a's key");
            assert_eq!(*got, *sent.key, "a to b, key {i}");

            let sent = b.next_key().expect("b has keys");
            assert_eq!(u64::from(index_of(&sent.id)), i, "b sends in order");
            assert_eq!(*sent.key, key_in(&original, PadSide::B, i));
            let got = a.take_key(&sent.id).expect("a holds b's key");
            assert_eq!(*got, *sent.key, "b to a, key {i}");
        }
        assert_eq!((a.remaining(), b.remaining()), (5, 5));

        // Both copies erased what they used, sent and taken, and nothing else.
        for path in [&a_path, &b_path] {
            let now = std::fs::read(path).unwrap();
            assert_eq!(now[..PAD_HEADER_LEN], original[..PAD_HEADER_LEN]);
            for side in [PadSide::A, PadSide::B] {
                for i in 0..8u64 {
                    let want = if i < 3 {
                        [0u8; PAD_KEY_LEN]
                    } else {
                        key_in(&original, side, i)
                    };
                    assert_eq!(key_in(&now, side, i), want, "side {side} slot {i}");
                }
            }
        }
    }

    #[test]
    fn an_id_from_another_pad_is_refused() {
        let (_d1, _, a1, _) = link(4);
        let (_d2, _, _, b2) = link(4);
        let a = PhysicalPad::open(&a1, PadSide::A).unwrap();
        let stranger = PhysicalPad::open(&b2, PadSide::B).unwrap();
        let sent = a.next_key().unwrap();
        assert!(stranger.take_key(&sent.id).is_none());
        // Same side and index in the stranger's own pad: still unused there.
        let own = stranger.key_id(PadSide::A, 0);
        assert!(stranger.take_key(&own).is_some());
    }

    /// The pad id check covers exactly the 11 bytes a key id carries. A pad
    /// whose id differs in any of them is another pad; one that differs only
    /// in the 5 bytes no key id carries cannot be told apart. (Two random pads
    /// almost always differ in their first byte, so the test above would also
    /// pass a check of fewer bytes.)
    #[test]
    fn the_pad_id_check_covers_the_11_bytes_a_key_id_carries() {
        let (dir, original, a_path, _) = link(4);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        let id = a.key_id(PadSide::A, 0);
        for byte in 0..PAD_ID_LEN {
            let mut bytes = original.clone();
            bytes[12 + byte] ^= 0x01;
            let path = dir.join(&format!("pad-id-differs-at-{byte}.pad"));
            write_private(&path, &bytes);
            let other = PhysicalPad::open(&path, PadSide::B).unwrap();
            assert_eq!(
                other.take_key(&id).is_some(),
                byte >= ID_PAD_BYTES,
                "a pad id that differs at byte {byte}"
            );
        }
    }

    #[test]
    fn an_id_naming_this_ends_own_stream_is_refused() {
        let (_dir, original, a_path, b_path) = link(4);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        let b = PhysicalPad::open(&b_path, PadSide::B).unwrap();
        let sent = a.next_key().unwrap();
        assert!(
            a.take_key(&sent.id).is_none(),
            "a never takes from its own stream"
        );
        assert!(b.take_key(&b.key_id(PadSide::B, 1)).is_none());
        let mut no_side = sent.id;
        no_side[11] = b'c';
        assert!(b.take_key(&no_side).is_none());
        // The refusals spent nothing: b's slot 1 is still its second key.
        b.next_key().unwrap();
        assert_eq!(*b.next_key().unwrap().key, key_in(&original, PadSide::B, 1));
        assert!(b.take_key(&sent.id).is_some(), "and a's key is still there");
    }

    #[test]
    fn an_index_past_the_end_is_refused() {
        let (_dir, _, _, b_path) = link(4);
        let b = PhysicalPad::open(&b_path, PadSide::B).unwrap();
        for index in [4u64, 5, u64::from(u32::MAX)] {
            assert!(
                b.take_key(&b.key_id(PadSide::A, index)).is_none(),
                "{index}"
            );
        }
        assert!(
            b.take_key(&b.key_id(PadSide::A, 3)).is_some(),
            "the last key"
        );
    }

    #[test]
    fn a_used_id_is_refused_even_after_a_restart() {
        let (_dir, _, a_path, b_path) = link(4);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        let b = PhysicalPad::open(&b_path, PadSide::B).unwrap();
        let sent = a.next_key().unwrap();
        assert!(b.take_key(&sent.id).is_some());
        assert!(b.take_key(&sent.id).is_none(), "a second take is refused");
        drop(b);
        let b = PhysicalPad::open(&b_path, PadSide::B).unwrap();
        assert!(b.take_key(&sent.id).is_none(), "and stays refused");
    }

    #[test]
    fn reopening_resumes_after_the_last_key_and_never_reissues_one() {
        let (_dir, original, a_path, _) = link(8);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        let before: Vec<_> = (0..3).map(|_| a.next_key().unwrap().id).collect();
        drop(a);
        let on_disk = std::fs::read(&a_path).unwrap();
        for i in 0..3 {
            assert_eq!(key_in(&on_disk, PadSide::A, i), [0u8; 32], "slot {i}");
        }
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        assert_eq!(a.remaining(), 5);
        let next = a.next_key().unwrap();
        assert_eq!(index_of(&next.id), 3);
        assert_eq!(*next.key, key_in(&original, PadSide::A, 3));
        assert!(!before.contains(&next.id));
    }

    /// Slot 0 is what a crash leaves when it hits after an erasure reached the
    /// disk and before the key was used; slot 2, a slot past the cursor that
    /// something else zeroed. Neither is handed out, and a zeroed slot of the
    /// peer's stream is refused.
    #[test]
    fn a_zeroed_slot_counts_as_used() {
        let (_dir, _, a_path, _) = link(8);
        zero_slot(&a_path, PadSide::A, 0);
        zero_slot(&a_path, PadSide::A, 2);
        zero_slot(&a_path, PadSide::B, 1);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        assert_eq!(a.remaining(), 7, "resumes at the first non-zero slot");
        assert_eq!(index_of(&a.next_key().unwrap().id), 1);
        assert_eq!(index_of(&a.next_key().unwrap().id), 3, "skips slot 2");
        assert!(a.take_key(&a.key_id(PadSide::B, 1)).is_none());
        assert!(a.take_key(&a.key_id(PadSide::B, 0)).is_some());
    }

    #[test]
    fn an_exhausted_side_hands_out_nothing_and_says_so_once() {
        let (_dir, _, a_path, b_path) = link(3);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        for _ in 0..3 {
            assert!(a.next_key().is_some());
        }
        assert_eq!(a.remaining(), 0);
        assert!(
            a.shared.lock_pool().warned_exhausted,
            "warned when the last key went"
        );
        assert!(a.next_key().is_none());
        assert!(a.next_key().is_none());
        drop(a);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        assert_eq!(a.remaining(), 0);
        assert!(a.next_key().is_none(), "still used up after a restart");
        // The other stream is separate: b still has all its keys.
        let b = PhysicalPad::open(&b_path, PadSide::B).unwrap();
        assert_eq!(b.remaining(), 3);
        assert!(b.next_key().is_some());
    }

    #[test]
    fn running_low_is_flagged_once_under_ten_percent() {
        let (_dir, _, a_path, _) = link(20);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        for _ in 0..18 {
            a.next_key().unwrap();
        }
        assert!(
            !a.shared.lock_pool().warned_low,
            "2 of 20 is 10%, not fewer"
        );
        a.next_key().unwrap();
        assert!(a.shared.lock_pool().warned_low, "1 of 20 is");
        assert!(!a.shared.lock_pool().warned_exhausted);
        a.next_key().unwrap();
        assert!(a.shared.lock_pool().warned_exhausted);
    }

    /// Running low and running out are each logged once, however many
    /// hand-outs come after; the test above checks only the flags.
    #[test]
    fn running_low_and_running_out_are_each_logged_once() {
        let (_dir, _, a_path, _) = link(40);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        let warnings = crate::test_log::warnings_during(|| {
            // Fewer than 10% left after the 37th, 38th and 39th: three
            // hand-outs that each find the side low.
            for _ in 0..40 {
                a.next_key().unwrap();
            }
            for _ in 0..5 {
                assert!(a.next_key().is_none());
            }
        });
        let count = |what: &str| warnings.iter().filter(|w| w.contains(what)).count();
        assert_eq!(count("fewer than 10%"), 1, "{warnings:#?}");
        assert_eq!(count("has no keys left"), 1, "{warnings:#?}");
    }

    #[test]
    fn concurrent_next_key_calls_hand_out_each_key_once() {
        const THREADS: usize = 4;
        const EACH: usize = 6;
        let n = (THREADS * EACH) as u32;
        // Without a pool, and with one the refill thread fills while the
        // callers drain it.
        for ready_keys in [0, 4] {
            let (_dir, _, a_path, _) = link(n);
            let a = Arc::new(
                PhysicalPad::open(&a_path, PadSide::A)
                    .unwrap()
                    .with_ready_keys(ready_keys)
                    .unwrap(),
            );
            let handles: Vec<_> = (0..THREADS)
                .map(|_| {
                    let a = a.clone();
                    std::thread::spawn(move || {
                        (0..EACH)
                            .map(|_| index_of(&a.next_key().expect("enough keys").id))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            let mut all = Vec::new();
            for h in handles {
                let mine = h.join().unwrap();
                assert!(
                    mine.windows(2).all(|w| w[0] < w[1]),
                    "ready_keys {ready_keys}: each caller sees the cursor move forward: {mine:?}"
                );
                all.extend(mine);
            }
            assert_eq!(
                all.iter().collect::<HashSet<_>>().len(),
                all.len(),
                "ready_keys {ready_keys}: no repeats"
            );
            all.sort_unstable();
            assert_eq!(all, (0..n).collect::<Vec<_>>(), "ready_keys {ready_keys}");
            assert!(a.next_key().is_none(), "ready_keys {ready_keys}");
        }
    }

    #[test]
    fn a_truncated_or_damaged_pad_is_refused() {
        let (dir, original, _, _) = link(4);
        let changed = |at: usize, bytes: &[u8]| {
            let mut v = original.clone();
            v[at..at + bytes.len()].copy_from_slice(bytes);
            v
        };
        let longer = [&original[..], &[0u8][..]].concat();
        let cases: Vec<(&str, Vec<u8>, &str)> = vec![
            ("empty", Vec::new(), "shorter than a pad header"),
            (
                "part of a header",
                original[..20].to_vec(),
                "shorter than a pad header",
            ),
            ("another magic", changed(0, b"PQTG-PAQ"), "not a pad file"),
            (
                "version 2",
                changed(8, &2u32.to_be_bytes()),
                "format version 2",
            ),
            ("a zero pad id", changed(12, &[0u8; 16]), "all-zero pad id"),
            ("no keys", changed(28, &0u32.to_be_bytes()), "no keys"),
            (
                "more keys than the file",
                changed(28, &5u32.to_be_bytes()),
                "truncated",
            ),
            (
                "one byte short",
                original[..original.len() - 1].to_vec(),
                "truncated",
            ),
            ("one byte long", longer, "truncated"),
        ];
        for (i, (what, bytes, expect)) in cases.into_iter().enumerate() {
            let path = dir.join(&format!("case-{i}.pad"));
            write_private(&path, &bytes);
            let err = PhysicalPad::open(&path, PadSide::A).unwrap_err();
            assert!(format!("{err:#}").contains(expect), "{what}: {err:#}");
        }
    }

    #[test]
    fn a_pad_already_open_is_refused_until_it_is_closed() {
        let (_dir, _, a_path, _) = link(2);
        let first = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        let err = PhysicalPad::open(&a_path, PadSide::A).unwrap_err();
        assert!(err.to_string().contains("already open"), "{err:#}");
        drop(first);
        PhysicalPad::open(&a_path, PadSide::A).expect("free again once closed");
    }

    #[cfg(unix)]
    #[test]
    fn a_pad_others_may_read_is_refused() {
        use std::os::unix::fs::PermissionsExt;
        let (_dir, _, a_path, _) = link(2);
        std::fs::set_permissions(&a_path, std::fs::Permissions::from_mode(0o640)).unwrap();
        let err = PhysicalPad::open(&a_path, PadSide::A).unwrap_err();
        assert!(err.to_string().contains("chmod 600"), "{err:#}");
    }

    #[test]
    fn the_generator_writes_a_private_pad_and_never_overwrites() {
        let dir = TempDir::new();
        let path = dir.join("new.pad");
        let pad_id = generate(&path, 5).unwrap();
        let bytes = std::fs::read(&path).unwrap();
        assert_eq!(bytes.len() as u64, pad_file_len(5));
        assert_eq!(&bytes[..8], b"PQTG-PAD");
        assert_eq!(&bytes[8..12], &[0, 0, 0, 1]);
        assert_eq!(&bytes[12..28], &pad_id);
        assert_eq!(&bytes[28..32], &[0, 0, 0, 5]);
        for slot in bytes[PAD_HEADER_LEN..].chunks(PAD_KEY_LEN) {
            assert!(!is_zero(slot), "no key is written already used");
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&path).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600);
        }
        let err = generate(&path, 5).unwrap_err();
        assert!(err.to_string().contains("already exists"), "{err:#}");
        assert_eq!(std::fs::read(&path).unwrap(), bytes, "left as it was");

        let none = dir.join("none.pad");
        assert!(generate(&none, 0).is_err());
        assert!(!none.exists());

        // Two pads never share an id (in practice: 2^-128).
        let other = dir.join("other.pad");
        assert_ne!(generate(&other, 1).unwrap(), pad_id);
    }

    /// The generator and the resume scan on open both work `CHUNK_KEYS` slots
    /// at a time, and every other test's pad fits in one chunk. Here the two
    /// streams span three: no two keys in the pad are alike (so the streams
    /// share none), and a side whose used slots run past the first chunk
    /// resumes right after them.
    #[test]
    fn a_pad_larger_than_one_chunk() {
        let n = CHUNK_KEYS as u32 + 52;
        let (_dir, original, a_path, _) = link(n);
        let keys: Vec<&[u8]> = original[PAD_HEADER_LEN..]
            .as_chunks::<PAD_KEY_LEN>()
            .0
            .iter()
            .map(|key| key.as_slice())
            .collect();
        assert_eq!(keys.len(), 2 * n as usize);
        assert!(keys.iter().all(|k| !is_zero(k)), "no key written as used");
        assert_eq!(
            keys.iter().collect::<HashSet<_>>().len(),
            keys.len(),
            "no two keys alike, within a stream or across the two"
        );

        // Side a's first CHUNK_KEYS + 1 slots used, as a relay that has sent
        // that many keys leaves them.
        let used = CHUNK_KEYS as u64 + 1;
        let mut f = OpenOptions::new().write(true).open(&a_path).unwrap();
        f.seek(SeekFrom::Start(slot_offset(n, PadSide::A, 0)))
            .unwrap();
        f.write_all(&vec![0u8; used as usize * PAD_KEY_LEN])
            .unwrap();
        drop(f);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        assert_eq!(a.remaining(), u64::from(n) - used);
        let next = a.next_key().unwrap();
        assert_eq!(u64::from(index_of(&next.id)), used);
        assert_eq!(*next.key, key_in(&original, PadSide::A, used));
    }

    /// After a read, write or sync error the pad hands out nothing more, even
    /// once the file reads and writes again: the slot it was working on is in
    /// an unknown state, and a key whose erasure is in doubt must not go out.
    #[test]
    fn after_a_read_or_write_error_the_pad_hands_out_nothing() {
        // A read error: the copy cut to its header behind the pad's back (the
        // lock is advisory), so the next read finds the end of the file.
        let (_dir, original, a_path, _) = link(4);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        OpenOptions::new()
            .write(true)
            .open(&a_path)
            .unwrap()
            .set_len(PAD_HEADER_LEN as u64)
            .unwrap();
        assert!(a.next_key().is_none(), "the read fails");
        // Every byte put back, so the slots hold their keys again.
        std::fs::write(&a_path, &original).unwrap();
        assert!(a.next_key().is_none(), "nothing after the error");
        assert!(a.take_key(&a.key_id(PadSide::B, 0)).is_none());
        assert_eq!(std::fs::read(&a_path).unwrap(), original, "nothing erased");

        // A write error: the pad's handle swapped for a read-only one, so the
        // read succeeds and the erasure fails.
        let (_dir, original, a_path, _) = link(4);
        let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
        let writable = std::mem::replace(
            &mut *a.shared.lock_disk(),
            Box::new(File::open(&a_path).unwrap()),
        );
        assert!(a.next_key().is_none(), "the erasure fails");
        *a.shared.lock_disk() = writable;
        assert!(a.next_key().is_none(), "nothing after the error");
        assert!(a.take_key(&a.key_id(PadSide::B, 0)).is_none());
        assert_eq!(std::fs::read(&a_path).unwrap(), original, "nothing erased");
    }

    /// A stand-in for the pad file: what the operating system holds
    /// (`cache`), and what the last sync made durable (`disk`).
    struct StandIn {
        cache: io::Cursor<Vec<u8>>,
        disk: Vec<u8>,
        writes: usize,
        fail_sync: bool,
    }

    impl StandIn {
        fn new(bytes: Vec<u8>, fail_sync: bool) -> Self {
            Self {
                disk: bytes.clone(),
                cache: io::Cursor::new(bytes),
                writes: 0,
                fail_sync,
            }
        }
    }

    impl Read for StandIn {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            self.cache.read(buf)
        }
    }

    impl Write for StandIn {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.writes += 1;
            self.cache.write(buf)
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    impl Seek for StandIn {
        fn seek(&mut self, pos: SeekFrom) -> io::Result<u64> {
            self.cache.seek(pos)
        }
    }

    impl SlotFile for StandIn {
        fn sync(&mut self) -> io::Result<()> {
            if self.fail_sync {
                return Err(io::Error::other("sync failed (injected)"));
            }
            self.disk = self.cache.get_ref().clone();
            Ok(())
        }
    }

    /// The order single use rests on, which reopening a file on the same
    /// machine cannot show (the operating system's cache already holds the
    /// zeros): a key is returned only once the zeros over its slot are on
    /// stable storage, a used slot costs no write, and a failed sync returns
    /// an error, never the key.
    #[test]
    fn a_key_is_returned_only_once_its_erasure_is_synced() {
        let key = [7u8; PAD_KEY_LEN];
        // Slot 0 used, slot 1 holds a key.
        let image = [[0u8; PAD_KEY_LEN], key].concat();

        let mut file = StandIn::new(image.clone(), false);
        let got = take_slot(&mut file, PAD_KEY_LEN as u64)
            .unwrap()
            .expect("a key");
        assert_eq!(*got, key);
        assert_eq!(
            file.disk,
            [0u8; 2 * PAD_KEY_LEN],
            "zero on stable storage before it was returned"
        );

        let mut file = StandIn::new(image.clone(), false);
        assert!(take_slot(&mut file, 0).unwrap().is_none(), "a used slot");
        assert_eq!(file.writes, 0, "costs no write");

        let mut file = StandIn::new(image, true);
        assert!(
            take_slot(&mut file, PAD_KEY_LEN as u64).is_err(),
            "no key without the sync"
        );
    }

    // ---- keys drawn ahead (the pool) ---------------------------------------

    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::mpsc;
    use std::thread::ThreadId;
    use std::time::{Duration, Instant};

    /// A stand-in for the pad file that a test can watch while the pad uses
    /// it: what the operating system holds (`cache`), what the last sync made
    /// durable (`disk`), and every operation with the thread that made it.
    /// Once armed, every sync on the refill thread first says it has been
    /// entered, then waits for the test to let it through, one at a time; a
    /// test that drops its sender lets all of them through. Once told to
    /// (`fail_refill_syncs`), every sync on the refill thread fails, after
    /// the gate, and makes nothing durable.
    #[derive(Clone)]
    struct Probe(Arc<ProbeInner>);

    struct ProbeInner {
        state: Mutex<ProbeState>,
        gate: Mutex<Option<(mpsc::Sender<()>, mpsc::Receiver<()>)>>,
        fail_refill_syncs: AtomicBool,
    }

    struct ProbeState {
        cache: Vec<u8>,
        disk: Vec<u8>,
        at: u64,
        ops: Vec<(ThreadId, &'static str)>,
    }

    impl Probe {
        fn new(image: Vec<u8>) -> Self {
            Self(Arc::new(ProbeInner {
                state: Mutex::new(ProbeState {
                    disk: image.clone(),
                    cache: image,
                    at: 0,
                    ops: Vec::new(),
                }),
                gate: Mutex::new(None),
                fail_refill_syncs: AtomicBool::new(false),
            }))
        }

        /// From now on, every sync on the refill thread fails.
        fn fail_refill_syncs(&self) {
            self.0.fail_refill_syncs.store(true, Ordering::SeqCst);
        }

        /// Operations made on any thread.
        fn ops(&self) -> usize {
            self.0.state.lock().unwrap().ops.len()
        }

        /// Hold every sync on the refill thread at a gate. Returns the
        /// channel that says a sync has been entered, and the sender that
        /// lets one through for each `()` it sends.
        fn arm(&self) -> (mpsc::Receiver<()>, mpsc::Sender<()>) {
            let (entered_tx, entered) = mpsc::channel();
            let (pass, pass_rx) = mpsc::channel();
            *self.0.gate.lock().unwrap() = Some((entered_tx, pass_rx));
            (entered, pass)
        }

        /// A pad of `n` keys per side over this file, as side `side`, with
        /// `ready_keys` drawn ahead.
        fn pad(&self, side: PadSide, ready_keys: usize) -> PhysicalPad {
            let image = self.0.state.lock().unwrap().cache.clone();
            let n = u32::from_be_bytes(image[28..32].try_into().unwrap());
            let pad_id = image[12..28].try_into().unwrap();
            PhysicalPad::over(
                Box::new(self.clone()),
                PathBuf::from("probe.pad"),
                pad_id,
                n,
                side,
                0,
            )
            .with_ready_keys(ready_keys)
            .unwrap()
        }

        fn slot(&self, durable: bool, side: PadSide, index: u64) -> [u8; PAD_KEY_LEN] {
            let state = self.0.state.lock().unwrap();
            key_in(
                if durable { &state.disk } else { &state.cache },
                side,
                index,
            )
        }

        /// Operations made on `thread`.
        fn ops_by(&self, thread: ThreadId) -> usize {
            let state = self.0.state.lock().unwrap();
            state.ops.iter().filter(|(t, _)| *t == thread).count()
        }

        fn record(&self, op: &'static str) -> MutexGuard<'_, ProbeState> {
            let mut state = self.0.state.lock().unwrap();
            state.ops.push((std::thread::current().id(), op));
            state
        }
    }

    impl Read for Probe {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let mut state = self.record("read");
            let at = state.at as usize;
            let n = buf.len().min(state.cache.len().saturating_sub(at));
            buf[..n].copy_from_slice(&state.cache[at..at + n]);
            state.at += n as u64;
            Ok(n)
        }
    }

    impl Write for Probe {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            let mut state = self.record("write");
            let at = state.at as usize;
            let end = at + buf.len();
            if end > state.cache.len() {
                state.cache.resize(end, 0);
            }
            state.cache[at..end].copy_from_slice(buf);
            state.at = end as u64;
            Ok(buf.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    impl Seek for Probe {
        fn seek(&mut self, pos: SeekFrom) -> io::Result<u64> {
            let mut state = self.record("seek");
            match pos {
                SeekFrom::Start(at) => state.at = at,
                _ => return Err(io::Error::other("the pad seeks from the start only")),
            }
            Ok(state.at)
        }
    }

    impl SlotFile for Probe {
        fn sync(&mut self) -> io::Result<()> {
            let refill = std::thread::current().name() == Some(REFILL_THREAD);
            if refill {
                let gate = self.0.gate.lock().unwrap();
                if let Some((entered, pass)) = gate.as_ref() {
                    let _ = entered.send(());
                    let _ = pass.recv();
                }
            }
            let mut state = self.record("sync");
            if refill && self.0.fail_refill_syncs.load(Ordering::SeqCst) {
                return Err(io::Error::other(
                    "sync failed on the refill thread (injected)",
                ));
            }
            state.disk = state.cache.clone();
            Ok(())
        }
    }

    /// A pad image of `n` keys per side, every key different and non-zero.
    fn pad_image(n: u32) -> Vec<u8> {
        let mut image = Vec::new();
        image.extend_from_slice(&PAD_MAGIC);
        image.extend_from_slice(&PAD_VERSION.to_be_bytes());
        image.extend_from_slice(&[0x5a; PAD_ID_LEN]);
        image.extend_from_slice(&n.to_be_bytes());
        for i in 0..2 * n {
            let mut key = [0u8; PAD_KEY_LEN];
            key[..4].copy_from_slice(&(i + 1).to_be_bytes());
            image.extend_from_slice(&key);
        }
        image
    }

    fn wait_until(what: &str, mut done: impl FnMut() -> bool) {
        let deadline = Instant::now() + Duration::from_secs(10);
        while !done() {
            assert!(Instant::now() < deadline, "timed out waiting until {what}");
            std::thread::sleep(Duration::from_millis(2));
        }
    }

    /// Whether `pad`'s refill thread was started and has ended.
    fn refill_ended(pad: &PhysicalPad) -> bool {
        pad.refill
            .lock()
            .unwrap()
            .as_ref()
            .is_some_and(|thread| thread.is_finished())
    }

    /// A key enters the pool only once its slot is zero on stable storage:
    /// while the refill thread's sync is held, the zeros are written but not
    /// durable, and the key is not in the pool; once the sync returns, it is.
    #[test]
    fn a_key_enters_the_pool_only_once_its_erasure_is_synced() {
        let image = pad_image(8);
        let probe = Probe::new(image.clone());
        // The gate after the pad: a failing check unwinds through the gate's
        // sender first, which lets the refill thread finish, so dropping the
        // pad cannot hang on it.
        let pad = probe.pad(PadSide::A, 2);
        let (entered, pass) = probe.arm();
        // The pool is empty, so this thread draws the first key itself, and
        // starts the refill thread.
        assert_eq!(index_of(&pad.next_key().unwrap().id), 0);
        for slot in 1..=2u64 {
            entered
                .recv_timeout(Duration::from_secs(10))
                .expect("the refill thread syncs its erasure");
            assert_eq!(
                pad.pooled(),
                slot as usize - 1,
                "slot {slot}: not in the pool while its erasure is not durable"
            );
            assert_eq!(probe.slot(false, PadSide::A, slot), [0u8; 32], "written");
            assert_eq!(
                probe.slot(true, PadSide::A, slot),
                key_in(&image, PadSide::A, slot),
                "slot {slot}: not yet on stable storage"
            );
            pass.send(()).unwrap();
            wait_until("the key is in the pool", || pad.pooled() == slot as usize);
            assert_eq!(
                probe.slot(true, PadSide::A, slot),
                [0u8; 32],
                "slot {slot}: zero on stable storage once it is in the pool"
            );
        }
        // Full: the refill thread draws nothing more.
        assert!(entered.recv_timeout(Duration::from_millis(100)).is_err());
        assert_eq!(pad.pooled(), 2);
        assert_eq!(
            probe.slot(true, PadSide::A, 3),
            key_in(&image, PadSide::A, 3)
        );
        drop(pass);
        drop(pad);
    }

    /// With keys in the pool, `next_key` does no disk work, and does not wait
    /// for the refill thread's: it returns while the refill thread holds the
    /// disk, inside a sync held at the gate.
    #[test]
    fn next_key_takes_from_the_pool_without_disk_work_or_waiting() {
        let probe = Probe::new(pad_image(8));
        let pad = probe.pad(PadSide::A, 2);
        let (entered, pass) = probe.arm();
        assert_eq!(index_of(&pad.next_key().unwrap().id), 0);
        for _ in 0..2 {
            entered.recv_timeout(Duration::from_secs(10)).unwrap();
            pass.send(()).unwrap();
        }
        wait_until("the pool is full", || pad.pooled() == 2);

        let me = std::thread::current().id();
        let before = probe.ops_by(me);
        let key = pad.next_key().expect("a key from the pool");
        assert_eq!(index_of(&key.id), 1, "the oldest key in the pool");
        assert_eq!(probe.ops_by(me), before, "no disk work on this thread");

        // That made room: the refill thread is now drawing slot 3, holding
        // the disk, its sync held at the gate.
        entered.recv_timeout(Duration::from_secs(10)).unwrap();
        let (sent, got) = mpsc::channel();
        std::thread::scope(|s| {
            s.spawn(|| {
                let key = pad.next_key();
                sent.send((std::thread::current().id(), key.map(|k| index_of(&k.id))))
                    .unwrap();
            });
            let outcome = got.recv_timeout(Duration::from_secs(5));
            // Let the refill thread through whatever happened, so the scope
            // can end.
            pass.send(()).unwrap();
            let (thread, index) =
                outcome.expect("next_key returned while the refill thread held the disk");
            assert_eq!(index, Some(2), "the next key in the pool");
            assert_eq!(probe.ops_by(thread), 0, "no disk work on that thread");
        });
        drop(pass);
        drop(pad);
    }

    /// `take_key` waits for at most the one draw the refill thread has under
    /// way: once that draw ends, the refill thread starts no other until the
    /// take has had the disk. Only one sync is let through the gate here; had
    /// the refill thread started another draw first, it would hold the disk
    /// at the gate and the take would never finish.
    #[test]
    fn take_key_waits_for_at_most_one_draw_of_the_refill_thread() {
        let image = pad_image(8);
        let probe = Probe::new(image.clone());
        let pad = probe.pad(PadSide::A, 4);
        let (entered, pass) = probe.arm();
        assert_eq!(index_of(&pad.next_key().unwrap().id), 0);
        // The refill thread is drawing slot 1, holding the disk.
        entered.recv_timeout(Duration::from_secs(10)).unwrap();
        let peer = pad.key_id(PadSide::B, 0);
        let (sent, got) = mpsc::channel();
        std::thread::scope(|s| {
            s.spawn(|| {
                sent.send(pad.take_key(&peer).map(|k| *k)).unwrap();
            });
            wait_until("the take is counted as waiting for the disk", || {
                pad.shared.lock_pool().foreground == 1
            });
            // One sync through: the draw under way ends.
            pass.send(()).unwrap();
            let outcome = got.recv_timeout(Duration::from_secs(5));
            // Then everything, so the scope can end whatever happened.
            drop(pass);
            assert_eq!(
                outcome.expect("the take finished after one of the refill thread's draws"),
                Some(key_in(&image, PadSide::B, 0))
            );
        });
        assert_eq!(
            probe.slot(true, PadSide::B, 0),
            [0u8; 32],
            "taken and erased"
        );
        drop(pad);
    }

    /// A pad dropped with keys in its pool: they are erased on disk, so they
    /// are lost, and a pad opened on the same copy never hands them out. The
    /// refill thread is gone (the copy's lock is free again), and erases
    /// nothing after the drop.
    #[test]
    fn keys_left_in_the_pool_stay_erased_and_are_never_handed_out() {
        let (_dir, original, a_path, _) = link(8);
        let a = PhysicalPad::open(&a_path, PadSide::A)
            .unwrap()
            .with_ready_keys(3)
            .unwrap();
        assert_eq!(index_of(&a.next_key().unwrap().id), 0);
        wait_until("the pool is full", || a.pooled() == 3);
        assert_eq!(a.remaining(), 7, "the pool's keys are still this end's");
        drop(a);
        let on_disk = std::fs::read(&a_path).unwrap();
        for i in 0..8u64 {
            let want = if i <= 3 {
                [0u8; PAD_KEY_LEN]
            } else {
                key_in(&original, PadSide::A, i)
            };
            assert_eq!(key_in(&on_disk, PadSide::A, i), want, "slot {i}");
        }
        std::thread::sleep(Duration::from_millis(50));
        assert_eq!(std::fs::read(&a_path).unwrap(), on_disk, "nothing after");

        let a = PhysicalPad::open(&a_path, PadSide::A).expect("the lock is free again");
        assert_eq!(a.remaining(), 4, "the pooled keys are gone");
        let next = a.next_key().unwrap();
        assert_eq!(index_of(&next.id), 4, "never 1, 2 or 3");
        assert_eq!(*next.key, key_in(&original, PadSide::A, 4));
    }

    /// Dropping the pad stops the refill thread and waits for it: the file
    /// is closed then, which needs the thread to have let go of it. A pad
    /// without a pool never starts one.
    #[test]
    fn the_refill_thread_stops_when_the_pad_is_dropped() {
        let probe = Probe::new(pad_image(8));
        let pad = probe.pad(PadSide::A, 4);
        assert!(pad.refill.lock().unwrap().is_none(), "not before a draw");
        pad.next_key().unwrap();
        assert!(pad.refill.lock().unwrap().is_some(), "started by the draw");
        wait_until("the pool is full", || pad.pooled() == 4);
        assert_eq!(Arc::strong_count(&probe.0), 2, "the test's and the pad's");
        drop(pad);
        assert_eq!(
            Arc::strong_count(&probe.0),
            1,
            "the file is closed: the refill thread has ended and let go of it"
        );

        let probe = Probe::new(pad_image(8));
        let pad = probe.pad(PadSide::A, 0);
        pad.next_key().unwrap();
        pad.next_key().unwrap();
        assert!(pad.refill.lock().unwrap().is_none(), "no pool, no thread");
        assert_eq!(pad.pooled(), 0);
    }

    /// Running out with a pool is running out without one: the keys go in
    /// order, the last one leaves nothing, the side is said to be used up
    /// once, and it stays so after a restart. The refill thread ends once
    /// the side is used up, while the pad is still open, rather than spin
    /// until it is dropped.
    #[test]
    fn with_a_pool_a_side_runs_out_as_without_one() {
        for ready_keys in [0, 4] {
            let (_dir, _, a_path, _) = link(3);
            let a = PhysicalPad::open(&a_path, PadSide::A)
                .unwrap()
                .with_ready_keys(ready_keys)
                .unwrap();
            let warnings = crate::test_log::warnings_during(|| {
                for i in 0..3 {
                    let key = a.next_key().expect("a key");
                    assert_eq!(index_of(&key.id), i, "ready_keys {ready_keys}");
                }
                assert_eq!(a.remaining(), 0, "ready_keys {ready_keys}");
                for _ in 0..3 {
                    assert!(a.next_key().is_none(), "ready_keys {ready_keys}");
                }
            });
            let used_up = warnings
                .iter()
                .filter(|w| w.contains("has no keys left"))
                .count();
            assert_eq!(used_up, 1, "ready_keys {ready_keys}: {warnings:#?}");
            if ready_keys == 0 {
                assert!(a.refill.lock().unwrap().is_none(), "no pool, no thread");
            } else {
                wait_until("the refill thread has ended, the pad still open", || {
                    refill_ended(&a)
                });
            }
            drop(a);
            let a = PhysicalPad::open(&a_path, PadSide::A).unwrap();
            assert_eq!(a.remaining(), 0, "ready_keys {ready_keys}");
            assert!(a.next_key().is_none(), "ready_keys {ready_keys}");
        }
    }

    #[test]
    fn ready_keys_is_bounded_and_set_before_the_first_draw() {
        let (_dir, _, a_path, _) = link(8);
        let err = PhysicalPad::open(&a_path, PadSide::A)
            .unwrap()
            .with_ready_keys(MAX_READY_KEYS + 1)
            .unwrap_err();
        assert!(err.to_string().contains("allowed"), "{err:#}");
        let a = PhysicalPad::open(&a_path, PadSide::A)
            .unwrap()
            .with_ready_keys(MAX_READY_KEYS)
            .unwrap();
        assert_eq!(a.ready_keys(), MAX_READY_KEYS);
        a.next_key().unwrap();
        let err = a.with_ready_keys(2).unwrap_err();
        assert!(err.to_string().contains("before the first key"), "{err:#}");
    }

    /// After an error the pool is wiped too: its keys were erased properly,
    /// but the pad hands out nothing more at all.
    #[test]
    fn after_an_error_the_pool_hands_out_nothing() {
        let (_dir, _, a_path, _) = link(8);
        let a = PhysicalPad::open(&a_path, PadSide::A)
            .unwrap()
            .with_ready_keys(3)
            .unwrap();
        a.next_key().unwrap();
        wait_until("the pool is full", || a.pooled() == 3);
        // A take that fails: the handle swapped for a read-only one.
        let writable = std::mem::replace(
            &mut *a.shared.lock_disk(),
            Box::new(File::open(&a_path).unwrap()),
        );
        assert!(a.take_key(&a.key_id(PadSide::B, 0)).is_none());
        *a.shared.lock_disk() = writable;
        assert_eq!(a.pooled(), 0, "the pool is wiped");
        assert!(a.next_key().is_none(), "nothing after the error");
    }

    /// The refill thread draws almost every key of this end's own stream, so
    /// an error in its own disk work must stop the pad as an error in a draw
    /// or a take does: the pad hands out nothing more, wipes its pool,
    /// touches the file no more, and the thread ends instead of retrying the
    /// slot. Two errors on the refill thread: a write that fails (the pad's
    /// handle swapped for a read-only one while the pool is full), and a sync
    /// that fails (a stand-in file).
    #[test]
    fn when_the_refill_threads_write_or_sync_fails_the_pad_hands_out_nothing() {
        // A write that fails. A key from the pool makes room, so the refill
        // thread draws: its read succeeds and its erasure fails.
        let (_dir, _, a_path, _) = link(8);
        let a = PhysicalPad::open(&a_path, PadSide::A)
            .unwrap()
            .with_ready_keys(3)
            .unwrap();
        assert_eq!(index_of(&a.next_key().unwrap().id), 0);
        wait_until("the pool is full", || a.pooled() == 3);
        let before = std::fs::read(&a_path).unwrap();
        let writable = std::mem::replace(
            &mut *a.shared.lock_disk(),
            Box::new(File::open(&a_path).unwrap()),
        );
        assert_eq!(index_of(&a.next_key().unwrap().id), 1, "from the pool");
        wait_until("the pad has failed", || a.shared.lock_pool().failed);
        wait_until("the refill thread has ended", || refill_ended(&a));
        assert_eq!(a.pooled(), 0, "the pool is wiped");
        assert!(a.next_key().is_none(), "nothing after the error");
        assert!(a.take_key(&a.key_id(PadSide::B, 0)).is_none());
        *a.shared.lock_disk() = writable;
        assert!(a.next_key().is_none(), "nothing, the file writable again");
        assert!(a.take_key(&a.key_id(PadSide::B, 0)).is_none());
        assert_eq!(
            std::fs::read(&a_path).unwrap(),
            before,
            "nothing erased from the failure on"
        );

        // A sync that fails: the refill thread's draw of slot 4 writes its
        // zeros, and they never become durable.
        let image = pad_image(8);
        let probe = Probe::new(image.clone());
        let pad = probe.pad(PadSide::A, 3);
        assert_eq!(index_of(&pad.next_key().unwrap().id), 0);
        wait_until("the pool is full", || pad.pooled() == 3);
        probe.fail_refill_syncs();
        assert_eq!(index_of(&pad.next_key().unwrap().id), 1, "from the pool");
        wait_until("the pad has failed", || pad.shared.lock_pool().failed);
        wait_until("the refill thread has ended", || refill_ended(&pad));
        assert_eq!(pad.pooled(), 0, "the pool is wiped");
        assert!(
            pad.shared
                .lock_pool()
                .ready
                .slots
                .iter()
                .all(|slot| *slot.key == [0u8; PAD_KEY_LEN]),
            "every slot of the pool wiped"
        );
        let ops = probe.ops();
        assert!(pad.next_key().is_none(), "nothing after the error");
        assert!(pad.take_key(&pad.key_id(PadSide::B, 0)).is_none());
        assert_eq!(probe.ops(), ops, "the file is not touched again");
        assert_eq!(
            probe.slot(true, PadSide::A, 4),
            key_in(&image, PadSide::A, 4),
            "slot 4's erasure never became durable, and its key never went out"
        );
    }

    /// With a pool, the side is flagged as running low, and as used up, at
    /// the same hand-outs as without one (`running_low_is_flagged_once_under_ten_percent`):
    /// the keys in the pool count as left until they are handed out, and a
    /// hand-out from the pool checks what is left as one from the file does.
    /// The pool is let fill before each hand-out, so the file's cursor runs
    /// up to four keys ahead of the keys handed out.
    #[test]
    fn with_a_pool_running_low_and_running_out_are_flagged_at_the_same_hand_outs() {
        const N: u64 = 20;
        let (_dir, _, a_path, _) = link(N as u32);
        let a = PhysicalPad::open(&a_path, PadSide::A)
            .unwrap()
            .with_ready_keys(4)
            .unwrap();
        for handed in 1..=N {
            if handed > 1 {
                wait_until("the pool is full, or the file has no key left", || {
                    let pool = a.shared.lock_pool();
                    pool.ready.len() == pool.ready.capacity() || pool.cursor >= N
                });
            }
            a.next_key().expect("a key");
            let pool = a.shared.lock_pool();
            assert_eq!(
                (pool.warned_low, pool.warned_exhausted),
                // 2 of 20 left is 10%, not fewer; 1 of 20 is; then none.
                (handed >= N - 1, handed == N),
                "after {handed} hand-outs, with {} keys in the pool and the cursor at {}",
                pool.ready.len(),
                pool.cursor
            );
        }
        assert!(a.next_key().is_none());
    }

    /// A key handed out of the pool is wiped where it sat: its slot reads
    /// zero once it is handed out, and stays so until the refill thread puts
    /// the next key there, which it does only once that key's erasure is
    /// durable. (`when_the_refill_threads_write_or_sync_fails_the_pad_hands_out_nothing`
    /// checks that a failure wipes every slot.)
    #[test]
    fn a_pooled_key_is_wiped_where_it_sat_once_handed_out() {
        let probe = Probe::new(pad_image(8));
        // The gate after the pad, as in the tests above.
        let pad = probe.pad(PadSide::A, 3);
        let (entered, pass) = probe.arm();
        assert_eq!(index_of(&pad.next_key().unwrap().id), 0);
        for _ in 0..3 {
            entered
                .recv_timeout(Duration::from_secs(10))
                .expect("the refill thread syncs its erasure");
            pass.send(()).unwrap();
        }
        wait_until("the pool is full", || pad.pooled() == 3);
        // Four keys go out of the pool, each from a different place in the
        // ring as it turns: keys 1, 2, 3 and 4.
        for round in 1..=4u32 {
            let (at, sitting) = {
                let pool = pad.shared.lock_pool();
                let at = pool.ready.head;
                (at, (pool.ready.slots[at].id, *pool.ready.slots[at].key))
            };
            assert_ne!(sitting.1, [0u8; PAD_KEY_LEN], "key {round} sits there");
            let key = pad.next_key().expect("a key from the pool");
            assert_eq!(index_of(&key.id), round);
            assert_eq!((key.id, *key.key), sitting, "the oldest key");
            let wiped = || {
                let pool = pad.shared.lock_pool();
                let slot = &pool.ready.slots[at];
                *slot.key == [0u8; PAD_KEY_LEN] && slot.id == [0u8; PHYSICAL_KEY_ID_LEN]
            };
            assert!(wiped(), "key {round}: wiped where it sat once handed out");
            // The refill thread draws the next key into the room made, its
            // erasure held at the gate: the slot is still wiped.
            entered
                .recv_timeout(Duration::from_secs(10))
                .expect("the refill thread refills");
            assert!(wiped(), "key {round}: still wiped while the next is drawn");
            pass.send(()).unwrap();
            wait_until("the pool is full again", || pad.pooled() == 3);
        }
        drop(pass);
        drop(pad);
    }
}
