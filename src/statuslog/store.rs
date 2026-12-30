//! What a log's writer keeps on disk: the entries, and the chain of heads.
//!
//! ```text
//! <folder>/entries.bin   append only: be32(length) || entry, repeated
//! <folder>/heads.jsonl   one line per cosigned head of a new size, with the
//!                        consistency proof from the head of the line before
//! ```
//!
//! **The entries.** An entry is bytes here, from 1 to [`MAX_ENTRY_BYTES`] of
//! them. What an entry says, and who may add one, belong to the part that
//! reads entries, which is not on this line yet. A leaf of the tree is the
//! hash of an entry's bytes ([`super::merkle::leaf_hash`]).
//!
//! One function adds an entry ([`append_entry`]). It takes the file for
//! itself (an exclusive lock), reads and checks every record already there,
//! lets its caller refuse on what is there, writes the new record in one
//! write and syncs it to disk before it returns. A write that fails is
//! undone: the file is cut back to where it was. No network message reaches
//! this function: whoever runs it holds the writer's folder.
//!
//! A reader ([`read_entries_from`]) takes the file shared and reads it to
//! its end. It refuses a record cut short, a length of zero or over the
//! limit, and a file shorter than it was: a writer does not serve a log it
//! cannot read whole. Nothing is repaired here. A record cut short by a
//! crash stops every reader until a person has looked.
//!
//! **The chain.** The small file anyone can check without the entries. A
//! line ([`ChainLink`]) holds a head with its writer's signature and its
//! cosignatures, the size of the head of the line before, and the proof that
//! the log only grew between the two (RFC 9162 2.1.4). A line verifies when
//! ([`verify_chain`]), in this order:
//!
//! ```text
//! 1. it is written the one way a line is written
//! 2. its head is of this log                  its log_id
//! 3. the head is believed under the policy    the writer's signature and k cosignatures
//! 4. it names the size of the head before     0 on the first line
//! 5. the log grew                             a line per new size, never a second for one
//! 6. time did not go back                     not dated before the head of the line before
//! 7. the log only grew                        the consistency proof verifies
//! ```
//!
//! One function adds a line ([`Chain::append`]), and only a line that
//! verifies after the last one. A last line that a crash cut short is
//! dropped when the chain is opened ([`Chain::open`]), and the count of bytes
//! dropped is kept for the caller to say: that head was never served from
//! this file, and its witnesses hand their cosignatures out again. Nothing
//! else is repaired: a whole line that does not verify stops the writer.
//!
//! While a [`Chain`] is open it holds the file for itself. A second writer
//! on the same folder is refused: two writers of one log sign two histories,
//! which is what a witness keeps as evidence of a fork.
//!
//! **The two together** ([`WriterFiles::open`], [`verify_files`]). The
//! entries must give, at the size of each head of the chain, the root that
//! head was cosigned for. Entries past the last head are entries no head
//! covers yet.
//!
//! **Whose files.** The folder is made for its owner alone (0700) and the
//! two files with mode 0600. A writer refuses a folder or a file that group
//! or others can write, and a symbolic link in their place: whoever can
//! write the entries adds to the log. The files hold no secret.
//!
//! **Not here.** The writer's loop: when it proposes a head, what it serves,
//! and to whom. The witness that asks it over a network. What an entry
//! means. And the clock: no function here reads it.

use super::head::{CosignedHead, TreeHead, WitnessPolicy};
use super::merkle::{empty_root, verify_consistency, MerkleLog, MAX_PROOF_LEN};
use super::{sync_parent, Hash};
use anyhow::{anyhow, bail, Context, Result};
use serde::{Deserialize, Serialize};
use std::fs::{File, OpenOptions, TryLockError};
use std::io::{BufRead, BufReader, ErrorKind, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

/// The file of entries, in the writer's folder.
pub const ENTRIES_FILE: &str = "entries.bin";
/// The chain of heads, in the writer's folder.
pub const CHAIN_FILE: &str = "heads.jsonl";
/// Longest entry, in bytes. It leaves room for a statement signed with the
/// organization's key, whose signature alone is 29,792 bytes.
pub const MAX_ENTRY_BYTES: usize = 65_536;
/// Longest line of the chain, without its newline. A head cosigned by 32
/// witnesses, with a proof of 64 elements, is under 220,000 bytes.
pub const MAX_CHAIN_LINE_BYTES: usize = 256 * 1024;

// ---------------------------------------------------------------------------
// Whose files
// ---------------------------------------------------------------------------

/// Refuse what is at `path` when it is a symbolic link, or when group or
/// others can write it. Nothing at `path` is fine.
fn refuse_writable_by_others(path: &Path, what: &str) -> Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let meta = match std::fs::symlink_metadata(path) {
            Ok(meta) => meta,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
            Err(e) => {
                return Err(e).with_context(|| format!("could not look at {}", path.display()))
            }
        };
        if meta.file_type().is_symlink() {
            bail!(
                "{what} {} is a symbolic link: give the path of the thing itself",
                path.display()
            );
        }
        let mode = meta.permissions().mode() & 0o777;
        if mode & 0o022 != 0 {
            bail!(
                "{what} {} has mode {mode:03o}: group or others can write it, and whoever can \
                 write it adds to the log",
                path.display()
            );
        }
    }
    #[cfg(not(unix))]
    let _ = (path, what);
    Ok(())
}

/// Make `dir`, and the folders above it that are missing, for their owner
/// alone.
fn create_private_dir(dir: &Path) -> Result<()> {
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder
        .create(dir)
        .with_context(|| format!("could not make the folder {}", dir.display()))
}

/// Open the file at `path` to read it and to add to its end, making it with
/// mode 0600 when nothing is there.
fn open_for_append(path: &Path) -> Result<File> {
    let mut options = OpenOptions::new();
    options.read(true).append(true).create(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    options
        .open(path)
        .with_context(|| format!("could not open {}", path.display()))
}

/// A file that is only added to, as [`write_or_undo`] needs it: so that the
/// undoing of a failed write is tested with a file that fails.
trait Appended {
    /// How long the file is, in bytes.
    fn length(&mut self) -> std::io::Result<u64>;
    fn put(&mut self, bytes: &[u8]) -> std::io::Result<()>;
    fn sync(&mut self) -> std::io::Result<()>;
    fn cut_to(&mut self, len: u64) -> std::io::Result<()>;
}

impl Appended for File {
    fn length(&mut self) -> std::io::Result<u64> {
        Ok(self.metadata()?.len())
    }

    fn put(&mut self, bytes: &[u8]) -> std::io::Result<()> {
        self.write_all(bytes)
    }

    fn sync(&mut self) -> std::io::Result<()> {
        self.sync_all()
    }

    fn cut_to(&mut self, len: u64) -> std::io::Result<()> {
        self.set_len(len)
    }
}

/// Add `bytes` to the end of `file`, which the caller holds alone, and sync
/// them to disk. If the write or the sync fails, cut the file back to the
/// length it had: half a record at the end of the entries would stop every
/// reader. The length is asked of the file here, before the write, so that
/// no caller hands in a length to cut back to.
fn write_or_undo(file: &mut impl Appended, bytes: &[u8]) -> Result<()> {
    let before = file
        .length()
        .context("nothing was added: the file's length could not be read")?;
    let Err(why) = file.put(bytes).and_then(|()| file.sync()) else {
        return Ok(());
    };
    match file.cut_to(before).and_then(|()| file.sync()) {
        Ok(()) => bail!("nothing was added ({why}): the file is as it was, {before} bytes long"),
        Err(undo) => bail!(
            "the write failed ({why}), and the file could not be cut back to {before} bytes \
             ({undo}): it may end with a piece of what was being added"
        ),
    }
}

// ---------------------------------------------------------------------------
// The entries
// ---------------------------------------------------------------------------

/// The records of `buf`, which starts at byte `base` of the entries file.
fn parse_records(buf: &[u8], base: u64) -> Result<Vec<Vec<u8>>> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos < buf.len() {
        let at = base + pos as u64;
        let rest = &buf[pos..];
        if rest.len() < 4 {
            bail!("{ENTRIES_FILE} ends with a record cut short, at byte {at}");
        }
        let len = u32::from_be_bytes([rest[0], rest[1], rest[2], rest[3]]) as usize;
        if len == 0 {
            bail!("{ENTRIES_FILE}: the record at byte {at} says it holds no byte");
        }
        if len > MAX_ENTRY_BYTES {
            bail!(
                "{ENTRIES_FILE}: the record at byte {at} says it holds {len} bytes, over the \
                 limit of {MAX_ENTRY_BYTES}"
            );
        }
        if rest.len() - 4 < len {
            bail!("{ENTRIES_FILE} ends with a record cut short, at byte {at}");
        }
        out.push(rest[4..4 + len].to_vec());
        pos += 4 + len;
    }
    Ok(out)
}

/// The entries of the folder `dir` from byte `offset` of the file on, and
/// the offset to give the next call. `offset` is 0 or what an earlier call
/// gave: it falls between two records. No file is an empty log.
///
/// Refused: a record cut short, a length of zero or over
/// [`MAX_ENTRY_BYTES`], and a file shorter than `offset`.
pub fn read_entries_from(dir: &Path, offset: u64) -> Result<(Vec<Vec<u8>>, u64)> {
    let path = dir.join(ENTRIES_FILE);
    let mut file = match File::open(&path) {
        Ok(file) => file,
        Err(e) if e.kind() == ErrorKind::NotFound && offset == 0 => return Ok((Vec::new(), 0)),
        Err(e) if e.kind() == ErrorKind::NotFound => bail!(
            "{} is gone, and it held {offset} bytes: history was cut",
            path.display()
        ),
        Err(e) => return Err(e).with_context(|| format!("could not open {}", path.display())),
    };
    file.lock_shared()
        .with_context(|| format!("could not take {} to read it", path.display()))?;
    let len = file
        .metadata()
        .with_context(|| format!("could not look at {}", path.display()))?
        .len();
    if len < offset {
        bail!(
            "{} shrank from {offset} to {len} bytes: history was cut",
            path.display()
        );
    }
    file.seek(SeekFrom::Start(offset))
        .with_context(|| format!("could not read {}", path.display()))?;
    let mut buf = Vec::new();
    file.read_to_end(&mut buf)
        .with_context(|| format!("could not read {}", path.display()))?;
    drop(file);
    let records = parse_records(&buf, offset).with_context(|| format!("{}", path.display()))?;
    Ok((records, offset + buf.len() as u64))
}

/// Every entry of the folder `dir`, in order ([`read_entries_from`]).
pub fn read_entries(dir: &Path) -> Result<Vec<Vec<u8>>> {
    Ok(read_entries_from(dir, 0)?.0)
}

/// Add one entry to the log of the folder `dir`, and return its index. The
/// only way an entry is added; see the module docs for what it does.
///
/// `max_entries` is the most entries the log's configuration allows: a head
/// over more is one no witness cosigns, so the entry that would make the log
/// larger is refused here, where a person reads why. `admit` sees the
/// entries already there, under the lock, and may refuse.
///
/// Refused, with nothing written: an entry of no byte or of more than
/// [`MAX_ENTRY_BYTES`]; a folder or a file that group or others can write,
/// or a symbolic link in their place; a file that does not read whole; a
/// full log; and what `admit` refuses.
pub fn append_entry(
    dir: &Path,
    entry: &[u8],
    max_entries: u64,
    admit: impl FnOnce(&[Vec<u8>]) -> Result<()>,
) -> Result<u64> {
    if entry.is_empty() {
        bail!("an entry of no byte is not added");
    }
    if entry.len() > MAX_ENTRY_BYTES {
        bail!(
            "an entry of {} bytes is not added: the limit is {MAX_ENTRY_BYTES}",
            entry.len()
        );
    }
    refuse_writable_by_others(dir, "the status log's folder")?;
    create_private_dir(dir)?;
    let path = dir.join(ENTRIES_FILE);
    refuse_writable_by_others(&path, "the status log's entries file")?;
    let mut file = open_for_append(&path)?;
    file.lock()
        .with_context(|| format!("could not take {} to add to it", path.display()))?;
    let mut buf = Vec::new();
    file.read_to_end(&mut buf)
        .with_context(|| format!("could not read {}", path.display()))?;
    let records = parse_records(&buf, 0).with_context(|| format!("{}", path.display()))?;
    let index = records.len() as u64;
    if index >= max_entries {
        bail!(
            "the log is full: it holds {index} entries, the most its configuration allows \
             ({max_entries})"
        );
    }
    admit(&records)?;
    let mut record = Vec::with_capacity(4 + entry.len());
    record.extend_from_slice(&(entry.len() as u32).to_be_bytes());
    record.extend_from_slice(entry);
    write_or_undo(&mut file, &record).with_context(|| format!("{}", path.display()))?;
    drop(file);
    if index == 0 {
        sync_parent(&path);
    }
    Ok(index)
}

// ---------------------------------------------------------------------------
// The chain of heads
// ---------------------------------------------------------------------------

/// Serde helper: a proof as a list of 64 lowercase hex digits each, of at
/// most [`MAX_PROOF_LEN`] elements.
mod serde_proof {
    use super::{Hash, MAX_PROOF_LEN};
    use crate::statuslog::{hex, unhex32};
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(proof: &[Hash], s: S) -> Result<S::Ok, S::Error> {
        s.collect_seq(proof.iter().map(|h| hex(h)))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<Hash>, D::Error> {
        let written = Vec::<String>::deserialize(d)?;
        if written.len() > MAX_PROOF_LEN {
            return Err(serde::de::Error::custom(format!(
                "a proof of {} elements, more than {MAX_PROOF_LEN}",
                written.len()
            )));
        }
        written
            .iter()
            .map(|h| {
                unhex32(h).ok_or_else(|| {
                    serde::de::Error::custom("a proof element is not 64 lowercase hex digits")
                })
            })
            .collect()
    }
}

/// One line of the chain.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChainLink {
    /// The head, with its writer's signature and its cosignatures.
    pub head: CosignedHead,
    /// The size of the head of the line before; 0 on the first line.
    pub prev_size: u64,
    /// The consistency proof from that head to this one; empty on the first
    /// line.
    #[serde(with = "serde_proof")]
    pub consistency: Vec<Hash>,
}

/// What a check of the chain found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainReport {
    /// How many lines, which is how many heads.
    pub heads: u64,
    /// The head of the last line, as that line holds it.
    pub last: Option<CosignedHead>,
}

impl ChainReport {
    /// The head of the last line.
    pub fn last_head(&self) -> Option<&TreeHead> {
        self.last.as_ref().map(|c| &c.head)
    }
}

/// Rules 2 to 7 of the module docs, for a line that comes after the head
/// `prev` (none before the first line).
fn check_link(
    link: &ChainLink,
    prev: Option<&TreeHead>,
    policy: &WitnessPolicy,
    log_id: &[u8; 32],
) -> Result<()> {
    let head = &link.head.head;
    if &head.log_id != log_id {
        bail!("its head is of another log");
    }
    policy
        .check(&link.head)
        .map_err(|why| anyhow!("its head is not believed: {why}"))?;
    let (prev_size, prev_root, prev_time) = match prev {
        Some(p) => (p.tree_size, p.root, p.timestamp_ms),
        None => (0, empty_root(), 0),
    };
    if link.prev_size != prev_size {
        bail!(
            "it says the head before it is at size {}, and that head is at size {prev_size}",
            link.prev_size
        );
    }
    if head.tree_size <= prev_size {
        bail!(
            "the log did not grow: size {} after size {prev_size}",
            head.tree_size
        );
    }
    if head.timestamp_ms < prev_time {
        bail!("it is dated before the head before it");
    }
    if !verify_consistency(
        prev_size,
        head.tree_size,
        &prev_root,
        &head.root,
        &link.consistency,
    ) {
        bail!(
            "its consistency proof from size {prev_size} to size {} does not verify",
            head.tree_size
        );
    }
    Ok(())
}

/// The next line of the chain from `reader`, without its newline; `None` at
/// the end. Refused: a line of more than [`MAX_CHAIN_LINE_BYTES`], and a
/// last line with no newline, which a crash cut short.
fn next_line(reader: &mut impl BufRead, number: u64) -> Result<Option<Vec<u8>>> {
    let mut line = Vec::new();
    let read = reader
        .take(MAX_CHAIN_LINE_BYTES as u64 + 1)
        .read_until(b'\n', &mut line)
        .with_context(|| format!("could not read {CHAIN_FILE}"))?;
    if read == 0 {
        return Ok(None);
    }
    if line.pop() != Some(b'\n') {
        if read > MAX_CHAIN_LINE_BYTES {
            bail!("{CHAIN_FILE} line {number} is longer than {MAX_CHAIN_LINE_BYTES} bytes");
        }
        bail!("{CHAIN_FILE} ends with a line cut short (line {number})");
    }
    Ok(Some(line))
}

/// Check every line read from `reader`. `visit` is given each head once its
/// line has verified, and may refuse it.
fn verify_reader(
    mut reader: impl BufRead,
    policy: &WitnessPolicy,
    log_id: &[u8; 32],
    mut visit: impl FnMut(&TreeHead) -> Result<()>,
) -> Result<ChainReport> {
    let mut heads = 0u64;
    let mut last: Option<CosignedHead> = None;
    while let Some(line) = next_line(&mut reader, heads + 1)? {
        let number = heads + 1;
        let link: ChainLink = serde_json::from_slice(&line).map_err(|why| {
            anyhow!("{CHAIN_FILE} line {number} is not a line of the chain ({why})")
        })?;
        // Rule 1. What was read is what this code writes for the same link:
        // no other spacing, order or spelling of it is a line of the chain.
        if serde_json::to_vec(&link)? != line {
            bail!("{CHAIN_FILE} line {number} is not written the one way a line is written");
        }
        let size = link.head.head.tree_size;
        check_link(&link, last.as_ref().map(|c| &c.head), policy, log_id)
            .and_then(|()| visit(&link.head.head))
            .with_context(|| {
                format!("{CHAIN_FILE} line {number} (tree size {size}) does not verify")
            })?;
        last = Some(link.head);
        heads = number;
    }
    Ok(ChainReport { heads, last })
}

/// Check the chain at `path` under `policy`, for the log `log_id`: every
/// rule of the module docs on every line. The first line that fails is the
/// error, with its number. No file is an empty chain.
///
/// Nothing is changed: a last line cut short is an error here, and
/// [`Chain::open`] is what drops it.
pub fn verify_chain(path: &Path, policy: &WitnessPolicy, log_id: &[u8; 32]) -> Result<ChainReport> {
    verify_chain_with(path, policy, log_id, |_| Ok(()))
}

fn verify_chain_with(
    path: &Path,
    policy: &WitnessPolicy,
    log_id: &[u8; 32],
    visit: impl FnMut(&TreeHead) -> Result<()>,
) -> Result<ChainReport> {
    match File::open(path) {
        Ok(file) => verify_reader(BufReader::new(file), policy, log_id, visit)
            .with_context(|| format!("{}", path.display())),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(ChainReport {
            heads: 0,
            last: None,
        }),
        Err(e) => Err(e).with_context(|| format!("could not open {}", path.display())),
    }
}

/// Cut from `file`, which is held by the caller alone, a last line that has
/// no newline. Returns how many bytes were cut. A tail with no newline that
/// is longer than a line can be is not a line cut short: it is refused, and
/// nothing is cut.
fn drop_torn_tail(file: &File, path: &Path) -> Result<usize> {
    let said = || format!("{}", path.display());
    let len = file.metadata().with_context(said)?.len();
    if len == 0 {
        return Ok(0);
    }
    let window = len.min(MAX_CHAIN_LINE_BYTES as u64 + 1);
    let mut tail = vec![0u8; window as usize];
    let mut reader = file;
    reader
        .seek(SeekFrom::Start(len - window))
        .and_then(|_| reader.read_exact(&mut tail))
        .with_context(said)?;
    if tail.last() == Some(&b'\n') {
        return Ok(0);
    }
    let keep = match tail.iter().rposition(|&b| b == b'\n') {
        Some(newline) => len - window + newline as u64 + 1,
        None if window == len => 0,
        None => bail!(
            "{}: what follows its last whole line is longer than a line can be \
             ({MAX_CHAIN_LINE_BYTES} bytes). Nothing was cut",
            path.display()
        ),
    };
    file.set_len(keep)
        .and_then(|()| file.sync_all())
        .with_context(|| format!("could not cut the last line of {}", path.display()))?;
    Ok((len - keep) as usize)
}

/// A chain file taken for one writer alone, before its lines are checked.
/// The two steps are apart so that a writer reads its entries between them:
/// once the file is held, no other writer adds a head over entries this one
/// has not read.
struct Held {
    path: PathBuf,
    file: File,
    dropped: usize,
}

impl Held {
    /// Open the file at `path`, making it when nothing is there, take it for
    /// this writer alone, and drop a last line a crash cut short.
    fn take(path: &Path) -> Result<Self> {
        refuse_writable_by_others(path, "the status log's chain of heads")?;
        let file = open_for_append(path)?;
        match file.try_lock() {
            Ok(()) => {}
            Err(TryLockError::WouldBlock) => bail!(
                "{} is held by another writer of this log: two writers of one log sign two \
                 histories",
                path.display()
            ),
            Err(TryLockError::Error(e)) => {
                return Err(e).with_context(|| format!("could not take {}", path.display()))
            }
        }
        let dropped = drop_torn_tail(&file, path)?;
        Ok(Self {
            path: path.to_path_buf(),
            file,
            dropped,
        })
    }

    /// Check every line under `policy`, for the log `log_id`
    /// ([`verify_reader`]), and give the chain.
    fn check(
        self,
        policy: WitnessPolicy,
        log_id: &[u8; 32],
        visit: impl FnMut(&TreeHead) -> Result<()>,
    ) -> Result<Chain> {
        let Self {
            path,
            file,
            dropped,
        } = self;
        let mut reader = &file;
        reader
            .seek(SeekFrom::Start(0))
            .with_context(|| format!("could not read {}", path.display()))?;
        let report = verify_reader(BufReader::new(reader), &policy, log_id, visit)
            .with_context(|| format!("{}", path.display()))?;
        Ok(Chain {
            path,
            file,
            policy,
            log_id: *log_id,
            heads: report.heads,
            last: report.last,
            dropped,
        })
    }
}

/// The chain of heads of one log, open for its writer. See the module docs.
#[derive(Debug)]
pub struct Chain {
    path: PathBuf,
    /// Open to be added to, and held for this chain alone until it is
    /// dropped.
    file: File,
    policy: WitnessPolicy,
    log_id: [u8; 32],
    heads: u64,
    last: Option<CosignedHead>,
    dropped: usize,
}

impl Chain {
    /// Open the chain at `path` for the writer of the log `log_id`: take the
    /// file for this writer alone, drop a last line a crash cut short, and
    /// check every line under `policy` ([`verify_chain`]). The file is made,
    /// empty, when nothing is there.
    ///
    /// Refused: a file that group or others can write, or a symbolic link in
    /// its place; a chain another writer holds open; and a chain with a line
    /// that does not verify.
    pub fn open(path: &Path, policy: WitnessPolicy, log_id: &[u8; 32]) -> Result<Self> {
        Held::take(path)?.check(policy, log_id, |_| Ok(()))
    }

    /// Add the line for `head`, a head of a larger size than the last line's,
    /// with the consistency proof from that one to it (empty for the first
    /// line). The only way a line is added. The line is checked as
    /// [`verify_chain`] will check it, written in one write and synced to
    /// disk before this returns; a write that fails is undone.
    ///
    /// Refused, with nothing written: a head that does not verify after the
    /// last line, by any rule of the module docs, and a line of more than
    /// [`MAX_CHAIN_LINE_BYTES`].
    pub fn append(&mut self, head: CosignedHead, consistency: Vec<Hash>) -> Result<()> {
        let link = ChainLink {
            head,
            prev_size: self.last_head().map_or(0, |h| h.tree_size),
            consistency,
        };
        let size = link.head.head.tree_size;
        check_link(&link, self.last_head(), &self.policy, &self.log_id)
            .with_context(|| format!("the head at size {size} is not added to {CHAIN_FILE}"))?;
        let mut line = serde_json::to_vec(&link)?;
        if line.len() > MAX_CHAIN_LINE_BYTES {
            bail!(
                "the head at size {size} is not added to {CHAIN_FILE}: its line would be {} \
                 bytes long, over the limit of {MAX_CHAIN_LINE_BYTES}",
                line.len()
            );
        }
        line.push(b'\n');
        write_or_undo(&mut self.file, &line).with_context(|| format!("{}", self.path.display()))?;
        self.heads += 1;
        self.last = Some(link.head);
        Ok(())
    }

    /// How many lines the chain holds.
    pub fn heads(&self) -> u64 {
        self.heads
    }

    /// The head of the last line, with its signatures.
    pub fn last(&self) -> Option<&CosignedHead> {
        self.last.as_ref()
    }

    /// The head of the last line.
    pub fn last_head(&self) -> Option<&TreeHead> {
        self.last.as_ref().map(|c| &c.head)
    }

    /// How many bytes of a last line cut short were dropped when the chain
    /// was opened; 0 when the file ended on a whole line.
    pub fn dropped(&self) -> usize {
        self.dropped
    }

    /// The policy the chain is checked under.
    pub fn policy(&self) -> &WitnessPolicy {
        &self.policy
    }
}

// ---------------------------------------------------------------------------
// The two together
// ---------------------------------------------------------------------------

/// The entries, as `log` holds them, must give at the size of `head` the
/// root `head` was cosigned for.
fn check_entries_give(head: &TreeHead, log: &MerkleLog) -> Result<()> {
    match log.root_at(head.tree_size) {
        Some(root) if root == head.root => Ok(()),
        Some(_) => bail!(
            "{ENTRIES_FILE} no longer gives the root of the cosigned head at size {}: history \
             was rewritten",
            head.tree_size
        ),
        None => bail!(
            "{ENTRIES_FILE} holds {} entries, fewer than the {} a cosigned head covers: history \
             was cut",
            log.size(),
            head.tree_size
        ),
    }
}

/// The tree over `entries`.
fn tree_of(entries: &[Vec<u8>]) -> MerkleLog {
    let mut log = MerkleLog::new();
    for entry in entries {
        log.push(entry);
    }
    log
}

/// A writer's two files, open and in agreement.
#[derive(Debug)]
pub struct WriterFiles {
    /// The chain, held for this writer alone.
    pub chain: Chain,
    /// Every entry of the entries file, in order.
    pub entries: Vec<Vec<u8>>,
    /// The tree over them.
    pub log: MerkleLog,
    /// Where the next read of the entries file starts
    /// ([`read_entries_from`]).
    pub offset: u64,
}

impl WriterFiles {
    /// Open the folder `dir` for the writer of the log `log_id`: make it if
    /// it is missing, take the chain for this writer alone ([`Chain::open`]),
    /// read every entry, and check that the entries give the root of every
    /// head of the chain.
    ///
    /// Refused: what [`Chain::open`] and [`read_entries_from`] refuse; a
    /// folder or an entries file that group or others can write, or a
    /// symbolic link in their place; and entries that no longer give the
    /// root of a head of the chain.
    pub fn open(dir: &Path, policy: WitnessPolicy, log_id: &[u8; 32]) -> Result<Self> {
        refuse_writable_by_others(dir, "the status log's folder")?;
        create_private_dir(dir)?;
        refuse_writable_by_others(&dir.join(ENTRIES_FILE), "the status log's entries file")?;
        // The chain is taken first: from here no other writer adds a head,
        // so no head of the chain covers an entry that is not read below.
        let held = Held::take(&dir.join(CHAIN_FILE))?;
        let (entries, offset) = read_entries_from(dir, 0)?;
        let log = tree_of(&entries);
        let chain = held.check(policy, log_id, |head| check_entries_give(head, &log))?;
        Ok(Self {
            chain,
            entries,
            log,
            offset,
        })
    }
}

/// What [`verify_files`] found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilesReport {
    /// How many heads the chain holds.
    pub heads: u64,
    /// The last of them.
    pub last: Option<TreeHead>,
    /// How many entries the entries file holds.
    pub entries: u64,
    /// How many of them the last head covers.
    pub covered: u64,
}

/// Check the two files of the folder `dir` as anyone may, a writer or not:
/// the chain under `policy` ([`verify_chain`]), every entry read whole
/// ([`read_entries_from`]), and the entries giving the root of every head of
/// the chain. Nothing is changed, nothing is repaired, and no file is held
/// against a writer.
pub fn verify_files(dir: &Path, policy: &WitnessPolicy, log_id: &[u8; 32]) -> Result<FilesReport> {
    let entries = read_entries(dir)?;
    let log = tree_of(&entries);
    let report = verify_chain_with(&dir.join(CHAIN_FILE), policy, log_id, |head| {
        check_entries_give(head, &log)
    })?;
    let last = report.last_head().copied();
    Ok(FilesReport {
        heads: report.heads,
        last,
        entries: log.size(),
        covered: last.map_or(0, |head| head.tree_size),
    })
}

#[cfg(test)]
mod tests {
    use super::super::head::{cosign, sign_head, writer_public_key, WitnessPublicKey};
    use super::super::head::{HEAD_ALGORITHM, HEAD_SIGNATURE_LEN};
    use super::super::hex;
    use super::*;
    use crate::keystore::{KeyRecord, KeyStore, Role, StoredKey};
    use crate::provider;
    use std::fs;

    const LOG: [u8; 32] = [7; 32];
    const T0: u64 = 1_794_000_000_000;
    /// The entries of the tests' log. In the file the first four take 7, 7,
    /// 9 and 8 bytes.
    const E: [&[u8]; 5] = [b"one", b"two", b"three", b"four", b"five"];

    /// A folder of its own under the system's temporary folder, removed
    /// when dropped.
    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            let dir = std::env::temp_dir().join(format!(
                "pqtg-statuslog-store-test-{}",
                uuid::Uuid::new_v4()
            ));
            fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn add(store: &mut KeyStore, role: Role) -> [u8; 32] {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(HEAD_ALGORITHM.sign_algorithm())
            .unwrap();
        let record = KeyRecord {
            algorithm: HEAD_ALGORITHM,
            role,
            created: 1_794_000_000,
            not_after: 1_794_000_000 + 365 * 86_400,
            secret: provider.export_signing_key(&key).unwrap(),
            public,
        };
        store.add(&record).unwrap().fingerprint
    }

    fn tree(entries: &[&[u8]]) -> MerkleLog {
        let mut log = MerkleLog::new();
        for entry in entries {
            log.push(entry);
        }
        log
    }

    /// The consistency proof between two sizes of the log of `entries`.
    fn proof(entries: &[&[u8]], old: u64, new: u64) -> Vec<Hash> {
        tree(entries).consistency_proof(old, new).unwrap()
    }

    fn admitted(_: &[Vec<u8>]) -> Result<()> {
        Ok(())
    }

    fn why<T>(result: Result<T>) -> String {
        match result {
            Ok(_) => panic!("it was not refused"),
            Err(e) => format!("{e:#}"),
        }
    }

    #[cfg(unix)]
    fn mode_of(path: &Path) -> u32 {
        use std::os::unix::fs::PermissionsExt;
        fs::metadata(path).unwrap().permissions().mode() & 0o777
    }

    /// A key store with a writer key and three witness keys, the policy of
    /// a log they run, two of three, and a folder for that log's files.
    struct Bench {
        dir: TempDir,
        store: KeyStore,
        writer: [u8; 32],
        witnesses: [[u8; 32]; 3],
        policy: WitnessPolicy,
    }

    impl Bench {
        fn new() -> Self {
            let dir = TempDir::new();
            let mut store = KeyStore::create(&dir.0.join("keys")).unwrap();
            let writer = add(&mut store, Role::StatusLogWriter);
            let witnesses = [0, 1, 2].map(|_| add(&mut store, Role::StatusLogWitness));
            let policy = {
                let key = |role, print: &[u8; 32]| store.find(role, HEAD_ALGORITHM, print).unwrap();
                let named = witnesses
                    .iter()
                    .enumerate()
                    .map(|(i, print)| {
                        let public = key(Role::StatusLogWitness, print).public.clone();
                        WitnessPublicKey::new(&format!("w{}", i + 1), public).unwrap()
                    })
                    .collect();
                let writer = writer_public_key(key(Role::StatusLogWriter, &writer)).unwrap();
                WitnessPolicy::new(writer, named, 2).unwrap()
            };
            Self {
                dir,
                store,
                writer,
                witnesses,
                policy,
            }
        }

        /// The folder of the log's files; not made here.
        fn folder(&self) -> PathBuf {
            self.dir.0.join("log")
        }

        /// The chain's path, in a folder that is there.
        fn chain_path(&self) -> PathBuf {
            fs::create_dir_all(self.folder()).unwrap();
            self.folder().join(CHAIN_FILE)
        }

        fn writer_key(&self) -> &StoredKey {
            self.store
                .find(Role::StatusLogWriter, HEAD_ALGORITHM, &self.writer)
                .unwrap()
        }

        fn witness_key(&self, i: usize) -> &StoredKey {
            self.store
                .find(Role::StatusLogWitness, HEAD_ALGORITHM, &self.witnesses[i])
                .unwrap()
        }

        /// The head of the log `log_id` over `entries`, dated `at`, signed
        /// by the writer and cosigned by the witnesses `by`.
        fn head_of(
            &self,
            log_id: &[u8; 32],
            entries: &[&[u8]],
            at: u64,
            by: &[usize],
        ) -> CosignedHead {
            let log = tree(entries);
            let head = TreeHead {
                log_id: *log_id,
                tree_size: log.size(),
                root: log.root(),
                timestamp_ms: at,
            };
            let signed = sign_head(self.writer_key(), head).unwrap();
            let cosignatures = by
                .iter()
                .map(|i| cosign(self.witness_key(*i), self.policy.writer(), &signed).unwrap())
                .collect();
            CosignedHead {
                head: signed.head,
                writer_signature: signed.writer_signature,
                cosignatures,
            }
        }

        fn head(&self, entries: &[&[u8]], at: u64, by: &[usize]) -> CosignedHead {
            self.head_of(&LOG, entries, at, by)
        }

        fn open(&self) -> Result<Chain> {
            Chain::open(&self.chain_path(), self.policy.clone(), &LOG)
        }

        fn check(&self) -> Result<ChainReport> {
            verify_chain(&self.chain_path(), &self.policy, &LOG)
        }
    }

    #[test]
    fn entries_are_added_one_record_at_a_time_and_read_back() {
        let dir = TempDir::new();
        let log = dir.0.join("log");
        // No folder yet: an empty log, and reading makes nothing.
        assert_eq!(read_entries(&log).unwrap(), Vec::<Vec<u8>>::new());
        assert_eq!(read_entries_from(&log, 0).unwrap(), (Vec::new(), 0));
        assert!(!log.exists());

        let long = vec![0xa5u8; MAX_ENTRY_BYTES];
        let entries: [&[u8]; 3] = [b"a", b"second entry", &long];
        let mut seen = Vec::new();
        for (i, entry) in entries.iter().enumerate() {
            let index = append_entry(&log, entry, 3, |there| {
                seen.push(there.to_vec());
                Ok(())
            })
            .unwrap();
            assert_eq!(index, i as u64);
        }
        // Whoever admits an entry is shown the entries already there.
        assert_eq!(seen[0], Vec::<Vec<u8>>::new());
        assert_eq!(seen[2], [b"a".to_vec(), b"second entry".to_vec()]);

        // The file: a length on four bytes, most significant first, then
        // the entry, and nothing else.
        let path = log.join(ENTRIES_FILE);
        let bytes = fs::read(&path).unwrap();
        let mut expected = vec![0, 0, 0, 1, b'a', 0, 0, 0, 12];
        expected.extend_from_slice(b"second entry");
        expected.extend_from_slice(&[0, 1, 0, 0]);
        expected.extend_from_slice(&long);
        assert_eq!(bytes, expected);
        assert_eq!(read_entries(&log).unwrap(), entries.map(<[u8]>::to_vec));

        // A reader goes on from where it stopped.
        let end = bytes.len() as u64;
        assert_eq!(
            read_entries_from(&log, 5).unwrap(),
            (vec![b"second entry".to_vec(), long.clone()], end)
        );
        assert_eq!(read_entries_from(&log, end).unwrap(), (Vec::new(), end));

        // Made for their owner alone.
        #[cfg(unix)]
        assert_eq!((mode_of(&log), mode_of(&path)), (0o700, 0o600));
    }

    #[test]
    fn what_is_refused_is_not_added_and_the_file_stays_as_it_was() {
        let dir = TempDir::new();
        let log = dir.0.join("log");
        // An entry that is not one is refused before anything is made.
        assert!(why(append_entry(&log, b"", 9, admitted)).contains("an entry of no byte"));
        let long = vec![1u8; MAX_ENTRY_BYTES + 1];
        assert!(why(append_entry(&log, &long, 9, admitted))
            .contains("an entry of 65537 bytes is not added: the limit is 65536"));
        assert!(!log.exists());

        append_entry(&log, b"one", 9, admitted).unwrap();
        append_entry(&log, b"two", 9, admitted).unwrap();
        let path = log.join(ENTRIES_FILE);
        let before = fs::read(&path).unwrap();
        for bad in [&b""[..], &long] {
            assert!(append_entry(&log, bad, 9, admitted).is_err());
        }
        // What the caller refuses, on what is there.
        let twice = append_entry(&log, b"two", 9, |there| {
            if there.iter().any(|e| e == b"two") {
                bail!("this entry is in the log already");
            }
            Ok(())
        });
        assert!(why(twice).contains("this entry is in the log already"));
        // A full log, which asks nobody.
        let full = append_entry(&log, b"three", 2, |_| panic!("a full log asks nobody"));
        assert!(why(full).contains(
            "the log is full: it holds 2 entries, the most its configuration allows (2)"
        ));
        assert_eq!(fs::read(&path).unwrap(), before);
        // With room for one more, the same entry is added.
        assert_eq!(append_entry(&log, b"three", 3, admitted).unwrap(), 2);
        assert_eq!(read_entries(&log).unwrap().len(), 3);
    }

    #[test]
    fn adders_at_the_same_time_take_turns() {
        let dir = TempDir::new();
        let log = dir.0.join("log");
        const ADDERS: usize = 8;
        const EACH: usize = 25;
        let added: Vec<(u64, Vec<u8>)> = std::thread::scope(|scope| {
            let adders: Vec<_> = (0..ADDERS)
                .map(|adder| {
                    let log = &log;
                    scope.spawn(move || {
                        (0..EACH)
                            .map(|i| {
                                let entry = format!("adder {adder}, entry {i}").into_bytes();
                                // Under the lock, what an adder is shown is
                                // the log as it is when its entry goes in.
                                let mut shown = 0;
                                let index = append_entry(log, &entry, 1_000, |there| {
                                    shown = there.len() as u64;
                                    Ok(())
                                })
                                .unwrap();
                                assert_eq!(index, shown);
                                (index, entry)
                            })
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            adders
                .into_iter()
                .flat_map(|adder| adder.join().unwrap())
                .collect()
        });
        // Every index once, and each entry where its adder was told it is.
        let entries = read_entries(&log).unwrap();
        assert_eq!(entries.len(), ADDERS * EACH);
        let mut by_index = added;
        by_index.sort();
        for (place, (index, entry)) in by_index.iter().enumerate() {
            assert_eq!(*index, place as u64);
            assert_eq!(&entries[place], entry);
        }
    }

    #[test]
    fn a_damaged_entries_file_is_refused_where_it_is_damaged() {
        let dir = TempDir::new();
        let log = dir.0.join("log");
        append_entry(&log, b"one", 9, admitted).unwrap();
        append_entry(&log, b"two", 9, admitted).unwrap();
        let path = log.join(ENTRIES_FILE);
        let good = fs::read(&path).unwrap();
        assert_eq!(good.len(), 14);
        let refused = |bytes: &[u8], what: &str| {
            fs::write(&path, bytes).unwrap();
            let read = why(read_entries(&log));
            assert!(read.contains(what), "expected `{what}` in: {read}");
            // Nothing is added to a file that does not read whole.
            let added = why(append_entry(&log, b"x", 9, |_| panic!("nobody is asked")));
            assert!(added.contains(what), "expected `{what}` in: {added}");
            assert_eq!(fs::read(&path).unwrap(), bytes);
        };
        let with = |tail: &[u8]| [&good[..], tail].concat();
        // Cut in an entry, and in a length.
        refused(&good[..13], "ends with a record cut short, at byte 7");
        refused(&good[..9], "ends with a record cut short, at byte 7");
        refused(
            &with(&[0, 0, 0, 5, b'f']),
            "ends with a record cut short, at byte 14",
        );
        // A length of zero, which is also what a tail of zeros reads as.
        refused(
            &with(&[0, 0, 0, 0]),
            "the record at byte 14 says it holds no byte",
        );
        refused(
            &with(&[0; 64]),
            "the record at byte 14 says it holds no byte",
        );
        // A length over the limit, and one at the limit with nothing after.
        refused(
            &with(&[0, 1, 0, 1, 9]),
            "the record at byte 14 says it holds 65537 bytes, over the limit of 65536",
        );
        refused(
            &with(&[0, 1, 0, 0, 9]),
            "ends with a record cut short, at byte 14",
        );

        // A file shorter than a reader left it, and a file that is gone.
        fs::write(&path, &good).unwrap();
        assert_eq!(read_entries_from(&log, 14).unwrap(), (Vec::new(), 14));
        assert!(why(read_entries_from(&log, 15))
            .contains("shrank from 15 to 14 bytes: history was cut"));
        fs::remove_file(&path).unwrap();
        assert!(why(read_entries_from(&log, 14))
            .contains("is gone, and it held 14 bytes: history was cut"));
        assert_eq!(read_entries_from(&log, 0).unwrap(), (Vec::new(), 0));
    }

    /// A file in memory that takes `room` bytes and then fails, as a full
    /// disk does; its sync fails `sync_failures` times; its cut fails when
    /// told to.
    struct Failing {
        bytes: Vec<u8>,
        room: usize,
        sync_failures: usize,
        cut_fails: bool,
        cuts: Vec<u64>,
    }

    impl Failing {
        fn holding(bytes: &[u8]) -> Self {
            Self {
                bytes: bytes.to_vec(),
                room: usize::MAX,
                sync_failures: 0,
                cut_fails: false,
                cuts: Vec::new(),
            }
        }
    }

    impl Appended for Failing {
        fn length(&mut self) -> std::io::Result<u64> {
            Ok(self.bytes.len() as u64)
        }

        fn put(&mut self, bytes: &[u8]) -> std::io::Result<()> {
            let fits = bytes.len().min(self.room);
            self.bytes.extend_from_slice(&bytes[..fits]);
            self.room -= fits;
            if fits < bytes.len() {
                return Err(std::io::Error::other("no space left"));
            }
            Ok(())
        }

        fn sync(&mut self) -> std::io::Result<()> {
            if self.sync_failures > 0 {
                self.sync_failures -= 1;
                return Err(std::io::Error::other("the disk said no"));
            }
            Ok(())
        }

        fn cut_to(&mut self, len: u64) -> std::io::Result<()> {
            self.cuts.push(len);
            if self.cut_fails {
                return Err(std::io::Error::other("no cutting either"));
            }
            self.bytes.truncate(len as usize);
            Ok(())
        }
    }

    #[test]
    fn a_write_that_fails_is_undone() {
        let whole = b"0123456789";
        // It fits: nothing is cut.
        let mut file = Failing::holding(whole);
        write_or_undo(&mut file, b"abcd").unwrap();
        assert_eq!(file.bytes, b"0123456789abcd");
        assert!(file.cuts.is_empty());

        // The disk fills in the middle of what is added: the piece goes.
        let mut file = Failing {
            room: 2,
            ..Failing::holding(whole)
        };
        let said = why(write_or_undo(&mut file, b"abcd"));
        assert!(
            said.contains(
                "nothing was added (no space left): the file is as it was, 10 bytes long"
            ),
            "{said}"
        );
        assert_eq!(
            (file.bytes.as_slice(), file.cuts.as_slice()),
            (&whole[..], &[10][..])
        );

        // It was written and the sync failed: undone as well.
        let mut file = Failing {
            sync_failures: 1,
            ..Failing::holding(whole)
        };
        let said = why(write_or_undo(&mut file, b"abcd"));
        assert!(
            said.contains("nothing was added (the disk said no)"),
            "{said}"
        );
        assert_eq!(
            (file.bytes.as_slice(), file.cuts.as_slice()),
            (&whole[..], &[10][..])
        );

        // The cut fails too, or its sync: said, with what may be left.
        for (cut_fails, sync_failures) in [(true, 0), (false, 2)] {
            let mut file = Failing {
                room: 2,
                cut_fails,
                sync_failures,
                ..Failing::holding(whole)
            };
            let said = why(write_or_undo(&mut file, b"abcd"));
            assert!(
                said.contains("the file could not be cut back to 10 bytes")
                    && said.contains("it may end with a piece of what was being added"),
                "{said}"
            );
            assert_eq!(file.cuts, [10]);
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_folder_or_a_file_that_others_can_write_is_refused() {
        use std::os::unix::fs::PermissionsExt;
        let b = Bench::new();
        let log = b.folder();
        append_entry(&log, b"one", 9, admitted).unwrap();
        drop(b.open().unwrap());
        let (entries, chain) = (log.join(ENTRIES_FILE), log.join(CHAIN_FILE));
        let set = |path: &Path, mode: u32| {
            fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap()
        };
        let adding = || why(append_entry(&log, b"x", 9, |_| panic!("nobody is asked")));
        let opening = || why(WriterFiles::open(&log, b.policy.clone(), &LOG));
        let both = |what: &str| {
            for said in [adding(), opening()] {
                assert!(said.contains(what), "expected `{what}` in: {said}");
            }
        };

        // The folder.
        set(&log, 0o720);
        both("the status log's folder");
        both("has mode 720: group or others can write it");
        set(&log, 0o702);
        both("has mode 702");
        // The entries.
        set(&log, 0o700);
        set(&entries, 0o620);
        both("the status log's entries file");
        set(&entries, 0o606);
        both("has mode 606");
        set(&entries, 0o600);
        // The chain, which adding an entry does not look at.
        set(&chain, 0o660);
        assert!(opening().contains("the status log's chain of heads"));
        assert!(why(b.open()).contains("has mode 660"));
        set(&chain, 0o600);

        // Others may read all three: the log holds no secret.
        set(&log, 0o755);
        set(&entries, 0o644);
        set(&chain, 0o644);
        drop(WriterFiles::open(&log, b.policy.clone(), &LOG).unwrap());

        // A symbolic link in the place of a file, and of the folder.
        for file in [&entries, &chain] {
            let real = file.with_extension("real");
            fs::rename(file, &real).unwrap();
            std::os::unix::fs::symlink(&real, file).unwrap();
            assert!(opening().contains("is a symbolic link"));
            fs::remove_file(file).unwrap();
            fs::rename(&real, file).unwrap();
        }
        let linked = b.dir.0.join("linked");
        std::os::unix::fs::symlink(&log, &linked).unwrap();
        for said in [
            why(append_entry(&linked, b"x", 9, admitted)),
            why(WriterFiles::open(&linked, b.policy.clone(), &LOG)),
        ] {
            assert!(
                said.contains("the status log's folder") && said.contains("is a symbolic link")
            );
        }
        // Through all of it nothing was added.
        assert_eq!(read_entries(&log).unwrap(), [b"one".to_vec()]);
        assert_eq!(b.check().unwrap().heads, 0);
    }

    #[test]
    fn a_chain_grows_by_heads_that_follow_and_is_read_back() {
        let b = Bench::new();
        let path = b.chain_path();
        // No file is an empty chain for whoever checks, and checking makes
        // none. A writer makes it, empty.
        assert_eq!(
            b.check().unwrap(),
            ChainReport {
                heads: 0,
                last: None
            }
        );
        assert!(!path.exists());
        let mut chain = b.open().unwrap();
        assert_eq!((chain.heads(), chain.last(), chain.dropped()), (0, None, 0));
        assert_eq!(fs::read(&path).unwrap(), b"");

        let one = b.head(&E[..1], T0, &[0, 1]);
        let three = b.head(&E[..3], T0 + 5, &[1, 2]);
        // Dated the same instant as the head before: time did not go back.
        let four = b.head(&E[..4], T0 + 5, &[0, 1, 2]);
        chain.append(one.clone(), Vec::new()).unwrap();
        chain.append(three.clone(), proof(&E, 1, 3)).unwrap();
        chain.append(four.clone(), proof(&E, 3, 4)).unwrap();
        assert_eq!((chain.heads(), chain.last()), (3, Some(&four)));
        assert_eq!(chain.last_head(), Some(&four.head));

        // The file: a line per head, each the JSON of its link, in the
        // order of its fields, and a newline.
        let text = fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = text.split_inclusive('\n').collect();
        assert_eq!(lines.len(), 3);
        let second = ChainLink {
            head: three.clone(),
            prev_size: 1,
            consistency: proof(&E, 1, 3),
        };
        assert_eq!(
            lines[1],
            format!("{}\n", serde_json::to_string(&second).unwrap())
        );
        assert!(lines[1].starts_with(&format!(
            "{{\"head\":{{\"head\":{{\"log_id\":\"{}\",\"tree_size\":3,\"root\":\"",
            hex(&LOG)
        )));
        assert!(lines[1].contains(&format!(
            "\"prev_size\":1,\"consistency\":[\"{}\"",
            hex(&second.consistency[0])
        )));
        assert!(lines[0].ends_with("\"prev_size\":0,\"consistency\":[]}\n"));
        assert_eq!(three.writer_signature.len(), HEAD_SIGNATURE_LEN);
        assert!(lines.iter().all(|l| l.len() < MAX_CHAIN_LINE_BYTES / 8));
        #[cfg(unix)]
        assert_eq!(mode_of(&path), 0o600);

        // Read back: by anyone, and by the writer when it starts again.
        let report = b.check().unwrap();
        assert_eq!((report.heads, report.last_head()), (3, Some(&four.head)));
        assert_eq!(report.last, Some(four.clone()));
        drop(chain);
        let again = b.open().unwrap();
        assert_eq!(
            (again.heads(), again.last(), again.dropped()),
            (3, Some(&four), 0)
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), text);
    }

    #[test]
    fn a_head_that_does_not_follow_is_not_added() {
        let b = Bench::new();
        let path = b.chain_path();
        let mut chain = b.open().unwrap();
        let refused = |chain: &mut Chain, head: CosignedHead, proof: Vec<Hash>, what: &str| {
            let before = fs::read(&path).unwrap();
            let (heads, last) = (chain.heads(), chain.last().cloned());
            let said = why(chain.append(head, proof));
            assert!(said.contains(what), "expected `{what}` in: {said}");
            assert_eq!(fs::read(&path).unwrap(), before, "{what}");
            assert_eq!(
                (chain.heads(), chain.last().cloned()),
                (heads, last),
                "{what}"
            );
        };

        // The first line: from the empty log, which needs no proof and takes
        // none, to a log that holds something.
        let two = b.head(&E[..2], T0, &[0, 1]);
        refused(
            &mut chain,
            two.clone(),
            vec![[1; 32]],
            "its consistency proof from size 0 to size 2 does not verify",
        );
        refused(
            &mut chain,
            b.head(&[], T0, &[0, 1]),
            Vec::new(),
            "the log did not grow: size 0 after size 0",
        );
        chain.append(two.clone(), Vec::new()).unwrap();

        let four = b.head(&E[..4], T0 + 10, &[0, 2]);
        let good = proof(&E, 2, 4);
        // Rule 2: another log's head, signed and cosigned by the same keys.
        refused(
            &mut chain,
            b.head_of(&[8; 32], &E[..4], T0 + 10, &[0, 2]),
            good.clone(),
            "the head at size 4 is not added to heads.jsonl: its head is of another log",
        );
        // Rule 3: the writer's signature, then two witnesses, counted once
        // each.
        let mut redated = four.clone();
        redated.head.timestamp_ms += 1;
        refused(
            &mut chain,
            redated,
            good.clone(),
            "its head is not believed: the writer's signature does not verify",
        );
        let alone = b.head(&E[..4], T0 + 10, &[2]);
        let mut twice = alone.clone();
        twice.cosignatures.push(twice.cosignatures[0].clone());
        for head in [alone, twice] {
            refused(
                &mut chain,
                head,
                good.clone(),
                "its head is not believed: 1 distinct valid cosignature(s), 2 needed",
            );
        }
        // Rule 5: a line per new size.
        refused(
            &mut chain,
            b.head(&E[..2], T0 + 10, &[0, 1]),
            Vec::new(),
            "the log did not grow: size 2 after size 2",
        );
        refused(
            &mut chain,
            b.head(&E[..1], T0 + 10, &[0, 1]),
            Vec::new(),
            "the log did not grow: size 1 after size 2",
        );
        // Rule 6.
        refused(
            &mut chain,
            b.head(&E[..4], T0 - 1, &[0, 1]),
            good.clone(),
            "it is dated before the head before it",
        );
        // Rule 7: no proof, the proof of another step, one element more,
        // and a log of the same size whose first entry is another.
        let mut longer = good.clone();
        longer.push([0; 32]);
        for bad in [Vec::new(), proof(&E, 3, 4), longer] {
            refused(
                &mut chain,
                four.clone(),
                bad,
                "its consistency proof from size 2 to size 4 does not verify",
            );
        }
        let other: [&[u8]; 4] = [b"ONE", b"two", b"three", b"four"];
        refused(
            &mut chain,
            b.head(&other, T0 + 10, &[0, 1]),
            proof(&other, 2, 4),
            "its consistency proof from size 2 to size 4 does not verify",
        );
        // The head that follows is added.
        chain.append(four.clone(), good).unwrap();
        assert_eq!((chain.heads(), chain.last()), (2, Some(&four)));

        // A head that is believed, and whose line would be longer than a
        // line can be.
        let mut heavy = b.head(&E[..5], T0 + 20, &[0, 1]);
        let more = heavy.cosignatures[0].clone();
        heavy.cosignatures.extend(std::iter::repeat_n(more, 60));
        assert!(b.policy.check(&heavy).is_ok());
        refused(
            &mut chain,
            heavy,
            proof(&E, 4, 5),
            "bytes long, over the limit of 262144",
        );
    }

    #[test]
    fn a_chain_file_that_was_changed_is_refused_at_its_line() {
        let b = Bench::new();
        let path = b.chain_path();
        let mut chain = b.open().unwrap();
        chain
            .append(b.head(&E[..1], T0, &[0, 1]), Vec::new())
            .unwrap();
        chain
            .append(b.head(&E[..3], T0 + 1, &[0, 1]), proof(&E, 1, 3))
            .unwrap();
        chain
            .append(b.head(&E[..4], T0 + 2, &[0, 1]), proof(&E, 3, 4))
            .unwrap();
        drop(chain);
        let good = fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = good.split_inclusive('\n').collect();
        let refused = |text: &str, what: &str| {
            fs::write(&path, text).unwrap();
            let checked = why(b.check());
            assert!(checked.contains(what), "expected `{what}` in: {checked}");
            // The writer does not start on it either, and leaves it be.
            let opened = why(b.open());
            assert!(opened.contains(what), "expected `{what}` in: {opened}");
            assert_eq!(fs::read_to_string(&path).unwrap(), text);
        };

        // Rule 4: a line taken out, two lines changed over, a line twice.
        refused(
            &[lines[1], lines[2]].concat(),
            "heads.jsonl line 1 (tree size 3) does not verify: it says the head before it is at \
             size 1, and that head is at size 0",
        );
        refused(
            &[lines[0], lines[2]].concat(),
            "heads.jsonl line 2 (tree size 4) does not verify: it says the head before it is at \
             size 3, and that head is at size 1",
        );
        refused(
            &[lines[0], lines[2], lines[1]].concat(),
            "heads.jsonl line 2 (tree size 4)",
        );
        refused(
            &[lines[0], lines[0]].concat(),
            "heads.jsonl line 2 (tree size 1) does not verify: it says the head before it is at \
             size 0, and that head is at size 1",
        );
        // What a line says of the line before, rewritten to fit: its proof
        // no longer does.
        let patched = lines[2].replacen("\"prev_size\":3", "\"prev_size\":1", 1);
        assert_ne!(patched, lines[2]);
        refused(
            &[lines[0], &patched].concat(),
            "heads.jsonl line 2 (tree size 4) does not verify: its consistency proof from size 1 \
             to size 4 does not verify",
        );

        // Not a line of the chain: other text, an empty line, a field more,
        // a proof element in capitals.
        refused(
            &[lines[0], "not a line\n", lines[1]].concat(),
            "heads.jsonl line 2 is not a line of the chain",
        );
        refused(
            &[lines[0], "\n", lines[1]].concat(),
            "heads.jsonl line 2 is not a line of the chain",
        );
        refused(
            &lines[0].replacen("{\"head\":", "{\"more\":1,\"head\":", 1),
            "heads.jsonl line 1 is not a line of the chain",
        );
        let element = hex(&proof(&E, 1, 3)[0]);
        let capitals = lines[1].replacen(&element, &element.to_uppercase(), 1);
        assert_ne!(capitals, lines[1]);
        refused(
            &[lines[0], &capitals].concat(),
            "heads.jsonl line 2 is not a line of the chain (a proof element is not 64 lowercase \
             hex digits",
        );
        // A proof of more elements than a proof can have.
        let at = lines[1].find("\"consistency\":[").unwrap();
        let many = vec![format!("\"{element}\""); MAX_PROOF_LEN + 1].join(",");
        refused(
            &format!(
                "{}{}\"consistency\":[{many}]}}\n",
                lines[0],
                &lines[1][..at]
            ),
            "heads.jsonl line 2 is not a line of the chain (a proof of 65 elements, more than 64",
        );
        // Rule 1: the same link, written another way.
        let one_way = "is not written the one way a line is written";
        refused(
            &lines[0].replacen("{\"head\":", "{ \"head\":", 1),
            &format!("heads.jsonl line 1 {one_way}"),
        );
        refused(&lines[0].replacen("}\n", "} \n", 1), one_way);
        let end = ",\"prev_size\":0,\"consistency\":[]}\n";
        let middle = lines[0]
            .strip_prefix("{\"head\":")
            .and_then(|l| l.strip_suffix(end))
            .unwrap();
        refused(
            &format!("{{\"prev_size\":0,\"head\":{middle},\"consistency\":[]}}\n"),
            one_way,
        );
        // A line longer than a line can be.
        refused(
            &format!("{}{}\n", lines[0], "x".repeat(MAX_CHAIN_LINE_BYTES + 1)),
            "heads.jsonl line 2 is longer than 262144 bytes",
        );

        // The file as it was verifies: under its policy and for its log.
        fs::write(&path, &good).unwrap();
        assert_eq!(b.check().unwrap().heads, 3);
        let all_three =
            WitnessPolicy::new(b.policy.writer().clone(), b.policy.witnesses().to_vec(), 3)
                .unwrap();
        assert!(why(verify_chain(&path, &all_three, &LOG)).contains(
            "heads.jsonl line 1 (tree size 1) does not verify: its head is not believed: 2 \
             distinct valid cosignature(s), 3 needed"
        ));
        assert!(why(verify_chain(&path, &b.policy, &[9; 32])).contains(
            "heads.jsonl line 1 (tree size 1) does not verify: its head is of another log"
        ));
    }

    #[test]
    fn a_last_line_cut_short_is_dropped_and_nothing_else_is() {
        let b = Bench::new();
        let path = b.chain_path();
        let three = b.head(&E[..3], T0 + 1, &[0, 1]);
        let mut chain = b.open().unwrap();
        chain
            .append(b.head(&E[..1], T0, &[0, 1]), Vec::new())
            .unwrap();
        chain.append(three.clone(), proof(&E, 1, 3)).unwrap();
        drop(chain);
        let good = fs::read(&path).unwrap();
        let first = good.iter().position(|&b| b == b'\n').unwrap() + 1;

        // Cut in the second line, and just before its newline.
        for cut in [first + 100, good.len() - 1] {
            fs::write(&path, &good[..cut]).unwrap();
            // Whoever only checks is told, and changes nothing.
            assert!(why(b.check()).contains("heads.jsonl ends with a line cut short (line 2)"));
            assert_eq!(fs::read(&path).unwrap().len(), cut);
            // The writer drops the piece, says how much, and goes on from
            // the line before.
            let mut chain = b.open().unwrap();
            assert_eq!((chain.heads(), chain.dropped()), (1, cut - first));
            assert_eq!(fs::read(&path).unwrap(), &good[..first]);
            // The head that was lost is added again.
            chain.append(three.clone(), proof(&E, 1, 3)).unwrap();
            drop(chain);
            assert_eq!(fs::read(&path).unwrap(), good);
        }
        // A file that is one line cut short becomes an empty chain.
        fs::write(&path, &good[..first - 1]).unwrap();
        let chain = b.open().unwrap();
        assert_eq!((chain.heads(), chain.dropped()), (0, first - 1));
        drop(chain);
        assert_eq!(fs::read(&path).unwrap(), b"");

        // A whole file is left as it is.
        fs::write(&path, &good).unwrap();
        let chain = b.open().unwrap();
        assert_eq!((chain.heads(), chain.dropped()), (2, 0));
        drop(chain);
        assert_eq!(fs::read(&path).unwrap(), good);

        // What follows the last whole line is as long as a line can be: it
        // may be a line cut short, and it is dropped.
        let with = |more: usize| [&good[..], &vec![b'x'; more]].concat();
        fs::write(&path, with(MAX_CHAIN_LINE_BYTES)).unwrap();
        let chain = b.open().unwrap();
        assert_eq!((chain.heads(), chain.dropped()), (2, MAX_CHAIN_LINE_BYTES));
        drop(chain);
        assert_eq!(fs::read(&path).unwrap(), good);
        // One byte more and it is not a line cut short: refused, and
        // nothing is cut.
        let odd = with(MAX_CHAIN_LINE_BYTES + 1);
        fs::write(&path, &odd).unwrap();
        let said = why(b.open());
        assert!(
            said.contains("is longer than a line can be") && said.contains("Nothing was cut"),
            "{said}"
        );
        assert_eq!(fs::read(&path).unwrap(), odd);
    }

    #[test]
    fn a_second_writer_of_the_same_chain_is_refused() {
        let b = Bench::new();
        let first = b.open().unwrap();
        let held = "is held by another writer of this log";
        assert!(why(b.open()).contains(held));
        assert!(why(WriterFiles::open(&b.folder(), b.policy.clone(), &LOG)).contains(held));
        // Checking is not writing, and neither is adding an entry.
        assert_eq!(b.check().unwrap().heads, 0);
        assert_eq!(append_entry(&b.folder(), b"one", 9, admitted).unwrap(), 0);
        // Once the first writer is gone the next one is let in.
        drop(first);
        drop(b.open().unwrap());
    }

    #[test]
    fn the_entries_must_give_the_root_of_every_head_of_the_chain() {
        let b = Bench::new();
        let dir = b.folder();
        // A folder that is not there is made, for its owner alone, with an
        // empty chain.
        let files = WriterFiles::open(&dir, b.policy.clone(), &LOG).unwrap();
        assert_eq!(
            (
                files.chain.heads(),
                files.entries.len(),
                files.log.size(),
                files.offset
            ),
            (0, 0, 0, 0)
        );
        #[cfg(unix)]
        assert_eq!(mode_of(&dir), 0o700);
        drop(files);

        for entry in &E[..4] {
            append_entry(&dir, entry, 9, admitted).unwrap();
        }
        let mut files = WriterFiles::open(&dir, b.policy.clone(), &LOG).unwrap();
        assert_eq!(
            files.entries,
            E[..4].iter().map(|e| e.to_vec()).collect::<Vec<_>>()
        );
        assert_eq!((files.log.root(), files.offset), (tree(&E[..4]).root(), 31));
        let three = b.head(&E[..3], T0 + 1, &[0, 1]);
        files
            .chain
            .append(b.head(&E[..1], T0, &[0, 1]), Vec::new())
            .unwrap();
        let grew = files.log.consistency_proof(1, 3).unwrap();
        files.chain.append(three.clone(), grew).unwrap();
        drop(files);

        // Anyone checks the two files. The fourth entry is one no head
        // covers yet.
        let whole = FilesReport {
            heads: 2,
            last: Some(three.head),
            entries: 4,
            covered: 3,
        };
        assert_eq!(verify_files(&dir, &b.policy, &LOG).unwrap(), whole);

        let path = dir.join(ENTRIES_FILE);
        let good = fs::read(&path).unwrap();
        let refused = |bytes: &[u8], what: &str| {
            fs::write(&path, bytes).unwrap();
            for said in [
                why(verify_files(&dir, &b.policy, &LOG)),
                why(WriterFiles::open(&dir, b.policy.clone(), &LOG)),
            ] {
                assert!(said.contains(what), "expected `{what}` in: {said}");
            }
            assert_eq!(fs::read(&path).unwrap(), bytes);
        };
        // The entries cut below what a head covers.
        refused(
            &good[..14],
            "heads.jsonl line 2 (tree size 3) does not verify: entries.bin holds 2 entries, fewer \
             than the 3 a cosigned head covers: history was cut",
        );
        refused(
            b"",
            "heads.jsonl line 1 (tree size 1) does not verify: entries.bin holds 0 entries, fewer \
             than the 1 a cosigned head covers: history was cut",
        );
        // An entry changed: one the first head covers, and one only the
        // second does.
        let flip = |at: usize| {
            let mut bytes = good.clone();
            bytes[at] ^= 1;
            bytes
        };
        refused(
            &flip(4),
            "heads.jsonl line 1 (tree size 1) does not verify: entries.bin no longer gives the \
             root of the cosigned head at size 1: history was rewritten",
        );
        refused(
            &flip(11),
            "heads.jsonl line 2 (tree size 3) does not verify: entries.bin no longer gives the \
             root of the cosigned head at size 3: history was rewritten",
        );
        // The fourth entry is under no head: nothing here vouches for it.
        fs::write(&path, flip(30)).unwrap();
        assert_eq!(verify_files(&dir, &b.policy, &LOG).unwrap(), whole);

        // The files as they were: the writer starts, holds the chain, and
        // reads on from where it was when an entry is added.
        fs::write(&path, &good).unwrap();
        let files = WriterFiles::open(&dir, b.policy.clone(), &LOG).unwrap();
        assert_eq!((files.chain.heads(), files.chain.last()), (2, Some(&three)));
        assert_eq!(append_entry(&dir, E[4], 9, admitted).unwrap(), 4);
        assert_eq!(
            read_entries_from(&dir, files.offset).unwrap(),
            (vec![E[4].to_vec()], 39)
        );
    }
}
