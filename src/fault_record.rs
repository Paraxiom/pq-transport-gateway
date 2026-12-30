//! The signing fault record: a file on disk that keeps PQTG stopped after a
//! signing fault, across restarts and reboots, until someone removes it by
//! hand.
//!
//! The process stops on a signing fault (`src/signing.rs`, exit code 86),
//! but a supervisor that starts the service at boot starts it again after a
//! reboot, and on a host whose journal lives in memory the reboot also erases
//! the only trace of the fault. So when the environment variable
//! `PQTG_FAULT_RECORD` names a file, the response to a fault writes a
//! plain-text record there before the process exits, and the binary refuses
//! to start while a record exists (`signing::check_fault_record_at_startup`).
//! The variable only names where the record goes: it cannot set the latch or
//! stop a running process, and unset or empty it changes nothing.
//!
//! This module holds the file work only: reading the variable, writing a
//! record, finding one, and describing one for a log line. What happens
//! around it (the latch, the log line, the exit) is in `src/signing.rs`.
//!
//! Names. The record is `<path>`, the path the variable names. When anything
//! already exists there, the record goes beside it, as `<path>.1`, then
//! `<path>.2` and so on up to `<path>.99`: an existing record is never
//! overwritten. The temporary file is `<path>.tmp-<process id>-<random>`.
//! The startup check refuses on any entry of the folder whose name starts
//! with the record's name, whatever it is (a file, a folder, a symbolic link
//! even to nowhere), so a record written beside another and a temporary file
//! that a crash left behind block the start too. That is the rule the board
//! kit's unit applies as well (`ConditionPathExistsGlob=!<path>*`), and it
//! is why the record belongs in a folder of its own.
//!
//! How a record is written ([`write`]):
//!
//! 1. a temporary file in the record's folder, created new with mode 0600,
//!    which never follows or replaces anything already at that name (a
//!    symbolic link included);
//! 2. the text, then a sync of the file (`sync_all`);
//! 3. a hard link from the temporary name to the first free final name. A
//!    hard link fails on any existing name, a symbolic link included, and
//!    never follows it, so it is a rename that cannot overwrite (`rename(2)`
//!    would replace an existing record);
//! 4. the temporary name removed;
//! 5. a sync of the folder, so that the new name is on disk.
//!
//! The record keeps PQTG stopped by being there; its text is for the
//! operator. So a failure in step 2 is reported but does not stop steps 3 to
//! 5: a record whose text could not be written still blocks the start. When
//! no final name can be linked (every one up to `.99` is taken, or the file
//! system has no hard links), the file stays under its temporary name, which
//! blocks the start just the same.
//!
//! A record that cannot be written keeps nothing stopped. So the startup
//! check also proves, when no record is there, that a record could be
//! written ([`probe`]): it creates a small file in the record's folder,
//! under a name that cannot start with the record's name, and removes it
//! again. And [`configured`] refuses a record name so long that its
//! temporary name would not fit in a file name.

use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

/// The environment variable that names the record file.
pub const FAULT_RECORD_ENV: &str = "PQTG_FAULT_RECORD";

/// The first line of every record. Only an entry that begins with it has
/// its text shown in a log line.
pub(crate) const RECORD_HEADER: &str = "PQTG signing fault record";

/// The highest suffix tried for a record beside an existing one.
pub(crate) const MAX_SUFFIX: u32 = 99;

/// The longest file name, in bytes, on the file systems PQTG runs on
/// (`NAME_MAX` on Linux and macOS).
const NAME_MAX: usize = 255;

/// What a temporary name adds to the record's name, at its longest:
/// `.tmp-`, a process id of up to 10 digits, `-` and 32 hexadecimal digits.
/// The `.99` of a record beside another is shorter.
const TEMP_SUFFIX_MAX: usize = ".tmp-".len() + 10 + 1 + 32;

/// How many temporary names the writer tries before it gives up. Each is
/// random, so a second one is needed only if something was planted at the
/// first.
const TEMP_TRIES: usize = 3;

/// At most this much of a record is read to describe it in a log line.
const PREVIEW_BYTES: u64 = 4096;

/// At most this many of its lines, empty ones left out.
const PREVIEW_LINES: usize = 12;

/// What `PQTG_FAULT_RECORD` holds: `Ok(None)` when it is unset or empty, the
/// path when it is an absolute path to a file whose temporary names fit in a
/// file name, and why not otherwise.
pub(crate) fn configured(value: Option<&OsStr>) -> Result<Option<PathBuf>, String> {
    let Some(value) = value.filter(|v| !v.is_empty()) else {
        return Ok(None);
    };
    let path = PathBuf::from(value);
    if !path.is_absolute() {
        return Err(format!(
            "is {}, which is not an absolute path",
            one_line(&path.to_string_lossy())
        ));
    }
    match (path.parent(), path.file_name()) {
        (Some(_), Some(name)) if name.len() + TEMP_SUFFIX_MAX > NAME_MAX => Err(format!(
            "is {}, whose file name is {} bytes long: with the {TEMP_SUFFIX_MAX} bytes a \
             temporary name adds, a record could not be written under a file name of at most \
             {NAME_MAX} bytes",
            one_line(&path.to_string_lossy()),
            name.len()
        )),
        (Some(_), Some(_)) => Ok(Some(path)),
        _ => Err(format!(
            "is {}, which does not name a file in a folder",
            one_line(&path.to_string_lossy())
        )),
    }
}

/// The name of the file [`probe`] makes in the record's folder: one that
/// cannot start with the record's name, whose first byte it never shares,
/// so that a probe a crash left behind is never taken for a record.
pub(crate) fn probe_name(record_name: &OsStr) -> OsString {
    let lead = if record_name.as_bytes().first() == Some(&b'.') {
        "~"
    } else {
        "."
    };
    OsString::from(format!(
        "{lead}pqtg-write-check-{}-{}",
        std::process::id(),
        uuid::Uuid::new_v4().simple()
    ))
}

/// Prove that a record could be written for the record path `path`: create
/// a new file in its folder (named by [`probe_name`], created new, so it
/// follows and replaces nothing), write a line to it, and remove it again.
/// An error means a fault in this process could not be recorded there.
pub(crate) fn probe(path: &Path) -> std::io::Result<()> {
    let Some((dir, name)) = split(path) else {
        return Err(std::io::Error::new(
            ErrorKind::InvalidInput,
            "the record path does not name a file in a folder",
        ));
    };
    let probe = dir.join(probe_name(name));
    // Only a file this call created is removed below.
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&probe)?;
    let written = file.write_all(b"PQTG checks that it can write a fault record here\n");
    drop(file);
    let removed = fs::remove_file(&probe);
    match (written, removed) {
        (Err(e), _) => Err(e),
        (Ok(()), Err(e)) => Err(std::io::Error::new(
            e.kind(),
            format!(
                "{} was written but could not be removed: {e}",
                one_line(&probe.to_string_lossy())
            ),
        )),
        (Ok(()), Ok(())) => Ok(()),
    }
}

/// What came of writing a record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RecordOutcome {
    /// `PQTG_FAULT_RECORD` is unset or empty: no record.
    NotConfigured,
    /// `PQTG_FAULT_RECORD` is set but unusable; why.
    Unusable(String),
    /// A record exists at `path`. `problems` lists the steps that failed on
    /// the way (the text, a sync, the final name), if any: the record may
    /// then be incomplete, not yet on disk, or under its temporary name.
    Written {
        path: PathBuf,
        problems: Vec<String>,
    },
    /// Nothing could be created; why.
    NotWritten { path: PathBuf, error: String },
    /// The write did not finish within its time limit: the record may be
    /// missing or incomplete.
    NotConfirmed { path: PathBuf },
}

/// The record's folder and file name. `configured` accepts only paths that
/// have both.
fn split(path: &Path) -> Option<(&Path, &OsStr)> {
    Some((path.parent()?, path.file_name()?))
}

/// `<folder>/<name><suffix>`, without going through a lossy string.
fn beside(dir: &Path, name: &OsStr, suffix: &str) -> PathBuf {
    let mut n = name.to_os_string();
    n.push(suffix);
    dir.join(n)
}

/// The names a record can take, in order: the record's own, then `.1` to
/// `.99`.
fn final_names(dir: &Path, name: &OsStr) -> impl Iterator<Item = PathBuf> {
    let (dir, name) = (dir.to_path_buf(), name.to_os_string());
    (0..=MAX_SUFFIX).map(move |i| {
        if i == 0 {
            dir.join(&name)
        } else {
            beside(&dir, &name, &format!(".{i}"))
        }
    })
}

/// Temporary names for a record at `path`, each with the process id and a
/// random part.
pub(crate) fn temp_names(path: &Path) -> impl Iterator<Item = PathBuf> {
    let (dir, name) = match split(path) {
        Some((d, n)) => (d.to_path_buf(), n.to_os_string()),
        None => (PathBuf::new(), OsString::new()),
    };
    let pid = std::process::id();
    std::iter::repeat_with(move || {
        beside(
            &dir,
            &name,
            &format!(".tmp-{pid}-{}", uuid::Uuid::new_v4().simple()),
        )
    })
}

/// Write a record holding `text` for the record path `path`, trying the
/// temporary names `temps` (see the module docs for the steps). Never
/// follows a symbolic link and never overwrites anything.
pub(crate) fn write(
    path: &Path,
    text: &[u8],
    temps: impl IntoIterator<Item = PathBuf>,
) -> RecordOutcome {
    let Some((dir, name)) = split(path) else {
        return RecordOutcome::Unusable(format!(
            "is {}, which does not name a file in a folder",
            one_line(&path.to_string_lossy())
        ));
    };

    // 1. The temporary file, created new: O_CREAT and O_EXCL, which fail on
    //    any existing name, a symbolic link included, without following it.
    let mut created = None;
    let mut refused = Vec::new();
    for tmp in temps.into_iter().take(TEMP_TRIES) {
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&tmp)
        {
            Ok(file) => {
                created = Some((tmp, file));
                break;
            }
            Err(e) => {
                let again = e.kind() == ErrorKind::AlreadyExists;
                refused.push(format!("{}: {e}", one_line(&tmp.to_string_lossy())));
                if !again {
                    break;
                }
            }
        }
    }
    let Some((tmp, mut file)) = created else {
        return RecordOutcome::NotWritten {
            path: path.to_path_buf(),
            error: format!(
                "could not create a temporary file beside it ({})",
                refused.join("; ")
            ),
        };
    };

    // 2. The text, synced. A failure is noted and the record goes on: it
    //    blocks the start by being there.
    let mut problems = Vec::new();
    if let Err(e) = file.write_all(text) {
        problems.push(format!("its text could not be written in full ({e})"));
    } else if let Err(e) = file.sync_all() {
        problems.push(format!("its text could not be synced to disk ({e})"));
    }
    drop(file);

    // 3. The final name, by a hard link, which never follows or replaces
    //    anything already there.
    let mut placed = None;
    let mut no_links = None;
    for candidate in final_names(dir, name) {
        match fs::hard_link(&tmp, &candidate) {
            Ok(()) => {
                placed = Some(candidate);
                break;
            }
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            Err(e) => {
                no_links = Some(e);
                break;
            }
        }
    }

    // 4. The temporary name goes once the final name holds the file.
    let record = match placed {
        Some(record) => {
            if let Err(e) = fs::remove_file(&tmp) {
                problems.push(format!(
                    "its temporary name {} could not be removed ({e}), and is a second name of \
                     the record",
                    one_line(&tmp.to_string_lossy())
                ));
            }
            record
        }
        None => {
            problems.push(match no_links {
                Some(e) => format!("it keeps its temporary name: no hard link could be made ({e})"),
                None => format!(
                    "it keeps its temporary name: every name from {0} to {0}.{MAX_SUFFIX} is \
                     taken",
                    one_line(&path.to_string_lossy())
                ),
            });
            tmp
        }
    };

    // 5. The folder, synced, so the new name is on disk too.
    if let Err(e) = File::open(dir).and_then(|d| d.sync_all()) {
        problems.push(format!("its folder could not be synced to disk ({e})"));
    }
    RecordOutcome::Written {
        path: record,
        problems,
    }
}

/// Everything that keeps PQTG from starting for the record path `path`:
/// every entry of its folder whose name starts with the record's name,
/// whatever it is (the record itself, a record written beside it, a
/// temporary file a crash left, a symbolic link even to nowhere, a folder).
/// Names are read from the folder; nothing is followed or opened. The
/// record's own name comes first, then the others in name order. An error
/// means the check could not be made, and the caller must not start.
pub(crate) fn find(path: &Path) -> std::io::Result<Vec<PathBuf>> {
    let Some((dir, name)) = split(path) else {
        return Err(std::io::Error::new(
            ErrorKind::InvalidInput,
            "the record path does not name a file in a folder",
        ));
    };
    let mut found = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry_name = entry?.file_name();
        if entry_name.as_bytes().starts_with(name.as_bytes()) {
            found.push(entry_name);
        }
    }
    // The record's own name first, then the others in name order.
    found.sort_by(|a, b| (a.as_os_str() != name, a).cmp(&(b.as_os_str() != name, b)));
    Ok(found.into_iter().map(|n| dir.join(n)).collect())
}

/// What [`describe`] found about one entry.
#[derive(Debug)]
pub(crate) struct Description {
    /// What a reader should see of it, on one line.
    pub(crate) text: String,
    /// It is a regular file that begins with [`RECORD_HEADER`].
    pub(crate) looks_like_a_record: bool,
}

/// What a reader should see of one entry `find` returned, for a log line.
/// For a regular file that begins with [`RECORD_HEADER`], its first lines
/// (at most `PREVIEW_BYTES` bytes and `PREVIEW_LINES` lines, empty ones left
/// out, control characters escaped). For any other regular file, only its
/// size: its text is never shown, so that a record path that names the
/// wrong place (a prefix of a key's or a pad's file name, say) cannot put a
/// secret in the log. For anything else, what it is.
///
/// A symbolic link it sees is never followed (its target's name is shown,
/// never what it points to), and only an entry seen as a regular file is
/// opened, since opening a pipe would block. An entry swapped between the
/// look and the open could still be opened through the swap, but nothing of
/// it is shown then: the file opened must have the device and inode numbers
/// of the one seen. The caller bounds the time this takes.
pub(crate) fn describe(path: &Path) -> Description {
    let other = |text: String| Description {
        text,
        looks_like_a_record: false,
    };
    let seen = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(e) => return other(format!("cannot be examined ({e})")),
    };
    let kind = seen.file_type();
    if kind.is_symlink() {
        let target = fs::read_link(path)
            .map(|t| one_line(&t.to_string_lossy()))
            .unwrap_or_else(|e| format!("an unreadable target ({e})"));
        return other(format!("is a symbolic link to {target}, not followed"));
    }
    if !kind.is_file() {
        let what = if kind.is_dir() {
            "a folder"
        } else {
            "neither a regular file nor a folder (a pipe, a socket or a device)"
        };
        return other(format!("is {what}, not opened"));
    }
    let mut file = match File::open(path) {
        Ok(f) => f,
        Err(e) => return other(format!("is a regular file that cannot be opened ({e})")),
    };
    match file.metadata() {
        Ok(opened) if (opened.dev(), opened.ino()) == (seen.dev(), seen.ino()) => {}
        _ => return other("changed while it was being opened; not shown".to_owned()),
    }
    let mut head = Vec::new();
    if let Err(e) = (&mut file).take(PREVIEW_BYTES).read_to_end(&mut head) {
        return other(format!("is a regular file that cannot be read ({e})"));
    }
    if head.is_empty() {
        return other("is an empty file".to_owned());
    }
    let header = RECORD_HEADER.as_bytes();
    let begins_like_a_record =
        head.starts_with(header) && matches!(head.get(header.len()), None | Some(b'\n'));
    if !begins_like_a_record {
        return other(format!(
            "is a regular file of {} bytes that does not begin like a fault record (with \
             \"{RECORD_HEADER}\"), so its text is not shown",
            seen.len()
        ));
    }
    let lines: Vec<String> = String::from_utf8_lossy(&head)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .take(PREVIEW_LINES)
        .map(one_line)
        .collect();
    Description {
        text: format!("begins: {}", lines.join(" | ")),
        looks_like_a_record: true,
    }
}

/// `s` on one line of plain ASCII (the American Standard Code for
/// Information Interchange): every character other than a printable ASCII
/// one or a space is escaped (`\n`, `\u{1b}`), so that text read from
/// a file cannot break a log line or send codes to a terminal.
pub(crate) fn one_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if c == ' ' || c.is_ascii_graphic() {
            out.push(c);
        } else {
            out.extend(c.escape_default());
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{symlink, PermissionsExt};

    /// A folder of its own under the temporary folder, removed when dropped.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            let dir =
                std::env::temp_dir().join(format!("pqtg-fault-record-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&dir).unwrap();
            Self(dir)
        }
        fn record(&self) -> PathBuf {
            self.0.join("signing-fault")
        }
        fn names(&self) -> Vec<String> {
            let mut n: Vec<String> = fs::read_dir(&self.0)
                .unwrap()
                .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .collect();
            n.sort();
            n
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn written(outcome: &RecordOutcome) -> (&Path, &[String]) {
        match outcome {
            RecordOutcome::Written { path, problems } => (path, problems),
            other => panic!("expected a written record, got {other:?}"),
        }
    }

    #[test]
    fn the_variable_names_an_absolute_file_or_nothing() {
        assert_eq!(configured(None), Ok(None));
        assert_eq!(configured(Some(OsStr::new(""))), Ok(None));
        assert_eq!(
            configured(Some(OsStr::new("/var/lib/pqtg-relay/fault/signing-fault"))),
            Ok(Some(PathBuf::from(
                "/var/lib/pqtg-relay/fault/signing-fault"
            )))
        );
        for bad in ["signing-fault", "fault/signing-fault", "./x", "/", "/a/.."] {
            assert!(
                configured(Some(OsStr::new(bad))).is_err(),
                "{bad:?} must be refused"
            );
        }
        let e = configured(Some(OsStr::new("relative\n\u{1b}[31m"))).unwrap_err();
        assert!(!e.contains('\n') && !e.contains('\u{1b}'), "{e:?}");

        // The longest name whose temporary names still fit in 255 bytes, and
        // one byte more.
        let longest = format!("/f/{}", "n".repeat(NAME_MAX - TEMP_SUFFIX_MAX));
        assert!(configured(Some(OsStr::new(&longest))).unwrap().is_some());
        let too_long = format!("{longest}n");
        let e = configured(Some(OsStr::new(&too_long))).unwrap_err();
        assert!(e.contains("could not be written"), "{e}");
        let longest_temp = temp_names(Path::new(&longest))
            .next()
            .unwrap()
            .file_name()
            .unwrap()
            .len();
        assert!(longest_temp <= NAME_MAX, "{longest_temp}");
    }

    /// The probe proves that a record can be written in the folder, and
    /// leaves nothing behind; in a folder it cannot write, it fails.
    #[test]
    fn the_probe_writes_and_removes_a_file_beside_the_record() {
        let s = Scratch::new();
        probe(&s.record()).unwrap();
        assert!(s.names().is_empty(), "{:?}", s.names());
        assert!(find(&s.record()).unwrap().is_empty());

        let missing = s.0.join("missing").join("signing-fault");
        assert_eq!(probe(&missing).unwrap_err().kind(), ErrorKind::NotFound);

        // A folder this process may not write. Root may write it anyway:
        // then there is nothing to test here.
        let locked = s.0.join("locked");
        fs::create_dir(&locked).unwrap();
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o500)).unwrap();
        let root_writes_anyway = fs::write(locked.join("x"), b"").is_ok();
        if !root_writes_anyway {
            let e = probe(&locked.join("signing-fault")).unwrap_err();
            assert_eq!(e.kind(), ErrorKind::PermissionDenied, "{e}");
            assert!(fs::read_dir(&locked).unwrap().next().is_none());
        }
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o700)).unwrap();
    }

    /// The probe's name never starts with the record's name, so a probe that
    /// a crash leaves behind is never taken for a record.
    #[test]
    fn the_probe_name_never_starts_with_the_record_name() {
        for record in [
            "signing-fault",
            ".signing-fault",
            ".",
            "~",
            ".pqtg",
            "~pqtg",
            "x",
        ] {
            let n = probe_name(OsStr::new(record));
            assert!(
                !n.as_bytes().starts_with(record.as_bytes()),
                "{n:?} starts with {record:?}"
            );
            assert!(n.to_string_lossy().contains("pqtg-write-check-"), "{n:?}");
        }
    }

    /// The record is written under its own name, mode 0600, with exactly the
    /// text given, and no temporary file is left.
    #[test]
    fn a_record_is_written_under_its_name_and_nothing_else_is_left() {
        let s = Scratch::new();
        let outcome = write(
            &s.record(),
            b"line one\nline two\n",
            temp_names(&s.record()),
        );
        let (path, problems) = written(&outcome);
        assert_eq!(path, s.record());
        assert!(problems.is_empty(), "{problems:?}");
        assert_eq!(fs::read(s.record()).unwrap(), b"line one\nline two\n");
        let mode = fs::metadata(s.record()).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        assert_eq!(s.names(), ["signing-fault"]);
    }

    /// An existing record is kept, byte for byte; the next one goes beside
    /// it as `.1`, then `.2`.
    #[test]
    fn an_existing_record_is_kept_and_the_next_goes_beside_it() {
        let s = Scratch::new();
        write(&s.record(), b"first\n", temp_names(&s.record()));
        let second = write(&s.record(), b"second\n", temp_names(&s.record()));
        assert_eq!(written(&second).0, s.0.join("signing-fault.1"));
        let third = write(&s.record(), b"third\n", temp_names(&s.record()));
        assert_eq!(written(&third).0, s.0.join("signing-fault.2"));
        assert_eq!(fs::read(s.record()).unwrap(), b"first\n");
        assert_eq!(fs::read(s.0.join("signing-fault.1")).unwrap(), b"second\n");
        assert_eq!(fs::read(s.0.join("signing-fault.2")).unwrap(), b"third\n");
        assert_eq!(
            s.names(),
            ["signing-fault", "signing-fault.1", "signing-fault.2"]
        );
    }

    /// A symbolic link at the record's name, to a file or to nowhere, is
    /// neither followed nor replaced: the record goes beside it.
    #[test]
    fn a_symbolic_link_at_the_record_name_is_neither_followed_nor_replaced() {
        for dangling in [false, true] {
            let s = Scratch::new();
            let canary = s.0.join("canary");
            if !dangling {
                fs::write(&canary, b"canary").unwrap();
            }
            symlink(&canary, s.record()).unwrap();
            let outcome = write(&s.record(), b"record\n", temp_names(&s.record()));
            assert_eq!(written(&outcome).0, s.0.join("signing-fault.1"));
            assert_eq!(fs::read_link(s.record()).unwrap(), canary, "the link stays");
            if dangling {
                assert!(
                    fs::symlink_metadata(&canary).is_err(),
                    "nothing was created"
                );
            } else {
                assert_eq!(fs::read(&canary).unwrap(), b"canary");
            }
            assert_eq!(fs::read(s.0.join("signing-fault.1")).unwrap(), b"record\n");
        }
    }

    /// A symbolic link at the temporary name is not followed: the writer
    /// moves on to the next temporary name.
    #[test]
    fn a_symbolic_link_at_the_temporary_name_is_not_followed() {
        let s = Scratch::new();
        let canary = s.0.join("canary");
        fs::write(&canary, b"canary").unwrap();
        let planted = s.0.join("signing-fault.tmp-planted");
        symlink(&canary, &planted).unwrap();
        let dangling = s.0.join("signing-fault.tmp-dangling");
        symlink(s.0.join("nowhere"), &dangling).unwrap();
        let temps = vec![
            planted.clone(),
            dangling.clone(),
            s.0.join("signing-fault.tmp-free"),
        ];
        let outcome = write(&s.record(), b"record\n", temps);
        assert_eq!(written(&outcome).0, s.record());
        assert_eq!(fs::read(&canary).unwrap(), b"canary");
        assert!(fs::symlink_metadata(s.0.join("nowhere")).is_err());
        assert_eq!(fs::read_link(&planted).unwrap(), canary);
        assert_eq!(fs::read(s.record()).unwrap(), b"record\n");
        assert!(fs::symlink_metadata(s.0.join("signing-fault.tmp-free")).is_err());

        // With every temporary name taken, nothing is written, and the
        // outcome says why.
        let none = write(&s.record(), b"x", vec![planted.clone(), dangling]);
        match none {
            RecordOutcome::NotWritten { error, .. } => assert!(error.contains("File exists")),
            other => panic!("{other:?}"),
        }
        assert_eq!(fs::read(&canary).unwrap(), b"canary");
    }

    /// When every final name is taken, the file stays under its temporary
    /// name, which `find` reports, so it still blocks the start.
    #[test]
    fn with_every_final_name_taken_the_record_keeps_its_temporary_name() {
        let s = Scratch::new();
        for name in final_names(&s.0, OsStr::new("signing-fault")) {
            fs::write(name, b"taken").unwrap();
        }
        let outcome = write(&s.record(), b"record\n", temp_names(&s.record()));
        let (path, problems) = written(&outcome);
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        assert!(name.starts_with("signing-fault.tmp-"), "{name}");
        assert!(problems[0].contains("every name"), "{problems:?}");
        assert_eq!(fs::read(path).unwrap(), b"record\n");
        assert!(find(&s.record()).unwrap().contains(&path.to_path_buf()));
        assert_eq!(fs::read(s.record()).unwrap(), b"taken");
    }

    /// A folder that does not exist: nothing is written, and the outcome
    /// says so.
    #[test]
    fn without_its_folder_no_record_is_written() {
        let s = Scratch::new();
        let path = s.0.join("missing").join("signing-fault");
        match write(&path, b"x", temp_names(&path)) {
            RecordOutcome::NotWritten { path: p, error } => {
                assert_eq!(p, path);
                assert!(error.contains("No such file"), "{error}");
            }
            other => panic!("{other:?}"),
        }
    }

    /// `find` sees every entry whose name starts with the record's name: the
    /// record, a record beside it, a temporary file left by a crash, links
    /// (even to nowhere) and folders, without following them. It ignores
    /// other names.
    #[test]
    fn find_sees_every_name_that_starts_with_the_record_name_and_nothing_else() {
        let s = Scratch::new();
        assert_eq!(find(&s.record()).unwrap(), Vec::<PathBuf>::new());
        fs::write(s.0.join("other"), b"").unwrap();
        fs::write(s.0.join(".signing-fault"), b"").unwrap();
        fs::write(s.0.join("a-signing-fault"), b"").unwrap();
        assert_eq!(find(&s.record()).unwrap(), Vec::<PathBuf>::new());

        fs::write(s.0.join("signing-fault.tmp-1-abc"), b"half").unwrap();
        assert_eq!(
            find(&s.record()).unwrap(),
            [s.0.join("signing-fault.tmp-1-abc")]
        );
        fs::write(s.0.join("signing-faults"), b"").unwrap();
        symlink(s.0.join("nowhere"), s.record()).unwrap();
        fs::create_dir(s.0.join("signing-fault.1")).unwrap();
        assert_eq!(
            find(&s.record()).unwrap(),
            [
                s.record(),
                s.0.join("signing-fault.1"),
                s.0.join("signing-fault.tmp-1-abc"),
                s.0.join("signing-faults"),
            ]
        );
        assert!(fs::symlink_metadata(s.0.join("nowhere")).is_err());
    }

    /// Without its folder, `find` cannot tell, and says so.
    #[test]
    fn find_fails_when_the_folder_cannot_be_read() {
        let s = Scratch::new();
        let e = find(&s.0.join("missing").join("signing-fault")).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::NotFound);
    }

    /// `describe` shows the first lines of a regular file that begins like
    /// a record, escaped and bounded; of any other regular file only its
    /// size; and only says what anything else is.
    #[test]
    fn describe_shows_only_the_text_of_a_record_and_escapes_it() {
        let s = Scratch::new();
        let mut text = format!("{RECORD_HEADER}\n\nrole: relay\u{1b}[31m server\n");
        for i in 0..40 {
            text.push_str(&format!("line {i}\n"));
        }
        fs::write(s.record(), &text).unwrap();
        let d = describe(&s.record());
        assert!(d.looks_like_a_record, "{d:?}");
        let d = d.text;
        assert!(
            d.starts_with("begins: PQTG signing fault record | role: relay\\u{1b}[31m server"),
            "{d}"
        );
        assert!(!d.contains('\u{1b}') && !d.contains('\n'), "{d}");
        assert_eq!(d.matches(" | ").count(), PREVIEW_LINES - 1, "{d}");

        let big = s.0.join("big");
        fs::write(&big, format!("{RECORD_HEADER}\n{}", "x".repeat(1 << 20))).unwrap();
        assert!(describe(&big).text.len() < 2 * PREVIEW_BYTES as usize);

        // A file that does not begin like a record, a pad or a key for one:
        // its size, never its text. The header alone, with no line break,
        // counts; the header followed by anything but a line break does not.
        let pad = s.0.join("link.pad");
        fs::write(&pad, b"PQTG-PAD SECRET-PAD-KEY-0123456789abcdef\n").unwrap();
        let d = describe(&pad);
        assert!(!d.looks_like_a_record, "{d:?}");
        assert_eq!(
            d.text,
            "is a regular file of 41 bytes that does not begin like a fault record (with \"PQTG \
             signing fault record\"), so its text is not shown"
        );
        for (content, record) in [
            (RECORD_HEADER.to_owned(), true),
            (format!("{RECORD_HEADER}S SECRET"), false),
            (format!(" {RECORD_HEADER}\nSECRET"), false),
        ] {
            fs::write(&pad, &content).unwrap();
            let d = describe(&pad);
            assert_eq!(d.looks_like_a_record, record, "{content:?}: {d:?}");
            assert!(!d.text.contains("SECRET"), "{d:?}");
        }

        let empty = s.0.join("empty");
        fs::write(&empty, b"").unwrap();
        assert_eq!(describe(&empty).text, "is an empty file");

        let canary = s.0.join("canary");
        fs::write(&canary, format!("{RECORD_HEADER}\nsecret")).unwrap();
        let link = s.0.join("link");
        symlink(&canary, &link).unwrap();
        let d = describe(&link);
        assert!(!d.looks_like_a_record, "{d:?}");
        assert!(
            d.text.contains("symbolic link") && !d.text.contains("secret"),
            "{d:?}"
        );

        let dir = s.0.join("dir");
        fs::create_dir(&dir).unwrap();
        assert!(describe(&dir).text.contains("a folder"));
        assert!(describe(&s.0.join("missing"))
            .text
            .contains("cannot be examined"));
    }

    #[test]
    fn one_line_escapes_everything_but_printable_ascii() {
        assert_eq!(one_line("a b-c/d:e"), "a b-c/d:e");
        assert_eq!(one_line("a\nb\tc\u{1b}[0m"), "a\\nb\\tc\\u{1b}[0m");
        assert_eq!(one_line("\u{202e}x"), "\\u{202e}x");
    }
}
