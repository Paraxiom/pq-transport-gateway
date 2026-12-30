//! Checks on the source of the hello replay guard, for the proofs Verus makes
//! about it (`src/replay.rs`, `src/replay_spec.rs`,
//! `formal/VERUS-REPLAY-RESULTS-2026-11-13.md`).
//!
//! Verus checks the functions of one block of `src/replay.rs` against the
//! step of the guard's model, for every guard whose map and queue say the
//! same thing. It does not read the code that calls the guard, and it does
//! not read the two functions that compute the window's length. What it
//! proves holds for every guard a caller can have only if a guard is made in
//! one place, and if its map and its queue are touched nowhere but in the
//! checked block. The fields are private, so the compiler holds that for the
//! rest of the crate; this test reads the source and holds it inside the
//! file, to the lists below:
//!
//! - the functions there are, which of them Verus reads, and that each of
//!   those carries a contract;
//! - every line that names the map or the queue;
//! - where a guard is made.
//!
//! A third block, `check_and_insert_if`, is not read by Verus and is NOT
//! covered by the proof. It is listed here so that it stays what it was
//! when it was looked at: it calls the checked functions, reads the map in
//! one line, and changes a guard only through `check_and_insert`.
//!
//! A grep over the source: it reads code, not behaviour. A new line that
//! names the map or the queue fails it, whatever the line does. Add the line
//! here once it has been looked at, and run Verus.

use std::path::PathBuf;

/// The code of a source file without its whole-line comments (doc comments
/// included).
fn strip_comment_lines(text: &str) -> String {
    text.lines()
        .map(|l| {
            if l.trim_start().starts_with("//") {
                ""
            } else {
                l
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// `src/replay.rs`, without its whole-line comments.
fn source() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("src")
        .join("replay.rs");
    strip_comment_lines(&std::fs::read_to_string(&path).unwrap())
}

/// The part of the file a normal build compiles: everything before its unit
/// tests, which is the last module of the file.
fn production(code: &str) -> &str {
    let at = code
        .rfind("\nmod tests {")
        .expect("the file ends with its unit tests");
    assert!(
        code[..at].ends_with("#[cfg(test)]"),
        "the module found is not the unit tests"
    );
    &code[..at]
}

/// Whether `line` holds `text` as a whole: where `text` starts with a
/// letter, a digit or an underscore, none comes just before it, and the
/// same at its end. So `seen` is found in `self.seen.len()` and not in
/// `seen_at`.
fn holds_word(line: &str, text: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let starts_as_a_word = text.chars().next().is_some_and(word);
    let ends_as_a_word = text.chars().next_back().is_some_and(word);
    line.match_indices(text).any(|(i, _)| {
        let joined_before = starts_as_a_word && line[..i].chars().next_back().is_some_and(word);
        let joined_after =
            ends_as_a_word && line[i + text.len()..].chars().next().is_some_and(word);
        !(joined_before || joined_after)
    })
}

/// The lines of `code` that hold one of `texts` as a word, trimmed, in order.
fn lines_naming(code: &str, texts: &[&str]) -> Vec<String> {
    code.lines()
        .filter(|line| texts.iter().any(|text| holds_word(line, text)))
        .map(|line| line.trim().to_owned())
        .collect()
}

/// What differs between two lists of lines, as a message.
fn difference(what: &str, found: &[String], listed: &[&str]) -> Option<String> {
    let listed: Vec<String> = listed.iter().map(|l| (*l).to_owned()).collect();
    (found != listed.as_slice()).then(|| {
        format!(
            "{what}:\n  {}\nand the list has:\n  {}",
            found.join("\n  "),
            listed.join("\n  ")
        )
    })
}

/// The two functions Verus does not read, in the first block: they compute
/// the window's length and make a guard only through `new`.
const NOT_READ_BY_VERUS: &[&str] = &[
    "pub const fn window_for_skew(max_skew_secs: u64) -> Duration {",
    "pub fn for_skew(max_skew_secs: u64, max_entries: usize) -> Self {",
];

/// The function of the third block, which Verus does not read either: it
/// calls the checked functions, reads the map in one place, and changes a
/// guard only through `check_and_insert`. It is NOT covered by the proof.
const NOT_COVERED_BY_VERUS: &[&str] = &["pub fn check_and_insert_if<E>("];

/// The functions Verus checks, in the second block, in order.
const CHECKED_BY_VERUS: &[&str] = &[
    "pub fn new(window: Duration, max_entries: usize) -> Self {",
    "pub fn check_and_insert(&mut self, id: [u8; 32], now: Instant) -> Verdict {",
    "fn sweep(&mut self, now: Instant) {",
    "pub fn len(&self) -> usize {",
    "pub fn is_empty(&self) -> bool {",
];

/// Every line of `src/replay.rs`, outside its unit tests, that names the map
/// (`seen`) or the queue (`order`): the two fields, their one making in
/// `new`, and what the checked functions do with them.
const THE_MAP_AND_THE_QUEUE: &[&str] = &[
    "seen: HashMap<[u8; 32], Instant>,",
    "order: VecDeque<([u8; 32], Instant)>,",
    "seen: HashMap::new(),",
    "order: VecDeque::new(),",
    "if self.seen.contains_key(&id) {",
    "if self.seen.len() >= self.max_entries {",
    "self.seen.insert(id, now);",
    "self.order.push_back((id, now));",
    "while let Some((id, seen_at)) = self.order.front() {",
    "self.order.pop_front();",
    "self.seen.remove(&id);",
    "self.seen.len()",
    "self.seen.is_empty()",
    // The third block, not read by Verus: a read of the map, no change.
    "if self.seen.contains_key(&id) {",
];

/// Every line that names the guard's type by `Self {` or `ReplayGuard {`: the
/// type, the three blocks, two functions that return a guard, and the one
/// place a guard is written out, in `new`.
const WHERE_A_GUARD_IS_NAMED: &[&str] = &[
    "pub struct ReplayGuard {",
    "impl ReplayGuard {",
    "pub fn for_skew(max_skew_secs: u64, max_entries: usize) -> Self {",
    "impl ReplayGuard {",
    "pub fn new(window: Duration, max_entries: usize) -> Self {",
    "Self {",
    "impl ReplayGuard {",
];

#[test]
fn the_guard_is_made_and_touched_where_listed_and_nowhere_else() {
    let file = source();
    let code = production(&file);
    let lines: Vec<&str> = code.lines().map(str::trim).collect();
    let mut found = Vec::new();

    // The three blocks: the first as it is, the second marked for Verus as
    // a whole, the third as it is (NOT covered by the proof).
    let blocks: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| l.starts_with("impl "))
        .map(|(n, _)| n)
        .collect();
    assert_eq!(blocks.len(), 3, "three blocks of functions");
    let above = |n: usize| {
        lines[..n]
            .iter()
            .rev()
            .find(|l| !l.is_empty())
            .copied()
            .expect("a line above")
    };
    assert_ne!(
        above(blocks[0]),
        "#[cfg_attr(verus_only, verus_verify)]",
        "the first block is the one Verus does not read"
    );
    assert_eq!(
        above(blocks[1]),
        "#[cfg_attr(verus_only, verus_verify)]",
        "the second block is marked for Verus"
    );
    assert_ne!(
        above(blocks[2]),
        "#[cfg_attr(verus_only, verus_verify)]",
        "the third block is the other one Verus does not read"
    );

    // The functions of each block.
    let functions_in = |from: usize, to: usize| -> Vec<String> {
        lines[from..to]
            .iter()
            .filter(|l| l.contains("fn ") && (l.starts_with("pub") || l.starts_with("fn ")))
            .map(|l| (*l).to_owned())
            .collect()
    };
    found.extend(difference(
        "the first block of src/replay.rs has these functions",
        &functions_in(blocks[0], blocks[1]),
        NOT_READ_BY_VERUS,
    ));
    found.extend(difference(
        "the second block of src/replay.rs has these functions",
        &functions_in(blocks[1], blocks[2]),
        CHECKED_BY_VERUS,
    ));
    found.extend(difference(
        "the third block of src/replay.rs has these functions",
        &functions_in(blocks[2], lines.len()),
        NOT_COVERED_BY_VERUS,
    ));
    assert!(
        functions_in(0, blocks[0]).is_empty(),
        "a function outside the three blocks"
    );

    // Each checked function carries a contract: the nearest line above it
    // closes one.
    for (n, line) in lines.iter().enumerate() {
        if CHECKED_BY_VERUS.contains(line) {
            assert_eq!(above(n), "))]", "`{line}` has no contract above it");
        }
    }
    // Five contracts and the invariant of the one loop, which sits on the
    // loop.
    let contracts: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| l.starts_with("#[cfg_attr(verus_only, verus_spec("))
        .map(|(n, _)| n)
        .collect();
    assert_eq!(contracts.len(), CHECKED_BY_VERUS.len() + 1);
    let the_loop = lines
        .iter()
        .position(|l| l.starts_with("while ") || l.starts_with("loop ") || l.starts_with("for "))
        .expect("the sweep's loop");
    assert_eq!(above(the_loop), "))]", "the loop has no invariant above it");
    assert_eq!(
        lines
            .iter()
            .filter(|l| l.starts_with("while ") || l.starts_with("loop ") || l.starts_with("for "))
            .count(),
        1,
        "one loop"
    );

    // The map and the queue.
    found.extend(difference(
        "src/replay.rs names its map or its queue on these lines",
        &lines_naming(code, &["seen", "order"]),
        THE_MAP_AND_THE_QUEUE,
    ));
    // Where a guard is made. Nothing is derived for the type (a copy of a
    // guard would be a second guard): the one `derive` is the verdict's.
    found.extend(difference(
        "src/replay.rs names the guard's type on these lines",
        &lines_naming(code, &["Self {", "ReplayGuard {"]),
        WHERE_A_GUARD_IS_NAMED,
    ));
    found.extend(difference(
        "src/replay.rs derives on these lines",
        &lines_naming(code, &["#[derive("]),
        &["#[derive(Debug, Clone, Copy, PartialEq, Eq)]"],
    ));
    let the_verdict = lines
        .iter()
        .position(|l| *l == "pub enum Verdict {")
        .expect("the verdict");
    assert_eq!(
        lines[the_verdict - 2],
        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]"
    );
    // The window and the cap are given once and never written again.
    found.extend(difference(
        "src/replay.rs writes the window or the cap on these lines",
        &lines_naming(code, &["self.window =", "self.max_entries ="]),
        &[],
    ));

    assert!(
        found.is_empty(),
        "the proofs about the replay guard count on these lists (see the top of this file):\n{}",
        found.join("\n")
    );

    // The modules under it: the specification, and its unit tests.
    let modules: Vec<&str> = file
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("mod ") || l.starts_with("pub mod ") || l.starts_with("pub("))
        .filter(|l| l.contains("mod "))
        .collect();
    assert_eq!(modules, ["mod spec;", "mod tests {"]);
}

/// The scans see what they are for.
#[test]
fn the_scans_see_a_new_line() {
    let listed: &[&str] = &["self.seen.insert(id, now);"];
    let as_listed = "        self.seen.insert(id, now);\n";
    let texts = &["seen", "order"];
    assert!(difference("x", &lines_naming(as_listed, texts), listed).is_none());
    for added in [
        "        self.order.clear();",
        "        self.seen.retain(|_, at| *at != now);",
        "        let peek = &mut self.order;",
        "        core::mem::take(&mut self.seen);",
    ] {
        let code = format!("{as_listed}{added}\n");
        assert!(
            difference("x", &lines_naming(&code, texts), listed).is_some(),
            "the scan misses: {added}"
        );
    }
    // `seen_at` and `reorder` are other words.
    let code = format!("{as_listed}        let seen_at = reorder(now);\n");
    assert!(difference("x", &lines_naming(&code, texts), listed).is_none());

    // A second place where a guard is written out.
    let listed: &[&str] = &["Self {"];
    let as_listed = "        Self {\n";
    let texts = &["Self {", "ReplayGuard {"];
    assert!(difference("x", &lines_naming(as_listed, texts), listed).is_none());
    for added in [
        "        let other = ReplayGuard { window, max_entries, seen, order };",
        "        return Self { window, ..other };",
    ] {
        let code = format!("{as_listed}{added}\n");
        assert!(
            difference("x", &lines_naming(&code, texts), listed).is_some(),
            "the scan misses: {added}"
        );
    }
}
