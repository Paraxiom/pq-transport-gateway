//! Checks on the source of the relay's record layer, for the proofs Verus
//! makes about its position (`src/relay_position.rs`,
//! `src/relay_position_spec.rs`, `formal/VERUS-RELAY-RESULTS-2026-11-13.md`).
//!
//! Verus checks every function of `src/relay_position.rs`: a record is
//! sealed or opened only at the position's own nonce, and a position only
//! moves forward, so no two records sealed through one position carry the
//! same nonce. Verus does not read `src/relay.rs`. What it proves says
//! something about the relay only if the relay has no other way to its
//! record cipher and to a position than the checked functions. This test
//! reads the sources and holds that to the lists below:
//!
//! - in `src/relay.rs`, outside its unit tests, every line that names a
//!   direction's cipher, or its position;
//! - in `src/relay_position.rs`, the functions there are, that each carries
//!   a contract, and that the two numbers are private fields of a type that
//!   cannot be copied.
//!
//! A grep over the source: it reads code, not behaviour. A new line that
//! names the cipher or the position fails it, whatever the line does. Add
//! the line here once it has been looked at.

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

/// `src/<name>`, without its whole-line comments.
fn source(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("src")
        .join(name);
    strip_comment_lines(&std::fs::read_to_string(&path).unwrap())
}

/// The part of a source file a normal build compiles: everything before its
/// unit tests, which is the last module of the file.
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
/// same at its end. So `.position` is found in `self.position.epoch()`, and
/// `cipher` is not found in `decipher`.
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

/// The lines of `code` that declare a module, whatever its visibility.
fn modules_declared(code: &str) -> Vec<String> {
    code.lines()
        .map(str::trim)
        .filter(|line| {
            let rest = match line.strip_prefix("pub") {
                Some(rest) => match rest.strip_prefix('(') {
                    Some(inner) => inner.split_once(')').map_or("", |(_, after)| after),
                    None => rest,
                },
                None => line,
            };
            rest.trim_start().starts_with("mod ")
        })
        .map(str::to_owned)
        .collect()
}

/// Every line of `src/relay.rs`, outside its unit tests, that names a
/// cipher. The first four are a boxed direction handed to a worker thread
/// and back, which is not the record cipher; the others are the record
/// cipher of a direction: its field, its making, its change at a ratchet,
/// and the two checked functions it is lent to.
const THE_CIPHER_IN_THE_RELAY: &[&str] = &[
    "cipher: Box<DirectionalCipher>,",
    "let mut cipher = cipher;",
    "let out = work(&mut cipher);",
    "(cipher, out)",
    "cipher: AeadKey,",
    "let cipher = provider::current().aead_key(key);",
    "cipher,",
    "self.cipher = provider::current().aead_key(&next);",
    ".seal_next(&self.cipher, body.as_slice())",
    ".open_expected(&self.cipher, nonce, ct)",
];

/// Every line of `src/relay.rs`, outside its unit tests, that names a
/// direction's position or the type: the field, its one making, what reads
/// it, and one call to each of the four checked functions that move it or
/// use its nonce. Two of the lines are helpers compiled for tests only
/// (`nonce_counter`, `set_position`); the second cannot compile otherwise,
/// since `Position::at` exists in tests only.
const THE_POSITION_IN_THE_RELAY: &[&str] = &[
    "use crate::relay_position::{Position, Refused};",
    "position: Position,",
    "position: Position::start(),",
    "self.position.epoch()",
    "self.position.counter()",
    "self.position = Position::at(epoch, counter);",
    "self.epoch() == 0 || self.position.counter() + 1 >= self.records_per_epoch",
    "let next_epoch = self.position.enter_next_epoch().map_err(position_refusal)?;",
    "let last_of_epoch = self.position.counter() + 1 >= self.records_per_epoch;",
    "if self.epoch() != 0 || self.position.counter() != 0 {",
    ".position",
    ".position",
    "self.position.record_opened().map_err(position_refusal)?;",
    "if c.epoch() != 0 || c.position.counter() != 0 {",
];

/// The functions of `src/relay_position.rs`, in order. All but the last are
/// checked by Verus; the last is compiled for tests only.
const THE_FUNCTIONS_OF_A_POSITION: &[&str] = &[
    "pub(crate) fn start() -> Self {",
    "pub(crate) fn epoch(&self) -> u32 {",
    "pub(crate) fn counter(&self) -> u64 {",
    "pub(crate) fn nonce(&self) -> [u8; 12] {",
    "pub(crate) fn seal_next(",
    "pub(crate) fn open_expected(",
    "pub(crate) fn record_opened(&mut self) -> Result<(), Refused> {",
    "pub(crate) fn enter_next_epoch(&mut self) -> Result<u32, Refused> {",
    "pub(crate) fn at(epoch: u32, counter: u64) -> Self {",
];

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

#[test]
fn the_relay_reaches_its_cipher_and_its_position_where_listed_and_nowhere_else() {
    let relay = source("relay.rs");
    let code = production(&relay);
    let mut found = Vec::new();
    found.extend(difference(
        "src/relay.rs names a cipher on these lines",
        &lines_naming(code, &["cipher"]),
        THE_CIPHER_IN_THE_RELAY,
    ));
    found.extend(difference(
        "src/relay.rs names a position on these lines",
        &lines_naming(code, &[".position", "position:", "Position"]),
        THE_POSITION_IN_THE_RELAY,
    ));
    assert!(
        found.is_empty(),
        "the proofs about the relay's position count on these lists (see the top of this file):\n{}",
        found.join("\n")
    );

    // The modules inside src/relay.rs see a direction's private fields too.
    // Outside the unit tests there is one, compiled for tests only and
    // written inside the file, so read above with it.
    assert_eq!(
        modules_declared(code),
        ["mod lock_steps {"],
        "src/relay.rs has a module this test does not know"
    );
}

#[test]
fn every_function_of_a_position_carries_a_contract() {
    let file = source("relay_position.rs");
    let code = production(&file);
    let lines: Vec<&str> = code.lines().map(str::trim).collect();

    // The functions there are.
    let functions: Vec<String> = lines
        .iter()
        .filter(|l| l.contains("fn ") && (l.starts_with("pub") || l.starts_with("fn ")))
        .map(|l| (*l).to_owned())
        .collect();
    if let Some(message) = difference(
        "src/relay_position.rs has these functions",
        &functions,
        THE_FUNCTIONS_OF_A_POSITION,
    ) {
        panic!("{message}");
    }

    // Each function Verus checks carries a contract: the nearest attribute
    // line above it opens one or, for a contract of several lines, closes
    // one. The last function is the tests' own.
    for (n, line) in lines.iter().enumerate() {
        if !THE_FUNCTIONS_OF_A_POSITION.contains(line) {
            continue;
        }
        let above = lines[..n]
            .iter()
            .rev()
            .find(|l| !l.is_empty())
            .expect("a line above");
        if line.contains("fn at(") {
            assert_eq!(*above, "#[cfg(test)]", "above `{line}`");
        } else {
            assert!(
                above.starts_with("#[cfg_attr(verus_only, verus_spec(") || *above == "))]",
                "`{line}` has no contract above it, but `{above}`"
            );
        }
    }
    let contracts = lines
        .iter()
        .filter(|l| l.starts_with("#[cfg_attr(verus_only, verus_spec("))
        .count();
    assert_eq!(contracts, THE_FUNCTIONS_OF_A_POSITION.len() - 1);

    // The block of functions is marked for Verus as a whole, and there is
    // one block.
    let blocks: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| l.starts_with("impl "))
        .map(|(n, _)| n)
        .collect();
    assert_eq!(blocks.len(), 1, "one block of functions");
    assert_eq!(lines[blocks[0]], "impl Position {");
    assert_eq!(
        lines[blocks[0] - 1],
        "#[cfg_attr(verus_only, verus_verify)]"
    );

    // The two numbers are private fields, and the type cannot be copied:
    // nothing is derived for it.
    let at = lines
        .iter()
        .position(|l| *l == "pub(crate) struct Position {")
        .expect("the type");
    assert_eq!(lines[at - 1], "#[cfg_attr(verus_only, verus_verify)]");
    assert_eq!(
        lines_naming(code, &["epoch:", "counter:"]),
        [
            "epoch: u32,",
            "counter: u64,",
            "epoch: 0,",
            "counter: 0,",
            "pub(crate) fn at(epoch: u32, counter: u64) -> Self {"
        ],
        "the fields, their one making in `start`, and the arguments of the tests' own function"
    );
    assert_eq!(
        lines_naming(code, &["self.epoch =", "self.counter ="]),
        [
            "self.counter = next;",
            "self.counter = next;",
            "self.epoch = next;",
            "self.counter = 0;"
        ],
        "the writes: one in `seal_next`, one in `record_opened`, two in `enter_next_epoch`"
    );

    // The modules under it: the specification, and its unit tests.
    assert_eq!(modules_declared(&file), ["mod spec;", "mod tests {"]);
}

/// The scans see what they are for.
#[test]
fn the_scans_see_a_new_line() {
    // A second way to the cipher.
    let listed: &[&str] = &[".seal_next(&self.cipher, body.as_slice())"];
    let as_listed = "            .seal_next(&self.cipher, body.as_slice())\n";
    assert!(difference("x", &lines_naming(as_listed, &["cipher"]), listed).is_none());
    for added in [
        "        let ct = self.cipher.seal(&nonce, body)?;",
        "        let stolen = &self.cipher;",
        "        other.cipher = provider::current().aead_key(&key);",
    ] {
        let code = format!("{as_listed}{added}\n");
        assert!(
            difference("x", &lines_naming(&code, &["cipher"]), listed).is_some(),
            "the scan misses: {added}"
        );
    }
    // `DirectionalCipher` and `decipher` are other words.
    let code = format!("{as_listed}    fn f(c: &DirectionalCipher) {{ decipher(c) }}\n");
    assert!(difference("x", &lines_naming(&code, &["cipher"]), listed).is_none());

    // A second position, or a position put back.
    let listed: &[&str] = &["position: Position::start(),"];
    let as_listed = "            position: Position::start(),\n";
    let texts = &[".position", "position:", "Position"];
    assert!(difference("x", &lines_naming(as_listed, texts), listed).is_none());
    for added in [
        "        self.position = Position::start();",
        "        let again = Position::start();",
        "        core::mem::swap(&mut self.position, &mut other);",
    ] {
        let code = format!("{as_listed}{added}\n");
        assert!(
            difference("x", &lines_naming(&code, texts), listed).is_some(),
            "the scan misses: {added}"
        );
    }
    // A word in a message is not the field.
    let code = format!("{as_listed}        warn!(\"every COMMIT position takes long\");\n");
    assert!(difference("x", &lines_naming(&code, texts), listed).is_none());

    assert_eq!(
        modules_declared("mod a;\npub(crate) mod b {\nlet model = 1;\n"),
        ["mod a;", "pub(crate) mod b {"]
    );
}
