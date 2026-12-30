//! Checks on the source of the gateway session code (`src/crypto.rs`), for
//! the proofs Verus makes about it (`src/session_spec.rs`,
//! `formal/VERUS-SESSION-RESULTS-2026-11-13.md`,
//! `formal/VERUS-FRAMING-RESULTS-2026-11-14.md`).
//!
//! Verus checks `session_nonce`, `PqSession::encrypt` and
//! `PqSession::decrypt`, and from their contracts that no nonce repeats over
//! a run of any length. That says something about the whole life of a session
//! only if nothing else writes its two counters and its two keys. They are
//! private fields, so only `src/crypto.rs` and the modules under it can. This
//! test reads those files and holds every line that names one of the four
//! fields, outside the unit tests, to the lists below: the declaration, the
//! constructor, the debug output (which reads the counters), the two
//! functions Verus checks, and the four views of the specification.
//!
//! Verus also checks the two functions that sign and frame
//! (`sign_and_encrypt`, `decrypt_and_verify`). Their contracts speak of the
//! session's role and of the peer's key as the session holds them, so the
//! lists hold those two fields the same way: each is given once, in the
//! constructor, and read after that. The peer's key is a public field, so
//! the test also holds that no other file of `src/` names it.
//!
//! A grep over the source: it reads code, not behaviour. A new line that
//! names one of the fields fails it, whatever the line does. Add the line
//! here once it has been looked at, and if it writes a field, give its
//! function a contract that Verus checks.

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

/// The part of `src/crypto.rs` a normal build compiles: everything before
/// its unit tests, which is the last module of the file.
fn production(code: &str) -> &str {
    let at = code
        .rfind("\nmod tests {")
        .expect("src/crypto.rs ends with its unit tests");
    assert!(
        code[..at].ends_with("#[cfg(test)]"),
        "the module found is not the unit tests"
    );
    &code[..at]
}

/// The lines of `code` that name `field` as a whole word, trimmed, in order.
/// `send` does not count in `send_counter` or `send_key`.
fn lines_naming(code: &str, field: &str) -> Vec<String> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    code.lines()
        .filter(|line| {
            line.match_indices(field).any(|(i, _)| {
                let before = line[..i].chars().next_back();
                let after = line[i + field.len()..].chars().next();
                !before.is_some_and(word) && !after.is_some_and(word)
            })
        })
        .map(|line| line.trim().to_owned())
        .collect()
}

/// Every line of `src/crypto.rs`, outside its unit tests, that names one of a
/// session's two counters or two keys.
const IN_THE_SESSION_CODE: &[(&str, &[&str])] = &[
    (
        "send_counter",
        &[
            // the field
            "send_counter: u64,",
            // the debug output reads it
            ".field(\"send_counter\", &self.send_counter)",
            // the constructor
            "send_counter: 0,",
            // PqSession::encrypt, which Verus checks
            "let nonce_bytes = session_nonce(self.send_counter);",
            ".send_counter",
            "self.send_counter = next;",
        ],
    ),
    (
        "recv_counter",
        &[
            "recv_counter: u64,",
            ".field(\"recv_counter\", &self.recv_counter)",
            "recv_counter: 0,",
            // PqSession::decrypt, which Verus checks
            "if *nonce != session_nonce(self.recv_counter) {",
            ".recv_counter",
            "self.recv_counter = next;",
        ],
    ),
    (
        "send",
        &[
            "send: AeadKey,",
            "send: provider.aead_key(send_key),",
            // PqSession::encrypt
            ".send",
        ],
    ),
    (
        "recv",
        &[
            "recv: AeadKey,",
            "recv: provider.aead_key(recv_key),",
            // PqSession::decrypt
            ".recv",
        ],
    ),
    (
        "role",
        &[
            // the field
            "role: Role,",
            // the debug output reads it
            ".field(\"role\", &self.role)",
            // `new`: its argument, handed on to the one place a session is
            // built
            "role: Role,",
            "Ok(Self::with_keys(&keys, role, session_id, remote_falcon_pk))",
            // `without_peer_key`, the session of wire 4.0: its argument,
            // handed on the same way
            "pub fn without_peer_key(keys: &DirectionKeys, role: Role, session_id: [u8; 32]) -> Self {",
            "Self::with_keys(keys, role, session_id, Vec::new())",
            // `with_keys`, where a session is built: its argument, the
            // choice of the two direction keys, and the field
            "role: Role,",
            "let (send_key, recv_key) = match role {",
            "role,",
            // PqSession::role reads it
            "pub fn role(&self) -> Role {",
            "self.role",
            // PqSession::sign_and_encrypt, which Verus checks, reads it
            "let site = match self.role {",
        ],
    ),
    (
        "remote_falcon_pk",
        &[
            // the field
            "pub remote_falcon_pk: Vec<u8>,",
            // the debug output reads its length
            ".field(\"remote_falcon_pk_len\", &self.remote_falcon_pk.len())",
            // `new`: its argument, the check of its length, and the hand-on
            // to the one place a session is built. `without_peer_key`
            // hands on an empty key and does not name the field
            "remote_falcon_pk: Vec<u8>,",
            "if remote_falcon_pk.len() != FALCON_512_VK_LEN {",
            "remote_falcon_pk.len()",
            "Ok(Self::with_keys(&keys, role, session_id, remote_falcon_pk))",
            // `with_keys`: its argument and the field
            "remote_falcon_pk: Vec<u8>,",
            "remote_falcon_pk,",
            // PqSession::decrypt_and_verify, which Verus checks, reads it
            "let ok = PqKeyExchange::verify_falcon(data, sig_bytes, &self.remote_falcon_pk)?;",
        ],
    ),
];

/// The same for `src/session_spec.rs`, which is a module under
/// `src/crypto.rs` and could reach the fields too: the four views, which
/// read them.
const IN_THE_SPECIFICATION: &[(&str, &[&str])] = &[
    ("send_counter", &["self.send_counter"]),
    ("recv_counter", &["self.recv_counter"]),
    ("send", &["self.send"]),
    ("recv", &["self.recv"]),
    // the view, and the function that says which signature each end makes
    (
        "role",
        &[
            "pub open spec fn site_of(role: Role) -> SignSite {",
            "match role {",
            "self.role",
        ],
    ),
    ("remote_falcon_pk", &["self.remote_falcon_pk@"]),
];

/// What differs between the lines of `code` that name a field and the list
/// for that field.
fn differences(file: &str, code: &str, expected: &[(&str, &[&str])]) -> Vec<String> {
    let mut found = Vec::new();
    for (field, lines) in expected {
        let named = lines_naming(code, field);
        let listed: Vec<String> = lines.iter().map(|l| (*l).to_owned()).collect();
        if named != listed {
            found.push(format!(
                "{file} names `{field}` on these lines:\n  {}\nand the list has:\n  {}",
                named.join("\n  "),
                listed.join("\n  ")
            ));
        }
    }
    found
}

#[test]
fn a_session_s_counters_and_keys_are_named_where_listed_and_nowhere_else() {
    let crypto = source("crypto.rs");
    let mut found = differences("src/crypto.rs", production(&crypto), IN_THE_SESSION_CODE);
    found.extend(differences(
        "src/session_spec.rs",
        &source("session_spec.rs"),
        IN_THE_SPECIFICATION,
    ));
    assert!(
        found.is_empty(),
        "the proofs about the session code count on these lists (see the top of this file):\n{}",
        found.join("\n")
    );

    // The peer's key is a public field: any file of the crate could write
    // it. None names it but the two read above.
    let src = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut elsewhere = Vec::new();
    // Every file under `src/`, folders included.
    let mut files: Vec<(String, PathBuf)> = Vec::new();
    let mut folders = vec![(String::new(), src)];
    while let Some((below, folder)) = folders.pop() {
        for entry in std::fs::read_dir(&folder).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            let shown = if below.is_empty() {
                name
            } else {
                format!("{below}/{name}")
            };
            if path.is_dir() {
                folders.push((shown, path));
            } else {
                files.push((shown, path));
            }
        }
    }
    files.sort();
    assert!(files.len() >= 10, "src/ looks wrong: {files:?}");
    for (name, path) in files {
        if name == "crypto.rs" || name == "session_spec.rs" {
            continue;
        }
        let code = strip_comment_lines(&std::fs::read_to_string(&path).unwrap());
        for line in lines_naming(&code, "remote_falcon_pk") {
            elsewhere.push(format!("src/{name}: {line}"));
        }
    }
    assert!(
        elsewhere.is_empty(),
        "the peer's key of a session is named outside src/crypto.rs:\n{}",
        elsewhere.join("\n")
    );

    // The modules under src/crypto.rs see its private fields too. They are:
    // the specification, read above; two counters of the tests, compiled
    // for tests only and written inside the file, so read above with it;
    // and the unit tests.
    assert_eq!(
        modules_declared(&crypto),
        [
            "mod session_spec;",
            "pub(crate) mod ml_kem_calls {",
            "pub(crate) mod kem_keys {",
            "mod tests {"
        ],
        "src/crypto.rs has a module this test does not know"
    );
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

#[test]
fn the_scan_sees_a_module_whatever_its_visibility() {
    let code = "mod a;\npub mod b {\npub(crate) mod c {\n    pub(in crate::x) mod d;\n\
                let model = 1;\nfn modulo() {}\npublic_mod();\n";
    assert_eq!(
        modules_declared(code),
        [
            "mod a;",
            "pub mod b {",
            "pub(crate) mod c {",
            "pub(in crate::x) mod d;"
        ]
    );
}

/// The scan sees a line that writes a counter or a key, and is not fooled by
/// a longer name.
#[test]
fn the_scan_sees_a_new_line_that_names_a_field() {
    let listed: &[(&str, &[&str])] = &[("send_counter", &["self.send_counter = next;"])];
    let as_listed = "        self.send_counter = next;\n";
    assert!(differences("example.rs", as_listed, listed).is_empty());

    for added in [
        "        self.send_counter = 0;",
        "        self.send_counter += 1;",
        "        let counter = &mut self.send_counter;",
        "        core::mem::swap(&mut self.send_counter, &mut other);",
        "        // prose, then code: \n        self.send_counter -= 1;",
    ] {
        let code = format!("{as_listed}{added}\n");
        assert!(
            !differences("example.rs", &strip_comment_lines(&code), listed).is_empty(),
            "the scan misses: {added}"
        );
    }

    // A line removed is seen too.
    assert!(!differences("example.rs", "", listed).is_empty());

    // `send` alone is not `send_counter`, `send_key` or `resend`.
    let keys: &[(&str, &[&str])] = &[("send", &[".send"])];
    let code =
        "            .send\n        let n = self.send_counter;\n        f(send_key, resend);\n";
    assert!(differences("example.rs", code, keys).is_empty());
    let code = "            .send\n        self.send = other;\n";
    assert!(!differences("example.rs", code, keys).is_empty());
}
