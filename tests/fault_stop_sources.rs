//! Checks on the source tree for the signing-fault stop (`src/signing.rs`):
//!
//! - no signature is made outside the chokepoint. Two halves since the
//!   provider layer (`src/provider.rs`): in `src/`, only `src/provider.rs`
//!   names the signers of `paraxiom-pqc`, and its code outside its test
//!   modules calls one of them exactly once, in `raw_sign`; and only
//!   `src/signing.rs` calls a provider's `raw_sign`, exactly once outside
//!   its test modules, under its stop on a signing fault;
//! - no other code path exits with the fault's exit code (86) than the two
//!   in `src/signing.rs` that must: the response to a fault, and the refusal
//!   to start while a fault record left by an earlier run exists; and the
//!   code avoids the values that already mean something else;
//! - the fault record is synced to disk: `fault_record::write` syncs the
//!   file before it links it to its final name, and the folder after. No
//!   test can see a sync (a test machine does not lose power), so this one
//!   reads the code.
//!
//! A grep over the sources, so it reads code, not behaviour: the tests in
//! `src/signing.rs` cover what the chokepoint does. It errs on the side of
//! refusing: only whole comment lines are left out, so a forbidden name in
//! a string or in a comment after code fails it too (reword the text).

use pq_qkd_proxy::signing::FALCON_FAULT_EXIT_CODE;
use std::path::{Path, PathBuf};

/// The code of a source file without its whole-line comments (doc comments
/// included), so that prose about signing is not taken for code. A comment
/// after code on the same line stays, and so does every string: cutting a
/// line at a `//` would also cut it inside a string such as a URL.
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

/// Every `.rs` file under `src/`, folders included, through
/// [`strip_comment_lines`]. A file in a folder is named by its path below
/// `src/` (`statuslog/merkle.rs`). So a rule that names `provider.rs` or
/// `signing.rs` means the file at the top, and every other file, at any
/// depth, is held to the rules for the rest.
fn sources() -> Vec<(String, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut out = Vec::new();
    for (name, path) in rust_files_under(&dir) {
        let text = std::fs::read_to_string(&path).unwrap();
        out.push((name, strip_comment_lines(&text)));
    }
    assert!(out.len() >= 10, "src/ looks wrong: {out:?}");
    out
}

/// The `.rs` files under `dir`, at any depth, each with its path below
/// `dir`, in a fixed order.
fn rust_files_under(dir: &Path) -> Vec<(String, PathBuf)> {
    fn walk(dir: &Path, below: &str, out: &mut Vec<(String, PathBuf)>) {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect();
        entries.sort();
        for path in entries {
            let name = path.file_name().unwrap().to_str().unwrap().to_owned();
            let shown = if below.is_empty() {
                name
            } else {
                format!("{below}/{name}")
            };
            if path.is_dir() {
                walk(&path, &shown, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                out.push((shown, path));
            }
        }
    }
    let mut out = Vec::new();
    walk(dir, "", &mut out);
    out
}

/// The walk reads folders, names a nested file by its path, and leaves out
/// what is not a Rust file.
#[test]
fn the_walk_of_the_source_tree_reads_folders() {
    let dir = std::env::temp_dir().join(format!("pqtg-walk-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("inner/deeper")).unwrap();
    for file in [
        "top.rs",
        "note.md",
        "inner/a.rs",
        "inner/deeper/b.rs",
        "inner/deeper/c.txt",
    ] {
        std::fs::write(dir.join(file), "").unwrap();
    }
    let names: Vec<String> = rust_files_under(&dir).into_iter().map(|(n, _)| n).collect();
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(names, ["inner/a.rs", "inner/deeper/b.rs", "top.rs"]);
}

/// `code` with the contents of its string and character literals replaced by
/// spaces, byte for byte, so that braces inside them do not count when
/// braces are matched. Lifetimes are left alone.
fn blank_literals(code: &str) -> String {
    let bytes = code.as_bytes();
    let mut out = bytes.to_vec();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    let step = if bytes[i] == b'\\' { 2 } else { 1 };
                    for b in out.iter_mut().skip(i).take(step) {
                        if *b != b'\n' {
                            *b = b' ';
                        }
                    }
                    i += step;
                }
                i += 1;
            }
            b'\'' => {
                // 'x' or '\x...': a character literal; anything else is a
                // lifetime or a label.
                let end = if bytes.get(i + 1) == Some(&b'\\') {
                    bytes[i + 2..]
                        .iter()
                        .position(|&b| b == b'\'')
                        .map(|p| i + 2 + p)
                } else {
                    std::str::from_utf8(&bytes[i + 1..])
                        .ok()
                        .and_then(|rest| rest.chars().next())
                        .map(|c| i + 1 + c.len_utf8())
                        .filter(|&j| bytes.get(j) == Some(&b'\''))
                };
                match end {
                    Some(j) => {
                        for b in &mut out[i + 1..j] {
                            *b = b' ';
                        }
                        i = j + 1;
                    }
                    None => i += 1,
                }
            }
            _ => i += 1,
        }
    }
    String::from_utf8(out).expect("only ASCII bytes were replaced")
}

/// The byte ranges of the `#[cfg(test)]` modules in `code`: the attribute
/// through the module's closing brace.
fn test_module_spans(code: &str) -> Vec<(usize, usize)> {
    let blanked = blank_literals(code);
    let mut spans = Vec::new();
    for (at, attr) in blanked.match_indices("#[cfg(test)]") {
        let after = at + attr.len();
        let rest = blanked[after..].trim_start();
        let item = after + (blanked.len() - after - rest.len());
        let is_module = ["mod ", "pub mod ", "pub(crate) mod ", "pub(super) mod "]
            .iter()
            .any(|p| rest.starts_with(p));
        if !is_module {
            continue;
        }
        // `mod name;` declares a module kept in another file (src/ has no
        // folders, and `test_log.rs` is checked like every other file).
        let open = match rest.find(['{', ';']) {
            Some(j) if rest.as_bytes()[j] == b'{' => item + j,
            _ => continue,
        };
        let mut depth = 0usize;
        let mut close = None;
        for (j, c) in blanked[open..].char_indices() {
            match c {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(open + j + 1);
                        break;
                    }
                }
                _ => {}
            }
        }
        spans.push((at, close.expect("a test module that ends")));
    }
    spans
}

/// `code` without its `#[cfg(test)]` modules: what a release build compiles.
fn production_code(code: &str) -> String {
    let mut out = String::new();
    let mut from = 0;
    for (start, end) in test_module_spans(code) {
        out.push_str(&code[from..start]);
        from = end;
    }
    out.push_str(&code[from..]);
    out
}

/// Each place `code` names the signer `sign::sign` itself: not followed by a
/// character that would continue the name (`sign::sign_randomized` and the
/// like are caught by name).
fn signer_paths(code: &str) -> Vec<usize> {
    code.match_indices("sign::sign")
        .filter(|(i, m)| {
            !code[i + m.len()..]
                .chars()
                .next()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
        })
        .map(|(i, _)| i)
        .collect()
}

/// What may be taken from `paraxiom_pqc::sign`: types, key generation and
/// verification, never a signer.
const ALLOWED_FROM_SIGN: &[&str] = &[
    "self",
    "SignAlgorithm",
    "Signature",
    "SigningKey",
    "VerificationKey",
    "SignKeypair",
    "keypair",
    "verify",
    "FALCON_SIGNING_AVAILABLE",
];

/// The names a `use` statement takes from `paraxiom_pqc::sign` (`*` for a
/// glob import).
fn names_used_from_sign(code: &str) -> Vec<String> {
    let mut names = Vec::new();
    let mut rest = code;
    while let Some(i) = rest.find("paraxiom_pqc::sign::") {
        rest = &rest[i + "paraxiom_pqc::sign::".len()..];
        if let Some(list) = rest.strip_prefix('{') {
            let end = list.find('}').expect("closed import list");
            names.extend(
                list[..end]
                    .split(',')
                    .map(|n| n.trim().to_owned())
                    .filter(|n| !n.is_empty()),
            );
        } else if rest.starts_with('*') {
            names.push("*".to_owned());
        } else {
            let end = rest
                .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            names.push(rest[..end].to_owned());
        }
    }
    names
}

/// Text that reaches a signer, or a crate that holds one, without the
/// chokepoint.
const FORBIDDEN: &[&str] = &[
    "sign::sign_",
    "sign_randomized",
    "sign_deterministic_dangerous",
    "paraxiom_pqc::sign as",
    "paraxiom_pqc::sign;",
    "paraxiom_pqc::{",
    "falcon::",
    "slh_dsa::",
    "ml_dsa::",
];

/// Every way the code of one file, other than `src/signing.rs`, could reach a
/// signer without going through the chokepoint.
fn chokepoint_violations(name: &str, code: &str) -> Vec<String> {
    let mut found = Vec::new();
    if !signer_paths(code).is_empty() {
        found.push(format!("src/{name} names the signer sign::sign"));
    }
    for forbidden in FORBIDDEN {
        if code.contains(forbidden) {
            found.push(format!("src/{name} contains {forbidden:?}"));
        }
    }
    for imported in names_used_from_sign(code) {
        if !ALLOWED_FROM_SIGN.contains(&imported.as_str()) {
            found.push(format!(
                "src/{name} takes {imported:?} from paraxiom_pqc::sign"
            ));
        }
    }
    found
}

/// What the one file that holds the signer may hold outside its test
/// modules: one call to the signer, `paraxiom_pqc::sign::sign(`, and no other
/// signer. That file is `src/provider.rs`; until the provider layer it was
/// `src/signing.rs`.
fn signer_holder_problems(name: &str, code: &str) -> Vec<String> {
    let production = production_code(code);
    let mut problems = Vec::new();
    let calls = signer_paths(&production);
    if calls.len() != 1 {
        problems.push(format!(
            "src/{name} names the signer {} times outside its test modules, not once",
            calls.len()
        ));
    }
    for at in calls {
        if !production[..at].ends_with("paraxiom_pqc::")
            || !production[at..].starts_with("sign::sign(")
        {
            problems.push(format!(
                "src/{name} names the signer other than as paraxiom_pqc::sign::sign("
            ));
        }
    }
    for other in FORBIDDEN.iter().take(3) {
        if production.contains(other) {
            problems.push(format!("src/{name} contains {other:?}"));
        }
    }
    problems
}

/// The name of the provider's signer, which only `src/signing.rs` may call.
const PROVIDER_SIGNER: &str = "raw_sign";

/// Each place `code` names the provider's signer as a whole word.
fn provider_signer_uses(code: &str) -> Vec<usize> {
    code.match_indices(PROVIDER_SIGNER)
        .filter(|(i, m)| {
            let before = code[..*i].chars().next_back();
            let after = code[i + m.len()..].chars().next();
            !before.is_some_and(|c| c.is_alphanumeric() || c == '_')
                && !after.is_some_and(|c| c.is_alphanumeric() || c == '_')
        })
        .map(|(i, _)| i)
        .collect()
}

/// What `src/signing.rs` may hold outside its test modules: no signer of
/// `paraxiom-pqc` at all, and one call to the provider's signer, written
/// `.raw_sign(`, which is the call its fault stop wraps.
fn signing_rs_problems(code: &str) -> Vec<String> {
    let production = production_code(code);
    let mut problems = chokepoint_violations("signing.rs", &production);
    let uses = provider_signer_uses(&production);
    if uses.len() != 1 {
        problems.push(format!(
            "src/signing.rs names the provider's signer {} times outside its test modules, \
             not once",
            uses.len()
        ));
    }
    for at in uses {
        if !production[..at].ends_with('.')
            || !production[at..].starts_with(&format!("{PROVIDER_SIGNER}("))
        {
            problems.push("src/signing.rs names the provider's signer other than as a call".into());
        }
    }
    problems
}

#[test]
fn no_signature_is_made_outside_the_chokepoint() {
    let mut checked = 0;
    let mut violations = Vec::new();
    let mut holders = 0;
    let mut callers = 0;
    for (name, code) in sources() {
        if name == "provider.rs" {
            // The one file that holds the signer.
            violations.extend(signer_holder_problems(&name, &code));
            holders += 1;
            continue;
        }
        if name == "signing.rs" {
            // The one file that calls the provider's signer.
            violations.extend(signing_rs_problems(&code));
            callers += 1;
            continue;
        }
        if name == "crypto.rs" {
            // The scan sees what this file takes from paraxiom_pqc::sign:
            // three types in its import, and key generation, twice, in a
            // test that builds a malformed identity.
            assert_eq!(
                names_used_from_sign(&code),
                [
                    "SignAlgorithm",
                    "SigningKey",
                    "VerificationKey",
                    "keypair",
                    "keypair"
                ]
            );
        }
        violations.extend(chokepoint_violations(&name, &code));
        // No other file reaches the provider's signer, in its tests either:
        // a signature that skipped `signing::sign` would skip the fault stop.
        if !provider_signer_uses(&code).is_empty() {
            violations.push(format!("src/{name} names the provider's signer, raw_sign"));
        }
        checked += 1;
    }
    assert_eq!(holders, 1, "src/provider.rs must hold the one signer");
    assert_eq!(callers, 1, "src/signing.rs must hold the one call to it");
    assert!(
        violations.is_empty(),
        "every signature must go through crate::signing::sign (src/signing.rs), and through \
         it to the provider's one signer (src/provider.rs):\n{}",
        violations.join("\n")
    );
    assert!(checked >= 10, "only {checked} files checked");
}

/// The scan catches the ways around the chokepoint it is there to catch, and
/// lets key types and verification through.
#[test]
fn the_chokepoint_scan_catches_a_direct_signer_call() {
    for bad in [
        "let s = sign::sign(&key, msg);",
        "let s = paraxiom_pqc::sign::sign(&key, msg);",
        "let s = sign::sign (&key, msg);",
        "let signer = sign::sign;",
        "let s = (sign::sign)(&key, msg);",
        "let s = f(\"https://kme.example\", sign::sign(&k, m));",
        "let s = sign::sign(&k, m); // a comment after the code",
        "use paraxiom_pqc::sign::{self, sign};",
        "use paraxiom_pqc::sign::{sign as s, SigningKey};",
        "use paraxiom_pqc::sign::*;",
        "use paraxiom_pqc::sign::sign_randomized;",
        "let s = sign::sign_deterministic_dangerous(&key, msg);",
        "use paraxiom_pqc::sign as s;",
        "use paraxiom_pqc::{kem, sign};",
    ] {
        let code = strip_comment_lines(bad);
        assert!(
            !chokepoint_violations("example.rs", &code).is_empty(),
            "the scan misses: {bad}"
        );
    }
    let fine = "use paraxiom_pqc::sign::{self, SignAlgorithm, SigningKey};\n\
                // the signer is sign::sign(&key, msg), reached through signing::sign\n\
                let ok = sign::verify(&vk, msg, &sig);\n\
                let kp = sign::keypair(SignAlgorithm::Falcon512);\n\
                let s = signing::sign(&kp.sk, msg, SignSite::LibraryCaller);";
    assert_eq!(
        chokepoint_violations("example.rs", &strip_comment_lines(fine)),
        Vec::<String>::new()
    );
}

/// The count in `src/signing.rs` covers all of it but its test modules: a
/// signer call after a test module counts, one inside a test module does
/// not, and braces inside strings and character literals do not confuse it.
#[test]
fn the_signer_count_covers_everything_but_the_test_modules() {
    let one = "fn sign() { paraxiom_pqc::sign::sign(key, msg) }\n\
               #[cfg(test)]\n\
               mod sites { fn f() { let _ = \"}\"; let _ = '}'; } }\n\
               #[cfg(test)]\n\
               mod tests { fn t() { paraxiom_pqc::sign::sign(&bad, b\"msg\"); let _ = \"{\"; } }\n";
    assert_eq!(
        signer_holder_problems("provider.rs", one),
        Vec::<String>::new()
    );
    let after_a_test_module = format!("{one}fn later() {{ paraxiom_pqc::sign::sign(key, msg) }}\n");
    assert!(!signer_holder_problems("provider.rs", &after_a_test_module).is_empty());
    let as_a_value = "fn sign() { let s = paraxiom_pqc::sign::sign; s(key, msg) }\n";
    assert!(!signer_holder_problems("provider.rs", as_a_value).is_empty());
    let none = "fn sign() { Ok(()) }\n#[cfg(test)]\nmod tests { fn t() { paraxiom_pqc::sign::sign(k, m); } }\n";
    assert!(!signer_holder_problems("provider.rs", none).is_empty());
    let other = "fn sign() { paraxiom_pqc::sign::sign(key, msg); paraxiom_pqc::sign::sign_randomized(key, msg) }\n";
    assert!(!signer_holder_problems("provider.rs", other).is_empty());
    // A test module kept in another file removes nothing here.
    let declared =
        "#[cfg(test)]\nmod test_log;\nfn sign() { paraxiom_pqc::sign::sign(key, msg) }\n";
    assert_eq!(
        signer_holder_problems("provider.rs", declared),
        Vec::<String>::new()
    );
    assert_eq!(production_code(declared), declared);
}

/// The rule for `src/signing.rs`: one call to the provider's signer outside
/// its test modules, written as a call, and no signer of `paraxiom-pqc`.
#[test]
fn the_signing_rs_rule_catches_a_second_way_to_a_signer() {
    let fine = "fn sign_through(p: &dyn CryptoProvider) { guard(|| p.raw_sign(key, msg)) }\n\
                #[cfg(test)]\n\
                mod tests { fn t() { let _ = fake.raw_sign(&k, b\"m\"); paraxiom_pqc::sign::sign(&k, m); } }\n";
    assert_eq!(signing_rs_problems(fine), Vec::<String>::new());
    for bad in [
        // no call at all
        "fn sign_through() { Ok(()) }\n",
        // two calls
        "fn a(p: &P) { p.raw_sign(k, m) }\nfn b(p: &P) { p.raw_sign(k, m) }\n",
        // the signer taken as a value
        "fn a(p: &P) { let f = P::raw_sign; f(p, k, m) }\n",
        // the library's signer, as before the provider layer
        "fn a(p: &P) { p.raw_sign(k, m); paraxiom_pqc::sign::sign(k, m) }\n",
        "fn a(p: &P) { p.raw_sign(k, m); sign::sign_randomized(k, m) }\n",
    ] {
        assert!(
            !signing_rs_problems(bad).is_empty(),
            "the rule misses: {bad}"
        );
    }
    // A name that only contains the signer's name is not the signer.
    assert!(provider_signer_uses("fn raw_sign_count() {} let n = my_raw_sign;").is_empty());
    assert_eq!(provider_signer_uses("x.raw_sign(k, m)").len(), 1);
}

/// The argument of each `process::exit(...)` call, with the file it is in,
/// test code included.
fn exit_calls() -> Vec<(String, String)> {
    let mut calls = Vec::new();
    for (name, code) in sources() {
        let mut rest = code.as_str();
        while let Some(i) = rest.find("process::exit(") {
            rest = &rest[i + "process::exit(".len()..];
            let end = rest.find(')').expect("closed call");
            calls.push((name.clone(), rest[..end].trim().to_owned()));
        }
    }
    calls
}

#[test]
fn no_other_code_path_exits_with_the_fault_code() {
    assert_eq!(FALCON_FAULT_EXIT_CODE, 86);
    let calls = exit_calls();
    // The scan sees the exits there are: `--verify-audit-log`'s 1 and 2.
    for known in ["1", "2"] {
        assert!(
            calls.contains(&("main.rs".to_owned(), known.to_owned())),
            "the scan missed main.rs's exit({known}): {calls:?}"
        );
    }
    let mut by_variable = Vec::new();
    for (name, arg) in &calls {
        match arg.parse::<i32>() {
            Ok(n) => assert_ne!(
                n, FALCON_FAULT_EXIT_CODE,
                "src/{name} exits with {n}, the signing-fault exit code"
            ),
            Err(_) => by_variable.push((name.as_str(), arg.as_str())),
        }
    }
    // The only exit whose code is not a literal is the production effect of
    // the chokepoint, `ProcessEffects::exit(code)`.
    assert_eq!(by_variable, vec![("signing.rs", "code")], "{calls:?}");

    // And in the code a release build compiles, only two functions ask for
    // that exit, both in src/signing.rs and both with the constant: the
    // response to a fault (`stop`, called by `guard`), and the refusal to
    // start while a fault record left by an earlier run exists
    // (`startup_check`, called by `check_fault_record_at_startup`).
    let mut asks = Vec::new();
    for (name, code) in sources() {
        let code = production_code(&code);
        let blanked = blank_literals(&code);
        for (i, _) in code.match_indices(".exit(") {
            let arg_end = code[i..].find(')').unwrap() + i;
            asks.push((
                name.clone(),
                enclosing_fn(&blanked, i),
                code[i + ".exit(".len()..arg_end].to_owned(),
            ));
        }
        for literal in ["exit(86", "ExitCode::from(86", "ExitCode::from(FALCON"] {
            assert!(!code.contains(literal), "src/{name} contains {literal:?}");
        }
    }
    let expected = |f: &str| {
        (
            "signing.rs".to_owned(),
            f.to_owned(),
            "FALCON_FAULT_EXIT_CODE".to_owned(),
        )
    };
    assert_eq!(
        asks,
        vec![expected("stop"), expected("startup_check")],
        "only crate::signing::stop and crate::signing::startup_check may request the \
         signing-fault exit"
    );
}

/// The name of the function whose `fn` comes last before byte `at` of
/// `code`, a text whose literals are blanked (`blank_literals`), so that a
/// `fn ` inside a string does not count.
fn enclosing_fn(code: &str, at: usize) -> String {
    let before = &code[..at];
    let start = before
        .match_indices("fn ")
        .filter(|(i, _)| {
            !before[..*i]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
        })
        .map(|(i, m)| i + m.len())
        .last()
        .expect("a function before the call");
    code[start..]
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect()
}

#[test]
fn enclosing_fn_names_the_function_a_call_is_in() {
    let code = "fn stop<E>(e: &E) { e.exit(X) }\n\
                pub(crate) fn startup_check(e: &E) { let s = \"fn fake \"; e.exit(X) }\n\
                fn shelfn () { e.exit(Y) }\n";
    let blanked = blank_literals(code);
    let names: Vec<String> = code
        .match_indices(".exit(")
        .map(|(i, _)| enclosing_fn(&blanked, i))
        .collect();
    assert_eq!(names, ["stop", "startup_check", "shelfn"]);
}

/// The body of the first function named `name` in `code`, a text whose
/// literals are blanked (`blank_literals`): from its opening brace through
/// the matching closing brace.
fn fn_body<'a>(code: &'a str, name: &str) -> &'a str {
    let start = code
        .match_indices(&format!("fn {name}("))
        .map(|(i, _)| i)
        .find(|&i| {
            !code[..i]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
        })
        .unwrap_or_else(|| panic!("no fn {name}( in the code"));
    let open = start + code[start..].find('{').expect("a body");
    let mut depth = 0usize;
    for (i, c) in code[open..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return &code[open..=open + i];
                }
            }
            _ => {}
        }
    }
    panic!("fn {name} has no closing brace");
}

#[test]
fn fn_body_takes_the_whole_body_of_the_named_function() {
    let code = "fn other() { a() }\n\
                pub(crate) fn write(p: &P) -> R { if x { y() } else { z(\"}\") } }\n\
                fn rewrite() {}\n";
    let blanked = blank_literals(code);
    let body = fn_body(&blanked, "write");
    assert!(body.starts_with("{ if x { y() }"), "{body}");
    assert!(body.ends_with("} }"), "{body}");
    assert!(!body.contains("rewrite"), "{body}");
}

/// The record survives a power cut only once it is on disk: in
/// `fault_record::write`, the file is synced (`sync_all`) before the hard
/// link that gives it its final name, and the folder is opened and synced
/// after that link, so that the name is on disk too.
#[test]
fn the_fault_record_is_synced_before_it_is_linked_and_its_folder_after() {
    let (_, code) = sources()
        .into_iter()
        .find(|(name, _)| name == "fault_record.rs")
        .expect("src/fault_record.rs");
    let blanked = blank_literals(&production_code(&code));
    let body = fn_body(&blanked, "write");
    let link = body
        .find("fs::hard_link(")
        .expect("write links the record to its final name with fs::hard_link");
    let file_sync = body
        .find("file.sync_all()")
        .expect("write syncs the file with file.sync_all()");
    assert!(
        file_sync < link,
        "the file must be synced before it is linked to its final name"
    );
    let dir_open = body[link..]
        .find("File::open(dir)")
        .map(|i| link + i)
        .expect("after the link, write opens the record's folder with File::open(dir)");
    assert!(
        body[dir_open..].contains(".sync_all()"),
        "and syncs it with sync_all()"
    );
}

/// The code avoids every value that already means something: success, the
/// binary's own 1 and 2, the `sysexits.h` range, a Rust panic, and what the
/// shell reserves.
#[test]
fn the_fault_exit_code_means_nothing_else() {
    let code = FALCON_FAULT_EXIT_CODE;
    assert!(code > 2, "0, 1 and 2 are taken");
    assert!(
        !(64..=78).contains(&code),
        "64 to 78 are the sysexits.h codes"
    );
    assert_ne!(code, 101, "101 is a Rust panic");
    assert!(code < 126, "126 and up belong to the shell and to signals");
}

/// Each place in `sources`, outside the test modules, that marks a key as
/// tried: the file and the function it is in.
fn tried_markers(sources: &[(String, String)]) -> Vec<(String, String)> {
    let mut marks = Vec::new();
    for (name, code) in sources {
        let blanked = blank_literals(&production_code(code));
        for (at, _) in blanked.match_indices(".mark_tried(") {
            marks.push((name.clone(), enclosing_fn(&blanked, at)));
        }
    }
    marks
}

/// A key of an algorithm the check at startup leaves out signs nothing
/// before its own trial signature has verified
/// (`signing::the_first_signature_is_the_trial`). The tests show that for the
/// keys they make. For every caller it holds only if two things are true of
/// the code, which this test reads:
///
/// - outside the test modules, two places mark a key as tried, each after
///   it has checked the trial signature: `keystore::load`, for a key read
///   from its file, and `suite::SigIdentity::generate`, for a key it has
///   just made (since the hash profile, 26 November 2026: a handshake
///   identity may be of the slow algorithm);
/// - `sign` asks before it reaches the signer and stops on the answer, and
///   nothing else outside the test modules calls `sign_through`.
#[test]
fn a_key_is_marked_tried_by_the_key_store_alone_and_sign_asks_first() {
    let sources = sources();
    assert_eq!(
        tried_markers(&sources),
        [
            ("keystore.rs".to_owned(), "load".to_owned()),
            ("suite.rs".to_owned(), "generate".to_owned())
        ],
        "who marks a key as tried"
    );

    let code_of = |file: &str| {
        let (_, code) = sources.iter().find(|(name, _)| name == file).unwrap();
        blank_literals(&production_code(code))
    };
    let keystore = code_of("keystore.rs");
    let load = fn_body(&keystore, "load");
    let checked = load
        .find("if !verified")
        .expect("load checks its trial signature");
    let marked = load.find(".mark_tried(").unwrap();
    assert!(
        checked < marked,
        "load marks the key before it has checked the trial signature"
    );
    // The same of the second place: it signs the trial at the trial's own
    // site, checks it, and only then marks.
    let suite = code_of("suite.rs");
    let generate = fn_body(&suite, "generate");
    let tried = generate
        .find("SignSite::KeyFileCheck")
        .expect("generate signs its trial at the trial's site");
    let checked = generate
        .find("if !verified")
        .expect("generate checks its trial signature");
    let marked = generate.find(".mark_tried(").unwrap();
    assert!(
        tried < checked && checked < marked,
        "generate marks the key before it has checked the trial signature"
    );

    let signing = code_of("signing.rs");
    let sign = fn_body(&signing, "sign");
    let asked = sign
        .find("the_first_signature_is_the_trial(")
        .expect("sign asks whether the key was tried");
    let signed = sign
        .find("sign_through(")
        .expect("sign reaches the signer through sign_through");
    assert!(asked < signed, "sign reaches the signer before it asks");
    assert!(
        sign[asked..signed].contains(")?;"),
        "sign does not stop on the answer"
    );
    let callers: Vec<String> = signing
        .match_indices("sign_through(")
        .map(|(at, _)| enclosing_fn(&signing, at))
        .collect();
    assert_eq!(callers, ["sign"], "who calls sign_through");
}

/// The scan for the mark sees a second place that sets it.
#[test]
fn the_scan_for_the_tried_mark_sees_a_second_marker() {
    let fine = "pub fn load(path: &Path) -> Result<StoredKey> { handle.mark_tried(); }\n\
                #[cfg(test)]\nmod tests { fn t() { key.mark_tried(); } }\n";
    let sources = vec![("keystore.rs".to_owned(), fine.to_owned())];
    assert_eq!(
        tried_markers(&sources),
        [("keystore.rs".to_owned(), "load".to_owned())]
    );
    let planted = "fn import(secret: &[u8]) -> KeyHandle { handle.mark_tried(); handle }\n";
    let sources = vec![
        ("keystore.rs".to_owned(), fine.to_owned()),
        ("provider.rs".to_owned(), planted.to_owned()),
    ];
    assert_eq!(tried_markers(&sources).len(), 2);
    // A mark named in a string is not one.
    let text = "fn say() { log(\"call key.mark_tried() later\"); }\n";
    assert!(tried_markers(&[("x.rs".to_owned(), text.to_owned())]).is_empty());
}
