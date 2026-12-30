//! The flag Verus sets keeps out of a normal build only what is for Verus.
//!
//! Verus sets a flag, `verus_only`, while it checks the library. The sources
//! use it to keep Verus's own material out of a normal build: contracts,
//! specifications, proof steps. The flag could also be used the other way:
//! a line compiled only without the flag would run in every build and never
//! be read by Verus, and a line compiled only with it could change what
//! Verus sees a function do. Either would make a record such as
//! `formal/VERUS-REPLAY-RESULTS-2026-11-13.md` say more than was checked.
//!
//! This test reads every file under `src/` and holds the uses of the flag to
//! a short list of forms:
//!
//! - an attribute that carries a contract or marks an item for Verus;
//! - the two compiler features Verus needs, in `src/lib.rs`;
//! - `#[cfg(verus_only)]` in front of a module, an import, or a proof step
//!   (`proof!`, `proof_decl!`), which can read a function's variables and
//!   cannot write them.
//!
//! A grep over the source: it reads code, not behaviour. It is about this
//! one flag; the other conditions a build can have (tests, features) are not
//! looked at here.

use std::path::PathBuf;

/// The lines of a source file without its whole-line comments, trimmed.
fn code_lines(text: &str) -> Vec<String> {
    text.lines()
        .map(str::trim)
        .map(|l| if l.starts_with("//") { "" } else { l })
        .map(str::to_owned)
        .collect()
}

/// Whether a line that names the flag does so in one of the forms a normal
/// build can ignore.
fn names_the_flag_as_allowed(line: &str) -> bool {
    line == "#[cfg(verus_only)]"
        || line == "#[cfg_attr(verus_only, verus_verify)]"
        || line.starts_with("#[cfg_attr(verus_only, verus_spec(")
        || line == "#![cfg_attr(verus_only, feature(proc_macro_hygiene))]"
        || line == "#![cfg_attr(verus_only, feature(allocator_api))]"
}

/// Whether what stands behind `#[cfg(verus_only)]` is a module, an import or
/// a proof step.
fn is_for_verus_alone(line: &str) -> bool {
    [
        "mod ",
        "pub(crate) mod ",
        "use ",
        "proof! {",
        "proof_decl! {",
    ]
    .iter()
    .any(|start| line.starts_with(start))
}

/// What is wrong with the uses of the flag in one file, if anything.
fn misuses(name: &str, text: &str) -> Vec<String> {
    let lines = code_lines(text);
    let mut found = Vec::new();
    for (n, line) in lines.iter().enumerate() {
        if !line.contains("verus_only") {
            continue;
        }
        if !names_the_flag_as_allowed(line) {
            found.push(format!("{name}:{}: `{line}`", n + 1));
            continue;
        }
        if line == "#[cfg(verus_only)]" {
            // Other attributes may stand between the flag and its item.
            let behind = lines[n + 1..]
                .iter()
                .find(|l| !l.is_empty() && !l.starts_with("#["))
                .map_or("", String::as_str);
            if !is_for_verus_alone(behind) {
                found.push(format!(
                    "{name}:{}: `#[cfg(verus_only)]` in front of `{behind}`",
                    n + 1
                ));
            }
        }
    }
    found
}

#[test]
fn the_flag_keeps_out_only_what_is_for_verus() {
    let src = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
    // Every file under `src/`, folders included. Each is a Rust file: what
    // is not would be a file this test cannot read for the flag.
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
                assert!(
                    path.extension().is_some_and(|e| e == "rs"),
                    "src/{shown} is not a Rust file"
                );
                files.push((shown, path));
            }
        }
    }
    files.sort();
    assert!(files.len() >= 10, "src/ looks wrong: {files:?}");

    let mut found = Vec::new();
    let mut uses = 0;
    for (name, path) in &files {
        let text = std::fs::read_to_string(path).unwrap();
        uses += code_lines(&text)
            .iter()
            .filter(|l| l.contains("verus_only"))
            .count();
        found.extend(misuses(name, &text));
    }
    assert!(
        found.is_empty(),
        "the flag `verus_only` is used in a form this test does not know (see the top of this file):\n{}",
        found.join("\n")
    );
    // The scan found the uses there are: the session code, the relay's
    // position and the replay guard carry dozens between them.
    assert!(uses >= 40, "only {uses} uses of the flag were found");
}

/// The scan sees what it is for.
#[test]
fn the_scan_sees_a_misuse() {
    let fine = "\
#[cfg(verus_only)]
#[path = \"replay_spec.rs\"]
mod spec;
#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg_attr(verus_only, verus_verify)]
impl Guard {
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures r == 1,
    ))]
    fn one(&mut self) -> u8 {
        // #[cfg(not(verus_only))] in a comment is not code
        #[cfg(verus_only)]
        proof_decl! { let ghost before = *self; }
        #[cfg(verus_only)]
        proof! { assert(true); }
        1
    }
}
";
    assert_eq!(misuses("fine.rs", fine), Vec::<String>::new());

    for (planted, why) in [
        (
            "#[cfg(not(verus_only))]\nself.seen.clear();\n",
            "a line Verus never reads",
        ),
        (
            "#[cfg(verus_only)]\nreturn Verdict::Replay;\n",
            "a line only Verus reads",
        ),
        (
            "#[cfg(verus_only)]\nself.order.pop_front();\n",
            "a change only Verus sees",
        ),
        (
            "if cfg!(verus_only) { return; }\n",
            "the flag read in an expression",
        ),
        (
            "#[cfg(any(test, verus_only))]\nfn helper() {}\n",
            "the flag mixed with another",
        ),
        (
            "#[cfg_attr(verus_only, allow(unused))]\nfn helper() {}\n",
            "another attribute behind the flag",
        ),
        (
            "#[cfg(verus_only)]\n#[inline]\nfn helper() {}\n",
            "a function only Verus compiles",
        ),
    ] {
        assert!(
            !misuses("planted.rs", &format!("{fine}{planted}")).is_empty(),
            "the scan misses {why}: {planted}"
        );
    }
}
