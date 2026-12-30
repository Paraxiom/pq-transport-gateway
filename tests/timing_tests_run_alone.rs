//! The relay's timing tests are run on their own, after the rest.
//!
//! They measure time, and so the host's scheduling with the relay's. Run
//! among the other tests on a busy machine they failed in some runs on
//! unchanged code. So each test of `relay::tests::timing` is set aside from
//! the plain run (`#[ignore]`), and the continuous integration and the
//! contributing guide run them alone:
//!
//! ```text
//! cargo test relay::tests::timing -- --ignored
//! ```
//!
//! A test that is set aside and that nothing runs is a test that is gone.
//! This file reads the sources so that the arrangement cannot come apart
//! quietly: a timing test added without the mark, the mark taken off one,
//! or the second run dropped from the continuous integration, fails here.

const RELAY: &str = include_str!("../src/relay.rs");
const CI: &str = include_str!("../.github/workflows/ci.yml");
const CONTRIBUTING: &str = include_str!("../CONTRIBUTING.md");

/// The command that runs them, as the reason of every mark gives it.
const ALONE: &str = "cargo test relay::tests::timing -- --ignored";
const MARK: &str =
    "#[ignore = \"a timing test, run on its own: cargo test relay::tests::timing -- --ignored\"]";

/// The text of the `timing` module: from its opening line to the end of the
/// file, where it is the last module of the relay's tests.
fn timing_module() -> &'static str {
    let opening = "\n    mod timing {\n";
    assert_eq!(
        RELAY.matches(opening).count(),
        1,
        "src/relay.rs: one module named timing"
    );
    let at = RELAY.find(opening).unwrap();
    let module = &RELAY[at..];
    assert!(
        !module[opening.len()..].contains("\n    mod "),
        "the timing module is no longer the last one of the relay's tests: this reader takes it \
         to run to the end of the file"
    );
    module
}

#[test]
fn every_timing_test_of_the_relay_is_set_aside_for_a_run_of_its_own() {
    let module = timing_module();
    let lines: Vec<&str> = module.lines().collect();
    let mut names = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let attribute = line.trim();
        if attribute != "#[test]" && !attribute.starts_with("#[tokio::test") {
            continue;
        }
        let mark = lines[i + 1].trim();
        let function = lines[i + 2].trim();
        assert_eq!(
            mark, MARK,
            "a test of relay::tests::timing is not set aside for a run of its own: {function}"
        );
        let name = function
            .strip_prefix("fn ")
            .or_else(|| function.strip_prefix("async fn "))
            .and_then(|rest| rest.split('(').next())
            .unwrap_or_else(|| panic!("not a test function: {function}"));
        names.push(name);
    }
    // The four there are. A fifth is welcome: add it here, with its mark.
    assert_eq!(
        names,
        [
            "commit_positions_take_the_same_time_under_every_policy",
            "an_overrun_is_counted_and_logged",
            "a_burst_of_sessions_waits_for_places_the_same_way_under_every_policy",
            "a_burst_of_sessions_over_real_pads_does_not_overrun_the_default_window",
        ]
    );
    // No mark is spent outside that module: a test set aside elsewhere under
    // this reason would be run by the same command, among these.
    assert_eq!(RELAY.matches(MARK).count(), names.len());
    assert!(MARK.contains(ALONE));
}

#[test]
fn the_timing_tests_are_run_by_the_continuous_integration_and_named_in_the_guide() {
    // The plain run, then the timing tests alone, as two steps of one job.
    let plain = CI
        .find("run: cargo test --verbose\n")
        .expect("the plain test run");
    let alone = CI
        .find("run: cargo test --verbose relay::tests::timing -- --ignored\n")
        .expect("the run of the timing tests on their own");
    assert!(
        plain < alone,
        "the timing tests run after the rest, not before"
    );
    assert!(
        CONTRIBUTING.contains(&format!("`{ALONE}`")),
        "CONTRIBUTING.md names the command"
    );
}
