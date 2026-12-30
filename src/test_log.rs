//! WARN lines the code logs, caught for tests.
//!
//! One subscriber, installed once as the default for the whole test process,
//! keeps every WARN line with the thread that logged it. A subscriber set for
//! one thread alone (`tracing::subscriber::with_default`) misses lines when
//! tests run in parallel: `tracing` caches, for each log statement, whether
//! any subscriber listens, and a test on another thread, with no subscriber,
//! that reaches the statement first caches "no". Shared by every module's
//! tests, because a process has one default subscriber.

use std::sync::{Mutex, Once};
use std::thread::ThreadId;
use tracing::field::{Field, Visit};
use tracing::{Level, Metadata, Subscriber};
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};

static LINES: Mutex<Vec<(ThreadId, String)>> = Mutex::new(Vec::new());
static INSTALL: Once = Once::new();

struct Message(String);

impl Visit for Message {
    fn record_debug(&mut self, field: &Field, value: &dyn std::fmt::Debug) {
        if field.name() == "message" {
            self.0 = format!("{value:?}");
        }
    }
}

struct Warnings;

impl<S: Subscriber> Layer<S> for Warnings {
    fn enabled(&self, metadata: &Metadata<'_>, _: Context<'_, S>) -> bool {
        *metadata.level() == Level::WARN
    }

    fn on_event(&self, event: &tracing::Event<'_>, _: Context<'_, S>) {
        let mut message = Message(String::new());
        event.record(&mut message);
        let mut lines = LINES.lock().unwrap_or_else(|p| p.into_inner());
        lines.push((std::thread::current().id(), message.0));
    }
}

fn install() {
    INSTALL.call_once(|| {
        tracing::subscriber::set_global_default(tracing_subscriber::registry().with(Warnings))
            .expect("no other test sets a default subscriber");
    });
}

/// The WARN lines this thread logs while `f` runs.
pub(crate) fn warnings_during(f: impl FnOnce()) -> Vec<String> {
    install();
    let me = std::thread::current().id();
    let start = mark();
    f();
    let lines = LINES.lock().unwrap_or_else(|p| p.into_inner());
    lines[start..]
        .iter()
        .filter(|(thread, _)| *thread == me)
        .map(|(_, line)| line.clone())
        .collect()
}

/// Where the lines logged from now on start, on any thread: for code that
/// logs from threads the test does not own, such as tokio's workers.
pub(crate) fn mark() -> usize {
    install();
    LINES.lock().unwrap_or_else(|p| p.into_inner()).len()
}

/// The WARN lines logged on any thread since `mark`, by this test or by
/// others running at the same time: filter them by what they say.
pub(crate) fn warnings_since(mark: usize) -> Vec<String> {
    let lines = LINES.lock().unwrap_or_else(|p| p.into_inner());
    lines[mark..].iter().map(|(_, line)| line.clone()).collect()
}
