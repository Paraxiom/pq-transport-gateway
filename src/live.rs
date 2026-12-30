//! A value the gateway read from a file, which a reload replaces whole.
//!
//! The clients' file (`security.authorized_keys`) was read once, at the
//! start: a new client, or one taken out, meant a restart, and a restart
//! closes every tunnel. A [`Live`] value is what the gateway holds instead
//! of the value itself:
//!
//! - whoever judges a hello takes the value of that moment ([`Live::now`])
//!   and judges the whole hello against it, so a hello is never judged
//!   against half of one file and half of the next;
//! - a reload puts the next value in its place in one step
//!   ([`Live::replace`]): a reader sees the value before or the value
//!   after, never a mixture;
//! - whoever was let in earlier and is still served, a tunnel for one, can
//!   wait for the next value ([`Live::changes`]) and check that it is still
//!   let in.
//!
//! What reads the file, and decides whether what it read may replace the
//! value in force, is `src/reload.rs`.

use std::sync::Arc;
use tokio::sync::watch;

/// A value that is replaced whole, and never changed in place.
pub struct Live<T> {
    value: watch::Sender<Arc<T>>,
}

impl<T> Live<T> {
    pub fn new(value: T) -> Self {
        Self::from_arc(Arc::new(value))
    }

    pub fn from_arc(value: Arc<T>) -> Self {
        let (sender, _) = watch::channel(value);
        Self { value: sender }
    }

    /// The value in force at this moment. The caller keeps it for as long
    /// as its judgement lasts: a replacement in the meantime does not change
    /// what the caller holds.
    pub fn now(&self) -> Arc<T> {
        self.value.borrow().clone()
    }

    /// Put `value` in force. Who holds the value before keeps it; who asks
    /// from now on gets this one.
    pub fn replace(&self, value: T) {
        self.value.send_replace(Arc::new(value));
    }

    /// The value in force at this moment, with the means to wait for each
    /// one after it. Taken in one step: no replacement can fall between the
    /// value returned and the first one the receiver reports.
    pub fn changes(&self) -> (Arc<T>, watch::Receiver<Arc<T>>) {
        let mut receiver = self.value.subscribe();
        let now = receiver.borrow_and_update().clone();
        (now, receiver)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_reader_keeps_the_value_it_took() {
        let live = Live::new(1u32);
        let before = live.now();
        live.replace(2);
        assert_eq!(*before, 1);
        assert_eq!(*live.now(), 2);
    }

    #[tokio::test]
    async fn changes_reports_every_value_after_the_one_it_returned() {
        let live = Live::new("first");
        let (now, mut next) = live.changes();
        assert_eq!(*now, "first");
        // Nothing has changed since: the receiver has nothing to report.
        assert!(!next.has_changed().unwrap());
        live.replace("second");
        next.changed().await.unwrap();
        assert_eq!(**next.borrow_and_update(), "second");
        assert!(!next.has_changed().unwrap());
    }
}
