//! Where one direction of a relay session stands: its ratchet generation
//! (the epoch) and how many records it has sealed or opened in that epoch.
//! The nonce of a record is its position, `epoch(4) || counter(8)`.
//!
//! This file is small on purpose. Verus checks every function in it, for
//! every input (`src/relay_position_spec.rs` holds the specification and the
//! proofs; `formal/VERUS-RELAY-RESULTS-2026-11-13.md` says what was run). The
//! two fields are private to this file, so the rest of the relay
//! (`src/relay.rs`), which Verus does not read, can move a position only
//! through the functions below, and can seal or open a record only at the
//! position's own nonce.
//!
//! What follows from the contracts, whatever the caller does: a position
//! only moves forward, and no two records sealed through one position carry
//! the same nonce, across epochs and whatever the key.

use crate::provider::AeadKey;

// The specification, for Verus. `verus_only` is a flag Verus sets while it
// checks; a normal build has none of this and compiles the same bodies.
#[cfg(verus_only)]
#[path = "relay_position_spec.rs"]
mod spec;
#[cfg(verus_only)]
use crate::assumed_spec::{opened_by, sealed_by};
#[cfg(verus_only)]
use spec::relay_nonce_of;
#[cfg(verus_only)]
use vstd::prelude::*;

/// Why a position refused a step. The relay turns each into its own words
/// (`position_refusal` in `src/relay.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_only, verus_verify)]
pub(crate) enum Refused {
    /// The record counter is at its last value: no further record in this
    /// epoch.
    CounterExhausted,
    /// The epoch is at its last value: no further ratchet.
    EpochExhausted,
    /// The cipher refused to seal.
    Sealing,
    /// The record's nonce is not the nonce of this position: a replayed, a
    /// reordered or a missing record.
    OutOfSequence,
    /// The cipher refused the record: it does not authenticate.
    NotAuthentic,
}

/// The position of the next record in one direction.
///
/// It is not `Clone`: a direction has one position, made once.
#[cfg_attr(verus_only, verus_verify)]
pub(crate) struct Position {
    /// Ratchet generation, the first four bytes of the nonce.
    epoch: u32,
    /// Records sealed or opened in this epoch, the last eight bytes of the
    /// nonce.
    counter: u64,
}

// Verus checks every function of this block: the attribute on the block
// tells it so, and each function carries its contract.
#[cfg_attr(verus_only, verus_verify)]
impl Position {
    /// The position every direction starts at: epoch 0, no record yet.
    #[cfg_attr(verus_only, verus_spec(p =>
        ensures
            p.spec_epoch() == 0,
            p.spec_counter() == 0,
    ))]
    pub(crate) fn start() -> Self {
        Position {
            epoch: 0,
            counter: 0,
        }
    }

    /// The ratchet generation.
    #[cfg_attr(verus_only, verus_spec(e => ensures e == self.spec_epoch()))]
    pub(crate) fn epoch(&self) -> u32 {
        self.epoch
    }

    /// How many records were sealed or opened in this epoch.
    #[cfg_attr(verus_only, verus_spec(c => ensures c == self.spec_counter()))]
    pub(crate) fn counter(&self) -> u64 {
        self.counter
    }

    /// The nonce of the record at this position: the epoch, then the
    /// counter, each with its most significant byte first.
    ///
    /// The bytes are written out one by one, and not with `to_be_bytes`,
    /// because Verus checks this body and cannot be given a specification of
    /// that function of the standard library. A unit test compares the two.
    #[cfg_attr(verus_only, verus_spec(nonce =>
        ensures
            nonce@ == relay_nonce_of(self.spec_epoch(), self.spec_counter()),
    ))]
    pub(crate) fn nonce(&self) -> [u8; 12] {
        [
            (self.epoch >> 24) as u8,
            (self.epoch >> 16) as u8,
            (self.epoch >> 8) as u8,
            self.epoch as u8,
            (self.counter >> 56) as u8,
            (self.counter >> 48) as u8,
            (self.counter >> 40) as u8,
            (self.counter >> 32) as u8,
            (self.counter >> 24) as u8,
            (self.counter >> 16) as u8,
            (self.counter >> 8) as u8,
            self.counter as u8,
        ]
    }

    /// Seal `body` as the record at this position, under `cipher`, and move
    /// to the next position. Returns the nonce used and the sealed bytes.
    ///
    /// Checked by Verus, whatever the cipher answers: a sealed record comes
    /// back only below the last counter value, with the nonce of the
    /// position, as the cipher's answer for this body under that nonce, and
    /// the counter is then one more in the same epoch. On a refusal the
    /// position has not moved.
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            match r {
                Ok((nonce, sealed)) => old(self).spec_counter() < u64::MAX
                    && nonce@ == relay_nonce_of(old(self).spec_epoch(), old(self).spec_counter())
                    && sealed_by(*cipher, nonce@, body@, sealed@)
                    && final(self).spec_epoch() == old(self).spec_epoch()
                    && final(self).spec_counter() == old(self).spec_counter() + 1,
                Err(refused) => final(self).spec_epoch() == old(self).spec_epoch()
                    && final(self).spec_counter() == old(self).spec_counter()
                    && (refused == Refused::CounterExhausted || refused == Refused::Sealing),
            },
    ))]
    pub(crate) fn seal_next(
        &mut self,
        cipher: &AeadKey,
        body: &[u8],
    ) -> Result<([u8; 12], Vec<u8>), Refused> {
        let next = self
            .counter
            .checked_add(1)
            .ok_or(Refused::CounterExhausted)?;
        let nonce = self.nonce();
        let sealed = match cipher.seal(&nonce, body) {
            Ok(sealed) => sealed,
            Err(_) => return Err(Refused::Sealing),
        };
        self.counter = next;
        Ok((nonce, sealed))
    }

    /// Open `record`, which came with `nonce`, as the record at this
    /// position, under `cipher`. The position does not move: the caller
    /// moves it with [`Self::record_opened`] once the record is acted on.
    ///
    /// Checked by Verus, whatever the cipher answers: a nonce other than
    /// this position's is refused as out of sequence, and a body comes back
    /// only for this position's nonce, as the cipher's answer for this
    /// record under that nonce.
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            match r {
                Ok(body) => nonce@ == relay_nonce_of(self.spec_epoch(), self.spec_counter())
                    && opened_by(*cipher, nonce@, record@, body@),
                Err(refused) => refused == Refused::OutOfSequence
                    || refused == Refused::NotAuthentic,
            },
            nonce@ != relay_nonce_of(self.spec_epoch(), self.spec_counter())
                ==> r == Err::<Vec<u8>, Refused>(Refused::OutOfSequence),
    ))]
    pub(crate) fn open_expected(
        &self,
        cipher: &AeadKey,
        nonce: &[u8; 12],
        record: &[u8],
    ) -> Result<Vec<u8>, Refused> {
        let expected = self.nonce();
        if *nonce != expected {
            return Err(Refused::OutOfSequence);
        }
        match cipher.open(&expected, record) {
            Ok(body) => Ok(body),
            Err(_) => Err(Refused::NotAuthentic),
        }
    }

    /// One record was opened and acted on at this position: move to the
    /// next one in the same epoch.
    ///
    /// Checked by Verus: the counter is one more, or, at its last value, the
    /// step is refused and nothing has moved.
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            match r {
                Ok(_) => old(self).spec_counter() < u64::MAX
                    && final(self).spec_epoch() == old(self).spec_epoch()
                    && final(self).spec_counter() == old(self).spec_counter() + 1,
                Err(refused) => final(self).spec_epoch() == old(self).spec_epoch()
                    && final(self).spec_counter() == old(self).spec_counter()
                    && refused == Refused::CounterExhausted,
            },
    ))]
    pub(crate) fn record_opened(&mut self) -> Result<(), Refused> {
        let next = self
            .counter
            .checked_add(1)
            .ok_or(Refused::CounterExhausted)?;
        self.counter = next;
        Ok(())
    }

    /// Ratchet: enter the next epoch, with no record in it yet. Returns the
    /// epoch entered.
    ///
    /// Checked by Verus: the epoch is one more and the counter zero, or, at
    /// the last epoch, the step is refused and nothing has moved.
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            match r {
                Ok(entered) => old(self).spec_epoch() < u32::MAX
                    && entered == old(self).spec_epoch() + 1
                    && final(self).spec_epoch() == entered
                    && final(self).spec_counter() == 0,
                Err(refused) => final(self).spec_epoch() == old(self).spec_epoch()
                    && final(self).spec_counter() == old(self).spec_counter()
                    && refused == Refused::EpochExhausted,
            },
    ))]
    pub(crate) fn enter_next_epoch(&mut self) -> Result<u32, Refused> {
        let next = self.epoch.checked_add(1).ok_or(Refused::EpochExhausted)?;
        self.epoch = next;
        self.counter = 0;
        Ok(next)
    }

    /// Tests only: a position chosen by hand, to try the edges of the
    /// counters and to forge records.
    #[cfg(test)]
    pub(crate) fn at(epoch: u32, counter: u64) -> Self {
        Position { epoch, counter }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The nonce is the epoch then the counter, each as `to_be_bytes` gives
    /// it: at the edges of every byte and for every single bit of both.
    #[test]
    fn the_nonce_is_the_epoch_then_the_counter_big_endian() {
        let mut epochs = vec![0u32, 1, 0xff, 0x100, 0x0102_0304, u32::MAX - 1, u32::MAX];
        for bit in 0..32 {
            epochs.push(1u32 << bit);
            epochs.push(!(1u32 << bit));
        }
        let mut counters = vec![
            0u64,
            1,
            0xff,
            0x100,
            0xffff_ffff,
            0x1_0000_0000,
            0x0102_0304_0506_0708,
            u64::MAX - 1,
            u64::MAX,
        ];
        for bit in 0..64 {
            counters.push(1u64 << bit);
            counters.push(!(1u64 << bit));
        }
        for &epoch in &epochs {
            for &counter in &counters {
                let nonce = Position::at(epoch, counter).nonce();
                assert_eq!(nonce[..4], epoch.to_be_bytes(), "epoch {epoch:#x}");
                assert_eq!(nonce[4..], counter.to_be_bytes(), "counter {counter:#x}");
            }
        }
        assert_eq!(
            Position::at(0x0a0b_0c0d, 0x0102_0304_0506_0708).nonce(),
            [0x0a, 0x0b, 0x0c, 0x0d, 1, 2, 3, 4, 5, 6, 7, 8]
        );
    }

    /// A position starts at epoch 0 with no record, and each step moves it
    /// as its name says.
    #[test]
    fn the_steps_move_the_position_as_they_say() {
        let mut p = Position::start();
        assert_eq!((p.epoch(), p.counter()), (0, 0));
        p.record_opened().unwrap();
        p.record_opened().unwrap();
        assert_eq!((p.epoch(), p.counter()), (0, 2));
        assert_eq!(p.enter_next_epoch(), Ok(1));
        assert_eq!((p.epoch(), p.counter()), (1, 0));
    }

    /// Neither counter wraps: at its last value the step is refused and the
    /// position stays where it was.
    #[test]
    fn neither_counter_wraps() {
        let mut p = Position::at(7, u64::MAX);
        assert_eq!(p.record_opened(), Err(Refused::CounterExhausted));
        assert_eq!((p.epoch(), p.counter()), (7, u64::MAX));

        let mut p = Position::at(u32::MAX, 5);
        assert_eq!(p.enter_next_epoch(), Err(Refused::EpochExhausted));
        assert_eq!((p.epoch(), p.counter()), (u32::MAX, 5));

        // The step before the last one still goes through.
        let mut p = Position::at(u32::MAX - 1, u64::MAX - 1);
        p.record_opened().unwrap();
        assert_eq!(p.enter_next_epoch(), Ok(u32::MAX));
        assert_eq!((p.epoch(), p.counter()), (u32::MAX, 0));
    }

    /// Sealing at the last counter value is refused before the cipher is
    /// asked, and a record is opened only under the position's own nonce.
    #[test]
    fn a_record_is_sealed_and_opened_only_at_the_position() {
        let cipher = crate::provider::current().aead_key(&[7u8; 32]);

        let mut exhausted = Position::at(1, u64::MAX);
        assert_eq!(
            exhausted.seal_next(&cipher, b"body").unwrap_err(),
            Refused::CounterExhausted
        );
        assert_eq!((exhausted.epoch(), exhausted.counter()), (1, u64::MAX));

        let mut sender = Position::at(1, 41);
        let (nonce, sealed) = sender.seal_next(&cipher, b"body").unwrap();
        assert_eq!(nonce, Position::at(1, 41).nonce());
        assert_eq!((sender.epoch(), sender.counter()), (1, 42));

        // The receiver at the same position opens it, and does not move.
        let receiver = Position::at(1, 41);
        assert_eq!(
            receiver.open_expected(&cipher, &nonce, &sealed).unwrap(),
            b"body"
        );
        assert_eq!((receiver.epoch(), receiver.counter()), (1, 41));

        // At any other position the same record is out of sequence.
        for other in [
            Position::at(1, 40),
            Position::at(1, 42),
            Position::at(0, 41),
            Position::at(2, 41),
        ] {
            assert_eq!(
                other.open_expected(&cipher, &nonce, &sealed).unwrap_err(),
                Refused::OutOfSequence
            );
        }

        // At the right position, a changed record does not authenticate.
        let mut changed = sealed.clone();
        changed[0] ^= 1;
        assert_eq!(
            receiver
                .open_expected(&cipher, &nonce, &changed)
                .unwrap_err(),
            Refused::NotAuthentic
        );
    }
}
