//! Wire 4.0, third part: the session.
//!
//! After the handshake (`src/handshake4.rs`) each end holds two record keys,
//! one per direction. A message of the session is one frame:
//!
//! ```text
//! frame = nonce (12) || AES-256-GCM(key of the direction, nonce, message)
//! nonce = 00 00 00 00 || be64(counter)        counter: 0, 1, 2, ... per direction
//! ```
//!
//! The ciphertext ends with the 16-byte tag, so a frame is its message and
//! 28 bytes. There is no length inside and **no signature**: a frame is
//! authentic because only the two ends of the signed handshake hold the
//! keys. That is the change from wire `3.2`, where the long-term key signed
//! every message.
//!
//! The rules of a session are those of wire `3.2`, and the code is the
//! same: this type wraps `crypto::PqSession` and calls its two functions
//! that Verus checks (`encrypt`, `decrypt`). Each direction has its own key
//! and counts from 0; a frame is taken only at the next position, so a
//! frame replayed, out of order or sent back to its sender is refused, and
//! a refused frame moves nothing; a counter never wraps. What this type
//! leaves out is what `4.0` drops: it offers no function that signs or
//! checks a signature, and the session under it holds no key of the peer.
//!
//! **What a leaked key gives.** Whoever holds the client-to-server key of
//! one session can put a request of their own into that session, which
//! under `3.2` they could not. They cannot read the answers, which are
//! under the other key, and the key is of no use in any other session. The
//! tests show the three.
//!
//! **Not here:** a limit on a session's life, in time and in messages (it
//! comes with reloading), and the requests themselves.

use crate::crypto::{DirectionKeys, PqSession, Role};
use anyhow::{anyhow, Result};

/// What a frame adds to its message: the nonce and the tag.
pub const FRAME_OVERHEAD: usize = 12 + 16;

/// One end of a wire `4.0` session.
pub struct Session4 {
    inner: PqSession,
}

impl Session4 {
    /// One end of the session a handshake opened, from its two record keys
    /// and its transcript. The transcript is the session's identifier: both
    /// ends hold it, and no two handshakes share one.
    pub fn new(keys: &DirectionKeys, role: Role, transcript: &[u8; 32]) -> Session4 {
        Session4 {
            inner: PqSession::without_peer_key(keys, role, *transcript),
        }
    }

    /// The session's identifier: the handshake's transcript. Not a secret.
    pub fn id(&self) -> &[u8; 32] {
        &self.inner.session_id
    }

    pub fn role(&self) -> Role {
        self.inner.role()
    }

    /// Seal one message in this end's direction, at its next position.
    pub fn seal(&mut self, message: &[u8]) -> Result<Vec<u8>> {
        let (ciphertext, nonce) = self.inner.encrypt(message)?;
        let mut frame = Vec::with_capacity(12usize.saturating_add(ciphertext.len()));
        frame.extend_from_slice(&nonce);
        frame.extend_from_slice(&ciphertext);
        Ok(frame)
    }

    /// Open one frame from the peer. Refused, with nothing moved: a frame
    /// too short to be one, one that is not at the next position, and one
    /// that does not authenticate under the peer's direction key.
    pub fn open(&mut self, frame: &[u8]) -> Result<Vec<u8>> {
        if frame.len() < FRAME_OVERHEAD {
            return Err(anyhow!(
                "a session frame is at least {FRAME_OVERHEAD} bytes"
            ));
        }
        let (nonce, ciphertext) = frame.split_at(12);
        let mut nonce_bytes = [0u8; 12];
        nonce_bytes.copy_from_slice(nonce);
        self.inner.decrypt(ciphertext, &nonce_bytes)
    }
}

impl std::fmt::Debug for Session4 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("Session4").field(&self.inner).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::crypto::session_nonce;
    use crate::provider;

    fn keys(n: u8) -> DirectionKeys {
        DirectionKeys {
            c2s: [n; 32],
            s2c: [n.wrapping_add(1); 32],
        }
    }

    fn pair(n: u8) -> (Session4, Session4) {
        let k = keys(n);
        (
            Session4::new(&k, Role::Client, &[n; 32]),
            Session4::new(&k, Role::Server, &[n; 32]),
        )
    }

    #[test]
    fn messages_go_both_ways_and_each_end_keeps_the_session_identifier() {
        let (mut client, mut server) = pair(1);
        assert_eq!(client.id(), &[1; 32]);
        assert_eq!(server.id(), client.id());
        assert_eq!(client.role(), Role::Client);
        assert_eq!(server.role(), Role::Server);
        for round in 0..5u8 {
            let request = vec![round; round as usize * 100];
            let frame = client.seal(&request).unwrap();
            assert_eq!(server.open(&frame).unwrap(), request);
            let response = vec![round ^ 0xff; 40];
            let frame = server.seal(&response).unwrap();
            assert_eq!(client.open(&frame).unwrap(), response);
        }
    }

    #[test]
    fn a_frame_is_the_nonce_then_the_cipher_and_nothing_else() {
        // Against the cipher called directly: no length and no signature
        // inside, and the nonce is the counter of the direction.
        let k = keys(3);
        let (mut client, mut server) = pair(3);
        let c2s = provider::current().aead_key(&k.c2s);
        let s2c = provider::current().aead_key(&k.s2c);
        for counter in 0..3u64 {
            let message = format!("request {counter}").into_bytes();
            let frame = client.seal(&message).unwrap();
            assert_eq!(frame.len(), message.len() + FRAME_OVERHEAD);
            let nonce = session_nonce(counter);
            assert_eq!(&frame[..12], &nonce);
            assert_eq!(&frame[12..], c2s.seal(&nonce, &message).unwrap());
            server.open(&frame).unwrap();

            let frame = server.seal(b"").unwrap();
            assert_eq!(frame.len(), FRAME_OVERHEAD, "an empty message is a frame");
            assert_eq!(&frame[12..], s2c.seal(&nonce, b"").unwrap());
            assert_eq!(client.open(&frame).unwrap(), b"");
        }
    }

    #[test]
    fn a_frame_replayed_reordered_reflected_or_changed_is_refused_and_moves_nothing() {
        let (mut client, mut server) = pair(5);
        let first = client.seal(b"one").unwrap();
        let second = client.seal(b"two").unwrap();

        // Out of order.
        assert!(server.open(&second).is_err());
        assert_eq!(server.open(&first).unwrap(), b"one");
        // Replayed.
        assert!(server.open(&first).is_err());
        // Sent back to its sender: under the other direction's key.
        let mut fresh_client = pair(5).0;
        assert!(fresh_client.open(&first).is_err());
        // Changed: each byte in turn, the nonce included.
        for i in 0..second.len() {
            let mut changed = second.clone();
            changed[i] ^= 1;
            assert!(server.open(&changed).is_err(), "byte {i}");
        }
        // Cut short, down to nothing.
        for cut in 0..second.len() {
            assert!(server.open(&second[..cut]).is_err(), "cut at {cut}");
        }
        // None of it moved the session: the right frame is still taken.
        assert_eq!(server.open(&second).unwrap(), b"two");
    }

    #[test]
    fn a_frame_of_one_session_is_refused_in_another() {
        let (mut client_a, _) = pair(7);
        let (_, mut server_b) = pair(9);
        let frame = client_a.seal(b"for session a").unwrap();
        assert!(server_b.open(&frame).is_err());
    }

    #[test]
    fn a_leaked_client_key_injects_into_its_session_and_reads_nothing() {
        // The attacker holds k_c2s of session 11, and nothing else.
        let k = keys(11);
        let leaked = provider::current().aead_key(&k.c2s);
        let (mut client, mut server) = pair(11);

        // It can write the next request of that session.
        let nonce = session_nonce(0);
        let mut forged = nonce.to_vec();
        forged.extend_from_slice(
            &leaked
                .seal(&nonce, b"a request the client never made")
                .unwrap(),
        );
        assert_eq!(
            server.open(&forged).unwrap(),
            b"a request the client never made"
        );

        // It cannot read the answer: that is under the other key.
        let answer = server.seal(b"the key that was asked for").unwrap();
        assert!(leaked.open(&session_nonce(0), &answer[12..]).is_err());
        assert_eq!(client.open(&answer).unwrap(), b"the key that was asked for");

        // And the key is of no use in another session.
        let (_, mut other_server) = pair(13);
        assert!(other_server.open(&forged).is_err());

        // The client's own first request now arrives at a used position:
        // the session is out of step, which both ends see.
        let own = client.seal(b"the client's request").unwrap();
        assert!(server.open(&own).is_err());
    }

    #[test]
    fn the_session_under_it_checks_no_signature() {
        // A wire 4.0 session holds no key of the peer, so the function of
        // wire 3.2 that expects a signed frame takes none of its frames.
        let k = keys(15);
        let mut client = Session4::new(&k, Role::Client, &[0; 32]);
        let mut server = PqSession::without_peer_key(&k, Role::Server, [0; 32]);
        let frame = client.seal(&[0u8; 900]).unwrap();
        assert!(server.decrypt_and_verify(&frame).is_err());
    }
}
