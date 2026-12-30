#![no_main]
//! Fuzz the readers of the two wire 4.0 hello messages.
//!
//! Target: `pq_qkd_proxy::wire4::ClientHelloV4::decode` and
//! `ServerHelloV4::decode`, which read bytes a stranger sent before any
//! signature is checked.
//! Inputs: arbitrary bytes, taken as a client's hello and as a server's.
//! Pass criterion: no panic, and an encoding is unique: whatever is read
//! writes back to the bytes it was read from, with the length the message
//! announces, and its digest is computed without an error.
//!
//! Run with:
//!   cargo +nightly fuzz run wire4_hello -- -max_total_time=3600

use libfuzzer_sys::fuzz_target;
use pq_qkd_proxy::wire4::{ClientHelloV4, ServerHelloV4};

fuzz_target!(|data: &[u8]| {
    if let Ok(hello) = ClientHelloV4::decode(data) {
        let written = hello.encode().expect("a hello that was read is written");
        assert_eq!(written, data);
        assert_eq!(written.len(), hello.encoded_len());
        hello.digest().expect("a hello that was read has a digest");
        // A stranger's signature: checked without a panic, whatever it says.
        let _ = hello.verify_sig();
    }
    if let Ok(hello) = ServerHelloV4::decode(data) {
        let written = hello.encode().expect("a hello that was read is written");
        assert_eq!(written, data);
        assert_eq!(written.len(), hello.encoded_len());
    }
});
