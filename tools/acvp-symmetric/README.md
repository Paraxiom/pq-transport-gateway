# acvp-symmetric

Runs NIST's published cases for AES-256-GCM, SHA3-256 and HMAC-SHA3-256 through PQTG's provider
(`src/provider.rs`, `CryptoProvider`), the one place where the gateway does its cryptography.
`tests/provider_acvp.rs` does the same for the post-quantum algorithms. The gateway's code and
manifest are unchanged; this folder is its own workspace.

    tools/acvp-symmetric/run.sh <work directory outside this repository>

It downloads the files, checks their SHA-256 (`SHA256SUMS`), checks that the crates are the
versions the gateway locks, answers, compares, then alters one expected value per set and requires
the comparison to notice. It never contacts NIST's ACVTS server.

## Result, 26 December 2026

trunk 4012e3c, macOS on Apple silicon, rustc 1.96.0; aes-gcm 0.10.3, sha3 0.10.9, hmac 0.12.1.

| Set | Compared | Equal | Left out |
| --- | --- | --- | --- |
| AES-256-GCM, NIST's GCM test files of 2012 (CAVS 14.0) | 150 (75 seal, 75 open, of which 33 must be refused) | 150 | 15600 |
| SHA3-256, revision 2.0 | 156 (151 messages, 1 Monte Carlo, 4 large: 1, 2, 4 and 8 GiB) | 156 | 1043 |
| HMAC-SHA3-256, revision 1.0 | 975 | 975 | 0 |
| HMAC-SHA3-256, revision 2.0 | 150 | 150 | 0 |

1431 cases compared, 1431 equal.

The same day on Linux x86_64 (AMD Ryzen 7 8745H, container rust:1-slim-bookworm, rustc 1.100.1), the
same counts, twice: once with the crates choosing their AES code for the processor, and once built
with `--cfg aes_force_soft --cfg polyval_force_soft`, the plain code for processors without AES
instructions.

## On NIST's ACVTS Demo server, 26 December 2026

Sample test session 796270, run from macOS with `acvp-client --product pqtg` (paraxiom-pqc repository,
`tools/acvp-client`, commit e3c07f3) and this program at e3bbf4f: 569 cases, all passed, and every answer
equal to the server's expected one.

| Vector set | Algorithm | Cases | Server |
| --- | --- | --- | --- |
| 4241264 | ACVP-AES-GCM 1.0 | 180 (90 encrypt, 90 decrypt, 19 of them to be refused; messages of 0 to 8192 bytes) | passed |
| 4241265 | SHA3-256 2.0 | 239 (237 messages of 0 to 8192 bytes, 1 Monte Carlo, 1 of 1 GiB) | passed |
| 4241266 | HMAC-SHA3-256 2.0 | 150 (messages of 0 to 512 bytes, tags up to 256 bits) | passed |

A sample session on the Demo server is a test, not a validation. The server chose the nonces, so it does
not test how the gateway makes them.

## What it does not show

- The left-out cases are ones the provider's interface cannot express: for GCM, associated data,
  other nonce lengths or shorter tags; for SHA3-256, messages that are not whole bytes.
- The GCM example set of usnistgov/ACVP-Server is AES-128 only, so it has no case for PQTG. The
  older files are used offline instead; their fitting messages are at most 51 bytes, far shorter than a
  real frame.
- The functions come from the RustCrypto crates. This checks them as the gateway calls them, not
  the handshake, the key derivations, nonce use or replay protection built on them.
- This is not a validation. PQTG has none.
- The gateway calls no SHAKE function directly; SHAKE is only inside the post-quantum algorithms.
