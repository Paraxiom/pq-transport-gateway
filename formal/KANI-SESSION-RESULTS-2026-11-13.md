# Bounded model checks of the gateway session code: rerun of 2026-11-13

**What this document is.** A record of what was run on 2026-11-13 with Kani
on the harnesses in `kani/`, after the session code was changed to take its
record cipher from the provider (`src/provider.rs`). It adds to
`KANI-SESSION-RESULTS-2026-11-12.md`, which stays the reference for what
each harness establishes and for the runs that gave no verdict.

**In one sentence.** The same five harnesses are verified on the changed
code, and each still fails when its bug is planted; they remain bounded
checks of the session logic, with the cipher and a few functions replaced by
stand-ins.

## What changed in the code under proof

- A session's two record keys were values of the cipher's own type, named
  in `src/crypto.rs`. They are now `AeadKey` handles made by the provider,
  and `encrypt` and `decrypt` call the handle's `seal` and `open`. The
  cipher is named in `src/provider.rs` only.
- So `kani/build.rs` wraps `src/provider.rs` as it wraps `src/crypto.rs`:
  the file as it is, in a module, with one child function after it
  (`proof_access::model_key`) that reads which key the cipher model behind
  a handle was made with. Only a child of that module can read it.
- The cipher model of `kani/aead-model/` is unchanged. It now stands in for
  the cipher inside `src/provider.rs`. The code of `AeadKey::seal`, of
  `AeadKey::open` and of the default provider's `aead_key` runs as it is.

## What is replaced, besides what the record of 2026-11-12 lists

- **`provider::current`**, in `d_each_end_*` only, by the default provider
  (`ParaxiomPqc`). That is what the real function gives when no other
  provider was installed, which is how the gateway binary runs. The real
  one reads a `OnceLock`, and the standard library's `Once` uses `ptr_mask`
  on macOS, which Kani does not support (the obstacle met on 2026-11-12
  with the `LazyLock` domain constants).

The three harnesses that seal and open build one end of a session field by
field and do not go through `provider::current`: they call the default
provider's `aead_key` by name.

`src/crypto.rs`, `src/kdf.rs` and `src/provider.rs` are compiled as they
are.

## Results

Kani 0.67.0, macOS arm64, one harness per run, one after the other:
`cargo kani -Z stubbing -Z unstable-options --harness <name>`, on commit
1a78a5e with a clean tree. The verdict is the tool's own line. In each run,
every check located in the harness file has status SUCCESS and none is
reported unreachable.

| Harness | Verdict | Verification time | Whole run | Checks in the harness file |
|---|---|---|---|---|
| `a_session_nonce_is_injective` | SUCCESSFUL | 0.2 s | 2 s | 3 |
| `b_one_seal_from_any_state` | SUCCESSFUL | 17 s | 42 s | 57 |
| `c_open_accepts_only_the_expected_nonce_and_moves_only_on_success` | SUCCESSFUL | 14 s | 37 s | 63 |
| `c_open_and_verify_never_panics_and_moves_only_on_an_authenticated_frame` | SUCCESSFUL | 15 s | 39 s | 81 |
| `d_each_end_seals_with_the_key_the_other_opens_with` | SUCCESSFUL | 29 s | 107 s | 42 |

"Verification time" is the tool's own figure. "Whole run" is the wall clock
of the command, with the compilation of the harness. The times of
2026-11-12 were taken with six runs at once, so the two records do not
compare.

The same five had been run an hour earlier on the tree that became commit
4f03fb9, the one that moved the record cipher: same verdicts.

## Later commits of the same day

Two commits after 1a78a5e change the code compiled for these checks without
changing the session logic: 6f92160 (the session code reads its sizes from
the registry, `src/suite.rs`, which this crate now compiles as it is too)
and 0274626 (the provider can take a decapsulation key from its seed, for
the conformance test). The five harnesses were rerun on each, same command,
clean tree. Both times all five were SUCCESSFUL, with every check in the
harness file at status SUCCESS and none unreachable. On 0274626 the
verification times were 0.2 s, 17 s, 13 s, 15 s and 29 s. The planted bugs
were not rerun on these two commits.

## After `session_nonce` was rewritten for Verus

Commit ef6888f changes the body of `session_nonce`: it writes the eight
bytes of the counter one by one and no longer calls `u64::to_be_bytes`
(`VERUS-SESSION-RESULTS-2026-11-13.md` says why). The five harnesses were
rerun on it, same command, clean tree, one after the other. All five were
SUCCESSFUL, with every check in the harness file at status SUCCESS and none
unreachable (3, 57, 63, 81 and 42 checks, as before). Verification times:
0.2 s, 18 s, 14 s, 15 s and 29 s.

`a_session_nonce_is_injective` is the one this change is about. It reads
the last eight bytes back with `u64::from_be_bytes` and compares with the
counter, for every counter, so it holds the new body to the same layout as
the old one. With the bug of the table below planted in the new body (the
four high bytes of the counter left at zero), the tool's verdict was FAILED
on `u64::from_be_bytes(tail) == a` and on `(na == nb) == (a == b)`. The
other four planted bugs were not rerun on this commit.

The five were rerun once more on c71eedf, which changes two lines of
`src/crypto.rs`, both imports that only Verus compiles: all five SUCCESSFUL.

The five were rerun on 2026-11-14 on the branch
`proofs/verus-framing-2026-11-14`, which changes `decrypt_and_verify` (the
length field read byte by byte, the returned copy named before it is
returned) and `sign_and_encrypt`, which no harness calls: all five
SUCCESSFUL (`VERUS-FRAMING-RESULTS-2026-11-14.md`). The planted bugs were
not planted again on that commit.

The crate's `Cargo.toml` now names `verus_only` among the flags it knows.
The flag is never set here: this crate compiles the session code without
the specifications Verus reads.

## The harnesses still catch the planted bugs

The planted bugs below were run on 1a78a5e.

The five bugs of 2026-11-12, one at a time in `src/crypto.rs`, the harness
run, the file put back. Each time the tool's verdict was FAILED, on the
assertions named.

| Bug planted | Harness | Assertions that failed |
|---|---|---|
| The nonce keeps only the low 32 bits of the counter | `a_session_nonce_is_injective` | `u64::from_be_bytes(tail) == a`; `(na == nb) == (a == b)` |
| A seal does not move the send counter | `b_one_seal_from_any_state` | `s.send_counter == c + 1` |
| A frame out of sequence is not refused | `c_open_accepts_only_the_expected_nonce_and_moves_only_on_success` | `nonce == expected`; `calls == 0` |
| The answer of the signature check is ignored | `c_open_and_verify_never_panics_and_moves_only_on_an_authenticated_frame` | `unsafe { FALCON_SAID_YES }` |
| The client is given the server's keys | `d_each_end_seals_with_the_key_the_other_opens_with` | `model_key(&client.send) == c2s` |

## Limits

- The limits of the record of 2026-11-12 hold: these are checks of a model
  of the session logic within stated bounds, on one machine and one version
  of the tool.
- New here: the role mapping harness runs on the default provider, not on
  whatever provider a process chose. It shows that, with the default
  provider, each end's two handles hold the keys the mapping says. That a
  process which installs nothing gets the default provider is read from the
  code of `provider::current`; no harness checks it.
- Whether the real cipher behaves as the model says is outside these
  checks, as before. A unit test and the startup check compare the
  provider's cipher with a published test case (`src/provider.rs`).
- Not rerun: the runs that gave no verdict on 2026-11-12 (several seals in
  a row). Nothing in this change makes them cheaper.
