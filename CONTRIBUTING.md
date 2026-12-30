# Contributing to PQ Transport Gateway

Thank you for your interest in PQTG. This project addresses a known vulnerability class in ETSI GS QKD 014 (classical TLS on the key delivery interface). Contribution quality and security hygiene matter.

## Getting started

1. Fork the repository
2. Create a feature branch: `git checkout -b feat/your-change`
3. Make your changes with tests
4. Ensure CI passes locally
5. Open a pull request against `main`

## Legal: Developer Certificate of Origin (DCO)

All commits must be signed off under the [Developer Certificate of Origin](https://developercertificate.org/):

```
git commit -s -m "your message"
```

Commits without a sign-off will be rejected by CI.

## Code standards

- **Formatting:** `cargo fmt --all` must produce no changes
- **Linting:** `cargo clippy --all-targets -- -D warnings` must pass
- **Unsafe code:** Avoid `unsafe` blocks in cryptographic paths. If unavoidable, include a safety comment
- **Lean models:** Update the Lean 4 models in `lean/` if you change the protocol surface they describe

## Testing

- Unit tests: `cargo test --lib`
- Integration tests: `cargo test --test '*'`
- The relay's timing tests, on their own and after the rest: `cargo test relay::tests::timing -- --ignored`.
  They measure time, so a plain `cargo test` sets them aside: run among the other tests on a busy
  machine they fail in some runs on unchanged code
- Interop tests against reference QKD hardware where available

## Security-sensitive changes

Any change touching the key delivery protocol, KEM negotiation, or key-derivation is security-sensitive. Tag the PR with `security-review`. Do not open public issues for suspected vulnerabilities — see [SECURITY.md](SECURITY.md).

## Commit messages

Follow [Conventional Commits](https://www.conventionalcommits.org/).

## Review process

- One non-author maintainer must approve before merge
- All required CI checks must pass (build, test, clippy, DCO)

## License

Contributions are accepted under the terms in [LICENSE.md](LICENSE.md).
