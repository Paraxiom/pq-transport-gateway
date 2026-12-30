# PQTG Quick Start Guide

## Build

```bash
cargo build --release
```

## Configure

Edit `config.toml`:

```toml
[proxy]
listen = "192.168.0.100:8443"  # Your QKD machine IP

[qkd]
vendor_api = "https://localhost:443"  # QKD vendor API

[security]
authorized_keys = "/etc/pqtg/authorized_keys"
```

## Run

```bash
PQ_QKD_PROXY_CONFIG=config.toml ./target/release/pq-qkd-proxy
```

`example-config.toml` has every setting. To write a client, see
`docs/CLIENT-INTEGRATION.md`; for wire `4.0` the program is its own client
(`--fetch-keys`).
