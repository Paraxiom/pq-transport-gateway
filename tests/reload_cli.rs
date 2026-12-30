//! The reload of the clients' file, asked of the binary itself with the
//! signal SIGHUP (`src/reload.rs`, `reload_on_hangup` in `src/main.rs`).
//!
//! What the reload does to a tunnel and to key delivery is tested through
//! the library (`tests/tunnel_v4.rs`, `tests/gateway_v4.rs`). This test
//! holds what only the process shows: that SIGHUP no longer stops the
//! gateway; that the file as it is on disk at the signal is put in force
//! for the next hello, with the tunnel that was open left open; and that a
//! file that does not read is refused, in the log, with the clients in
//! force left in force.
//!
//! The same signal reads the order file of the root again
//! (`src/suite_order.rs`). The second test holds what only the process
//! shows of that: an order signed by the root is put in force at the signal
//! and acts on the tunnels that are open; an order that does not verify, or
//! an older one, is refused in the log and changes nothing; and the gateway
//! does not start again without the order it obeyed.

#![cfg(unix)]

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use pq_qkd_proxy::handshake4::{ClientConfig, ServerPin};
use pq_qkd_proxy::keystore::{KeyAlg, KeyRecord, KeyStore, Role};
use pq_qkd_proxy::provider;
use pq_qkd_proxy::relay::{CommitWindow, RelayClient, Wire4Dial};
use pq_qkd_proxy::suite::{SigAlg, Suite};
use pq_qkd_proxy::suite_order::{self, SignedOrder, SuiteOrder};
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

const IO_TIMEOUT: Duration = Duration::from_secs(30);

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!("pqtg-reload-cli-{}", uuid::Uuid::new_v4()));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A child process, killed and reaped on drop, so that a failing test
/// leaves no gateway running.
struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn unix_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}

/// A key store in `folder` with one key of each algorithm, all of `role`.
fn key_store(folder: &Path, algorithms: &[KeyAlg], role: Role) -> KeyStore {
    let mut store = KeyStore::create(folder).unwrap();
    let now = unix_now();
    for algorithm in algorithms {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(algorithm.sign_algorithm())
            .unwrap();
        store
            .add(&KeyRecord {
                algorithm: *algorithm,
                role,
                created: now - 86_400,
                not_after: now + 365 * 86_400,
                secret: provider.export_signing_key(&key).unwrap(),
                public,
            })
            .unwrap();
    }
    store
}

/// A client's key store, with one `gateway-client` key, and its line of the
/// gateway's clients' file.
fn client(dir: &TempDir, name: &str, algorithm: KeyAlg, options: &str) -> (Arc<KeyStore>, String) {
    let store = key_store(&dir.join(name), &[algorithm], Role::GatewayClient);
    let key = store.with_role(Role::GatewayClient).next().unwrap();
    let line = format!(
        "{} {} client={name} {options}\n",
        algorithm.name(),
        B64.encode(&key.public)
    );
    (Arc::new(store), line)
}

/// A backend that sends back what it receives, with a mark in front.
async fn echo_backend() -> SocketAddr {
    let backend = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = backend.local_addr().unwrap();
    tokio::spawn(async move {
        loop {
            let Ok((mut s, _)) = backend.accept().await else {
                return;
            };
            tokio::spawn(async move {
                let mut buf = [0u8; 1024];
                while let Ok(n) = s.read(&mut buf).await {
                    if n == 0
                        || s.write_all(b"echo:").await.is_err()
                        || s.write_all(&buf[..n]).await.is_err()
                    {
                        break;
                    }
                }
            });
        }
    });
    addr
}

/// Start a relay client in this process and return the local address an
/// application connects to: each connection to it is one tunnel.
async fn local_end(dial: Wire4Dial, server: SocketAddr) -> SocketAddr {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let client = RelayClient::for_wire4(dial, server.to_string())
        .with_commit_window(CommitWindow::new(Duration::ZERO));
    tokio::spawn(async move { client.serve(listener).await });
    addr
}

/// Send `message` on `s` and read the backend's answer. `false`: the
/// tunnel is closed, or never opened.
async fn say(s: &mut TcpStream, message: &[u8]) -> bool {
    if s.write_all(message).await.is_err() {
        return false;
    }
    let mut back = vec![0u8; 5 + message.len()];
    match tokio::time::timeout(IO_TIMEOUT, s.read_exact(&mut back)).await {
        Ok(Ok(_)) => {
            assert_eq!(back, [b"echo:".as_slice(), message].concat());
            true
        }
        Ok(Err(_)) => false,
        Err(_) => panic!("no answer and no close in {IO_TIMEOUT:?}"),
    }
}

/// Open one tunnel through `local`. `None`: it did not open.
async fn open_tunnel(local: SocketAddr, message: &[u8]) -> Option<TcpStream> {
    let mut s = TcpStream::connect(local).await.unwrap();
    say(&mut s, message).await.then_some(s)
}

/// Wait until the gateway's log holds `marker` a `times`-th time, and
/// return the log. The gateway must still be running.
async fn wait_for(running: &mut Running, log: &Path, marker: &str, times: usize) -> String {
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        let text = std::fs::read_to_string(log).unwrap_or_default();
        if text.matches(marker).count() >= times {
            return text;
        }
        if let Some(status) = running.0.try_wait().unwrap() {
            panic!("the gateway exited ({status}) while {marker:?} was awaited:\n{text}");
        }
        assert!(
            Instant::now() < deadline,
            "{marker:?} did not come {times} time(s) in time:\n{text}"
        );
        tokio::time::sleep(Duration::from_millis(20)).await;
    }
}

/// Ask the gateway to read its clients' file again, as an operator does.
fn hang_up(running: &Running) {
    let status = Command::new("kill")
        .args(["-HUP", &running.0.id().to_string()])
        .status()
        .unwrap();
    assert!(status.success(), "kill -HUP: {status}");
}

#[tokio::test]
async fn sighup_reads_the_clients_file_again_and_the_gateway_keeps_running() {
    let dir = TempDir::new();
    // The gateway's key store: a handshake key of each family it answers.
    let (install_id, pins) = {
        let store = key_store(
            &dir.join("gateway-keys"),
            &[KeyAlg::MlDsa87, KeyAlg::SlhDsaShake256f],
            Role::GatewayHandshake,
        );
        let pins: Vec<ServerPin> = store
            .with_role(Role::GatewayHandshake)
            .map(|k| ServerPin {
                algorithm: match k.algorithm {
                    KeyAlg::MlDsa87 => SigAlg::MlDsa87,
                    _ => SigAlg::SlhDsaShake256f,
                },
                fingerprint: k.fingerprint,
            })
            .collect();
        (*store.install_id(), pins)
    };
    let config_for = |offer: &[Suite]| ClientConfig {
        target: install_id,
        offer: offer.to_vec(),
        pins: pins.clone(),
        sae_id: String::new(),
        qkd_capable: false,
        requested_key_size: 32,
        accept_pqc_only: true,
        highest_serial_seen: 0,
    };
    let (site_keys, site_line) = client(&dir, "site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let (late_keys, late_line) = client(
        &dir,
        "late",
        KeyAlg::SlhDsaShake256f,
        "suites=hash-5f tunnel=yes",
    );
    let authorized_keys = dir.join("authorized_keys");
    std::fs::write(&authorized_keys, &site_line).unwrap();
    let backend = echo_backend().await;

    // A standalone tunnel server under wire 4.0. Everything but [relay] and
    // the two files it reads only has to pass the checks at load.
    let config = dir.join("gateway.toml");
    std::fs::write(
        &config,
        format!(
            r#"
[proxy]
listen = "127.0.0.1:0"

[qkd]
vendor_api = "https://localhost:9"

[security]
authorized_keys = '{}'
proxy_private_key = '{}'
proxy_certificate = '{}'
key_store = '{}'

[relay]
standalone = true
mode = "server"
listen = "127.0.0.1:0"
backend = "{backend}"
handshake = "4.0"
"#,
            authorized_keys.display(),
            dir.join("unused.key").display(),
            dir.join("unused.pub").display(),
            dir.join("gateway-keys").display(),
        ),
    )
    .unwrap();
    let log = dir.join("gateway.log");
    let out = std::fs::File::create(&log).unwrap();
    let child = Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
        .env("PQ_QKD_PROXY_CONFIG", &config)
        .env("RUST_LOG", "pq_qkd_proxy=info")
        .env("NO_COLOR", "1")
        .env_remove("PQTG_FAULT_RECORD")
        .stdout(out.try_clone().unwrap())
        .stderr(out)
        .spawn()
        .unwrap();
    let mut running = Running(child);
    const LISTENING: &str = "relay listening on ";
    let text = wait_for(&mut running, &log, LISTENING, 1).await;
    let at = text.find(LISTENING).unwrap() + LISTENING.len();
    let server: SocketAddr = text[at..]
        .split(',')
        .next()
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    assert!(
        text.contains("SIGHUP reads the clients' file again"),
        "the gateway does not say how a reload is asked for:\n{text}"
    );

    // site-a opens a tunnel, which stays open through what follows.
    let dial = Wire4Dial::new(config_for(&[Suite::Std5]), site_keys, None).unwrap();
    let site_local = local_end(dial, server).await;
    let mut open = open_tunnel(site_local, b"before\n")
        .await
        .expect("site-a opens a tunnel");
    // late is not in the file: no tunnel.
    let dial = Wire4Dial::new(config_for(&[Suite::Hash5f]), late_keys, None).unwrap();
    let late_local = local_end(dial, server).await;
    assert!(open_tunnel(late_local, b"too early\n").await.is_none());

    // The operator adds late's line and asks for a reload.
    std::fs::write(&authorized_keys, format!("{site_line}{late_line}")).unwrap();
    hang_up(&running);
    let text = wait_for(&mut running, &log, "is in force", 1).await;
    assert!(
        text.contains("wire 4.0 clients added: late"),
        "the log does not name who came in:\n{text}"
    );
    assert!(
        open_tunnel(late_local, b"after the reload\n")
            .await
            .is_some(),
        "the client the reload added opens no tunnel"
    );
    assert!(
        say(&mut open, b"the same tunnel\n").await,
        "the tunnel that was open before the reload was closed by it"
    );

    // A file that does not read: refused, and said. late is still let in.
    std::fs::write(
        &authorized_keys,
        format!("{site_line}ml-dsa-87 not-a-key client=mistyped\n"),
    )
    .unwrap();
    hang_up(&running);
    let text = wait_for(&mut running, &log, "Reload refused", 1).await;
    assert!(text.contains("line 2:"), "{text}");
    assert!(
        open_tunnel(late_local, b"after the refused reload\n")
            .await
            .is_some(),
        "a refused reload took out a client that was in force"
    );
    assert!(say(&mut open, b"the same tunnel, again\n").await);

    // Three signals in all would have stopped the gateway of before, at
    // the first. It runs.
    hang_up(&running);
    wait_for(&mut running, &log, "Reload refused", 2).await;
    assert!(
        running.0.try_wait().unwrap().is_none(),
        "the gateway stopped at a SIGHUP"
    );
}

/// A root that signs orders, for this test: a STAND-IN for the module that
/// holds the root key. One LMS tree of height 5, its private key in memory.
struct StandInRoot {
    key: lms_signature::lms::SigningKey<RootMode>,
    rng: CountingRng,
}

type RootMode = lms_signature::lms::LmsSha256M32H5<lms_signature::ots::LmsOtsSha256N32W4>;

/// Bytes for the signer's randomizer. A fixture, not randomness.
struct CountingRng(u8);

impl rand_core::TryRng for CountingRng {
    type Error = rand_core::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        let mut b = [0u8; 4];
        self.try_fill_bytes(&mut b)?;
        Ok(u32::from_le_bytes(b))
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        let mut b = [0u8; 8];
        self.try_fill_bytes(&mut b)?;
        Ok(u64::from_le_bytes(b))
    }
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Self::Error> {
        for byte in dst {
            self.0 = self.0.wrapping_mul(37).wrapping_add(11);
            *byte = self.0;
        }
        Ok(())
    }
}
impl rand_core::TryCryptoRng for CountingRng {}

impl StandInRoot {
    fn new(seed: u8) -> StandInRoot {
        StandInRoot {
            key: lms_signature::lms::SigningKey::<RootMode>::new_from_seed(
                [seed; 16],
                [seed ^ 0x5a; 32],
            )
            .unwrap(),
            rng: CountingRng(seed),
        }
    }

    /// The root's public key as the gateway's file holds it: HSS with one
    /// level, then the LMS public key.
    fn public_file(&self) -> String {
        let vk = self.key.public();
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&1u32.to_be_bytes());
        bytes.extend_from_slice(&5u32.to_be_bytes()); // LMS_SHA256_M32_H5
        bytes.extend_from_slice(&3u32.to_be_bytes()); // LMOTS_SHA256_N32_W4
        bytes.extend_from_slice(vk.id().as_ref());
        bytes.extend_from_slice(vk.k());
        format!(
            "# the stand-in root of this test\n{}\n",
            suite_order::to_hex(&bytes)
        )
    }

    /// The order file for `order`, signed with the next one-time key.
    fn sign(&mut self, order: &SuiteOrder) -> SignedOrder {
        use signature::RandomizedSignerMut;
        let bytes = order.encode();
        let lms = Vec::from(self.key.try_sign_with_rng(&mut self.rng, &bytes).unwrap());
        SignedOrder {
            order: bytes,
            signature: [&0u32.to_be_bytes()[..], &lms].concat(),
        }
    }
}

/// Wait until the far end closes `s`.
async fn closed(s: &mut TcpStream) -> bool {
    let mut buf = [0u8; 16];
    match tokio::time::timeout(IO_TIMEOUT, s.read(&mut buf)).await {
        Ok(Ok(0)) | Ok(Err(_)) => true,
        Ok(Ok(_)) => false,
        Err(_) => panic!("the tunnel was not closed in {IO_TIMEOUT:?}"),
    }
}

#[tokio::test]
async fn sighup_puts_an_order_of_the_root_in_force_and_a_restart_does_not_undo_it() {
    let dir = TempDir::new();
    let (install_id, pins) = {
        let store = key_store(
            &dir.join("gateway-keys"),
            &[KeyAlg::MlDsa87, KeyAlg::SlhDsaShake256f],
            Role::GatewayHandshake,
        );
        let pins: Vec<ServerPin> = store
            .with_role(Role::GatewayHandshake)
            .map(|k| ServerPin {
                algorithm: match k.algorithm {
                    KeyAlg::MlDsa87 => SigAlg::MlDsa87,
                    _ => SigAlg::SlhDsaShake256f,
                },
                fingerprint: k.fingerprint,
            })
            .collect();
        (*store.install_id(), pins)
    };
    let config_for = |offer: &[Suite]| ClientConfig {
        target: install_id,
        offer: offer.to_vec(),
        pins: pins.clone(),
        sae_id: String::new(),
        qkd_capable: false,
        requested_key_size: 32,
        accept_pqc_only: true,
        highest_serial_seen: 0,
    };
    let (gate_keys, gate_line) = client(&dir, "gate", KeyAlg::MlDsa87, "tunnel=yes");
    let (board_keys, board_line) = client(
        &dir,
        "board",
        KeyAlg::SlhDsaShake256f,
        "suites=hash-5f tunnel=yes",
    );
    let authorized_keys = dir.join("authorized_keys");
    std::fs::write(&authorized_keys, format!("{gate_line}{board_line}")).unwrap();
    let backend = echo_backend().await;

    let mut root = StandInRoot::new(31);
    let root_file = dir.join("root.hss.pub");
    std::fs::write(&root_file, root.public_file()).unwrap();
    let order_file = dir.join("suite-order");

    let config = dir.join("gateway.toml");
    std::fs::write(
        &config,
        format!(
            r#"
[proxy]
listen = "127.0.0.1:0"

[qkd]
vendor_api = "https://localhost:9"

[security]
authorized_keys = '{}'
proxy_private_key = '{}'
proxy_certificate = '{}'
key_store = '{}'
suite_order_root = '{}'
suite_order = '{}'

[relay]
standalone = true
mode = "server"
listen = "127.0.0.1:0"
backend = "{backend}"
handshake = "4.0"
"#,
            authorized_keys.display(),
            dir.join("unused.key").display(),
            dir.join("unused.pub").display(),
            dir.join("gateway-keys").display(),
            root_file.display(),
            order_file.display(),
        ),
    )
    .unwrap();
    let log = dir.join("gateway.log");
    let start = |log: &Path| {
        let out = std::fs::File::create(log).unwrap();
        Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
            .env("PQ_QKD_PROXY_CONFIG", &config)
            .env("RUST_LOG", "pq_qkd_proxy=info")
            .env("NO_COLOR", "1")
            .env_remove("PQTG_FAULT_RECORD")
            .stdout(out.try_clone().unwrap())
            .stderr(out)
            .spawn()
            .unwrap()
    };
    const LISTENING: &str = "relay listening on ";
    let address_in = |text: &str| -> SocketAddr {
        let at = text.find(LISTENING).unwrap() + LISTENING.len();
        text[at..]
            .split(',')
            .next()
            .unwrap()
            .trim()
            .parse()
            .unwrap()
    };
    let mut running = Running(start(&log));
    let text = wait_for(&mut running, &log, LISTENING, 1).await;
    let server = address_in(&text);
    assert!(
        text.contains("Suite order: none in force"),
        "the gateway does not say that it obeys a root and has no order yet:\n{text}"
    );

    // Two tunnels: gate on std-5, board on hash-5f.
    let dial = Wire4Dial::new(config_for(&[Suite::Std5]), gate_keys.clone(), None).unwrap();
    let gate_local = local_end(dial, server).await;
    let mut gate_open = open_tunnel(gate_local, b"gate\n").await.expect("gate");
    let dial = Wire4Dial::new(config_for(&[Suite::Hash5f]), board_keys.clone(), None).unwrap();
    let board_local = local_end(dial, server).await;
    let mut board_open = open_tunnel(board_local, b"board\n").await.expect("board");

    // An order that does not verify, first: one byte of a signed order
    // changed. Refused, and said; nothing is in force.
    let now = unix_now();
    let leave_std5 = |serial: u64, refuse_after: u64| SuiteOrder {
        scope: suite_order::EVERY_GATEWAY,
        serial,
        issued: now,
        adopt: Suite::Hash5f,
        adopt_from: now,
        retire: vec![Suite::Std5],
        refuse_after,
    };
    let mut forged = root.sign(&leave_std5(1, now));
    let last = forged.order.len() - 1;
    forged.order[last] ^= 1;
    std::fs::write(&order_file, forged.to_text()).unwrap();
    hang_up(&running);
    let text = wait_for(&mut running, &log, "Suite order REFUSED", 1).await;
    assert!(text.contains("does not verify"), "{text}");
    assert!(say(&mut gate_open, b"gate, after the forged order\n").await);

    // The root's order: leave std-5 for hash-5f, refused in a few seconds.
    let refuse_after = unix_now() + 4;
    std::fs::write(
        &order_file,
        root.sign(&leave_std5(2, refuse_after)).to_text(),
    )
    .unwrap();
    hang_up(&running);
    let text = wait_for(&mut running, &log, "Suite order in force", 1).await;
    assert!(text.contains("order 2"), "{text}");
    assert!(text.contains("move to hash-5f"), "{text}");
    assert!(text.contains("std-5 refused from"), "{text}");
    // gate's tunnel is closed at the order's second moment; board's stays.
    assert!(closed(&mut gate_open).await, "gate's tunnel is on std-5");
    assert!(
        unix_now() >= refuse_after,
        "closed before the second moment"
    );
    let text = wait_for(&mut running, &log, "closed by the gateway", 1).await;
    assert!(text.contains("retired by order 2"), "{text}");
    assert!(open_tunnel(gate_local, b"gate, once more\n")
        .await
        .is_none());
    assert!(say(&mut board_open, b"board, the same tunnel\n").await);

    // An older order of the root, which retires nothing: refused, and gate
    // stays out.
    let older = SuiteOrder {
        retire: vec![],
        ..leave_std5(1, now)
    };
    std::fs::write(&order_file, root.sign(&older).to_text()).unwrap();
    hang_up(&running);
    let text = wait_for(&mut running, &log, "Suite order REFUSED", 2).await;
    assert!(text.contains("an older order is not put back"), "{text}");
    assert!(open_tunnel(gate_local, b"gate, after the older order\n")
        .await
        .is_none());

    // The gateway is stopped. It does not start again with the older
    // order's file, nor with no order file at all.
    drop(running);
    for (what, expected) in [
        ("the older order", "an older order is not put back"),
        ("no order file", "not taken back by removing its file"),
    ] {
        if what == "no order file" {
            std::fs::remove_file(&order_file).unwrap();
        }
        let again = dir.join("again.log");
        let mut child = start(&again);
        let deadline = Instant::now() + Duration::from_secs(30);
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if Instant::now() > deadline {
                let _ = child.kill();
                panic!(
                    "with {what} the gateway kept running:\n{}",
                    std::fs::read_to_string(&again).unwrap_or_default()
                );
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
        };
        let text = std::fs::read_to_string(&again).unwrap();
        assert!(
            !status.success(),
            "with {what} the gateway started:\n{text}"
        );
        assert!(text.contains(expected), "with {what}:\n{text}");
        assert!(
            !text.contains(LISTENING),
            "with {what} it listened:\n{text}"
        );
    }

    // With the order it obeyed back in its file, it starts, the order is in
    // force from the first hello, and gate is still refused.
    std::fs::write(
        &order_file,
        root.sign(&leave_std5(2, refuse_after)).to_text(),
    )
    .unwrap();
    let third = dir.join("third.log");
    let mut running = Running(start(&third));
    let text = wait_for(&mut running, &third, LISTENING, 1).await;
    assert!(text.contains("Suite order in force"), "{text}");
    let server = address_in(&text);
    let dial = Wire4Dial::new(config_for(&[Suite::Std5]), gate_keys, None).unwrap();
    let gate_local = local_end(dial, server).await;
    assert!(open_tunnel(gate_local, b"gate, after the restart\n")
        .await
        .is_none());
    let dial = Wire4Dial::new(config_for(&[Suite::Hash5f]), board_keys, None).unwrap();
    let board_local = local_end(dial, server).await;
    assert!(open_tunnel(board_local, b"board, after the restart\n")
        .await
        .is_some());
}

/// The gateway program itself moves an open tunnel when the root orders
/// it, with nobody asking, and the device's end is the same program too.
///
/// The gateway's program runs as an operator runs it, with a root it
/// trusts and no order yet. Two devices open a tunnel under std-3: the
/// pump, whose end is the program set as a relay client that answers asks
/// to switch (`relay.answer_switch`), and the counter, whose end runs in
/// this process and does not answer them. The root's
/// order to leave std-3 for std-5 is written to the order file and the
/// program is told to read it (SIGHUP). The program asks the pump, the
/// pump's tunnel moves to std-5 on its open connection, and the program's
/// log says so with the order's serial. At the order's second moment the
/// counter's tunnel is closed and the pump's carries on.
///
/// The relay of this test stands alone, and a relay that stands alone
/// opens no audit log: the audit line of a move is held by
/// `tests/tunnel_switch.rs`.
#[tokio::test]
async fn an_order_of_the_root_moves_an_open_tunnel_of_the_running_gateway() {
    let dir = TempDir::new();
    let both = [KeyAlg::MlDsa65, KeyAlg::MlDsa87];
    let sig_alg = |algorithm: KeyAlg| match algorithm {
        KeyAlg::MlDsa65 => SigAlg::MlDsa65,
        _ => SigAlg::MlDsa87,
    };
    let (install_id, pins, printed_install_id, printed_pins) = {
        let store = key_store(&dir.join("gateway-keys"), &both, Role::GatewayHandshake);
        let pins: Vec<ServerPin> = store
            .with_role(Role::GatewayHandshake)
            .map(|k| ServerPin {
                algorithm: sig_alg(k.algorithm),
                fingerprint: k.fingerprint,
            })
            .collect();
        // The same, as an operator copies them into a device's settings.
        let printed: Vec<String> = store
            .with_role(Role::GatewayHandshake)
            .map(|k| k.printed_fingerprint())
            .collect();
        (
            *store.install_id(),
            pins,
            store.printed_install_id(),
            printed,
        )
    };
    let config_for = |offer: &[Suite]| ClientConfig {
        target: install_id,
        offer: offer.to_vec(),
        pins: pins.clone(),
        sae_id: String::new(),
        qkd_capable: false,
        requested_key_size: 32,
        accept_pqc_only: true,
        highest_serial_seen: 0,
    };
    // The pump holds a key of each algorithm, and its two lines let it have
    // both suites.
    let pump_keys = Arc::new(key_store(&dir.join("pump"), &both, Role::GatewayClient));
    let pump_lines: String = pump_keys
        .with_role(Role::GatewayClient)
        .map(|key| {
            format!(
                "{} {} client=pump suites=std-3,std-5 tunnel=yes\n",
                key.algorithm.name(),
                B64.encode(&key.public)
            )
        })
        .collect();
    let (counter_keys, counter_line) =
        client(&dir, "counter", KeyAlg::MlDsa65, "suites=std-3 tunnel=yes");
    let authorized_keys = dir.join("authorized_keys");
    std::fs::write(&authorized_keys, format!("{pump_lines}{counter_line}")).unwrap();
    let backend = echo_backend().await;

    let mut root = StandInRoot::new(47);
    let root_file = dir.join("root.hss.pub");
    std::fs::write(&root_file, root.public_file()).unwrap();
    let order_file = dir.join("suite-order");

    let config = dir.join("gateway.toml");
    std::fs::write(
        &config,
        format!(
            r#"
[proxy]
listen = "127.0.0.1:0"

[qkd]
vendor_api = "https://localhost:9"

[security]
authorized_keys = '{}'
proxy_private_key = '{}'
proxy_certificate = '{}'
key_store = '{}'
suite_order_root = '{}'
suite_order = '{}'

[relay]
standalone = true
mode = "server"
listen = "127.0.0.1:0"
backend = "{backend}"
handshake = "4.0"
"#,
            authorized_keys.display(),
            dir.join("unused.key").display(),
            dir.join("unused.pub").display(),
            dir.join("gateway-keys").display(),
            root_file.display(),
            order_file.display(),
        ),
    )
    .unwrap();
    let log = dir.join("gateway.log");
    let out = std::fs::File::create(&log).unwrap();
    let mut running = Running(
        Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
            .env("PQ_QKD_PROXY_CONFIG", &config)
            .env("RUST_LOG", "pq_qkd_proxy=info")
            .env("NO_COLOR", "1")
            .env_remove("PQTG_FAULT_RECORD")
            .stdout(out.try_clone().unwrap())
            .stderr(out)
            .spawn()
            .unwrap(),
    );
    const LISTENING: &str = "relay listening on ";
    let text = wait_for(&mut running, &log, LISTENING, 1).await;
    let at = text.find(LISTENING).unwrap() + LISTENING.len();
    let server: SocketAddr = text[at..]
        .split(',')
        .next()
        .unwrap()
        .trim()
        .parse()
        .unwrap();

    // The pump's end: the program, set as a relay client under wire 4.0
    // that answers asks to switch, with the settings file an operator
    // writes for a device.
    drop(pump_keys);
    let pump_settings = dir.join("pump-settings.toml");
    std::fs::write(
        &pump_settings,
        format!(
            "gateway = \"{server}\"\ntarget = \"{printed_install_id}\"\npins = [{}]\n\
             key_store = '{}'\nsuites = [\"std-3\", \"std-5\"]\n",
            printed_pins
                .iter()
                .map(|pin| format!("\"{pin}\""))
                .collect::<Vec<_>>()
                .join(", "),
            dir.join("pump").display(),
        ),
    )
    .unwrap();
    // The program asks for a clients' file to exist, whatever its mode: a
    // device lists nobody.
    std::fs::write(dir.join("unused-authorized"), "").unwrap();
    let pump_config = dir.join("pump.toml");
    std::fs::write(
        &pump_config,
        format!(
            r#"
[proxy]
listen = "127.0.0.1:0"

[qkd]
vendor_api = "https://localhost:9"

[security]
authorized_keys = '{}'
proxy_private_key = '{}'
proxy_certificate = '{}'

[relay]
standalone = true
mode = "client"
listen = "127.0.0.1:0"
handshake = "4.0"
client_settings = '{}'
answer_switch = true
"#,
            dir.join("unused-authorized").display(),
            dir.join("unused.key").display(),
            dir.join("unused.pub").display(),
            pump_settings.display(),
        ),
    )
    .unwrap();
    let pump_log = dir.join("pump.log");
    let out = std::fs::File::create(&pump_log).unwrap();
    let mut pump = Running(
        Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
            .env("PQ_QKD_PROXY_CONFIG", &pump_config)
            .env("RUST_LOG", "pq_qkd_proxy=info")
            .env("NO_COLOR", "1")
            .env_remove("PQTG_FAULT_RECORD")
            .stdout(out.try_clone().unwrap())
            .stderr(out)
            .spawn()
            .unwrap(),
    );
    const CLIENT_LISTENING: &str = "relay client listening on ";
    let text = wait_for(&mut pump, &pump_log, CLIENT_LISTENING, 1).await;
    assert!(
        text.contains("it answers the server's asks to move to another of those suites"),
        "{text}"
    );
    let at = text.find(CLIENT_LISTENING).unwrap() + CLIENT_LISTENING.len();
    let pump_local: SocketAddr = text[at..]
        .split([',', ' ', '\n'])
        .next()
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let mut pump_open = open_tunnel(pump_local, b"pump, under std-3\n")
        .await
        .expect("pump");
    let dial = Wire4Dial::new(config_for(&[Suite::Std3]), counter_keys.clone(), None).unwrap();
    let counter_local = local_end(dial, server).await;
    let mut counter_open = open_tunnel(counter_local, b"counter, under std-3\n")
        .await
        .expect("counter");
    let text = wait_for(&mut running, &log, "under wire 4.0, suite std-3", 2).await;
    assert_eq!(
        text.matches("its client answers an ask to move to another suite")
            .count(),
        1,
        "{text}"
    );

    // The root's order: leave std-3 for std-5, from now, refused in a few
    // seconds. Written to the file, and the program told to read it.
    let now = unix_now();
    let refuse_after = now + 6;
    let order = SuiteOrder {
        scope: suite_order::EVERY_GATEWAY,
        serial: 7,
        issued: now,
        adopt: Suite::Std5,
        adopt_from: now,
        retire: vec![Suite::Std3],
        refuse_after,
    };
    std::fs::write(&order_file, root.sign(&order).to_text()).unwrap();
    hang_up(&running);
    let text = wait_for(&mut running, &log, "Suite order in force", 1).await;
    assert!(text.contains("order 7"), "{text}");

    // The gateway's program asks the pump, of its own, and the tunnel
    // moves: the device's program says each thing in its log.
    let at_pump = wait_for(
        &mut pump,
        &pump_log,
        "the tunnel is on std-5 from here on",
        1,
    )
    .await;
    for said in [
        "switch of suite: asked to move to std-5",
        "switch of suite: the handshake under std-5 finished at this end",
        "switch of suite: the tunnel is on std-5 from here on",
    ] {
        assert_eq!(at_pump.matches(said).count(), 1, "{said}:\n{at_pump}");
    }
    assert_eq!(
        at_pump
            .matches("key took the secret of a switch of suite")
            .count(),
        2,
        "{at_pump}"
    );
    // From that step each direction makes the offers of its key changes
    // with the key encapsulation of the suite moved to.
    assert_eq!(
        at_pump
            .matches("the offers of this direction are ML-KEM-1024, not ML-KEM-768")
            .count(),
        2,
        "{at_pump}"
    );
    let text = wait_for(&mut running, &log, "the tunnel is on std-5 from here on", 1).await;
    assert!(
        text.contains(
            "order 7 of the root retires the suite of this tunnel: asking its device to move to \
             std-5"
        ),
        "{text}"
    );
    assert!(
        unix_now() < refuse_after,
        "the switch took longer than this test allows before the order's second moment"
    );
    assert!(say(&mut pump_open, b"pump, moved\n").await);
    // Asked once: the reload that put the order in force also read the
    // clients' file again, which is no reason to ask a second time.
    assert_eq!(
        text.matches("asking its device to move to").count(),
        1,
        "{text}"
    );

    // At the order's second moment the counter's tunnel is closed, and not
    // before; the pump's, on the connection it opened under std-3, carries
    // on.
    assert!(closed(&mut counter_open).await, "the counter is on std-3");
    assert!(
        unix_now() >= refuse_after,
        "closed before the second moment"
    );
    tokio::time::sleep(Duration::from_millis(1200)).await;
    assert!(say(&mut pump_open, b"pump, after the second moment\n").await);
    let text = wait_for(&mut running, &log, "closed by the gateway", 1).await;
    assert_eq!(text.matches("closed by the gateway").count(), 1, "{text}");
    assert!(
        text.contains("(client counter) closed by the gateway"),
        "{text}"
    );
    // Each direction of the pump's tunnel took the secret, at the program's
    // end: said once for what it receives and once for what it sends.
    assert_eq!(
        text.matches("key took the secret of a switch of suite")
            .count(),
        2,
        "{text}"
    );
    assert_eq!(
        text.matches("the offers of this direction are ML-KEM-1024, not ML-KEM-768")
            .count(),
        2,
        "{text}"
    );
}
