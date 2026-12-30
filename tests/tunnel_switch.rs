//! The switch of suite inside an open tunnel, end to end over real
//! sockets: the messages, tied to the tunnel, and the tunnel's keys taking
//! the secret of the new handshake while the tunnel carries on.
//!
//! The pieces are tested where they are written: the messages and the two
//! ends in `src/tunnel_switch.rs`, the mark on a record in `src/relay.rs`,
//! the purposes of a hello in `src/handshake4.rs`, the binding and the
//! targets against an independent implementation in `tests/kdf_kat.rs`.
//! These tests hold what the relay adds: that a relay server asks the
//! devices whose tunnels are open, that the messages cross a tunnel that
//! keeps carrying the application's bytes on the same connection, before,
//! while and after both its directions change key, that a tunnel whose
//! client does not answer such asks is sent nothing, that each way a
//! switch can fail leaves the tunnel open and says why at both ends, and
//! that a tunnel that moved is let in, from then on, for the suite it is
//! on and the key that signed for it.

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use pq_qkd_proxy::handshake4::{ClientConfig, ServerPin};
use pq_qkd_proxy::keystore::{KeyAlg, KeyRecord, KeyStore, Role};
use pq_qkd_proxy::live::Live;
use pq_qkd_proxy::policy::ClientRegistry;
use pq_qkd_proxy::provider;
use pq_qkd_proxy::relay::{CommitWindow, RelayClient, RelayServer, SwitchReport, Wire4Dial};
use pq_qkd_proxy::suite::{SigAlg, Suite};
use pq_qkd_proxy::suite_order::{self, SuiteOrder};
use pq_qkd_proxy::tunnel_switch::Report;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::broadcast::Receiver;

const IO_TIMEOUT: Duration = Duration::from_secs(60);

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn temp_dir() -> TempDir {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = TempDir(std::env::temp_dir().join(format!(
        "pqtg-tunnel-switch-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    )));
    std::fs::create_dir_all(&dir.0).unwrap();
    dir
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

const fn sig_alg(algorithm: KeyAlg) -> SigAlg {
    match algorithm {
        KeyAlg::MlDsa87 => SigAlg::MlDsa87,
        KeyAlg::MlDsa65 => SigAlg::MlDsa65,
        KeyAlg::Falcon512 => SigAlg::Falcon512,
        KeyAlg::SlhDsaShake256s => SigAlg::SlhDsaShake256s,
        KeyAlg::SlhDsaShake128f => SigAlg::SlhDsaShake128f,
        KeyAlg::SlhDsaShake256f => SigAlg::SlhDsaShake256f,
    }
}

/// A device: its key store, with one `gateway-client` key of each
/// algorithm, and one line of the gateway's clients' file for each key.
struct Device {
    keys: Arc<KeyStore>,
    _dir: TempDir,
}

impl Device {
    fn new(algorithms: &[KeyAlg]) -> Device {
        let dir = temp_dir();
        let store = key_store(&dir.0.join("keys"), algorithms, Role::GatewayClient);
        Device {
            keys: Arc::new(store),
            _dir: dir,
        }
    }

    /// The line of the clients' file that gives this device's key of
    /// `algorithm` to the client `name`, with `options`.
    fn line(&self, algorithm: KeyAlg, name: &str, options: &str) -> String {
        let key = self
            .keys
            .with_role(Role::GatewayClient)
            .find(|k| k.algorithm == algorithm)
            .expect("a key of that algorithm");
        format!(
            "{} {} client={name} {options}\n",
            algorithm.name(),
            B64.encode(&key.public)
        )
    }
}

async fn listener() -> (TcpListener, SocketAddr) {
    let l = TcpListener::bind("127.0.0.1:0").await.expect("bind");
    let a = l.local_addr().expect("address");
    (l, a)
}

/// A backend that sends back what it receives, with a mark in front.
async fn echo_backend() -> SocketAddr {
    let (backend, addr) = listener().await;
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

/// A relay server whose tunnels open under wire 4.0.
struct Server {
    addr: SocketAddr,
    relay: Arc<RelayServer>,
    install_id: [u8; 32],
    pins: Vec<ServerPin>,
    clients: Arc<Live<ClientRegistry>>,
    /// The order of the root in force at the server, or none.
    orders: Arc<suite_order::Orders>,
    _dir: TempDir,
}

impl Server {
    /// What a client of this server is set up with: the target is the
    /// install identifier, and every key of the gateway is pinned.
    fn config(&self, offer: &[Suite]) -> ClientConfig {
        ClientConfig {
            target: self.install_id,
            offer: offer.to_vec(),
            pins: self.pins.clone(),
            sae_id: String::new(),
            qkd_capable: false,
            requested_key_size: 32,
            accept_pqc_only: true,
            highest_serial_seen: 0,
        }
    }

    fn reload(&self, clients_file: &str) {
        let registry = ClientRegistry::parse(clients_file);
        assert!(registry.refused().is_empty(), "{:?}", registry.refused());
        self.clients.replace(registry);
    }

    /// Put an order of the root in force while the server runs, as a reload
    /// of the order file does once the order is verified.
    fn order(&self, order: SuiteOrder) {
        order.check().unwrap();
        self.orders.replace(Some(order));
    }
}

async fn start_server(handshake_keys: &[KeyAlg], clients_file: &str) -> Server {
    start_server_allowing(handshake_keys, clients_file, None).await
}

/// [`start_server`], with `per_minute` handshakes a minute for each client
/// in place of the default allowance.
async fn start_server_allowing(
    handshake_keys: &[KeyAlg],
    clients_file: &str,
    per_minute: Option<u32>,
) -> Server {
    let dir = temp_dir();
    let store = key_store(&dir.0.join("keys"), handshake_keys, Role::GatewayHandshake);
    let install_id = *store.install_id();
    let pins = store
        .with_role(Role::GatewayHandshake)
        .map(|k| ServerPin {
            algorithm: sig_alg(k.algorithm),
            fingerprint: k.fingerprint,
        })
        .collect();
    let registry = ClientRegistry::parse(clients_file);
    assert!(registry.refused().is_empty(), "{:?}", registry.refused());
    let clients = Arc::new(Live::new(registry));
    let backend = echo_backend().await;
    let (server_listener, addr) = listener().await;
    let orders = suite_order::no_orders();
    let relay = RelayServer::for_wire4_obeying(
        Arc::new(store),
        clients.clone(),
        orders.clone(),
        backend,
        16,
    )
    .unwrap()
    .with_commit_window(CommitWindow::new(Duration::ZERO));
    let relay = Arc::new(match per_minute {
        Some(per_minute) => relay.with_client_handshakes_per_minute(per_minute),
        None => relay,
    });
    let serving = relay.clone();
    tokio::spawn(async move { serving.serve(server_listener).await });
    Server {
        addr,
        relay,
        install_id,
        pins,
        clients,
        orders,
        _dir: dir,
    }
}

/// Start a relay client for `dial`: the local address an application
/// connects to, and what the device's end says of its switches.
async fn start_client(dial: Wire4Dial, server: SocketAddr) -> (SocketAddr, Receiver<SwitchReport>) {
    let (client_listener, addr) = listener().await;
    let client = RelayClient::for_wire4(dial, server.to_string())
        .with_commit_window(CommitWindow::new(Duration::ZERO));
    let reports = client.switch_reports();
    tokio::spawn(async move { client.serve(client_listener).await });
    (addr, reports)
}

/// Send `message` on an open connection of the application and read the
/// backend's answer: the tunnel behind it carries bytes both ways.
async fn carries(s: &mut TcpStream, message: &[u8]) {
    s.write_all(message).await.expect("write");
    let mut back = vec![0u8; 5 + message.len()];
    tokio::time::timeout(IO_TIMEOUT, s.read_exact(&mut back))
        .await
        .expect("an answer in time")
        .expect("the tunnel is open");
    assert_eq!(back, [b"echo:".as_slice(), message].concat());
}

/// The application's connection was closed: the tunnel behind it is gone.
async fn closed(s: &mut TcpStream) -> bool {
    let mut buf = [0u8; 64];
    matches!(
        tokio::time::timeout(Duration::from_secs(30), s.read(&mut buf)).await,
        Ok(Ok(0)) | Ok(Err(_))
    )
}

/// What each end says of a switch that runs to its end, in order: asked,
/// the handshake finished, the tunnel moved.
async fn moves(b: &mut Bench, suite: Suite) {
    assert_eq!(next(&mut b.at_gateway).await, Report::Asked(suite));
    assert_eq!(next(&mut b.at_device).await, Report::Asked(suite));
    assert_eq!(next(&mut b.at_gateway).await, Report::Completed(suite));
    assert_eq!(next(&mut b.at_device).await, Report::Completed(suite));
    assert_eq!(next(&mut b.at_gateway).await, Report::Moved(suite));
    assert_eq!(next(&mut b.at_device).await, Report::Moved(suite));
}

/// The audit log of this process, opened once: every test of this file
/// that runs after writes to it, so a test reads the lines of its own
/// client, by a name no other test uses.
fn audit_log() -> &'static Path {
    static LOG: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    LOG.get_or_init(|| {
        let path = std::env::temp_dir().join(format!(
            "pqtg-tunnel-switch-audit-{}.log",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&path);
        pq_qkd_proxy::audit::init_with(&path.to_string_lossy(), None, 1000).unwrap();
        path
    })
}

/// The lines of the audit log of the type `kind` that name `client`.
fn audit_lines(kind: &str, client: &str) -> Vec<serde_json::Value> {
    std::fs::read_to_string(audit_log())
        .unwrap_or_default()
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|entry| entry["event_type"] == kind && entry["details"]["client"] == client)
        .map(|entry| entry["details"].clone())
        .collect()
}

/// The next thing an end says of a switch, with the order it is of.
async fn next_said(reports: &mut Receiver<SwitchReport>) -> (Report, Option<u64>) {
    let said = tokio::time::timeout(IO_TIMEOUT, reports.recv())
        .await
        .expect("a report in time")
        .expect("the end still says what happens");
    (said.report, said.order)
}

/// The next thing an end says of a switch.
async fn next(reports: &mut Receiver<SwitchReport>) -> Report {
    tokio::time::timeout(IO_TIMEOUT, reports.recv())
        .await
        .expect("a report in time")
        .expect("the end still says what happens")
        .report
}

/// Nothing more is said for a moment.
async fn nothing_more(reports: &mut Receiver<SwitchReport>) {
    let more = tokio::time::timeout(Duration::from_millis(300), reports.recv()).await;
    assert!(more.is_err(), "{more:?}");
}

fn failed(report: &Report, suite: Suite, with: &str) {
    match report {
        Report::Failed {
            suite: Some(s),
            why,
        } if *s == suite && why.contains(with) => {}
        other => panic!(
            "expected a failure for {} with {with:?}, got {other:?}",
            suite.name()
        ),
    }
}

/// A sensor with a key of ML-DSA-65 and one of ML-DSA-87, whose two lines
/// let it have `std-3` and `std-5`, and a tunnel of its own, open under
/// `std-3`, with the application's connection that opened it.
struct Bench {
    server: Server,
    device: Device,
    app: TcpStream,
    at_gateway: Receiver<SwitchReport>,
    at_device: Receiver<SwitchReport>,
}

const SENSOR: &str = "suites=std-3,std-5 tunnel=yes";

/// `lines` gives the clients' file from the device; `dial` sets the
/// device's relay client up from the server and the device.
async fn bench(
    gateway_keys: &[KeyAlg],
    lines: impl Fn(&Device) -> String,
    dial: impl Fn(&Server, &Device) -> Wire4Dial,
) -> Bench {
    let device = Device::new(&[KeyAlg::MlDsa65, KeyAlg::MlDsa87]);
    let server = start_server(gateway_keys, &lines(&device)).await;
    let at_gateway = server.relay.switch_reports();
    let (local, at_device) = start_client(dial(&server, &device), server.addr).await;
    let mut app = TcpStream::connect(local).await.expect("connect");
    carries(&mut app, b"before the switch\n").await;
    Bench {
        server,
        device,
        app,
        at_gateway,
        at_device,
    }
}

fn both_lines(device: &Device) -> String {
    format!(
        "{}{}",
        device.line(KeyAlg::MlDsa65, "sensor", SENSOR),
        device.line(KeyAlg::MlDsa87, "sensor", SENSOR)
    )
}

fn answering(server: &Server, device: &Device) -> Wire4Dial {
    Wire4Dial::new(
        server.config(&[Suite::Std3, Suite::Std5]),
        device.keys.clone(),
        None,
    )
    .unwrap()
    .answering_switches()
}

/// An application's connection whose tunnel the server refused: the relay
/// client closes it, and nothing comes back.
async fn refused(local: SocketAddr, message: &[u8]) {
    let mut app = TcpStream::connect(local).await.expect("connect");
    let _ = app.write_all(message).await;
    assert!(closed(&mut app).await, "a tunnel over the allowance opened");
}

/// The allowance of handshakes a minute is the client's, under either of
/// the two targets a tunnel opens with. A device that answers switches
/// opens its tunnels with the second target, and each is counted like any
/// other: with an allowance of two, its third tunnel is refused, and so is
/// a tunnel of the same client that takes no switch.
#[tokio::test]
async fn a_client_that_answers_switches_is_held_to_its_allowance_of_handshakes() {
    let device = Device::new(&[KeyAlg::MlDsa65, KeyAlg::MlDsa87]);
    let server = start_server_allowing(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        &both_lines(&device),
        Some(2),
    )
    .await;
    let (local, _said) = start_client(answering(&server, &device), server.addr).await;
    let mut first = TcpStream::connect(local).await.expect("connect");
    carries(&mut first, b"the first of the allowance\n").await;
    let mut second = TcpStream::connect(local).await.expect("connect");
    carries(&mut second, b"the second of the allowance\n").await;

    refused(local, b"over the allowance, with the target that answers\n").await;
    let plain = Wire4Dial::new(
        server.config(&[Suite::Std3, Suite::Std5]),
        device.keys.clone(),
        None,
    )
    .unwrap();
    let (local_plain, _said_plain) = start_client(plain, server.addr).await;
    refused(local_plain, b"over the allowance, with the other target\n").await;

    // The two that were let in still carry.
    carries(&mut first, b"still open\n").await;
    carries(&mut second, b"still open\n").await;
}

/// The allowance counts the hellos that open tunnels, whichever target
/// comes first: here a tunnel that takes no switch spends it, and the same
/// client's tunnel with the target that answers is refused.
#[tokio::test]
async fn the_allowance_of_handshakes_is_one_over_the_two_targets_of_a_tunnel() {
    let device = Device::new(&[KeyAlg::MlDsa65, KeyAlg::MlDsa87]);
    let server = start_server_allowing(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        &both_lines(&device),
        Some(1),
    )
    .await;
    let plain = Wire4Dial::new(
        server.config(&[Suite::Std3, Suite::Std5]),
        device.keys.clone(),
        None,
    )
    .unwrap();
    let (local_plain, _said_plain) = start_client(plain, server.addr).await;
    let mut first = TcpStream::connect(local_plain).await.expect("connect");
    carries(&mut first, b"the allowance, spent with the first target\n").await;

    let (local, _said) = start_client(answering(&server, &device), server.addr).await;
    refused(local, b"over the allowance, with the target that answers\n").await;
    carries(&mut first, b"still open\n").await;
}

/// The hello of a switch inside an open tunnel is not counted against the
/// client's allowance of handshakes: the gateway asked for it. With an
/// allowance of one, spent by the tunnel's opening, the tunnel still moves
/// to another suite and back; and the switches gave the client nothing: a
/// second tunnel of its own is refused before them and after them.
#[tokio::test]
async fn a_switch_inside_an_open_tunnel_is_not_counted_against_the_allowance() {
    let device = Device::new(&[KeyAlg::MlDsa65, KeyAlg::MlDsa87]);
    let server = start_server_allowing(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        &both_lines(&device),
        Some(1),
    )
    .await;
    let at_gateway = server.relay.switch_reports();
    let (local, at_device) = start_client(answering(&server, &device), server.addr).await;
    let mut app = TcpStream::connect(local).await.expect("connect");
    carries(&mut app, b"before the switch\n").await;
    let mut b = Bench {
        server,
        device,
        app,
        at_gateway,
        at_device,
    };
    refused(local, b"over the allowance, before the switch\n").await;

    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    moves(&mut b, Suite::Std5).await;
    carries(&mut b.app, b"after the switch, under std-5\n").await;
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std3), 1);
    moves(&mut b, Suite::Std3).await;
    carries(&mut b.app, b"back under std-3\n").await;

    refused(local, b"over the allowance, after the switches\n").await;
    carries(&mut b.app, b"still open\n").await;
}

/// A tunnel that takes switches and opens under std-5 carries from its
/// first records, whose offers are keys of ML-KEM-1024: each end makes and
/// reads them with the key encapsulation of the suite the tunnel opened
/// under. An end that took them for ML-KEM-768 would refuse the first data
/// record it is sent. The tunnel then moves to std-3 and carries on.
#[tokio::test]
async fn a_tunnel_opened_under_std_5_carries_and_moves_to_std_3() {
    const FIVE_FIRST: &str = "suites=std-5,std-3 tunnel=yes";
    let mut b = bench(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        |device| {
            format!(
                "{}{}",
                device.line(KeyAlg::MlDsa87, "sensor", FIVE_FIRST),
                device.line(KeyAlg::MlDsa65, "sensor", FIVE_FIRST)
            )
        },
        |server, device| {
            Wire4Dial::new(
                server.config(&[Suite::Std5, Suite::Std3]),
                device.keys.clone(),
                None,
            )
            .unwrap()
            .answering_switches()
        },
    )
    .await;
    // The tunnel is on std-5: asked for it, the gateway asks nothing.
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    failed(
        &next(&mut b.at_gateway).await,
        Suite::Std5,
        "on that suite already",
    );
    nothing_more(&mut b.at_device).await;
    carries(&mut b.app, b"under std-5, again\n").await;

    assert_eq!(b.server.relay.ask_to_switch(Suite::Std3), 1);
    moves(&mut b, Suite::Std3).await;
    carries(&mut b.app, b"after the switch, under std-3\n").await;
}

/// The messages cross an open tunnel, each end says the handshake under
/// the new suite finished and then that the tunnel moved, and the
/// application's connection carries bytes before, while and after: nothing
/// was closed. After the move both directions are under keys that took the
/// handshake's secret, at each end: a key that differed at one end would
/// fail the first record after it, and here many records pass each way.
/// The tunnel then moves back, by the same means, and is asked nothing for
/// the suite it is on.
#[tokio::test]
async fn a_tunnel_moves_to_another_suite_and_keeps_carrying() {
    let mut b = bench(&[KeyAlg::MlDsa65, KeyAlg::MlDsa87], both_lines, answering).await;

    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    assert_eq!(next(&mut b.at_gateway).await, Report::Asked(Suite::Std5));
    assert_eq!(next(&mut b.at_device).await, Report::Asked(Suite::Std5));
    carries(&mut b.app, b"while the switch runs\n").await;
    assert_eq!(
        next(&mut b.at_gateway).await,
        Report::Completed(Suite::Std5)
    );
    assert_eq!(next(&mut b.at_device).await, Report::Completed(Suite::Std5));
    assert_eq!(next(&mut b.at_gateway).await, Report::Moved(Suite::Std5));
    assert_eq!(next(&mut b.at_device).await, Report::Moved(Suite::Std5));
    carries(&mut b.app, b"after the switch\n").await;
    // Many records after it, each way: the two ends agree on every key and
    // every position.
    let large: Vec<u8> = (0..150_000u32).map(|i| (i % 251) as u8).collect();
    {
        let (mut r, mut w) = b.app.split();
        let write = async {
            w.write_all(&large).await.expect("write");
        };
        let read = async {
            let mut got = 0usize;
            let mut buf = [0u8; 65536];
            while got < large.len() {
                let n = tokio::time::timeout(IO_TIMEOUT, r.read(&mut buf))
                    .await
                    .expect("bytes in time")
                    .expect("read");
                assert!(n > 0, "the tunnel closed after the switch");
                got += n;
            }
        };
        tokio::join!(write, read);
    }
    nothing_more(&mut b.at_gateway).await;
    nothing_more(&mut b.at_device).await;

    // The tunnel is on std-5: asked for it again, the gateway asks nothing.
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    failed(
        &next(&mut b.at_gateway).await,
        Suite::Std5,
        "on that suite already",
    );
    nothing_more(&mut b.at_device).await;

    // And back to std-3, a switch like another, on the same connection.
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std3), 1);
    moves(&mut b, Suite::Std3).await;
    carries(&mut b.app, b"after the way back\n").await;
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std3), 1);
    failed(
        &next(&mut b.at_gateway).await,
        Suite::Std3,
        "on that suite already",
    );
}

/// Two asks, one right after the other: whichever way the first one ends
/// (run to its end before the second was taken, or replaced by it), the
/// tunnel ends on the suite asked for at both ends, and carries on.
#[tokio::test]
async fn a_second_ask_right_after_the_first_leaves_the_tunnel_on_the_suite() {
    let mut b = bench(&[KeyAlg::MlDsa65, KeyAlg::MlDsa87], both_lines, answering).await;
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    for reports in [&mut b.at_gateway, &mut b.at_device] {
        loop {
            match next(reports).await {
                Report::Moved(Suite::Std5) => break,
                Report::Asked(Suite::Std5) | Report::Completed(Suite::Std5) => {}
                // The first ask, replaced by the second.
                Report::Failed {
                    suite: Some(Suite::Std5),
                    why,
                } if why.contains("asked again") => {}
                other => panic!("{other:?}"),
            }
        }
    }
    carries(&mut b.app, b"after two asks\n").await;
}

/// The hash profile: the hello and the answer of SLH-DSA-SHAKE-256f, about
/// 50 KB each, cross the tunnel as one record each, and the tunnel moves.
#[tokio::test]
async fn a_switch_carries_the_hello_and_the_answer_of_a_hash_suite() {
    audit_log();
    let device = Device::new(&[KeyAlg::SlhDsaShake128f, KeyAlg::SlhDsaShake256f]);
    let options = "suites=hash-1,hash-5f tunnel=yes";
    let lines = format!(
        "{}{}",
        device.line(KeyAlg::SlhDsaShake128f, "meter", options),
        device.line(KeyAlg::SlhDsaShake256f, "meter", options)
    );
    let server = start_server(&[KeyAlg::SlhDsaShake128f, KeyAlg::SlhDsaShake256f], &lines).await;
    let mut at_gateway = server.relay.switch_reports();
    let dial = Wire4Dial::new(
        server.config(&[Suite::Hash1, Suite::Hash5f]),
        device.keys.clone(),
        None,
    )
    .unwrap()
    .answering_switches();
    let (local, mut at_device) = start_client(dial, server.addr).await;
    let mut app = TcpStream::connect(local).await.expect("connect");
    carries(&mut app, b"before\n").await;

    assert_eq!(server.relay.ask_to_switch(Suite::Hash5f), 1);
    assert_eq!(next(&mut at_gateway).await, Report::Asked(Suite::Hash5f));
    assert_eq!(next(&mut at_device).await, Report::Asked(Suite::Hash5f));
    assert_eq!(
        next(&mut at_gateway).await,
        Report::Completed(Suite::Hash5f)
    );
    assert_eq!(next(&mut at_device).await, Report::Completed(Suite::Hash5f));
    assert_eq!(next(&mut at_gateway).await, Report::Moved(Suite::Hash5f));
    assert_eq!(next(&mut at_device).await, Report::Moved(Suite::Hash5f));
    carries(&mut app, b"after\n").await;

    // The audit log has the move, and no order asked for it.
    let moved = audit_lines("tunnel_switch", "meter");
    assert_eq!(moved.len(), 1, "{moved:?}");
    assert_eq!(moved[0]["from_suite"], "hash-1");
    assert_eq!(moved[0]["suite"], "hash-5f");
    assert_eq!(moved[0]["key_exchange"], "ML-KEM-1024");
    assert_eq!(moved[0]["signature"], "SLH-DSA-SHAKE-256f");
    assert_eq!(moved[0]["order"], serde_json::Value::Null);
    assert!(moved[0]["peer_address"].as_str().is_some());
    assert!(audit_lines("alarm", "meter").is_empty());
}

/// A tunnel whose client did not say it answers such asks is sent nothing:
/// software from before the switch would refuse the record and close.
#[tokio::test]
async fn a_tunnel_whose_client_does_not_answer_is_asked_nothing() {
    let mut b = bench(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        both_lines,
        |server, device| {
            Wire4Dial::new(
                server.config(&[Suite::Std3, Suite::Std5]),
                device.keys.clone(),
                None,
            )
            .unwrap()
        },
    )
    .await;
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 0);
    nothing_more(&mut b.at_gateway).await;
    nothing_more(&mut b.at_device).await;
    carries(&mut b.app, b"still open\n").await;
}

/// The device's own reasons not to move: a suite its settings do not list,
/// no key that signs for it, no pin for the gateway's key. Each is said at
/// both ends, and the tunnel stays open.
#[tokio::test]
async fn a_device_that_cannot_move_says_why_and_the_tunnel_stays_open() {
    audit_log();
    // Its settings list std-3 alone.
    let mut b = bench(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        both_lines,
        |server, device| {
            Wire4Dial::new(server.config(&[Suite::Std3]), device.keys.clone(), None)
                .unwrap()
                .answering_switches()
        },
    )
    .await;
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    assert_eq!(next(&mut b.at_gateway).await, Report::Asked(Suite::Std5));
    failed(
        &next(&mut b.at_device).await,
        Suite::Std5,
        "do not list that suite",
    );
    failed(
        &next(&mut b.at_gateway).await,
        Suite::Std5,
        "its settings do not list the suite",
    );
    carries(&mut b.app, b"still open\n").await;

    // It pins the gateway's ML-DSA-65 key alone.
    let mut b = bench(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        both_lines,
        |server, device| {
            let mut config = server.config(&[Suite::Std3, Suite::Std5]);
            config.pins.retain(|pin| pin.algorithm == SigAlg::MlDsa65);
            Wire4Dial::new(config, device.keys.clone(), None)
                .unwrap()
                .answering_switches()
        },
    )
    .await;
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    assert_eq!(next(&mut b.at_gateway).await, Report::Asked(Suite::Std5));
    failed(
        &next(&mut b.at_device).await,
        Suite::Std5,
        "pins no key of the gateway",
    );
    failed(
        &next(&mut b.at_gateway).await,
        Suite::Std5,
        "it pins no key",
    );
    carries(&mut b.app, b"still open\n").await;

    // It holds a key of ML-DSA-65 alone.
    let device = Device::new(&[KeyAlg::MlDsa65]);
    let server = start_server(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        &device.line(KeyAlg::MlDsa65, "sensor", SENSOR),
    )
    .await;
    let mut at_gateway = server.relay.switch_reports();
    let dial = Wire4Dial::new(
        server.config(&[Suite::Std3, Suite::Std5]),
        device.keys.clone(),
        None,
    )
    .unwrap()
    .answering_switches();
    let (local, mut at_device) = start_client(dial, server.addr).await;
    let mut app = TcpStream::connect(local).await.expect("connect");
    carries(&mut app, b"before\n").await;
    assert_eq!(server.relay.ask_to_switch(Suite::Std5), 1);
    assert_eq!(next(&mut at_gateway).await, Report::Asked(Suite::Std5));
    failed(
        &next(&mut at_device).await,
        Suite::Std5,
        "no gateway-client key of ML-DSA-87",
    );
    failed(&next(&mut at_gateway).await, Suite::Std5, "it holds no key");
    carries(&mut app, b"still open\n").await;
    // These switches were asked for by a caller of the library, who was
    // told why they failed: no order of the root asked for them, so the
    // audit log has no alarm of them.
    assert!(audit_lines("alarm", "sensor").is_empty());
}

/// The gateway judges the hello of a switch as it judges the hello that
/// opens a tunnel, against the clients' file in force now, and for the
/// tunnel's own client. A hello it refuses changes nothing, is said at both
/// ends, and the tunnel stays open.
#[tokio::test]
async fn the_gateway_refuses_a_hello_the_clients_file_does_not_let_in() {
    // The device's ML-DSA-87 key is not in the clients' file.
    let mut b = bench(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        |device| device.line(KeyAlg::MlDsa65, "sensor", SENSOR),
        answering,
    )
    .await;
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    assert_eq!(next(&mut b.at_gateway).await, Report::Asked(Suite::Std5));
    assert_eq!(next(&mut b.at_device).await, Report::Asked(Suite::Std5));
    failed(
        &next(&mut b.at_gateway).await,
        Suite::Std5,
        "the client's key is not registered",
    );
    failed(
        &next(&mut b.at_device).await,
        Suite::Std5,
        "the gateway does not go on",
    );
    carries(&mut b.app, b"still open\n").await;

    // A reload puts the key in the file, under the tunnel's client: the
    // next ask goes through, on the same tunnel.
    b.server.reload(&both_lines(&b.device));
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    moves(&mut b, Suite::Std5).await;
    carries(&mut b.app, b"still open\n").await;

    // The device's ML-DSA-87 key is in the file, under another client that
    // may open tunnels with std-5: it does not move the sensor's tunnel.
    let mut b = bench(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        |device| {
            format!(
                "{}{}",
                device.line(KeyAlg::MlDsa65, "sensor", SENSOR),
                device.line(KeyAlg::MlDsa87, "gate", "tunnel=yes")
            )
        },
        answering,
    )
    .await;
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    assert_eq!(next(&mut b.at_gateway).await, Report::Asked(Suite::Std5));
    assert_eq!(next(&mut b.at_device).await, Report::Asked(Suite::Std5));
    failed(
        &next(&mut b.at_gateway).await,
        Suite::Std5,
        "signed by a key of gate, and the tunnel is sensor's",
    );
    failed(
        &next(&mut b.at_device).await,
        Suite::Std5,
        "the gateway does not go on",
    );
    carries(&mut b.app, b"still open\n").await;
}

/// The device judges the answer as it judges the answer that opens a
/// tunnel: a gateway whose key of the new algorithm is not the one pinned
/// is refused, which is said at both ends, the gateway's after it had
/// counted the handshake as finished. No key of the tunnel changes: the
/// device sends no confirmation, and the tunnel carries on.
#[tokio::test]
async fn the_device_refuses_an_answer_under_a_key_it_does_not_pin() {
    let mut b = bench(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        both_lines,
        |server, device| {
            let mut config = server.config(&[Suite::Std3, Suite::Std5]);
            // The pin of ML-DSA-87 is of some other key.
            for pin in &mut config.pins {
                if pin.algorithm == SigAlg::MlDsa87 {
                    pin.fingerprint[0] ^= 1;
                }
            }
            Wire4Dial::new(config, device.keys.clone(), None)
                .unwrap()
                .answering_switches()
        },
    )
    .await;
    assert_eq!(b.server.relay.ask_to_switch(Suite::Std5), 1);
    assert_eq!(next(&mut b.at_gateway).await, Report::Asked(Suite::Std5));
    assert_eq!(next(&mut b.at_device).await, Report::Asked(Suite::Std5));
    assert_eq!(
        next(&mut b.at_gateway).await,
        Report::Completed(Suite::Std5)
    );
    failed(
        &next(&mut b.at_device).await,
        Suite::Std5,
        "the server's key is not pinned",
    );
    failed(
        &next(&mut b.at_gateway).await,
        Suite::Std5,
        "the device does not go on",
    );
    carries(&mut b.app, b"still open\n").await;
}

/// An order of the root moves the tunnels whose device answers, with
/// nobody asking, and a tunnel that moved is let in, from then on, for the
/// suite it is on and for the key that signed for it.
///
/// Two devices have a tunnel open under std-3. The pump answers asks to
/// switch and the counter does not. An order of the root retires std-3 for
/// std-5, from a first moment two seconds away. Until then nothing is
/// asked. At that moment the gateway asks the pump, whose tunnel moves to
/// std-5 on its open connection: the audit log has the move and the
/// order's serial. At the order's second moment the counter's tunnel is
/// closed and the pump's carries on. Then the pump's line of the key that
/// opened the tunnel goes from the clients' file, and the tunnel stays: it
/// rests on the key that signed for std-5. When that line goes too, the
/// tunnel is closed.
#[tokio::test]
async fn an_order_of_the_root_moves_the_tunnel_whose_device_answers() {
    audit_log();
    let both = [KeyAlg::MlDsa65, KeyAlg::MlDsa87];
    let (pump, counter) = (Device::new(&both), Device::new(&both));
    let lines = |name: &str, device: &Device| {
        format!(
            "{}{}",
            device.line(KeyAlg::MlDsa65, name, SENSOR),
            device.line(KeyAlg::MlDsa87, name, SENSOR)
        )
    };
    let counters_lines = lines("counter", &counter);
    let server = start_server(&both, &format!("{}{counters_lines}", lines("pump", &pump))).await;
    let mut at_gateway = server.relay.switch_reports();
    let offer = [Suite::Std3, Suite::Std5];
    let dial = Wire4Dial::new(server.config(&offer), pump.keys.clone(), None)
        .unwrap()
        .answering_switches();
    let (pump_local, mut at_pump) = start_client(dial, server.addr).await;
    let dial = Wire4Dial::new(server.config(&offer), counter.keys.clone(), None).unwrap();
    let (counter_local, _at_counter) = start_client(dial, server.addr).await;
    let mut pump_app = TcpStream::connect(pump_local).await.expect("connect");
    let mut counter_app = TcpStream::connect(counter_local).await.expect("connect");
    carries(&mut pump_app, b"pump, under std-3\n").await;
    carries(&mut counter_app, b"counter, under std-3\n").await;

    // The order: leave std-3 for std-5, asked in two seconds, refused in
    // seven.
    let now = unix_now();
    let (adopt_from, refuse_after) = (now + 2, now + 7);
    server.order(SuiteOrder {
        scope: suite_order::EVERY_GATEWAY,
        serial: 41,
        issued: now,
        adopt: Suite::Std5,
        adopt_from,
        retire: vec![Suite::Std3],
        refuse_after,
    });

    // Before the first moment nothing is asked.
    nothing_more(&mut at_gateway).await;
    assert!(
        unix_now() < adopt_from,
        "this test ran too slowly to see it"
    );

    // At the first moment the gateway asks the pump, of its own, and says
    // each thing with the order's serial. The device says the same, and
    // knows of no order.
    for said in [
        Report::Asked(Suite::Std5),
        Report::Completed(Suite::Std5),
        Report::Moved(Suite::Std5),
    ] {
        assert_eq!(next_said(&mut at_gateway).await, (said.clone(), Some(41)));
        assert_eq!(next_said(&mut at_pump).await, (said, None));
    }
    assert!(
        unix_now() >= adopt_from,
        "asked before the order's first moment"
    );
    assert!(
        unix_now() < refuse_after,
        "the switch took longer than this test allows before the order's second moment"
    );
    carries(&mut pump_app, b"pump, moved\n").await;
    // Asked once: the tunnel is on a suite the order does not retire.
    nothing_more(&mut at_gateway).await;

    // The audit log has the move, with the order that asked for it.
    let moved = audit_lines("tunnel_switch", "pump");
    assert_eq!(moved.len(), 1, "{moved:?}");
    assert_eq!(moved[0]["from_suite"], "std-3");
    assert_eq!(moved[0]["suite"], "std-5");
    assert_eq!(moved[0]["key_exchange"], "ML-KEM-1024");
    assert_eq!(moved[0]["signature"], "ML-DSA-87");
    assert_eq!(moved[0]["order"], 41);
    assert!(audit_lines("alarm", "pump").is_empty());
    assert!(audit_lines("tunnel_switch", "counter").is_empty());

    // At the second moment the counter's tunnel, still on std-3, is closed,
    // and not before.
    assert!(
        closed(&mut counter_app).await,
        "the counter's tunnel is on std-3"
    );
    assert!(
        unix_now() >= refuse_after,
        "closed before the order's second moment"
    );
    // The pump's tunnel is on std-5: it carries on, on the connection it
    // opened under std-3.
    tokio::time::sleep(Duration::from_millis(1200)).await;
    carries(&mut pump_app, b"pump, after the second moment\n").await;

    // The line of the key that opened the tunnel goes: the tunnel rests on
    // the key that signed for std-5, and stays.
    server.reload(&format!(
        "{}{counters_lines}",
        pump.line(KeyAlg::MlDsa87, "pump", "suites=std-5 tunnel=yes")
    ));
    tokio::time::sleep(Duration::from_millis(500)).await;
    carries(&mut pump_app, b"pump, on its new key alone\n").await;

    // That line goes too: the tunnel is closed.
    server.reload(&counters_lines);
    assert!(closed(&mut pump_app).await, "no line lets the pump in");
}

/// A switch that an order asked for and that does not take place: the
/// tunnel keeps running on the suite it was on, with an alarm in the audit
/// log, until the order's second moment, and is closed then.
///
/// The valve's settings list std-3 alone, so it refuses the ask. The
/// gateway says so with the order's serial, writes the alarm, and asks no
/// more for that order and that clients' file. A reload of the clients'
/// file makes it ask once more: the file may now list what was missing.
#[tokio::test]
async fn a_switch_an_order_asked_for_that_fails_leaves_the_tunnel_until_the_second_moment() {
    audit_log();
    let both = [KeyAlg::MlDsa65, KeyAlg::MlDsa87];
    let valve = Device::new(&both);
    let lines = format!(
        "{}{}",
        valve.line(KeyAlg::MlDsa65, "valve", SENSOR),
        valve.line(KeyAlg::MlDsa87, "valve", SENSOR)
    );
    let server = start_server(&both, &lines).await;
    let mut at_gateway = server.relay.switch_reports();
    let dial = Wire4Dial::new(server.config(&[Suite::Std3]), valve.keys.clone(), None)
        .unwrap()
        .answering_switches();
    let (local, mut at_valve) = start_client(dial, server.addr).await;
    let mut app = TcpStream::connect(local).await.expect("connect");
    carries(&mut app, b"valve, under std-3\n").await;

    let now = unix_now();
    let refuse_after = now + 5;
    server.order(SuiteOrder {
        scope: suite_order::EVERY_GATEWAY,
        serial: 42,
        issued: now,
        adopt: Suite::Std5,
        adopt_from: now,
        retire: vec![Suite::Std3],
        refuse_after,
    });

    // Asked, refused by the device, said at both ends.
    assert_eq!(
        next_said(&mut at_gateway).await,
        (Report::Asked(Suite::Std5), Some(42))
    );
    failed(
        &next(&mut at_valve).await,
        Suite::Std5,
        "do not list that suite",
    );
    let (said, order) = next_said(&mut at_gateway).await;
    failed(&said, Suite::Std5, "its settings do not list the suite");
    assert_eq!(order, Some(42));
    // Asked once, and the tunnel carries on, on std-3.
    nothing_more(&mut at_gateway).await;
    carries(&mut app, b"valve, still under std-3\n").await;

    // The alarm, with what an operator needs: who, which suite, which
    // order, why.
    let alarms = audit_lines("alarm", "valve");
    assert_eq!(alarms.len(), 1, "{alarms:?}");
    assert_eq!(alarms[0]["kind"], "tunnel_switch_failed");
    assert_eq!(alarms[0]["suite"], "std-5");
    assert_eq!(alarms[0]["order"], 42);
    assert!(alarms[0]["reason"]
        .as_str()
        .unwrap()
        .contains("its settings do not list the suite"));
    assert!(alarms[0]["peer_address"].as_str().is_some());
    assert!(audit_lines("tunnel_switch", "valve").is_empty());

    // A reload of the clients' file: asked once more, refused once more.
    if unix_now() < refuse_after - 1 {
        server.reload(&lines);
        assert_eq!(
            next_said(&mut at_gateway).await,
            (Report::Asked(Suite::Std5), Some(42))
        );
        failed(
            &next(&mut at_valve).await,
            Suite::Std5,
            "do not list that suite",
        );
        let (said, order) = next_said(&mut at_gateway).await;
        failed(&said, Suite::Std5, "its settings do not list the suite");
        assert_eq!(order, Some(42));
        assert_eq!(audit_lines("alarm", "valve").len(), 2);
    }

    // At the order's second moment, and not before, the tunnel is closed.
    assert!(closed(&mut app).await, "the valve's tunnel is on std-3");
    assert!(
        unix_now() >= refuse_after,
        "closed before the order's second moment"
    );
}

/// A tunnel whose client's line has no suite the order leaves: nothing is
/// asked of its device. It is said once, with an alarm, and the tunnel is
/// closed at the order's second moment.
#[tokio::test]
async fn a_tunnel_with_no_suite_to_move_to_is_said_once_and_closed_at_the_second_moment() {
    audit_log();
    let gauge = Device::new(&[KeyAlg::MlDsa65]);
    let server = start_server(
        &[KeyAlg::MlDsa65, KeyAlg::MlDsa87],
        &gauge.line(KeyAlg::MlDsa65, "gauge", "suites=std-3 tunnel=yes"),
    )
    .await;
    let mut at_gateway = server.relay.switch_reports();
    let dial = Wire4Dial::new(server.config(&[Suite::Std3]), gauge.keys.clone(), None)
        .unwrap()
        .answering_switches();
    let (local, mut at_gauge) = start_client(dial, server.addr).await;
    let mut app = TcpStream::connect(local).await.expect("connect");
    carries(&mut app, b"gauge, under std-3\n").await;

    let now = unix_now();
    let refuse_after = now + 3;
    server.order(SuiteOrder {
        scope: suite_order::EVERY_GATEWAY,
        serial: 43,
        issued: now,
        adopt: Suite::Std5,
        adopt_from: now,
        retire: vec![Suite::Std3],
        refuse_after,
    });
    let (said, order) = next_said(&mut at_gateway).await;
    match &said {
        Report::Failed { suite: None, why }
            if why.contains("has no suite this gateway can move it to")
                && why.contains("order 43") => {}
        other => panic!("{other:?}"),
    }
    assert_eq!(order, Some(43));
    nothing_more(&mut at_gateway).await;
    nothing_more(&mut at_gauge).await;
    // The same clients' file put in force again wakes the tunnel's task:
    // the line still has no suite to move to, and it is not said again.
    server.reload(&gauge.line(KeyAlg::MlDsa65, "gauge", "suites=std-3 tunnel=yes"));
    nothing_more(&mut at_gateway).await;
    let alarms = audit_lines("alarm", "gauge");
    assert_eq!(alarms.len(), 1, "{alarms:?}");
    assert_eq!(alarms[0]["kind"], "tunnel_switch_failed");
    assert_eq!(alarms[0]["suite"], serde_json::Value::Null);
    assert_eq!(alarms[0]["order"], 43);

    assert!(closed(&mut app).await, "the gauge's tunnel is on std-3");
    assert!(
        unix_now() >= refuse_after,
        "closed before the order's second moment"
    );
}

/// The other side of the same: a tunnel that did not move is let in for
/// the key and the suite it opened under, as before. With the line of that
/// key gone at a reload, it is closed, though the device holds another key
/// the file lists.
#[tokio::test]
async fn a_tunnel_that_did_not_move_rests_on_the_key_that_opened_it() {
    let mut b = bench(&[KeyAlg::MlDsa65, KeyAlg::MlDsa87], both_lines, answering).await;
    b.server.reload(
        &b.device
            .line(KeyAlg::MlDsa87, "sensor", "suites=std-5 tunnel=yes"),
    );
    assert!(closed(&mut b.app).await);
}
