//! A tunnel opened under wire 4.0, end to end, over real sockets.
//!
//! The pieces are tested where they are written: the purpose of a hello and
//! who may open a tunnel in `src/handshake4.rs` and `src/policy.rs`, the
//! tunnel's first keys against an independent implementation in
//! `tests/kdf_kat.rs`. These tests hold what the relay adds: that a relay
//! client and a relay server set for wire 4.0 open a tunnel under each
//! suite and carry bytes both ways through the record layer; that the
//! server lets in only a client whose line says `tunnel=yes`, with a suite
//! of that client's list; that a hello for key delivery opens no tunnel;
//! that a client refuses a server whose key it does not pin; and that the
//! two handshakes of a tunnel do not answer each other.

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use pq_qkd_proxy::crypto::PqKeyExchange;
use pq_qkd_proxy::handshake4::{ClientConfig, ClientHandshake, ServerPin};
use pq_qkd_proxy::keystore::{KeyAlg, KeyRecord, KeyStore, Role};
use pq_qkd_proxy::live::Live;
use pq_qkd_proxy::policy::ClientRegistry;
use pq_qkd_proxy::provider;
use pq_qkd_proxy::relay::{
    ClientPolicy, CommitWindow, PinPolicy, RelayClient, RelayServer, ServerPin as RelayPin,
    Wire4Dial,
};
use pq_qkd_proxy::suite::{SigAlg, Suite};
use pq_qkd_proxy::suite_order::{self, SuiteOrder};
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

const IO_TIMEOUT: Duration = Duration::from_secs(30);

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn temp_dir() -> TempDir {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = TempDir(std::env::temp_dir().join(format!(
        "pqtg-tunnel-v4-{}-{}",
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

/// A client: its key store, with one `gateway-client` key, and the line of
/// the gateway's clients' file that names it.
struct Client {
    keys: Arc<KeyStore>,
    line: String,
    _dir: TempDir,
}

fn client(name: &str, algorithm: KeyAlg, options: &str) -> Client {
    let dir = temp_dir();
    let store = key_store(&dir.0.join("keys"), &[algorithm], Role::GatewayClient);
    let key = store.with_role(Role::GatewayClient).next().unwrap();
    let line = format!(
        "{} {} client={name} {options}\n",
        algorithm.name(),
        B64.encode(&key.public)
    );
    Client {
        keys: Arc::new(store),
        line,
        _dir: dir,
    }
}

async fn listener() -> (TcpListener, SocketAddr) {
    let l = TcpListener::bind("127.0.0.1:0").await.expect("bind");
    let a = l.local_addr().expect("address");
    (l, a)
}

/// A backend that sends back what it receives, with a mark in front, so
/// that an answer is known to have crossed the tunnel both ways.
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
    install_id: [u8; 32],
    pins: Vec<ServerPin>,
    /// The clients' file the server judges its hellos against, as a reload
    /// replaces it.
    clients: Arc<Live<ClientRegistry>>,
    /// The order of the root in force at the server, or none.
    orders: Arc<suite_order::Orders>,
    _dir: TempDir,
}

impl Server {
    /// Put `clients_file` in force while the server runs, as a reload of
    /// the clients' file does (`src/reload.rs`, which reads the file and
    /// refuses one that does not read: `tests/gateway_v4.rs`).
    fn reload(&self, clients_file: &str) {
        let registry = ClientRegistry::parse(clients_file);
        assert!(registry.refused().is_empty(), "{:?}", registry.refused());
        self.clients.replace(registry);
    }

    /// Put an order of the root in force while the server runs, as a reload
    /// of the order file does once the order is verified
    /// (`src/suite_order.rs`, whose own tests and `tests/reload_cli.rs` hold
    /// the reading and the verifying).
    fn order(&self, order: SuiteOrder) {
        order.check().unwrap();
        self.orders.replace(Some(order));
    }

    /// What a client of this server is set up with, as for key delivery:
    /// the target is the install identifier.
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
}

async fn start_server(handshake_keys: &[KeyAlg], clients_file: &str) -> Server {
    start_server_limited(handshake_keys, clients_file, None).await
}

/// The same, with `relay.client_handshakes_per_minute` set.
async fn start_server_limited(
    handshake_keys: &[KeyAlg],
    clients_file: &str,
    handshakes_per_minute: Option<u32>,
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
    let server = RelayServer::for_wire4_obeying(
        Arc::new(store),
        clients.clone(),
        orders.clone(),
        backend,
        16,
    )
    .unwrap()
    .with_commit_window(CommitWindow::new(Duration::ZERO));
    let server = match handshakes_per_minute {
        Some(n) => server.with_client_handshakes_per_minute(n),
        None => server,
    };
    tokio::spawn(async move { server.serve(server_listener).await });
    Server {
        addr,
        install_id,
        pins,
        clients,
        orders,
        _dir: dir,
    }
}

/// Start a relay client for `dial` and return the local address an
/// application connects to.
async fn start_client(dial: Wire4Dial, server: SocketAddr) -> SocketAddr {
    let (client_listener, addr) = listener().await;
    let client = RelayClient::for_wire4(dial, server.to_string())
        .with_commit_window(CommitWindow::new(Duration::ZERO));
    tokio::spawn(async move { client.serve(client_listener).await });
    addr
}

/// Send `message` through the tunnel's local end and read the backend's
/// answer. `None`: nothing came back, the tunnel did not open.
async fn through(local: SocketAddr, message: &[u8]) -> Option<Vec<u8>> {
    let mut s = TcpStream::connect(local).await.expect("connect");
    s.write_all(message).await.ok()?;
    let mut back = vec![0u8; 5 + message.len()];
    match tokio::time::timeout(IO_TIMEOUT, s.read_exact(&mut back)).await {
        Ok(Ok(_)) => Some(back),
        Ok(Err(_)) => None,
        Err(_) => panic!("no answer and no close in {IO_TIMEOUT:?}"),
    }
}

fn echoed(message: &[u8]) -> Vec<u8> {
    [b"echo:".as_slice(), message].concat()
}

/// One server, three clients, one suite each: a tunnel opens under
/// ML-DSA-87, under ML-DSA-65 and under Falcon-512, and carries bytes both
/// ways, large ones too.
#[tokio::test]
async fn a_tunnel_opens_under_each_suite_and_carries_bytes_both_ways() {
    let strong = client("site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let lighter = client("sensor", KeyAlg::MlDsa65, "suites=std-3 tunnel=yes");
    let compact = client("sat-link", KeyAlg::Falcon512, "tunnel=yes");
    let server = start_server(
        &[KeyAlg::MlDsa87, KeyAlg::MlDsa65, KeyAlg::Falcon512],
        &format!("{}{}{}", strong.line, lighter.line, compact.line),
    )
    .await;

    for (who, suite) in [
        (&strong, Suite::Std5),
        (&lighter, Suite::Std3),
        (&compact, Suite::Compact),
    ] {
        let dial = Wire4Dial::new(server.config(&[suite]), who.keys.clone(), None).unwrap();
        let local = start_client(dial, server.addr).await;
        let message = format!("a reading, under {}\n", suite.name()).into_bytes();
        assert_eq!(
            through(local, &message).await,
            Some(echoed(&message)),
            "{}",
            suite.name()
        );
        // More than one record each way, on a second connection: every
        // connection is a handshake and a session of its own.
        let large: Vec<u8> = (0..200_000u32).map(|i| (i % 251) as u8).collect();
        let mut s = TcpStream::connect(local).await.expect("connect");
        let (mut r, mut w) = s.split();
        let write = async {
            w.write_all(&large).await.expect("write");
        };
        let read = async {
            let mut back = Vec::new();
            let mut buf = [0u8; 65536];
            // Each read of the backend is answered behind its own mark.
            while back.len() < large.len() {
                let n = tokio::time::timeout(IO_TIMEOUT, r.read(&mut buf))
                    .await
                    .expect("bytes in time")
                    .expect("read");
                assert!(n > 0, "the tunnel closed early, under {}", suite.name());
                back.extend_from_slice(&buf[..n]);
            }
            back
        };
        let ((), back) = tokio::join!(write, read);
        assert!(back.starts_with(b"echo:"), "{}", suite.name());
    }
}

/// The hash profile: a tunnel opens under SLH-DSA-SHAKE-256s (`hash-5`),
/// under SLH-DSA-SHAKE-128f (`hash-1`) and under SLH-DSA-SHAKE-256f
/// (`hash-5f`), and carries bytes both ways. The two hellos of each are
/// over the 16 KiB of the earlier wire versions.
#[tokio::test]
async fn a_tunnel_opens_under_each_suite_of_the_hash_profile() {
    let vault = client("vault", KeyAlg::SlhDsaShake256s, "tunnel=yes");
    let meter = client("meter", KeyAlg::SlhDsaShake128f, "suites=hash-1 tunnel=yes");
    let board = client(
        "board",
        KeyAlg::SlhDsaShake256f,
        "suites=hash-5f tunnel=yes",
    );
    let server = start_server(
        &[
            KeyAlg::SlhDsaShake256s,
            KeyAlg::SlhDsaShake128f,
            KeyAlg::SlhDsaShake256f,
        ],
        &format!("{}{}{}", vault.line, meter.line, board.line),
    )
    .await;
    for (who, suite) in [
        (&vault, Suite::Hash5),
        (&meter, Suite::Hash1),
        (&board, Suite::Hash5f),
    ] {
        let dial = Wire4Dial::new(server.config(&[suite]), who.keys.clone(), None).unwrap();
        let local = start_client(dial, server.addr).await;
        let message = format!("a reading, under {}\n", suite.name()).into_bytes();
        assert_eq!(
            through(local, &message).await,
            Some(echoed(&message)),
            "{}",
            suite.name()
        );
    }
}

/// The server lets in a client whose line says `tunnel=yes`, with a suite
/// of that client's list, and nobody else.
#[tokio::test]
async fn a_tunnel_is_refused_to_whoever_the_clients_file_does_not_let_in() {
    let allowed = client("site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let keys_only = client("site-b", KeyAlg::MlDsa87, "");
    let said_no = client("site-c", KeyAlg::MlDsa87, "tunnel=no");
    let stranger = client("nobody", KeyAlg::MlDsa87, "tunnel=yes");
    // On std-5 only: its ML-DSA-65 key signs for a suite it is not given.
    let wrong_suite = client("site-d", KeyAlg::MlDsa65, "suites=std-3 tunnel=yes");
    let server = start_server(
        &[KeyAlg::MlDsa87],
        &format!(
            "{}{}{}{}",
            allowed.line, keys_only.line, said_no.line, wrong_suite.line
        ),
    )
    .await;
    let message = b"is anybody there\n";

    for (who, offer, why) in [
        (&keys_only, Suite::Std5, "no tunnel=yes on its line"),
        (&said_no, Suite::Std5, "tunnel=no"),
        (&stranger, Suite::Std5, "not in the clients' file"),
        (
            &wrong_suite,
            Suite::Std3,
            "the server has no key of that suite",
        ),
    ] {
        let dial = Wire4Dial::new(server.config(&[offer]), who.keys.clone(), None).unwrap();
        let local = start_client(dial, server.addr).await;
        assert_eq!(through(local, message).await, None, "{why}");
    }
    // The one that is let in still is, after the refusals.
    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), allowed.keys.clone(), None).unwrap();
    let local = start_client(dial, server.addr).await;
    assert_eq!(through(local, message).await, Some(echoed(message)));
}

/// A client gets its allowance of handshakes a minute, over all its keys,
/// and no more; another client still gets in. The count is made with first
/// sight in the replay guard (`handshake4::Gateway::admit_counted`), so a
/// hello over the allowance is not remembered there either.
#[tokio::test]
async fn a_client_gets_its_allowance_of_tunnels_a_minute_and_another_still_gets_in() {
    let noisy = client("site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let other = client("site-b", KeyAlg::MlDsa87, "tunnel=yes");
    let server = start_server_limited(
        &[KeyAlg::MlDsa87],
        &format!("{}{}", noisy.line, other.line),
        Some(2),
    )
    .await;
    let message = b"one more\n";

    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), noisy.keys.clone(), None).unwrap();
    let local = start_client(dial, server.addr).await;
    for n in 0..2 {
        assert_eq!(
            through(local, message).await,
            Some(echoed(message)),
            "tunnel {n} of the allowance"
        );
    }
    for _ in 0..3 {
        assert_eq!(through(local, message).await, None, "over the allowance");
    }
    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), other.keys.clone(), None).unwrap();
    let local = start_client(dial, server.addr).await;
    assert_eq!(through(local, message).await, Some(echoed(message)));
}

/// A hello for key delivery, signed by a client that may open a tunnel,
/// opens none: the tunnel's server answers nothing to it.
#[tokio::test]
async fn a_hello_for_key_delivery_opens_no_tunnel() {
    let allowed = client("site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let server = start_server(&[KeyAlg::MlDsa87], &allowed.line).await;
    let key = allowed.keys.with_role(Role::GatewayClient).next().unwrap();

    // The hello a client of key delivery sends: its target is the install
    // identifier itself.
    let handshake =
        ClientHandshake::start_with_key(&server.config(&[Suite::Std5]), key, unix_now()).unwrap();
    let hello = handshake.hello_bytes().unwrap();
    let mut s = TcpStream::connect(server.addr).await.expect("connect");
    s.write_all(&(hello.len() as u32).to_be_bytes())
        .await
        .unwrap();
    s.write_all(&hello).await.unwrap();
    let mut answer = [0u8; 4];
    let got = tokio::time::timeout(IO_TIMEOUT, s.read(&mut answer))
        .await
        .expect("a close in time");
    assert!(matches!(got, Ok(0) | Err(_)), "an answer came: {got:?}");

    // The same client, the same key, addressed to the tunnel: let in.
    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), allowed.keys.clone(), None).unwrap();
    let local = start_client(dial, server.addr).await;
    assert_eq!(through(local, b"now\n").await, Some(echoed(b"now\n")));
}

/// A client pins the server's keys. A server that holds other keys, with
/// the same install identifier in the client's settings and the client in
/// its file, is refused by the client: nothing crosses.
#[tokio::test]
async fn a_client_refuses_a_server_whose_key_it_does_not_pin() {
    let allowed = client("site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let real = start_server(&[KeyAlg::MlDsa87], &allowed.line).await;
    let other = start_server(&[KeyAlg::MlDsa87], &allowed.line).await;

    // The real server's pins, and the other server's address and install
    // identifier: the other server admits the hello and answers with a key
    // the client does not pin.
    let mut config = other.config(&[Suite::Std5]);
    config.pins = real.pins.clone();
    let dial = Wire4Dial::new(config, allowed.keys.clone(), None).unwrap();
    let local = start_client(dial, other.addr).await;
    assert_eq!(through(local, b"hello\n").await, None);

    // With the other server's install identifier left out as well, it is
    // the server that refuses: the hello is not for it.
    let dial = Wire4Dial::new(real.config(&[Suite::Std5]), allowed.keys.clone(), None).unwrap();
    let local = start_client(dial, other.addr).await;
    assert_eq!(through(local, b"hello\n").await, None);
}

/// One listener, one handshake: a client of `relay-7` gets no tunnel from a
/// server set for wire 4.0, nor a client of wire 4.0 from a server of
/// `relay-7`.
#[tokio::test]
async fn the_two_handshakes_of_a_tunnel_do_not_answer_each_other() {
    let allowed = client("site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let server4 = start_server(&[KeyAlg::MlDsa87], &allowed.line).await;

    // relay-7 client, wire 4.0 server.
    let old = Arc::new(PqKeyExchange::new().unwrap());
    let (l, old_local) = listener().await;
    let old_client = RelayClient::new(old.clone(), server4.addr, PinPolicy::Unpinned);
    tokio::spawn(async move { old_client.serve(l).await });
    assert_eq!(through(old_local, b"relay-7 here\n").await, None);

    // wire 4.0 client, relay-7 server.
    let identity = Arc::new(PqKeyExchange::new().unwrap());
    let backend = echo_backend().await;
    let (l, server7) = listener().await;
    let server = RelayServer::new(
        identity,
        backend,
        8,
        ClientPolicy::Authorized(vec![RelayPin::of(&old)]),
    );
    tokio::spawn(async move { server.serve(l).await });
    let dial = Wire4Dial::new(server4.config(&[Suite::Std5]), allowed.keys.clone(), None).unwrap();
    let local = start_client(dial, server7).await;
    assert_eq!(through(local, b"wire 4.0 here\n").await, None);
}

/// What cannot open a tunnel is refused when the client is set up, not at
/// its first connection.
#[test]
fn a_client_that_could_open_no_tunnel_is_refused_when_it_is_set_up() {
    let allowed = client("site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let config = |offer: &[Suite]| ClientConfig {
        target: [0x7a; 32],
        offer: offer.to_vec(),
        pins: vec![ServerPin {
            algorithm: SigAlg::MlDsa87,
            fingerprint: [1; 32],
        }],
        sae_id: String::new(),
        qkd_capable: false,
        requested_key_size: 32,
        accept_pqc_only: true,
        highest_serial_seen: 0,
    };
    let refused = |config: ClientConfig| match Wire4Dial::new(config, allowed.keys.clone(), None) {
        Ok(_) => panic!("taken"),
        Err(e) => format!("{e:#}"),
    };
    Wire4Dial::new(config(&[Suite::Std5]), allowed.keys.clone(), None).unwrap();
    // No key of the offered suite's algorithm in the client's store.
    assert!(refused(config(&[Suite::Compact])).contains("no gateway-client key"));
    // No offer, no pin.
    assert!(refused(config(&[])).contains("at least one suite"));
    let mut no_pin = config(&[Suite::Std5]);
    no_pin.pins.clear();
    assert!(refused(no_pin).contains("pins at least one key"));
    // A key from a key manager is not mixed into a tunnel's handshake yet.
    let mut with_qkd = config(&[Suite::Std5]);
    with_qkd.sae_id = "sae-1".into();
    with_qkd.qkd_capable = true;
    assert!(refused(with_qkd).contains("takes no key from a key manager yet"));
}

/// Open one connection through the tunnel's local end, which is one tunnel,
/// and check that it carries bytes both ways. The connection is returned
/// open. `None`: the tunnel did not open.
async fn open_tunnel(local: SocketAddr, message: &[u8]) -> Option<TcpStream> {
    let mut s = TcpStream::connect(local).await.expect("connect");
    say(&mut s, message).await.then_some(s)
}

/// Send `message` on a connection that is open and read the backend's
/// answer. `false`: the tunnel is closed.
async fn say(s: &mut TcpStream, message: &[u8]) -> bool {
    if s.write_all(message).await.is_err() {
        return false;
    }
    let mut back = vec![0u8; 5 + message.len()];
    match tokio::time::timeout(IO_TIMEOUT, s.read_exact(&mut back)).await {
        Ok(Ok(_)) => {
            assert_eq!(back, echoed(message));
            true
        }
        Ok(Err(_)) => false,
        Err(_) => panic!("no answer and no close in {IO_TIMEOUT:?}"),
    }
}

/// Wait until the far end closes `s`: nothing more is read from it.
async fn closed(s: &mut TcpStream) -> bool {
    let mut buf = [0u8; 16];
    match tokio::time::timeout(IO_TIMEOUT, s.read(&mut buf)).await {
        Ok(Ok(0)) | Ok(Err(_)) => true,
        Ok(Ok(_)) => false,
        Err(_) => panic!("the tunnel was not closed in {IO_TIMEOUT:?}"),
    }
}

/// A reload of the clients' file without a restart: a client the file did
/// not have is let in from then on, and the tunnel that was open stays
/// open, the same connection carrying bytes before and after.
#[tokio::test]
async fn a_reload_lets_a_new_client_in_and_the_open_tunnel_stays_open() {
    let site = client("site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let late = client("late", KeyAlg::SlhDsaShake256f, "suites=hash-5f tunnel=yes");
    let server = start_server(&[KeyAlg::MlDsa87, KeyAlg::SlhDsaShake256f], &site.line).await;

    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), site.keys.clone(), None).unwrap();
    let site_local = start_client(dial, server.addr).await;
    let mut open = open_tunnel(site_local, b"before the reload\n")
        .await
        .expect("site-a opens a tunnel");

    // Not in the file: no tunnel.
    let dial = Wire4Dial::new(server.config(&[Suite::Hash5f]), late.keys.clone(), None).unwrap();
    let late_local = start_client(dial, server.addr).await;
    assert_eq!(through(late_local, b"too early\n").await, None);

    // The line is added, in front of the other so that the other moves.
    server.reload(&format!("{}{}", late.line, site.line));

    assert_eq!(
        through(late_local, b"after the reload\n").await,
        Some(echoed(b"after the reload\n")),
        "the client the reload added opens a tunnel"
    );
    assert!(
        say(&mut open, b"the same tunnel, after the reload\n").await,
        "the tunnel that was open before the reload was closed by it"
    );
}

/// The move the reload is for: a device changes its signature family, from
/// ML-DSA-87 to SLH-DSA-SHAKE-256f, while the gateway runs. Its line is
/// replaced by one with its new key. Its tunnel under the old key is
/// closed at the reload; it dials again with the new key and is served
/// under `hash-5f`; and the tunnel of another device, which the change does
/// not concern, stays open from before the reload to after it.
#[tokio::test]
async fn a_device_moves_from_ml_dsa_to_slh_dsa_without_a_restart() {
    let before = client("site-a", KeyAlg::MlDsa87, "tunnel=yes");
    let after = client(
        "site-a",
        KeyAlg::SlhDsaShake256f,
        "suites=hash-5f tunnel=yes",
    );
    let other = client("site-b", KeyAlg::MlDsa87, "tunnel=yes");
    let server = start_server(
        &[KeyAlg::MlDsa87, KeyAlg::SlhDsaShake256f],
        &format!("{}{}", before.line, other.line),
    )
    .await;

    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), before.keys.clone(), None).unwrap();
    let old_local = start_client(dial, server.addr).await;
    let mut old = open_tunnel(old_local, b"site-a, under ML-DSA-87\n")
        .await
        .expect("site-a opens a tunnel with its first key");
    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), other.keys.clone(), None).unwrap();
    let other_local = start_client(dial, server.addr).await;
    let mut untouched = open_tunnel(other_local, b"site-b, before\n")
        .await
        .expect("site-b opens a tunnel");

    // The device's new end, set up beside the old one. Its key is not in
    // the file yet: no tunnel.
    let dial = Wire4Dial::new(server.config(&[Suite::Hash5f]), after.keys.clone(), None).unwrap();
    let new_local = start_client(dial, server.addr).await;
    assert_eq!(through(new_local, b"too early\n").await, None);

    // The move: one line of the file replaced, and a reload.
    let started = std::time::Instant::now();
    server.reload(&format!("{}{}", after.line, other.line));
    let served = through(new_local, b"site-a, under SLH-DSA\n").await;
    let took = started.elapsed();
    assert_eq!(
        served,
        Some(echoed(b"site-a, under SLH-DSA\n")),
        "the device is served with its new key under hash-5f"
    );
    // For whoever reads the test's output: on this machine, from the reload
    // to the first bytes back through a tunnel under the new suite, the
    // handshake with its two SLH-DSA signatures included.
    eprintln!("from the reload to the first answer under hash-5f: {took:?}");

    assert!(
        closed(&mut old).await,
        "the tunnel opened with the key that is gone is still open"
    );
    assert_eq!(
        through(old_local, b"the old key again\n").await,
        None,
        "the key that is gone opens a tunnel"
    );
    assert!(
        say(&mut untouched, b"site-b, after\n").await,
        "the tunnel of a device the change does not concern was closed"
    );
}

/// What a reload takes from a client that keeps its key ends the tunnel
/// that rested on it: the right to open a tunnel, and the suite the tunnel
/// was opened under. A reload that takes neither leaves the tunnel open.
#[tokio::test]
async fn a_reload_closes_the_tunnel_of_a_client_that_lost_what_opened_it() {
    let gate = client("gate", KeyAlg::MlDsa87, "tunnel=yes");
    let sensor = client("sensor", KeyAlg::MlDsa65, "suites=std-5,std-3 tunnel=yes");
    let server = start_server(
        &[KeyAlg::MlDsa87, KeyAlg::MlDsa65],
        &format!("{}{}", gate.line, sensor.line),
    )
    .await;

    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), gate.keys.clone(), None).unwrap();
    let gate_local = start_client(dial, server.addr).await;
    let mut gate_open = open_tunnel(gate_local, b"gate\n").await.expect("gate");
    let dial = Wire4Dial::new(server.config(&[Suite::Std3]), sensor.keys.clone(), None).unwrap();
    let sensor_local = start_client(dial, server.addr).await;
    let mut sensor_open = open_tunnel(sensor_local, b"sensor\n")
        .await
        .expect("sensor");

    // The same two clients, with a comment changed: nothing either tunnel
    // rests on has moved.
    server.reload(&format!(
        "{}{}",
        gate.line.replace('\n', " the gate\n"),
        sensor.line
    ));
    assert!(say(&mut gate_open, b"gate, still\n").await);
    assert!(say(&mut sensor_open, b"sensor, still\n").await);

    // std-3 goes out of the sensor's list: its tunnel under std-3 closes.
    // The gate's stays.
    server.reload(&format!(
        "{}{}",
        gate.line,
        sensor.line.replace("suites=std-5,std-3", "suites=std-5")
    ));
    assert!(closed(&mut sensor_open).await, "the suite is gone");
    assert!(say(&mut gate_open, b"gate, again\n").await);

    // tunnel=yes goes out of the gate's line: its tunnel closes, and it
    // opens no other.
    server.reload(&gate.line.replace(" tunnel=yes", ""));
    assert!(closed(&mut gate_open).await, "tunnel=yes is gone");
    assert_eq!(through(gate_local, b"once more\n").await, None);
}

/// An order of the root that retires a suite (`src/suite_order.rs`). From
/// its first moment a device whose line has the suite adopted gets it; a
/// tunnel open on the retired suite is served until the second moment and
/// closed at it; from then on the retired suite opens no tunnel. A tunnel
/// on a suite the order does not retire stays open throughout.
#[tokio::test]
async fn an_order_of_the_root_retires_a_suite_while_the_server_runs() {
    let gate = client("gate", KeyAlg::MlDsa87, "tunnel=yes");
    let sensor = client("sensor", KeyAlg::MlDsa65, "suites=std-5,std-3 tunnel=yes");
    let board = client(
        "board",
        KeyAlg::SlhDsaShake256f,
        "suites=hash-5f tunnel=yes",
    );
    let server = start_server(
        &[KeyAlg::MlDsa87, KeyAlg::MlDsa65, KeyAlg::SlhDsaShake256f],
        &format!("{}{}{}", gate.line, sensor.line, board.line),
    )
    .await;

    // gate has std-5 alone; sensor offers both of its suites and gets the
    // first of its line, std-5; board is on hash-5f.
    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), gate.keys.clone(), None).unwrap();
    let gate_local = start_client(dial, server.addr).await;
    let mut gate_open = open_tunnel(gate_local, b"gate\n").await.expect("gate");
    let dial = Wire4Dial::new(
        server.config(&[Suite::Std5, Suite::Std3]),
        sensor.keys.clone(),
        None,
    )
    .unwrap();
    let sensor_local = start_client(dial, server.addr).await;
    let mut sensor_open = open_tunnel(sensor_local, b"sensor\n")
        .await
        .expect("sensor");
    let dial = Wire4Dial::new(server.config(&[Suite::Hash5f]), board.keys.clone(), None).unwrap();
    let board_local = start_client(dial, server.addr).await;
    let mut board_open = open_tunnel(board_local, b"board\n").await.expect("board");

    // The order: leave std-5 for std-3, asked from now, refused in a few
    // seconds.
    let now = unix_now();
    let refuse_after = now + 4;
    server.order(SuiteOrder {
        scope: suite_order::EVERY_GATEWAY,
        serial: 1,
        issued: now,
        adopt: Suite::Std3,
        adopt_from: now,
        retire: vec![Suite::Std5],
        refuse_after,
    });

    // Before the second moment the three tunnels carry bytes, and gate,
    // which has nothing but the retired suite, still opens one.
    assert!(say(&mut gate_open, b"gate, after the order\n").await);
    assert!(say(&mut sensor_open, b"sensor, after the order\n").await);
    assert!(say(&mut board_open, b"board, after the order\n").await);
    if unix_now() < refuse_after - 1 {
        assert_eq!(
            through(gate_local, b"gate, a second tunnel\n").await,
            Some(echoed(b"gate, a second tunnel\n")),
            "the retired suite is served until the order's second moment"
        );
    }

    // At the second moment the two tunnels that opened under std-5 are
    // closed by the server.
    assert!(closed(&mut gate_open).await, "gate's tunnel is on std-5");
    assert!(
        closed(&mut sensor_open).await,
        "sensor's tunnel is on std-5"
    );
    assert!(
        unix_now() >= refuse_after,
        "closed before the order's second moment"
    );

    // From then on: gate opens no tunnel; sensor does, on the suite adopted,
    // which its line has; board never noticed.
    assert_eq!(through(gate_local, b"gate, once more\n").await, None);
    assert_eq!(
        through(sensor_local, b"sensor, on std-3\n").await,
        Some(echoed(b"sensor, on std-3\n"))
    );
    assert!(say(&mut board_open, b"board, the same tunnel\n").await);
}

/// An order whose second moment has already passed when it is put in force
/// closes at once the tunnels on the suites it retires, and no later order
/// is needed for the suite to open no tunnel.
#[tokio::test]
async fn an_order_already_due_closes_its_tunnels_at_once() {
    let gate = client("gate", KeyAlg::MlDsa87, "tunnel=yes");
    let board = client(
        "board",
        KeyAlg::SlhDsaShake256f,
        "suites=hash-5f tunnel=yes",
    );
    let server = start_server(
        &[KeyAlg::MlDsa87, KeyAlg::SlhDsaShake256f],
        &format!("{}{}", gate.line, board.line),
    )
    .await;
    let dial = Wire4Dial::new(server.config(&[Suite::Std5]), gate.keys.clone(), None).unwrap();
    let gate_local = start_client(dial, server.addr).await;
    let mut gate_open = open_tunnel(gate_local, b"gate\n").await.expect("gate");
    let dial = Wire4Dial::new(server.config(&[Suite::Hash5f]), board.keys.clone(), None).unwrap();
    let board_local = start_client(dial, server.addr).await;
    let mut board_open = open_tunnel(board_local, b"board\n").await.expect("board");

    // An order that retires nothing first: nothing closes.
    let now = unix_now();
    let nothing = SuiteOrder {
        scope: suite_order::EVERY_GATEWAY,
        serial: 1,
        issued: now,
        adopt: Suite::Hash5f,
        adopt_from: now - 10,
        retire: vec![],
        refuse_after: now - 5,
    };
    server.order(nothing.clone());
    assert!(say(&mut gate_open, b"gate, nothing retired\n").await);

    // Then one that retires std-5 with its second moment in the past.
    server.order(SuiteOrder {
        serial: 2,
        retire: vec![Suite::Std5],
        ..nothing
    });
    assert!(
        closed(&mut gate_open).await,
        "std-5 is refused since before"
    );
    assert_eq!(through(gate_local, b"gate, once more\n").await, None);
    assert!(say(&mut board_open, b"board, the same tunnel\n").await);
}
