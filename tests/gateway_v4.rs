//! Wire 4.0 through the gateway's listener, over a real socket, with a key
//! manager emulator behind it.
//!
//! The pieces are tested where they are written (`src/wire4.rs`,
//! `src/handshake4.rs`, `src/session4.rs`). These tests hold what the
//! listener adds: that a gateway whose settings list `"4.0"` answers a 4.0
//! hello and serves key requests in its session, for clients of two suites
//! at once; that it draws a QKD key only for a hello that passed every
//! check; and that a gateway whose settings do not list it refuses the
//! hello at the version.

use anyhow::Result;
use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use httpmock::prelude::*;
use pq_qkd_proxy::handshake4::{ClientConfig, ClientHandshake, ClientRefused, ServerPin};
use pq_qkd_proxy::keystore::{KeyAlg, KeyRecord, KeyStore, Role};
use pq_qkd_proxy::provider;
use pq_qkd_proxy::proxy::{KeyMode, KeyRequest, KeyResponse, ProxyServer};
use pq_qkd_proxy::reload::ClientsFile;
use pq_qkd_proxy::session4::Session4;
use pq_qkd_proxy::suite::{SigAlg, SigIdentity, Suite};
use pq_qkd_proxy::ProxyConfig;
use serde_json::json;
use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::task::JoinHandle;

/// What the key manager hands the gateway for a key request in a session.
const KEY_ID: &str = "0b5e0b5e-1111-2222-3333-444455556666";
const DELIVERED: [u8; 32] = [0xD7; 32];
/// What it hands the gateway for alice's SAE at the handshake.
const ALICE_SAE: &str = "sae-v4-alice";
const QKD_KEY_ID: &str = "9a9a9a9a-aaaa-bbbb-cccc-ddddeeeeffff";
const QKD_BYTES: [u8; 32] = [0x5A; 32];
/// The SAE of erin, the client that runs as the command does.
const ERIN_SAE: &str = "sae-v4-erin";
/// An SAE the key manager has no key for.
const DRY_SAE: &str = "sae-v4-dry";
/// The SAE of the hash profile's client, with a key at the key manager.
const VAULT_SAE: &str = "sae-v4-vault";
const IO_TIMEOUT: Duration = Duration::from_secs(20);

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The three clients of the test gateway.
struct Clients {
    /// ML-DSA-87, standard, bound to [`ALICE_SAE`].
    alice: SigIdentity,
    /// Falcon-512, compact, no SAE.
    carol: SigIdentity,
    /// ML-DSA-87, standard, bound to [`DRY_SAE`].
    dora: SigIdentity,
    /// More lines for the gateway's `authorized_keys`: the clients whose
    /// keys are in a key store of their own.
    more_lines: String,
}

/// A gateway that serves `connections` connections, one after the other.
struct Gateway {
    addr: SocketAddr,
    install_id: [u8; 32],
    pins: Vec<ServerPin>,
    outcomes: JoinHandle<Vec<Result<()>>>,
    alice_sae_route: usize,
    default_sae_route: usize,
    kme: MockServer,
    /// The gateway's clients' file, and what reads it again while the
    /// gateway runs (`src/reload.rs`).
    authorized_keys: PathBuf,
    reload: ClientsFile,
    /// The order of the root in force at the gateway, or none
    /// (`src/suite_order.rs`).
    orders: Arc<pq_qkd_proxy::suite_order::Orders>,
    _dir: TempDir,
}

impl Gateway {
    async fn keys_drawn_for_alice(&self) -> usize {
        httpmock::Mock::new(self.alice_sae_route, &self.kme)
            .hits_async()
            .await
    }

    async fn keys_drawn_by_requests(&self) -> usize {
        httpmock::Mock::new(self.default_sae_route, &self.kme)
            .hits_async()
            .await
    }

    /// What the gateway returned for each connection, with its causes.
    async fn outcomes(self) -> Vec<Result<(), String>> {
        self.outcomes
            .await
            .unwrap()
            .into_iter()
            .map(|r| r.map_err(|e| format!("{e:#}")))
            .collect()
    }

    fn config(&self, offer: &[Suite], sae: &str) -> ClientConfig {
        ClientConfig {
            target: self.install_id,
            offer: offer.to_vec(),
            pins: self.pins.clone(),
            sae_id: sae.to_owned(),
            qkd_capable: !sae.is_empty(),
            requested_key_size: 32,
            accept_pqc_only: true,
            highest_serial_seen: 0,
        }
    }
}

fn unix_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}

fn temp_dir() -> TempDir {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = TempDir(std::env::temp_dir().join(format!(
        "pqtg-gateway-v4-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    )));
    std::fs::create_dir_all(&dir.0).unwrap();
    dir
}

/// Make a key store in `folder` with a key of each role and algorithm
/// given.
fn key_store(folder: &std::path::Path, keys: &[(KeyAlg, Role)]) -> KeyStore {
    let mut store = KeyStore::create(folder).unwrap();
    let now = unix_now();
    for (algorithm, role) in keys {
        let provider = provider::current();
        let (key, public) = provider
            .generate_signing_key(algorithm.sign_algorithm())
            .unwrap();
        store
            .add(&KeyRecord {
                algorithm: *algorithm,
                role: *role,
                created: now - 86_400,
                not_after: now + 365 * 86_400,
                secret: provider.export_signing_key(&key).unwrap(),
                public,
            })
            .unwrap();
    }
    store
}

/// The configuration of a test gateway in `dir`: an identity for today's
/// versions, the clients' file, and the key manager's address.
fn base_config(dir: &TempDir, clients: &Clients, kme: &MockServer) -> ProxyConfig {
    let identity = pq_qkd_proxy::PqKeyExchange::new().unwrap();
    let key_path = dir.0.join("proxy.key");
    identity.save(&key_path).unwrap();
    let b64 = |id: &SigIdentity| B64.encode(id.vk());
    let authorized = dir.0.join("authorized_keys");
    std::fs::write(
        &authorized,
        format!(
            "ml-dsa-87 {} client=alice sae={ALICE_SAE}\n\
             falcon-512 {} client=carol profile=compact\n\
             ml-dsa-87 {} client=dora sae={DRY_SAE}\n{}",
            b64(&clients.alice),
            b64(&clients.carol),
            b64(&clients.dora),
            clients.more_lines
        ),
    )
    .unwrap();
    let mut config = ProxyConfig::default();
    config.qkd.vendor_api = kme.url("");
    config.qkd.key_timeout = 5;
    config.security.authorized_keys = authorized.to_string_lossy().into_owned();
    config.security.proxy_private_key = key_path.to_string_lossy().into_owned();
    config
}

fn clients() -> Clients {
    Clients {
        alice: SigIdentity::generate(SigAlg::MlDsa87).unwrap(),
        carol: SigIdentity::generate(SigAlg::Falcon512).unwrap(),
        dora: SigIdentity::generate(SigAlg::MlDsa87).unwrap(),
        more_lines: String::new(),
    }
}

/// A gateway that accepts `versions`, with a key store that holds a
/// handshake key of ML-DSA-87 and one of Falcon-512.
async fn start_gateway(clients: &Clients, versions: &[&str], connections: usize) -> Gateway {
    start_gateway_limited(clients, versions, connections, None).await
}

/// The same, with `proxy.client_handshakes_per_minute` set.
async fn start_gateway_limited(
    clients: &Clients,
    versions: &[&str],
    connections: usize,
    handshakes_per_minute: Option<u32>,
) -> Gateway {
    start_gateway_with(
        clients,
        versions,
        connections,
        handshakes_per_minute,
        &[KeyAlg::MlDsa87, KeyAlg::Falcon512],
    )
    .await
}

/// The same, with a handshake key of each algorithm of `handshake_keys` in
/// the gateway's key store.
async fn start_gateway_with(
    clients: &Clients,
    versions: &[&str],
    connections: usize,
    handshakes_per_minute: Option<u32>,
    handshake_keys: &[KeyAlg],
) -> Gateway {
    start_gateway_serving(
        clients,
        versions,
        connections,
        handshakes_per_minute,
        handshake_keys,
        false,
    )
    .await
}

/// The same. With `together`, the gateway serves its connections at the
/// same time, as the binary does, so that one session can stay open while
/// others come; without, one after the other. Either way the outcomes are
/// in the order the connections were accepted.
async fn start_gateway_serving(
    clients: &Clients,
    versions: &[&str],
    connections: usize,
    handshakes_per_minute: Option<u32>,
    handshake_keys: &[KeyAlg],
    together: bool,
) -> Gateway {
    start_gateway_guarded(
        clients,
        versions,
        connections,
        handshakes_per_minute,
        handshake_keys,
        together,
        None,
    )
    .await
}

/// The same, with `proxy.hello_replay_cache_entries` set.
async fn start_gateway_guarded(
    clients: &Clients,
    versions: &[&str],
    connections: usize,
    handshakes_per_minute: Option<u32>,
    handshake_keys: &[KeyAlg],
    together: bool,
    replay_cache_entries: Option<usize>,
) -> Gateway {
    let dir = temp_dir();
    let kme = MockServer::start_async().await;
    let default_sae_route = kme
        .mock_async(|when, then| {
            when.method(POST)
                .path("/api/v1/keys/default-slave/enc_keys");
            then.status(200).json_body(json!({
                "keys": [{ "key_ID": KEY_ID, "key": B64.encode(DELIVERED) }]
            }));
        })
        .await
        .id;
    let alice_sae_route = kme
        .mock_async(|when, then| {
            when.method(POST)
                .path(format!("/api/v1/keys/{ALICE_SAE}/enc_keys"));
            then.status(200).json_body(json!({
                "keys": [{ "key_ID": QKD_KEY_ID, "key": B64.encode(QKD_BYTES) }]
            }));
        })
        .await
        .id;
    // erin's SAE, and what a client's own key manager answers when asked
    // for the key the gateway named: here one emulator plays both.
    kme.mock_async(|when, then| {
        when.method(POST)
            .path(format!("/api/v1/keys/{ERIN_SAE}/enc_keys"));
        then.status(200).json_body(json!({
            "keys": [{ "key_ID": QKD_KEY_ID, "key": B64.encode(QKD_BYTES) }]
        }));
    })
    .await;
    kme.mock_async(|when, then| {
        when.method(POST)
            .path("/api/v1/keys/default-master/dec_keys");
        then.status(200).json_body(json!({
            "keys": [{ "key_ID": QKD_KEY_ID, "key": B64.encode(QKD_BYTES) }]
        }));
    })
    .await;
    kme.mock_async(|when, then| {
        when.method(POST)
            .path(format!("/api/v1/keys/{DRY_SAE}/enc_keys"));
        then.status(503)
            .json_body(json!({ "message": "no key available" }));
    })
    .await;

    let store_folder = dir.0.join("keys");
    let roles: Vec<(KeyAlg, Role)> = handshake_keys
        .iter()
        .map(|algorithm| (*algorithm, Role::GatewayHandshake))
        .collect();
    let store = key_store(&store_folder, &roles);
    let install_id = *store.install_id();
    let pins = store
        .with_role(Role::GatewayHandshake)
        .map(|k| ServerPin {
            algorithm: match k.algorithm {
                KeyAlg::MlDsa87 => SigAlg::MlDsa87,
                KeyAlg::MlDsa65 => SigAlg::MlDsa65,
                KeyAlg::Falcon512 => SigAlg::Falcon512,
                KeyAlg::SlhDsaShake256s => SigAlg::SlhDsaShake256s,
                KeyAlg::SlhDsaShake128f => SigAlg::SlhDsaShake128f,
                KeyAlg::SlhDsaShake256f => SigAlg::SlhDsaShake256f,
            },
            fingerprint: k.fingerprint,
        })
        .collect();

    let mut config = base_config(&dir, clients, &kme);
    if let Some(n) = handshakes_per_minute {
        config.proxy.client_handshakes_per_minute = n;
    }
    if let Some(n) = replay_cache_entries {
        config.proxy.hello_replay_cache_entries = n;
    }
    config.proxy.versions = versions.iter().map(|v| v.to_string()).collect();
    config.security.key_store = Some(store_folder.to_string_lossy().into_owned());
    let authorized_keys = PathBuf::from(&config.security.authorized_keys);
    let config = Arc::new(config);
    let orders = pq_qkd_proxy::suite_order::no_orders();
    let proxy = ProxyServer::new(config.clone())
        .await
        .unwrap()
        .obeying(orders.clone());
    let reload = ClientsFile::new(config, Some(proxy.clients()), None);
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let outcomes = tokio::spawn(async move {
        let mut outcomes = Vec::with_capacity(connections);
        let mut served = Vec::new();
        for _ in 0..connections {
            let (stream, peer) = listener.accept().await.expect("accept");
            if together {
                let proxy = proxy.clone();
                served.push(tokio::spawn(async move {
                    proxy.handle_connection(stream, peer).await
                }));
            } else {
                outcomes.push(proxy.handle_connection(stream, peer).await);
            }
        }
        for connection in served {
            outcomes.push(connection.await.expect("a connection's task"));
        }
        outcomes
    });
    Gateway {
        addr,
        install_id,
        pins,
        outcomes,
        alice_sae_route,
        default_sae_route,
        kme,
        authorized_keys,
        reload,
        orders,
        _dir: dir,
    }
}

async fn write_frame(s: &mut TcpStream, bytes: &[u8]) {
    s.write_all(&(bytes.len() as u32).to_be_bytes())
        .await
        .unwrap();
    s.write_all(bytes).await.unwrap();
    s.flush().await.unwrap();
}

/// One length-prefixed frame, or `None` once the gateway has closed the
/// connection.
async fn read_frame(s: &mut TcpStream) -> Option<Vec<u8>> {
    let mut len = [0u8; 4];
    tokio::time::timeout(IO_TIMEOUT, s.read_exact(&mut len))
        .await
        .expect("the gateway neither answered nor closed")
        .ok()?;
    let mut buf = vec![0u8; u32::from_be_bytes(len) as usize];
    tokio::time::timeout(IO_TIMEOUT, s.read_exact(&mut buf))
        .await
        .expect("the gateway stalled mid-frame")
        .ok()?;
    Some(buf)
}

/// A client's handshake over the socket, up to its session. `qkd` is the
/// key the client would fetch from its own key manager.
async fn connect(
    gw: &Gateway,
    config: &ClientConfig,
    identity: &SigIdentity,
) -> (TcpStream, Result<(Session4, KeyMode, Suite), ClientRefused>) {
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    let handshake = ClientHandshake::start(config, identity, unix_now()).unwrap();
    write_frame(&mut s, &handshake.hello_bytes().unwrap()).await;
    let answer = read_frame(&mut s).await.expect("the server's hello");
    let outcome = handshake.finish(&answer).map(|accepted| {
        let mode = accepted.key_mode();
        let suite = accepted.suite();
        if mode == KeyMode::Hybrid {
            assert_eq!(accepted.qkd_key_id(), QKD_KEY_ID);
            assert_eq!(accepted.master_sae_id(), "default-master");
        }
        let qkd = (mode == KeyMode::Hybrid).then_some(&QKD_BYTES[..]);
        (accepted.session(qkd).unwrap(), mode, suite)
    });
    (s, outcome)
}

fn request() -> Vec<u8> {
    bincode::serialize(&KeyRequest {
        key_id: String::new(),
        size: 32,
        purpose: "gateway-v4 e2e".to_string(),
    })
    .unwrap()
}

/// One key request and its response, which must carry the key the key
/// manager handed the gateway.
async fn round_trip(s: &mut TcpStream, session: &mut Session4) {
    write_frame(s, &session.seal(&request()).unwrap()).await;
    let frame = read_frame(s).await.expect("a response");
    let response: KeyResponse = bincode::deserialize(&session.open(&frame).unwrap()).unwrap();
    assert_eq!(response.key_id, KEY_ID);
    assert_eq!(response.key_data, DELIVERED);
}

/// The audit log of this test binary, started once: the log is one per
/// process, so every gateway of these tests writes to it from then on.
fn audit_log() -> &'static std::path::Path {
    static PATH: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    PATH.get_or_init(|| {
        let path = std::env::temp_dir().join(format!("pqtg-gw4-audit-{}.log", std::process::id()));
        let _ = std::fs::remove_file(&path);
        pq_qkd_proxy::audit::init_with(&path.to_string_lossy(), None, 1000).unwrap();
        path
    })
}

#[tokio::test]
async fn one_gateway_serves_two_clients_on_two_suites() {
    let log = audit_log();
    let clients = clients();
    let gw = start_gateway(&clients, &["3.2", "4.0"], 2).await;

    // alice: ML-KEM-1024 with ML-DSA-87, and a QKD key mixed in.
    let (mut s, outcome) =
        connect(&gw, &gw.config(&[Suite::Std5], ALICE_SAE), &clients.alice).await;
    let (mut session, mode, suite) = outcome.unwrap();
    assert_eq!((suite, mode), (Suite::Std5, KeyMode::Hybrid));
    for _ in 0..3 {
        round_trip(&mut s, &mut session).await;
    }
    drop(s);

    // carol: ML-KEM-768 with Falcon-512, no QKD key.
    let (mut s, outcome) = connect(&gw, &gw.config(&[Suite::Compact], ""), &clients.carol).await;
    let (mut session, mode, suite) = outcome.unwrap();
    assert_eq!((suite, mode), (Suite::Compact, KeyMode::PqcOnly));
    round_trip(&mut s, &mut session).await;
    drop(s);

    assert_eq!(gw.keys_drawn_for_alice().await, 1);
    assert_eq!(gw.keys_drawn_by_requests().await, 4);
    let install_id = hex(&gw.install_id);
    for outcome in gw.outcomes().await {
        outcome.unwrap();
    }

    // What the gateway wrote down, and what the console makes of it. Other
    // tests of this file write to the same log, so the counts are floors.
    let text = std::fs::read_to_string(log).unwrap();
    let entries: Vec<serde_json::Value> = text
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let has = |kind: &str, check: &dyn Fn(&serde_json::Value) -> bool| {
        entries
            .iter()
            .any(|e| e["event_type"] == kind && check(&e["details"]))
    };
    assert!(has("wire4_ready", &|d| d["install_id"]
        == install_id.as_str()
        && d["handshake_keys"].as_array().unwrap().len() == 2));
    assert!(has("session", &|d| d["client"] == "alice"
        && d["suite"] == "std-5"
        && d["key_mode"] == "Hybrid"
        && d["wire"] == "4.0"));
    assert!(has("session", &|d| d["client"] == "carol"
        && d["suite"] == "compact"
        && d["key_mode"] == "PqcOnly"));
    // No key and no secret in the log: the delivered bytes and the QKD
    // bytes of the emulator appear nowhere in it.
    assert!(!text.contains(&B64.encode(DELIVERED)));
    assert!(!text.contains(&B64.encode(QKD_BYTES)));
    let state = pq_qkd_proxy::console::summarize(text.lines());
    let row = |name: &str| {
        state["clients"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["name"] == name)
            .unwrap_or_else(|| panic!("no client {name}"))
            .clone()
    };
    let alice = row("alice");
    assert_eq!(alice["registered"], true);
    assert_eq!(alice["may_ask_key_manager"], true);
    assert!(alice["sessions"].as_u64().unwrap() >= 1);
    assert!(alice["keys_delivered"].as_u64().unwrap() >= 3);
    let carol = row("carol");
    assert_eq!(carol["profile"], "compact");
    assert!(carol["keys_delivered"].as_u64().unwrap() >= 1);
    assert!(state["totals"]["sessions_hybrid"].as_u64().unwrap() >= 1);
}

/// The lighter suite of the standard profile, over a socket. A client whose
/// line says `suites=std-3` is served with ML-KEM-768 and ML-DSA-65 by a
/// gateway that holds a handshake key of that size. A client with a key of
/// the same size whose lines name no suites is refused, and so is the first
/// client when the gateway holds no key of that size.
#[tokio::test]
async fn a_client_whose_line_lists_the_lighter_suite_is_served_with_it() {
    let log = audit_log();
    let mut clients = clients();
    let sensor = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
    let dave = SigIdentity::generate(SigAlg::MlDsa65).unwrap();
    clients.more_lines = format!(
        "ml-dsa-65 {} client=sensor suites=std-3\nml-dsa-65 {} client=dave\n",
        B64.encode(sensor.vk()),
        B64.encode(dave.vk())
    );
    let gw = start_gateway_with(
        &clients,
        &["4.0"],
        2,
        None,
        &[KeyAlg::MlDsa87, KeyAlg::MlDsa65, KeyAlg::Falcon512],
    )
    .await;

    let (mut s, outcome) = connect(&gw, &gw.config(&[Suite::Std3], ""), &sensor).await;
    let (mut session, mode, suite) = outcome.unwrap();
    assert_eq!((suite, mode), (Suite::Std3, KeyMode::PqcOnly));
    round_trip(&mut s, &mut session).await;
    drop(s);

    // dave: no answer at all.
    let hello = ClientHandshake::start(&gw.config(&[Suite::Std3], ""), &dave, unix_now()).unwrap();
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    write_frame(&mut s, &hello.hello_bytes().unwrap()).await;
    assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    drop(s);

    let outcomes = gw.outcomes().await;
    outcomes[0].as_ref().unwrap();
    let said = outcomes[1].as_ref().unwrap_err().to_string();
    assert!(
        said.contains("the client's policy does not sign with ML-DSA-65"),
        "{said}"
    );

    // The session is in the audit log under its suite, and the start of
    // the gateway recorded the client's list.
    let text = std::fs::read_to_string(log).unwrap();
    let entries: Vec<serde_json::Value> = text
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert!(entries.iter().any(|e| e["event_type"] == "session"
        && e["details"]["client"] == "sensor"
        && e["details"]["suite"] == "std-3"
        && e["details"]["wire"] == "4.0"));
    assert!(entries.iter().any(|e| e["event_type"] == "policy_loaded"
        && e["details"]["next"]["clients"]
            .as_array()
            .is_some_and(|clients| clients
                .iter()
                .any(|c| c["name"] == "sensor" && c["suites"] == json!(["std-3"])))));

    // A gateway with no handshake key of that size cannot serve the suite:
    // the client's offer finds nothing in common.
    let gw = start_gateway(&clients, &["4.0"], 1).await;
    let hello =
        ClientHandshake::start(&gw.config(&[Suite::Std3], ""), &sensor, unix_now()).unwrap();
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    write_frame(&mut s, &hello.hello_bytes().unwrap()).await;
    assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    drop(s);
    let outcomes = gw.outcomes().await;
    let said = outcomes[0].as_ref().unwrap_err().to_string();
    assert!(said.contains("no suite in common"), "{said}");
}

/// The hash profile, end to end over a socket: a client with an
/// SLH-DSA-SHAKE-256s key is served under `hash-5` with a QKD key mixed in,
/// one with an SLH-DSA-SHAKE-128f key under `hash-1` and one with an
/// SLH-DSA-SHAKE-256f key under `hash-5f` because their lines list those,
/// and a client of the standard profile is served by the same gateway as
/// before. Each hello of the hash profile is over the 16 KiB the earlier
/// wire versions hold a hello to.
#[tokio::test]
async fn a_client_of_the_hash_profile_is_served_under_slh_dsa() {
    let mut clients = clients();
    let vault = SigIdentity::generate(SigAlg::SlhDsaShake256s).unwrap();
    let meter = SigIdentity::generate(SigAlg::SlhDsaShake128f).unwrap();
    let plain = SigIdentity::generate(SigAlg::SlhDsaShake128f).unwrap();
    let board = SigIdentity::generate(SigAlg::SlhDsaShake256f).unwrap();
    clients.more_lines = format!(
        "slh-dsa-shake-256s {} client=vault sae={VAULT_SAE}\n\
         slh-dsa-shake-128f {} client=meter suites=hash-1\n\
         slh-dsa-shake-128f {} client=plain\n\
         slh-dsa-shake-256f {} client=board suites=hash-5f\n",
        B64.encode(vault.vk()),
        B64.encode(meter.vk()),
        B64.encode(plain.vk()),
        B64.encode(board.vk())
    );
    let gw = start_gateway_with(
        &clients,
        &["4.0"],
        5,
        None,
        &[
            KeyAlg::MlDsa87,
            KeyAlg::SlhDsaShake256s,
            KeyAlg::SlhDsaShake128f,
            KeyAlg::SlhDsaShake256f,
        ],
    )
    .await;
    gw.kme
        .mock_async(|when, then| {
            when.method(POST)
                .path(format!("/api/v1/keys/{VAULT_SAE}/enc_keys"));
            then.status(200).json_body(json!({
                "keys": [{ "key_ID": QKD_KEY_ID, "key": B64.encode(QKD_BYTES) }]
            }));
        })
        .await;

    let config = gw.config(&[Suite::Hash5], VAULT_SAE);
    let hello = ClientHandshake::start(&config, &vault, unix_now()).unwrap();
    assert!(hello.hello_bytes().unwrap().len() > 16 * 1024);
    let (mut s, outcome) = connect(&gw, &config, &vault).await;
    let (mut session, mode, suite) = outcome.unwrap();
    assert_eq!((suite, mode), (Suite::Hash5, KeyMode::Hybrid));
    round_trip(&mut s, &mut session).await;
    drop(s);

    let (mut s, outcome) = connect(&gw, &gw.config(&[Suite::Hash1], ""), &meter).await;
    let (mut session, mode, suite) = outcome.unwrap();
    assert_eq!((suite, mode), (Suite::Hash1, KeyMode::PqcOnly));
    round_trip(&mut s, &mut session).await;
    drop(s);

    // plain: its line lists no suite, so it has hash-5 alone, and its
    // SLH-DSA-SHAKE-128f key signs for none of its suites. No answer.
    let hello =
        ClientHandshake::start(&gw.config(&[Suite::Hash1], ""), &plain, unix_now()).unwrap();
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    write_frame(&mut s, &hello.hello_bytes().unwrap()).await;
    assert!(read_frame(&mut s).await.is_none());
    drop(s);

    // board: category 5 with the fast signature, because its line lists
    // hash-5f. Its hello is the largest a suite of this build makes.
    let config = gw.config(&[Suite::Hash5f], "");
    let hello = ClientHandshake::start(&config, &board, unix_now()).unwrap();
    assert_eq!(hello.hello_bytes().unwrap().len(), 51_604 - 12);
    let (mut s, outcome) = connect(&gw, &config, &board).await;
    let (mut session, mode, suite) = outcome.unwrap();
    assert_eq!((suite, mode), (Suite::Hash5f, KeyMode::PqcOnly));
    round_trip(&mut s, &mut session).await;
    drop(s);

    // The standard profile on the same gateway, as before.
    let (mut s, outcome) = connect(&gw, &gw.config(&[Suite::Std5], ""), &clients.alice).await;
    let (mut session, mode, suite) = outcome.unwrap();
    assert_eq!((suite, mode), (Suite::Std5, KeyMode::PqcOnly));
    round_trip(&mut s, &mut session).await;
    drop(s);

    let outcomes = gw.outcomes.await.unwrap();
    let refused: Vec<bool> = outcomes.iter().map(|o| o.is_err()).collect();
    assert_eq!(refused, [false, false, true, false, false], "{outcomes:?}");
}

/// The larger hello is for wire 4.0 alone. A gateway that lists 4.0 reads a
/// frame of up to 64 KiB, and then holds a hello of an earlier version to
/// the 16 KiB it always had; a gateway that does not list 4.0 reads no
/// frame over 16 KiB at all.
#[tokio::test]
async fn a_hello_of_an_earlier_version_stays_under_16_kib() {
    // What bincode writes for a hello that starts with the version "3.2",
    // then filler up to 17 KiB: over the old limit, under the new one.
    let mut frame = vec![3u8, 0, 0, 0, 0, 0, 0, 0, b'3', b'.', b'2'];
    frame.resize(17 * 1024, 0);

    for versions in [&["3.2", "4.0"][..], &["3.2"][..]] {
        let clients = clients();
        let gw = start_gateway(&clients, versions, 1).await;
        let mut s = TcpStream::connect(gw.addr).await.unwrap();
        write_frame(&mut s, &frame).await;
        assert!(read_frame(&mut s).await.is_none(), "{versions:?}");
        drop(s);
        let outcomes = gw.outcomes.await.unwrap();
        let why = format!("{:#}", outcomes[0].as_ref().unwrap_err());
        assert!(
            why.contains("Frame too large: 17408 > 16384"),
            "{versions:?}: {why}"
        );
    }
}

#[tokio::test]
async fn a_gateway_that_does_not_list_4_0_refuses_it_at_the_version() {
    let clients = clients();
    // The default setting, with a key store that could sign: still off.
    let gw = start_gateway(&clients, &["3.2"], 1).await;
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    let handshake = ClientHandshake::start(
        &gw.config(&[Suite::Std5], ALICE_SAE),
        &clients.alice,
        unix_now(),
    )
    .unwrap();
    write_frame(&mut s, &handshake.hello_bytes().unwrap()).await;
    assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    assert_eq!(gw.keys_drawn_for_alice().await, 0);
    let outcomes = gw.outcomes().await;
    let error = outcomes[0].as_ref().unwrap_err();
    assert!(error.contains("wire 4.0 is switched off"), "{error}");
}

#[tokio::test]
async fn no_key_is_drawn_for_a_hello_that_is_refused() {
    let clients = clients();
    let gw = start_gateway(&clients, &["4.0"], 5).await;
    let good = gw.config(&[Suite::Std5], ALICE_SAE);
    let addr = gw.addr;
    let send = |bytes: Vec<u8>| async move {
        let mut s = TcpStream::connect(addr).await.unwrap();
        write_frame(&mut s, &bytes).await;
        assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    };

    // A hello for another gateway.
    let mut config = good.clone();
    config.target = [0x33; 32];
    let hello = ClientHandshake::start(&config, &clients.alice, unix_now()).unwrap();
    send(hello.hello_bytes().unwrap()).await;

    // A client nobody registered.
    let stranger = SigIdentity::generate(SigAlg::MlDsa87).unwrap();
    let hello = ClientHandshake::start(&good, &stranger, unix_now()).unwrap();
    send(hello.hello_bytes().unwrap()).await;

    // alice's hello with one byte of its signature changed.
    let hello = ClientHandshake::start(&good, &clients.alice, unix_now()).unwrap();
    let mut bytes = hello.hello_bytes().unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    send(bytes).await;

    // A hello dated an hour ago.
    let hello = ClientHandshake::start(&good, &clients.alice, unix_now() - 3600).unwrap();
    send(hello.hello_bytes().unwrap()).await;

    assert_eq!(gw.keys_drawn_for_alice().await, 0);

    // A good hello, then the same bytes again from someone who recorded it.
    let hello = ClientHandshake::start(&good, &clients.alice, unix_now()).unwrap();
    let bytes = hello.hello_bytes().unwrap();
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    write_frame(&mut s, &bytes).await;
    let answer = read_frame(&mut s).await.expect("the server's hello");
    hello.finish(&answer).unwrap();
    drop(s);
    assert_eq!(gw.keys_drawn_for_alice().await, 1);

    // The gateway serves five connections; the replay is a sixth, so it
    // goes to a second gateway below. Here: what each refusal said.
    let outcomes = gw.outcomes().await;
    let said = |i: usize| outcomes[i].as_ref().unwrap_err().clone();
    assert!(said(0).contains("another gateway"), "{}", said(0));
    assert!(said(1).contains("not registered"), "{}", said(1));
    assert!(said(2).contains("signature does not verify"), "{}", said(2));
    assert!(said(3).contains("from the server's clock"), "{}", said(3));
    outcomes[4].as_ref().unwrap();
}

#[tokio::test]
async fn a_recorded_hello_draws_no_second_key() {
    let clients = clients();
    let gw = start_gateway(&clients, &["4.0"], 2).await;
    let hello = ClientHandshake::start(
        &gw.config(&[Suite::Std5], ALICE_SAE),
        &clients.alice,
        unix_now(),
    )
    .unwrap();
    let bytes = hello.hello_bytes().unwrap();
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    write_frame(&mut s, &bytes).await;
    let answer = read_frame(&mut s).await.expect("the server's hello");
    hello.finish(&answer).unwrap();
    drop(s);

    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    write_frame(&mut s, &bytes).await;
    assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    assert_eq!(gw.keys_drawn_for_alice().await, 1);
    let outcomes = gw.outcomes().await;
    outcomes[0].as_ref().unwrap();
    let error = outcomes[1].as_ref().unwrap_err();
    assert!(error.contains("already admitted"), "{error}");
}

#[tokio::test]
async fn a_client_whose_sae_has_no_key_gets_a_session_without_and_may_refuse_it() {
    let clients = clients();
    let gw = start_gateway(&clients, &["4.0"], 2).await;

    // dora accepts a session without a QKD key: she is told, under the
    // gateway's signature, and gets one.
    let config = gw.config(&[Suite::Std5], DRY_SAE);
    let (mut s, outcome) = connect(&gw, &config, &clients.dora).await;
    let (mut session, mode, _) = outcome.unwrap();
    assert_eq!(mode, KeyMode::PqcOnly);
    round_trip(&mut s, &mut session).await;
    drop(s);

    // dora set to require one refuses the same answer.
    let mut config = gw.config(&[Suite::Std5], DRY_SAE);
    config.accept_pqc_only = false;
    let (_s, outcome) = connect(&gw, &config, &clients.dora).await;
    assert_eq!(outcome.unwrap_err(), ClientRefused::PqcOnlyRefused);
}

#[tokio::test]
async fn a_request_replayed_or_changed_ends_the_session() {
    let clients = clients();
    let gw = start_gateway(&clients, &["4.0"], 2).await;
    let config = gw.config(&[Suite::Std5], ALICE_SAE);

    // The first request sent twice.
    let (mut s, outcome) = connect(&gw, &config, &clients.alice).await;
    let (mut session, _, _) = outcome.unwrap();
    let frame = session.seal(&request()).unwrap();
    write_frame(&mut s, &frame).await;
    read_frame(&mut s).await.expect("a response");
    write_frame(&mut s, &frame).await;
    assert!(read_frame(&mut s).await.is_none(), "a replay was answered");
    drop(s);

    // A request with one byte changed.
    let (mut s, outcome) = connect(&gw, &config, &clients.alice).await;
    let (mut session, _, _) = outcome.unwrap();
    let mut frame = session.seal(&request()).unwrap();
    frame[20] ^= 1;
    write_frame(&mut s, &frame).await;
    assert!(
        read_frame(&mut s).await.is_none(),
        "a changed frame was answered"
    );
    drop(s);

    assert_eq!(gw.keys_drawn_by_requests().await, 1);
    for outcome in gw.outcomes().await {
        assert!(outcome.is_err());
    }
}

#[tokio::test]
async fn a_gateway_that_lists_4_0_and_cannot_sign_it_does_not_start() {
    let clients = clients();
    let kme = MockServer::start_async().await;
    let start = |config: ProxyConfig| async {
        match ProxyServer::new(Arc::new(config)).await {
            Ok(_) => panic!("the gateway started"),
            Err(e) => format!("{e:#}"),
        }
    };

    // No key store named.
    let dir = temp_dir();
    let mut config = base_config(&dir, &clients, &kme);
    config.proxy.versions = vec!["4.0".to_string()];
    let said = start(config).await;
    assert!(said.contains("names no key store"), "{said}");

    // A key store that does not exist.
    let dir = temp_dir();
    let mut config = base_config(&dir, &clients, &kme);
    config.proxy.versions = vec!["4.0".to_string()];
    config.security.key_store = Some(dir.0.join("absent").to_string_lossy().into_owned());
    let said = start(config).await;
    assert!(said.contains("opening the key store"), "{said}");

    // A key store with a relay key and no gateway key.
    let dir = temp_dir();
    let folder = dir.0.join("keys");
    key_store(&folder, &[(KeyAlg::MlDsa87, Role::RelayHandshake)]);
    let mut config = base_config(&dir, &clients, &kme);
    config.proxy.versions = vec!["4.0".to_string()];
    config.security.key_store = Some(folder.to_string_lossy().into_owned());
    let said = start(config).await;
    assert!(said.contains("no gateway-handshake key"), "{said}");

    // The same store serves a gateway that does not list 4.0.
    let mut config = base_config(&dir, &clients, &kme);
    config.security.key_store = Some(folder.to_string_lossy().into_owned());
    ProxyServer::new(Arc::new(config)).await.unwrap();
}

#[tokio::test]
async fn a_client_over_its_allowance_of_handshakes_is_refused_and_draws_no_key() {
    let clients = clients();
    let gw = start_gateway_limited(&clients, &["4.0"], 3, Some(1)).await;
    let config = gw.config(&[Suite::Std5], ALICE_SAE);

    let (s, outcome) = connect(&gw, &config, &clients.alice).await;
    outcome.unwrap();
    drop(s);
    // alice's second handshake in the minute: signed, fresh, and refused.
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    let hello = ClientHandshake::start(&config, &clients.alice, unix_now()).unwrap();
    write_frame(&mut s, &hello.hello_bytes().unwrap()).await;
    assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    assert_eq!(gw.keys_drawn_for_alice().await, 1);
    // The allowance is each client's own: carol still gets in.
    let (s, outcome) = connect(&gw, &gw.config(&[Suite::Compact], ""), &clients.carol).await;
    outcome.unwrap();
    drop(s);

    let outcomes = gw.outcomes().await;
    let error = outcomes[1].as_ref().unwrap_err();
    assert!(error.contains("over its limit of 1 handshakes"), "{error}");
    assert!(error.contains("client:alice"), "{error}");
}

/// A client over its allowance is refused, and that is all: its hellos must
/// not also fill the hello replay guard, which all clients share and which
/// refuses everyone once it is full. The guard here holds 4 hellos.
#[tokio::test]
async fn a_client_over_its_allowance_of_handshakes_does_not_fill_the_replay_guard() {
    let clients = clients();
    let gw = start_gateway_guarded(
        &clients,
        &["4.0"],
        7,
        Some(1),
        &[KeyAlg::MlDsa87, KeyAlg::Falcon512],
        false,
        Some(4),
    )
    .await;
    let config = gw.config(&[Suite::Std5], ALICE_SAE);

    // alice's first handshake is served, her next five in the minute are
    // signed, fresh, and over her allowance of one.
    let (s, outcome) = connect(&gw, &config, &clients.alice).await;
    outcome.unwrap();
    drop(s);
    for _ in 0..5 {
        let mut s = TcpStream::connect(gw.addr).await.unwrap();
        let hello = ClientHandshake::start(&config, &clients.alice, unix_now()).unwrap();
        write_frame(&mut s, &hello.hello_bytes().unwrap()).await;
        assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    }
    // carol has made no handshake, and gets in.
    let (s, outcome) = connect(&gw, &gw.config(&[Suite::Compact], ""), &clients.carol).await;
    let carol = outcome.map(|_| ());
    drop(s);

    let outcomes = gw.outcomes().await;
    for (i, outcome) in outcomes.iter().enumerate().take(6).skip(1) {
        let error = outcome.as_ref().unwrap_err();
        assert!(
            error.contains("over its limit of 1 handshakes"),
            "connection {i}: {error}"
        );
    }
    assert!(
        carol.is_ok(),
        "a client that had made no handshake was refused: {:?}",
        outcomes[6]
    );
}

/// A client's own key store with one `gateway-client` key, and the line
/// the gateway's operator adds for it.
fn client_store(dir: &TempDir, name: &str, algorithm: KeyAlg, options: &str) -> (PathBuf, String) {
    let folder = dir.0.join(format!("client-{name}"));
    let store = key_store(&folder, &[(algorithm, Role::GatewayClient)]);
    let key = &store.keys()[0];
    let line = format!(
        "{} {} client={name} {options}\n",
        algorithm.name(),
        B64.encode(&key.public)
    );
    (folder, line)
}

fn pin_lines(gw: &Gateway) -> String {
    gw.pins
        .iter()
        .map(|pin| {
            let algorithm = if pin.algorithm == SigAlg::MlDsa87 {
                KeyAlg::MlDsa87
            } else {
                KeyAlg::Falcon512
            };
            format!(
                "\"{}\"",
                pq_qkd_proxy::keystore::format_fingerprint(algorithm, &pin.fingerprint)
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[tokio::test]
async fn the_client_command_fetches_keys_on_two_suites() {
    use pq_qkd_proxy::client4::{fetch, ClientSettings};

    let own = temp_dir();
    let (erin_keys, erin_line) =
        client_store(&own, "erin", KeyAlg::MlDsa87, &format!("sae={ERIN_SAE}"));
    let (frank_keys, frank_line) =
        client_store(&own, "frank", KeyAlg::Falcon512, "profile=compact");
    let mut clients = clients();
    clients.more_lines = format!("{erin_line}{frank_line}");
    let gw = start_gateway(&clients, &["3.2", "4.0"], 3).await;
    let serial_file = own.0.join("serial");

    // erin: the default suite, a QKD key fetched from her key manager, and
    // a session that must have one.
    let erin = ClientSettings::parse(&format!(
        "gateway = \"{}\"\ntarget = \"{}\"\npins = [{}]\nkey_store = \"{}\"\n\
         sae_id = \"{ERIN_SAE}\"\naccept_pqc_only = false\nserial_file = \"{}\"\n\
         [key_manager]\nurl = \"{}\"\n",
        gw.addr,
        hex(&gw.install_id),
        pin_lines(&gw),
        erin_keys.display(),
        serial_file.display(),
        gw.kme.url("")
    ))
    .unwrap();
    let report = fetch(&erin, 3, unix_now()).await.unwrap();
    assert_eq!(report.suite, Suite::Std5);
    assert_eq!(report.key_mode, KeyMode::Hybrid);
    assert_eq!(report.keys.len(), 3);
    let expected = provider::current().sha3_256(&[&DELIVERED]);
    for key in &report.keys {
        assert_eq!((key.key_id.as_str(), key.len), (KEY_ID, 32));
        assert_eq!(key.sha3_start, expected[..8]);
    }
    let said = report.render();
    assert!(
        said.contains("std-5 (ML-KEM-1024 with ML-DSA-87)"),
        "{said}"
    );
    assert!(said.contains("Keys delivered: 3"), "{said}");
    // No key in what is printed.
    assert!(!said.contains(&hex(&DELIVERED)), "{said}");
    assert!(!said.contains(&hex(&QKD_BYTES)), "{said}");

    // frank: the compact suite, no QKD key, on the same gateway.
    let frank = ClientSettings::parse(&format!(
        "gateway = \"{}\"\ntarget = \"{}\"\npins = [{}]\nkey_store = \"{}\"\n\
         suites = [\"compact\"]\n",
        gw.addr,
        hex(&gw.install_id),
        pin_lines(&gw),
        frank_keys.display()
    ))
    .unwrap();
    let report = fetch(&frank, 1, unix_now()).await.unwrap();
    assert_eq!(report.suite, Suite::Compact);
    assert_eq!(report.key_mode, KeyMode::PqcOnly);
    assert_eq!(report.keys.len(), 1);

    // frank naming another gateway: refused there, and the client says the
    // gateway closed the connection.
    let mut elsewhere = frank.clone();
    elsewhere.target = "33".repeat(32);
    let said = format!("{:#}", fetch(&elsewhere, 1, unix_now()).await.unwrap_err());
    assert!(said.contains("closed the connection"), "{said}");

    // A client that has seen a higher policy serial refuses this gateway.
    std::fs::write(&serial_file, "5\n").unwrap();
    let gw2 = start_gateway(&clients, &["4.0"], 1).await;
    let mut erin2 = erin.clone();
    erin2.gateway = gw2.addr.to_string();
    erin2.target = hex(&gw2.install_id);
    erin2.pins = gw2
        .pins
        .iter()
        .filter(|p| p.algorithm == SigAlg::MlDsa87)
        .map(|p| pq_qkd_proxy::keystore::format_fingerprint(KeyAlg::MlDsa87, &p.fingerprint))
        .collect();
    let said = format!("{:#}", fetch(&erin2, 1, unix_now()).await.unwrap_err());
    assert!(said.contains("ALARM"), "{said}");
    assert_eq!(std::fs::read_to_string(&serial_file).unwrap(), "5\n");

    let outcomes = gw.outcomes().await;
    outcomes[0].as_ref().unwrap();
    outcomes[1].as_ref().unwrap();
    assert!(outcomes[2]
        .as_ref()
        .unwrap_err()
        .contains("another gateway"));
}

/// A reload of the clients' file while the gateway runs (`src/reload.rs`),
/// for key delivery:
///
/// - a client added to the file is served from the reload on, under the
///   suite of its line, and the session that was open before is still
///   served after;
/// - a file with a line that does not read, and a file that is not there,
///   are refused whole: who was let in is still let in, and the audit log
///   holds an alarm;
/// - a client taken out of the file opens no session any more. The one it
///   had open is not judged again (the module says so under "Not here").
#[tokio::test]
async fn a_reload_of_the_clients_file_is_put_in_force_without_a_restart() {
    let log = audit_log();
    let clients = clients();
    let gw = start_gateway_serving(
        &clients,
        &["4.0"],
        5,
        None,
        &[KeyAlg::MlDsa87, KeyAlg::Falcon512, KeyAlg::SlhDsaShake256f],
        true,
    )
    .await;
    let original = std::fs::read_to_string(&gw.authorized_keys).unwrap();
    let newcomer = SigIdentity::generate(SigAlg::SlhDsaShake256f).unwrap();
    let newcomer_line = format!(
        "slh-dsa-shake-256f {} client=newcomer suites=hash-5f\n",
        B64.encode(newcomer.vk())
    );
    let hash = gw.config(&[Suite::Hash5f], "");

    // Connection 1: alice, whose session stays open through what follows.
    let (mut alice_s, outcome) = connect(&gw, &gw.config(&[Suite::Std5], ""), &clients.alice).await;
    let (mut alice_session, _, suite) = outcome.unwrap();
    assert_eq!(suite, Suite::Std5);
    round_trip(&mut alice_s, &mut alice_session).await;

    // Connection 2: the newcomer is not in the file. No answer.
    let hello = ClientHandshake::start(&hash, &newcomer, unix_now()).unwrap();
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    write_frame(&mut s, &hello.hello_bytes().unwrap()).await;
    assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    drop(s);

    // Its line is added, and the file is read again.
    std::fs::write(&gw.authorized_keys, format!("{newcomer_line}{original}")).unwrap();
    let done = gw.reload.reload().unwrap();
    assert_eq!(done.added, ["newcomer"]);
    assert!(
        done.removed.is_empty() && done.changed.is_empty(),
        "{done:?}"
    );
    assert_eq!((done.today_added, done.today_removed), (0, 0));

    // Connection 3: the newcomer is served, under SLH-DSA.
    let (mut s, outcome) = connect(&gw, &hash, &newcomer).await;
    let (mut session, mode, suite) = outcome.unwrap();
    assert_eq!((suite, mode), (Suite::Hash5f, KeyMode::PqcOnly));
    round_trip(&mut s, &mut session).await;
    drop(s);
    // And alice's session, open since before the reload, is still served.
    round_trip(&mut alice_s, &mut alice_session).await;

    // The same file read again changes nothing, and says so.
    let done = gw.reload.reload().unwrap();
    assert!(!done.changed_anything(), "{done:?}");

    // A line that does not read: the reload is refused whole.
    let good = std::fs::read_to_string(&gw.authorized_keys).unwrap();
    std::fs::write(
        &gw.authorized_keys,
        format!("ml-dsa-87 not-a-key client=mistyped\n{original}"),
    )
    .unwrap();
    let refused = format!("{:#}", gw.reload.reload().unwrap_err());
    assert!(refused.contains("line 1:"), "{refused}");
    assert!(refused.contains("the clients in force stay"), "{refused}");
    // A file that is not there: refused too.
    std::fs::remove_file(&gw.authorized_keys).unwrap();
    let refused = format!("{:#}", gw.reload.reload().unwrap_err());
    assert!(refused.contains("is not there"), "{refused}");
    // Connection 4: the newcomer, which neither of those files had, is
    // still let in: what was in force stayed in force.
    let (mut s, outcome) = connect(&gw, &hash, &newcomer).await;
    let (mut session, _, _) = outcome.unwrap();
    round_trip(&mut s, &mut session).await;
    drop(s);

    // alice is taken out.
    let without_alice: String = good
        .lines()
        .filter(|line| !line.contains("client=alice"))
        .map(|line| format!("{line}\n"))
        .collect();
    std::fs::write(&gw.authorized_keys, without_alice).unwrap();
    let done = gw.reload.reload().unwrap();
    assert_eq!(done.removed, ["alice"]);
    assert!(done.added.is_empty() && done.changed.is_empty(), "{done:?}");
    // Connection 5: she opens no session any more.
    let hello =
        ClientHandshake::start(&gw.config(&[Suite::Std5], ""), &clients.alice, unix_now()).unwrap();
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    write_frame(&mut s, &hello.hello_bytes().unwrap()).await;
    assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    drop(s);
    // The session she had open is not judged again.
    round_trip(&mut alice_s, &mut alice_session).await;
    drop(alice_s);

    let outcomes = gw.outcomes().await;
    for served in [0, 2, 3] {
        outcomes[served].as_ref().unwrap();
    }
    for refused in [1, 4] {
        let said = outcomes[refused].as_ref().unwrap_err();
        assert!(
            said.contains("the client's key is not registered"),
            "{said}"
        );
    }

    // The audit log: a `policy_loaded` line for each reload put in force,
    // naming who came in and who went out, and an alarm for each refused.
    let text = std::fs::read_to_string(log).unwrap();
    let entries: Vec<serde_json::Value> = text
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let reloads: Vec<&serde_json::Value> = entries
        .iter()
        .filter(|e| e["event_type"] == "policy_loaded" && e["details"]["reload"].is_object())
        .map(|e| &e["details"])
        .collect();
    assert!(reloads
        .iter()
        .any(|d| d["reload"]["added"] == json!(["newcomer"])
            && d["next"]["clients"].as_array().is_some_and(|c| c
                .iter()
                .any(|c| c["name"] == "newcomer" && c["suites"] == json!(["hash-5f"])))));
    assert!(reloads
        .iter()
        .any(|d| d["reload"]["removed"] == json!(["alice"])
            && d["next"]["clients"]
                .as_array()
                .is_some_and(|c| c.iter().all(|c| c["name"] != "alice"))));
    let alarms = entries
        .iter()
        .filter(|e| {
            e["event_type"] == "alarm" && e["details"]["kind"] == "clients_file_reload_refused"
        })
        .count();
    assert_eq!(alarms, 2, "one alarm for each refused reload");
}

/// Key delivery obeys an order of the root (`src/suite_order.rs`) as the
/// tunnel does: once the order's second moment has come, a hello that can
/// have nothing but a retired suite gets no answer, and the refusal names
/// the suite and the order; a client on another suite is served as before;
/// and a later order of the root that no longer retires the suite lets it
/// in again.
#[tokio::test]
async fn an_order_of_the_root_refuses_a_retired_suite_at_key_delivery() {
    use pq_qkd_proxy::suite_order::{SuiteOrder, EVERY_GATEWAY};
    let clients = clients();
    let gw = start_gateway(&clients, &["4.0"], 4).await;
    let std5 = gw.config(&[Suite::Std5], "");

    let (s, outcome) = connect(&gw, &std5, &clients.alice).await;
    assert_eq!(outcome.unwrap().2, Suite::Std5);
    drop(s);

    let now = unix_now();
    let leave_std5 = SuiteOrder {
        scope: EVERY_GATEWAY,
        serial: 3,
        issued: now,
        adopt: Suite::Hash5f,
        adopt_from: now - 10,
        retire: vec![Suite::Std5],
        refuse_after: now - 5,
    };
    gw.orders.replace(Some(leave_std5.clone()));
    let hello = ClientHandshake::start(&std5, &clients.alice, unix_now()).unwrap();
    let mut s = TcpStream::connect(gw.addr).await.unwrap();
    write_frame(&mut s, &hello.hello_bytes().unwrap()).await;
    assert!(read_frame(&mut s).await.is_none(), "the gateway answered");
    drop(s);

    // carol is on the compact suite, which the order does not retire.
    let (s, outcome) = connect(&gw, &gw.config(&[Suite::Compact], ""), &clients.carol).await;
    assert_eq!(outcome.unwrap().2, Suite::Compact);
    drop(s);

    // The root's next order retires nothing: std-5 is served again.
    gw.orders.replace(Some(SuiteOrder {
        serial: 4,
        retire: vec![],
        ..leave_std5
    }));
    let (s, outcome) = connect(&gw, &std5, &clients.alice).await;
    assert_eq!(outcome.unwrap().2, Suite::Std5);
    drop(s);

    let outcomes = gw.outcomes().await;
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    let refusal = outcomes[1].as_ref().unwrap_err();
    assert!(
        refusal.contains("std-5 is retired by order 3 of the root"),
        "{refusal}"
    );
    assert!(outcomes[2].is_ok(), "{:?}", outcomes[2]);
    assert!(outcomes[3].is_ok(), "{:?}", outcomes[3]);
}
