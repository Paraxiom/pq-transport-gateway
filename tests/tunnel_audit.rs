//! The tunnel server's lines of the audit log, end to end.
//!
//! A gateway that also serves a tunnel (relay mode, server side) writes a
//! line when a tunnel opens, a line when it closes, and a line when it
//! refuses a client. The console's diagram is drawn from those lines. Here
//! a real tunnel is opened through a relay client, used, and closed, and a
//! client that is not in the allow-list is refused; then the log is read.
//!
//! The audit log is one per process, so this file holds one test.

use pq_qkd_proxy::crypto::PqKeyExchange;
use pq_qkd_proxy::relay::{ClientPolicy, PinPolicy, RelayClient, RelayServer, ServerPin};
use serde_json::Value;
use std::sync::Arc;
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

async fn listener() -> (TcpListener, std::net::SocketAddr) {
    let l = TcpListener::bind("127.0.0.1:0").await.expect("bind");
    let a = l.local_addr().expect("address");
    (l, a)
}

fn events(path: &std::path::Path, kind: &str) -> Vec<Value> {
    std::fs::read_to_string(path)
        .unwrap_or_default()
        .lines()
        .filter_map(|l| serde_json::from_str::<Value>(l).ok())
        .filter(|e| e["event_type"] == kind)
        .collect()
}

#[tokio::test]
async fn a_tunnel_opened_closed_and_one_refused_are_in_the_audit_log() {
    let path = std::env::temp_dir().join(format!("pqtg-tunnel-audit-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&path);
    pq_qkd_proxy::audit::init_with(&path.to_string_lossy(), None, 1000).unwrap();

    // The backend: it sends back what it receives.
    let (backend, backend_addr) = listener().await;
    tokio::spawn(async move {
        loop {
            let Ok((mut s, _)) = backend.accept().await else {
                return;
            };
            tokio::spawn(async move {
                let mut buf = [0u8; 256];
                while let Ok(n) = s.read(&mut buf).await {
                    if n == 0 || s.write_all(&buf[..n]).await.is_err() {
                        break;
                    }
                }
            });
        }
    });

    let server_identity = Arc::new(PqKeyExchange::new().expect("server identity"));
    let allowed = Arc::new(PqKeyExchange::new().expect("allowed client"));
    let stranger = Arc::new(PqKeyExchange::new().expect("stranger"));
    let allowed_name = ServerPin::of(&allowed).to_string();
    let (server_listener, server_addr) = listener().await;
    let server = RelayServer::new(
        server_identity.clone(),
        backend_addr,
        8,
        ClientPolicy::Authorized(vec![ServerPin::of(&allowed)]),
    );
    tokio::spawn(async move { server.serve(server_listener).await });

    // The allowed client's end of the tunnel, and a message through it.
    let (client_listener, client_addr) = listener().await;
    let client = RelayClient::new(
        allowed,
        server_addr,
        PinPolicy::Require(ServerPin::of(&server_identity)),
    );
    tokio::spawn(async move { client.serve(client_listener).await });
    let message = b"a reading, through the tunnel\n";
    let mut through = TcpStream::connect(client_addr).await.expect("connect");
    through.write_all(message).await.expect("write");
    let mut back = vec![0u8; message.len()];
    tokio::time::timeout(Duration::from_secs(20), through.read_exact(&mut back))
        .await
        .expect("an answer in time")
        .expect("read");
    assert_eq!(back, message);

    // While it is open the log says so, and names the client by the
    // fingerprint of the allow-list.
    let open = events(&path, "tunnel_open");
    assert_eq!(open.len(), 1, "{open:?}");
    let d = &open[0]["details"];
    assert_eq!(d["client"], allowed_name.as_str());
    assert_eq!(d["wire"], pq_qkd_proxy::relay::RELAY_VERSION);
    assert_eq!(d["key_exchange"], "ML-KEM-768");
    assert_eq!(d["signature"], "Falcon-512");
    assert!(events(&path, "tunnel_closed").is_empty());
    let peer = d["peer_address"].as_str().expect("an address").to_string();

    // Closed: the same address, and what was carried each way, as counts.
    through.shutdown().await.expect("shutdown");
    drop(through);
    let mut closed = Vec::new();
    for _ in 0..200 {
        closed = events(&path, "tunnel_closed");
        if !closed.is_empty() {
            break;
        }
        tokio::time::sleep(Duration::from_millis(100)).await;
    }
    assert_eq!(closed.len(), 1, "the tunnel's close is in the log");
    let d = &closed[0]["details"];
    assert_eq!(d["peer_address"], peer.as_str());
    assert_eq!(d["client"], allowed_name.as_str());
    assert_eq!(d["bytes_from_client"], message.len() as u64);
    assert_eq!(d["bytes_to_client"], message.len() as u64);
    assert_eq!(d["error"], Value::Null);

    // A client that is not in the allow-list: refused, and no tunnel.
    let (stranger_listener, stranger_addr) = listener().await;
    let outsider = RelayClient::new(
        stranger,
        server_addr,
        PinPolicy::Require(ServerPin::of(&server_identity)),
    );
    tokio::spawn(async move { outsider.serve(stranger_listener).await });
    let mut refused = TcpStream::connect(stranger_addr).await.expect("connect");
    let _ = refused.write_all(message).await;
    let mut nothing = [0u8; 8];
    let got = tokio::time::timeout(Duration::from_secs(20), refused.read(&mut nothing))
        .await
        .expect("the refusal in time");
    assert!(matches!(got, Ok(0) | Err(_)), "nothing comes back: {got:?}");
    let mut refusals = Vec::new();
    for _ in 0..100 {
        refusals = events(&path, "tunnel_refused");
        if !refusals.is_empty() {
            break;
        }
        tokio::time::sleep(Duration::from_millis(100)).await;
    }
    assert_eq!(refusals.len(), 1, "the refusal is in the log");
    let reason = refusals[0]["details"]["reason"].as_str().unwrap();
    assert!(reason.contains("is not in the allow-list"), "{reason}");
    assert_eq!(events(&path, "tunnel_open").len(), 1, "no tunnel for it");

    // No line holds what the tunnel carried.
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(!text.contains("a reading, through the tunnel"));

    // And the console's reading of those lines: one tunnel, closed, with its
    // counts, and one refusal.
    let state = pq_qkd_proxy::console::summarize(text.lines());
    assert_eq!(state["totals"]["tunnels"], 1);
    assert_eq!(state["totals"]["tunnels_open"], 0);
    assert_eq!(state["tunnels"][0]["client"], allowed_name.as_str());
    assert_eq!(state["tunnels"][0]["open"], false);
    assert_eq!(
        state["tunnels"][0]["bytes_from_client"],
        message.len() as u64
    );
    assert_eq!(state["totals"]["refused"], 1);
    let _ = std::fs::remove_file(&path);
}
