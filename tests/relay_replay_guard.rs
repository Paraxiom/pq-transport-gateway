//! One relay client cannot keep the others out by filling the hello replay
//! guard, which all clients share and which refuses everyone once it is
//! full. The guard here holds 4 hellos and a client is allowed 2 handshakes a
//! minute; the relay's own guard holds 65,536 for 242 seconds, and its
//! allowance is `relay.client_handshakes_per_minute` (600 by default).
//!
//! Up to 3.1.0 the relay had no such allowance: every signed hello was
//! remembered, and after four tunnels of one client the next client was
//! refused ("relay hello replay cache full").

use pq_qkd_proxy::ratelimit::ClientLimiter;
use pq_qkd_proxy::relay::{
    client_handshake, server_handshake_limited, ClientPolicy, PinPolicy, ServerPin,
};
use pq_qkd_proxy::replay::ReplayGuard;
use pq_qkd_proxy::PqKeyExchange;
use std::net::IpAddr;
use std::sync::{Arc, Mutex};
use tokio::net::{TcpListener, TcpStream};

/// A relay server's handshake side: serves the connections one after the
/// other, taking the n-th as coming from `sources[n]`, and gives each
/// outcome.
async fn serve(
    listener: TcpListener,
    server: Arc<PqKeyExchange>,
    clients: ClientPolicy,
    sources: Vec<IpAddr>,
) -> Vec<Result<(), String>> {
    let guard = Mutex::new(ReplayGuard::for_skew(120, 4));
    let handshakes = Mutex::new(ClientLimiter::per_minute(2));
    let mut outcomes = Vec::new();
    for source in sources {
        let (mut stream, _) = listener.accept().await.unwrap();
        let r =
            server_handshake_limited(&mut stream, &server, &clients, &guard, &handshakes, source)
                .await;
        outcomes.push(r.map(|_| ()).map_err(|e| e.to_string()));
    }
    outcomes
}

/// Six hellos of `noisy`, then one of `other`. The noisy client gets its two
/// handshakes a minute, and the other one is served.
async fn the_other_client_is_served(
    clients: ClientPolicy,
    server: Arc<PqKeyExchange>,
    noisy: &PqKeyExchange,
    other: &PqKeyExchange,
    sources: Vec<IpAddr>,
) {
    let pin = PinPolicy::Require(ServerPin::of(&server));
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let serving = tokio::spawn(serve(listener, server, clients, sources));

    let mut served = 0;
    for _ in 0..6 {
        let mut s = TcpStream::connect(addr).await.unwrap();
        if client_handshake(&mut s, noisy, pin).await.is_ok() {
            served += 1;
        }
    }
    let mut s = TcpStream::connect(addr).await.unwrap();
    let mine = client_handshake(&mut s, other, pin).await;
    let outcomes = serving.await.unwrap();

    assert_eq!(served, 2, "the allowance is two handshakes a minute");
    for outcome in &outcomes[2..6] {
        let why = outcome.as_ref().unwrap_err();
        assert!(
            why.contains("over its limit of 2 handshakes per minute"),
            "{why}"
        );
    }
    assert!(
        mine.is_ok(),
        "after six hellos of one client, another client was refused: {:?}",
        outcomes[6]
    );
}

/// Where the relay accepts any client, a key costs nothing, so the allowance
/// is counted by source address.
#[tokio::test]
async fn a_stranger_cannot_shut_an_open_relay_to_everyone_else() {
    let server = Arc::new(PqKeyExchange::new().unwrap());
    let stranger = PqKeyExchange::new().unwrap();
    let validator = PqKeyExchange::new().unwrap();
    let from = |last: u8| IpAddr::from([192, 0, 2, last]);
    let mut sources = vec![from(1); 6];
    sources.push(from(2));
    the_other_client_is_served(
        ClientPolicy::AnyClient,
        server,
        &stranger,
        &validator,
        sources,
    )
    .await;
}

/// Where clients are listed, the allowance is counted by key: two clients
/// behind one address do not share it, and one of them cannot use up the
/// other's.
#[tokio::test]
async fn an_allow_listed_client_cannot_shut_the_relay_to_the_others() {
    let server = Arc::new(PqKeyExchange::new().unwrap());
    let noisy = PqKeyExchange::new().unwrap();
    let other = PqKeyExchange::new().unwrap();
    let clients = ClientPolicy::Authorized(vec![ServerPin::of(&noisy), ServerPin::of(&other)]);
    let one_address = vec![IpAddr::from([192, 0, 2, 1]); 7];
    the_other_client_is_served(clients, server, &noisy, &other, one_address).await;
}
