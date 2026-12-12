//! A relay server that accepts any client (`relay.allow_any_client`): can one
//! stranger keep everyone else out by filling the hello replay guard? The
//! guard here holds 4 hellos; the relay's own holds 65,536 for 242 seconds.
//!
//! On 3.1.0 it can, and this review's patch does not change that: the relay
//! has no limit on handshakes per client or per source, and what the limit
//! should be is the maintainer's choice. The test is therefore `#[ignore]`d:
//! run it with `cargo test --test relay_replay_guard -- --ignored` to see the
//! finding, and drop the attribute with the fix.

use pq_qkd_proxy::relay::{client_handshake, server_handshake, ClientPolicy, PinPolicy, ServerPin};
use pq_qkd_proxy::replay::ReplayGuard;
use pq_qkd_proxy::PqKeyExchange;
use std::sync::{Arc, Mutex};
use tokio::net::{TcpListener, TcpStream};

#[tokio::test]
#[ignore = "shows a finding that is not fixed yet: the relay has no handshake limit"]
async fn a_stranger_cannot_shut_an_open_relay_to_everyone_else() {
    let server = Arc::new(PqKeyExchange::new().unwrap());
    let pin = PinPolicy::Require(ServerPin::of(&server));
    let guard = Arc::new(Mutex::new(ReplayGuard::for_skew(120, 4)));
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let serving = {
        let (server, guard) = (server.clone(), guard.clone());
        tokio::spawn(async move {
            let mut outcomes = Vec::new();
            for _ in 0..5 {
                let (mut stream, _) = listener.accept().await.unwrap();
                let r =
                    server_handshake(&mut stream, &server, &ClientPolicy::AnyClient, &guard).await;
                outcomes.push(r.map(|_| ()).map_err(|e| e.to_string()));
            }
            outcomes
        })
    };

    // A stranger, with a key it made itself, opens four tunnels.
    let stranger = PqKeyExchange::new().unwrap();
    for _ in 0..4 {
        let mut s = TcpStream::connect(addr).await.unwrap();
        client_handshake(&mut s, &stranger, pin)
            .await
            .expect("an open relay accepts a stranger");
    }
    // Someone else now wants one.
    let validator = PqKeyExchange::new().unwrap();
    let mut s = TcpStream::connect(addr).await.unwrap();
    let mine = client_handshake(&mut s, &validator, pin).await;
    let outcomes = serving.await.unwrap();
    assert!(
        mine.is_ok(),
        "after four tunnels of a stranger, another client was refused: {:?}",
        outcomes[4]
    );
}
