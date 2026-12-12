//! `proxy.max_connections` bounds the connections the gateway holds, and one
//! source address cannot take all of them. Starts the real binary, with a key
//! manager emulator for its startup check. Nothing leaves the loopback
//! interface.

use httpmock::prelude::*;
use serde_json::json;
use std::io::Read;
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

struct Gateway {
    child: Child,
    addr: SocketAddr,
    dir: PathBuf,
    _kme: MockServer,
}

impl Drop for Gateway {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn start_gateway(max_connections: usize) -> Gateway {
    let kme = MockServer::start();
    kme.mock(|when, then| {
        when.method(GET).path("/api/v1/keys/sae-b/status");
        then.status(200).json_body(json!({
            "source_KME_ID": "kme-a", "target_KME_ID": "kme-b",
            "master_SAE_ID": "sae-a", "slave_SAE_ID": "sae-b",
            "key_size": 256, "stored_key_count": 1, "max_key_count": 1000,
            "max_key_per_request": 1, "max_key_size": 256, "min_key_size": 256,
            "max_SAE_ID_count": 0
        }));
    });
    let dir = std::env::temp_dir().join(format!("pqtg-connection-limit-{}", uuid::Uuid::new_v4()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("authorized_keys"), "").unwrap();
    let port = TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    // Listens on every loopback address, so a test can come from two sources.
    let addr: SocketAddr = format!("127.0.0.1:{port}").parse().unwrap();
    let config = format!(
        r#"
[proxy]
listen = "0.0.0.0:{port}"
max_connections = {max_connections}
connection_timeout = 30

[qkd]
vendor_api = "http://127.0.0.1:{}"
default_slave_sae_id = "sae-b"
default_master_sae_id = "sae-a"

[security]
pq_algorithm = "falcon512"
sig_algorithm = "sphincsplus"
authorized_keys = "{}"
proxy_private_key = "{}"
proxy_certificate = "{}"
audit_enabled = false
"#,
        kme.port(),
        dir.join("authorized_keys").display(),
        dir.join("proxy.key").display(),
        dir.join("proxy.crt").display(),
    );
    let config_path = dir.join("config.toml");
    std::fs::write(&config_path, config).unwrap();
    let child = Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
        .env("PQ_QKD_PROXY_CONFIG", &config_path)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let gw = Gateway {
        child,
        addr,
        dir,
        _kme: kme,
    };
    // Wait until it accepts. The probe is closed at once, and the gateway is
    // given a moment to notice, so it does not count below.
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        if TcpStream::connect_timeout(&gw.addr, Duration::from_millis(200)).is_ok() {
            break;
        }
        assert!(Instant::now() < deadline, "the gateway did not start");
        std::thread::sleep(Duration::from_millis(100));
    }
    std::thread::sleep(Duration::from_millis(500));
    gw
}

/// A connection from the loopback address `127.0.0.<from>`.
fn connect_from(from: u8, to: SocketAddr) -> TcpStream {
    use socket2::{Domain, Socket, Type};
    let socket = Socket::new(Domain::IPV4, Type::STREAM, None).unwrap();
    let local: SocketAddr = format!("127.0.0.{from}:0").parse().unwrap();
    socket.bind(&local.into()).unwrap();
    socket.connect(&to.into()).unwrap();
    socket.into()
}

/// What the gateway does with a connection that sends nothing, within `wait`:
/// `true` when it closed it, `false` when it still holds it.
fn closed_by_the_gateway(stream: &mut TcpStream, wait: Duration) -> bool {
    stream.set_read_timeout(Some(wait)).unwrap();
    let mut byte = [0u8; 1];
    match stream.read(&mut byte) {
        Ok(0) => true,
        Ok(_) => panic!("the gateway sent data to a connection that said nothing"),
        Err(e)
            if matches!(
                e.kind(),
                std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut
            ) =>
        {
            false
        }
        Err(_) => true,
    }
}

#[test]
fn the_gateway_holds_no_more_connections_than_max_connections() {
    let gw = start_gateway(3);
    // Three connections that say nothing: the gateway waits for their hello
    // (`connection_timeout`, 30 s here).
    let mut held: Vec<TcpStream> = (0..3).map(|_| connect_from(1, gw.addr)).collect();
    std::thread::sleep(Duration::from_millis(300));
    // The next ones are over `max_connections = 3`.
    for i in 0..5 {
        let mut extra = connect_from(1, gw.addr);
        assert!(
            closed_by_the_gateway(&mut extra, Duration::from_secs(3)),
            "connection {} was accepted and held although max_connections is 3",
            i + 4
        );
    }
    // The three that were within the limit are still held.
    for (i, s) in held.iter_mut().enumerate() {
        assert!(
            !closed_by_the_gateway(s, Duration::from_millis(200)),
            "connection {} was within the limit and was closed",
            i + 1
        );
    }
    // And a place that is given back can be taken again.
    drop(held.pop());
    std::thread::sleep(Duration::from_millis(500));
    let mut again = connect_from(1, gw.addr);
    assert!(
        !closed_by_the_gateway(&mut again, Duration::from_millis(500)),
        "a place that was given back could not be taken again"
    );
}

#[test]
fn one_source_address_cannot_take_every_place() {
    let gw = start_gateway(40);
    // One address takes as many places as it is given.
    let mut held = Vec::new();
    let mut refused = 0;
    for _ in 0..40 {
        let mut s = connect_from(1, gw.addr);
        if closed_by_the_gateway(&mut s, Duration::from_millis(150)) {
            refused += 1;
        } else {
            held.push(s);
        }
    }
    assert!(
        refused > 0,
        "one address took all {} places of the gateway",
        held.len()
    );
    // Another address is still served.
    let mut other = connect_from(2, gw.addr);
    assert!(
        !closed_by_the_gateway(&mut other, Duration::from_millis(500)),
        "a second address found no place left"
    );
}
