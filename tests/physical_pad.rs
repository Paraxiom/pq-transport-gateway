//! End to end with a pad file, the bench stand-in for a physical link
//! (`docs/PHYSICAL-PAD.md`): the `--generate-pad` command; a relay server and
//! a relay client over real TCP (Transmission Control Protocol) sockets, each
//! with its own copy of one pad (sides a and b); and the binary itself, run
//! as two standalone relays configured with `[relay.physical]`.

use pq_qkd_proxy::physical_pad::{self, PadSide, PhysicalPad, PAD_HEADER_LEN, PAD_KEY_LEN};
use pq_qkd_proxy::relay::{
    ClientPolicy, PhysicalKeyPolicy, PhysicalKeySource, PinPolicy, RelayClient, RelayServer,
    ServerPin,
};
use pq_qkd_proxy::PqKeyExchange;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

/// A directory under the system temporary directory, removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("{tag}-{}", uuid::Uuid::new_v4()));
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

/// Key slot `index` of `side`'s stream, in a pad's bytes.
fn slot(bytes: &[u8], side: PadSide, index: usize) -> &[u8] {
    let n = u32::from_be_bytes(bytes[28..32].try_into().unwrap()) as usize;
    let stream = match side {
        PadSide::A => 0,
        PadSide::B => 1,
    };
    let at = PAD_HEADER_LEN + (stream * n + index) * PAD_KEY_LEN;
    &bytes[at..at + PAD_KEY_LEN]
}

/// A new pad of `keys` keys per side, copied to `client.pad` and
/// `server.pad` in `dir`, and the original removed: as on the bench, the two
/// copies in use and no third. Returns the pad's bytes as generated and the
/// paths of the two copies.
fn copies_of_a_new_pad(dir: &TempDir, keys: usize) -> (Vec<u8>, PathBuf, PathBuf) {
    let original = dir.join("original.pad");
    physical_pad::generate(&original, keys as u32).unwrap();
    let generated = std::fs::read(&original).unwrap();
    let (client_copy, server_copy) = (dir.join("client.pad"), dir.join("server.pad"));
    std::fs::copy(&original, &client_copy).unwrap();
    std::fs::copy(&original, &server_copy).unwrap();
    std::fs::remove_file(&original).unwrap();
    (generated, client_copy, server_copy)
}

/// Check that each copy has erased side a's first `used_a` keys and side b's
/// first `used_b`, and holds every other key as generated.
fn assert_used(copies: &[&Path], generated: &[u8], keys: usize, used_a: usize, used_b: usize) {
    for copy in copies {
        let now = std::fs::read(copy).unwrap();
        assert_eq!(
            now[..PAD_HEADER_LEN],
            generated[..PAD_HEADER_LEN],
            "{}: header",
            copy.display()
        );
        for (side, used) in [(PadSide::A, used_a), (PadSide::B, used_b)] {
            for i in 0..keys {
                let want = if i < used {
                    &[0u8; PAD_KEY_LEN][..]
                } else {
                    slot(generated, side, i)
                };
                assert_eq!(
                    slot(&now, side, i),
                    want,
                    "{}: side {side} key {i} should be {}",
                    copy.display(),
                    if i < used { "erased" } else { "intact" }
                );
            }
        }
    }
}

/// Run the binary; exit code, stdout, stderr.
fn run(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
        // A record path from the shell that runs the tests must not leak in.
        .env_remove("PQTG_FAULT_RECORD")
        .args(args)
        .output()
        .unwrap();
    (
        out.status.code().unwrap(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn the_generate_pad_command_writes_a_private_pad_and_never_overwrites() {
    let dir = TempDir::new("pqtg-pad-cli");
    let pad = dir.join("link.pad");
    let pad_arg = pad.to_str().unwrap();

    let (code, out, err) = run(&["--generate-pad", pad_arg, "--pad-keys", "10"]);
    assert_eq!(code, 0, "{out}{err}");
    let bytes = std::fs::read(&pad).unwrap();
    assert_eq!(bytes.len(), 32 + 64 * 10);
    let pad_id = physical_pad::hex(&bytes[12..28]);
    assert!(out.contains(&format!("Pad id:         {pad_id}")), "{out}");
    assert!(out.contains("Keys per side:  10"), "{out}");
    assert!(out.contains("bench stand-in"), "{out}");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = std::fs::metadata(&pad).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
    }
    PhysicalPad::open(&pad, PadSide::A).expect("the pad opens");

    let (code, _, err) = run(&["--generate-pad", pad_arg, "--pad-keys", "10"]);
    assert_ne!(code, 0);
    assert!(err.contains("already exists"), "{err}");
    assert_eq!(std::fs::read(&pad).unwrap(), bytes, "left as it was");

    let other = dir.join("other.pad");
    let other_arg = other.to_str().unwrap();
    for args in [
        &["--generate-pad"][..],
        &["--generate-pad", other_arg],
        &["--generate-pad", other_arg, "--pad-keys"],
        &["--generate-pad", other_arg, "--pad-keys", "0"],
        &["--generate-pad", other_arg, "--pad-keys", "ten"],
        &["--generate-pad", other_arg, "--pad-keys", "4294967296"],
        &["--generate-pad", other_arg, "--keys", "10"],
    ] {
        let (code, _, err) = run(args);
        assert_ne!(code, 0, "{args:?}");
        assert!(
            err.contains("--generate-pad") || err.contains("--pad-keys"),
            "{args:?}: {err}"
        );
        assert!(!other.exists(), "{args:?} wrote a file");
    }
}

/// A plaintext echo service, standing in for what the relay fronts. It also
/// keeps every byte it receives, so a test can tell what reached it.
async fn spawn_echo() -> (SocketAddr, Arc<Mutex<Vec<u8>>>) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let received = Arc::new(Mutex::new(Vec::new()));
    let kept = received.clone();
    tokio::spawn(async move {
        while let Ok((mut s, _)) = listener.accept().await {
            let kept = kept.clone();
            tokio::spawn(async move {
                let mut buf = vec![0u8; 8192];
                loop {
                    match s.read(&mut buf).await {
                        Ok(0) | Err(_) => break,
                        Ok(n) => {
                            kept.lock().unwrap().extend_from_slice(&buf[..n]);
                            if s.write_all(&buf[..n]).await.is_err() {
                                break;
                            }
                        }
                    }
                }
            });
        }
    });
    (addr, received)
}

/// A relay server in front of `backend` and a relay client pinned to it, in
/// this process, each with its copy of one pad and its own policy. Returns
/// the address the client takes plaintext on.
async fn spawn_relays(
    backend: SocketAddr,
    server_pad: Arc<PhysicalPad>,
    server_policy: PhysicalKeyPolicy,
    client_pad: Arc<PhysicalPad>,
    client_policy: PhysicalKeyPolicy,
) -> SocketAddr {
    let client_identity = Arc::new(PqKeyExchange::new().unwrap());
    let server_identity = Arc::new(PqKeyExchange::new().unwrap());
    let server_pin = ServerPin::of(&server_identity);

    let server_listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let server_addr = server_listener.local_addr().unwrap();
    let server = RelayServer::new(
        server_identity,
        backend,
        8,
        ClientPolicy::Authorized(vec![ServerPin::of(&client_identity)]),
    )
    .with_physical_keys(server_pad, server_policy);
    tokio::spawn(async move {
        let _ = server.serve(server_listener).await;
    });

    let client_listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let entry = client_listener.local_addr().unwrap();
    let client = RelayClient::new(client_identity, server_addr, PinPolicy::Require(server_pin))
        .with_physical_keys(client_pad, client_policy);
    tokio::spawn(async move {
        let _ = client.serve(client_listener).await;
    });
    entry
}

/// Send `msg` into the relay client and read back what the echo service
/// returns through both relays; `None` when the relays close the connection
/// (or stay silent for ten seconds) instead.
async fn try_echo(entry: SocketAddr, msg: &[u8]) -> Option<Vec<u8>> {
    let mut c = TcpStream::connect(entry).await.unwrap();
    c.write_all(msg).await.ok()?;
    let mut back = vec![0u8; msg.len()];
    match tokio::time::timeout(Duration::from_secs(10), c.read_exact(&mut back)).await {
        Ok(Ok(_)) => Some(back),
        Ok(Err(_)) | Err(_) => None,
    }
}

/// Two relays with two copies of one pad, physical keys Required at both
/// ends. Three connections, two of them at once, so three sessions share one
/// link. Each session closes epoch 0 with a physical key in each direction
/// before any data (the opening COMMIT); records per epoch keep their default
/// of 65,536, so no session here reaches a later boundary (the unit test
/// `spliced_sessions_ratchet_with_a_pad_at_every_boundary` in `src/relay.rs`
/// covers those). The pads are opened without a pool (`PhysicalPad::open`
/// draws each key when it is needed), so the keys erased are exactly the
/// keys used.
#[tokio::test]
async fn two_relays_with_one_pad_ratchet_with_physical_keys_both_ways() {
    const KEYS: usize = 12;
    const CONNECTIONS: usize = 3;
    let dir = TempDir::new("pqtg-pad-relays");
    let (generated, client_copy, server_copy) = copies_of_a_new_pad(&dir, KEYS);
    let client_pad = Arc::new(PhysicalPad::open(&client_copy, PadSide::A).unwrap());
    let server_pad = Arc::new(PhysicalPad::open(&server_copy, PadSide::B).unwrap());
    let (backend, _) = spawn_echo().await;
    let entry = spawn_relays(
        backend,
        server_pad.clone(),
        PhysicalKeyPolicy::Required,
        client_pad.clone(),
        PhysicalKeyPolicy::Required,
    )
    .await;

    let first = b"through two relays keyed from one pad".to_vec();
    assert_eq!(try_echo(entry, &first).await, Some(first));
    let (m2, m3) = (vec![2u8; 3_000], vec![3u8; 70_000]);
    let (r2, r3) = tokio::join!(try_echo(entry, &m2), try_echo(entry, &m3));
    assert_eq!(r2, Some(m2), "second connection");
    assert_eq!(
        r3,
        Some(m3),
        "third connection, more than one record each way"
    );

    // Under Required a receiver refuses any data in epoch 0, so every byte
    // that came back crossed each direction under an epoch key that absorbed
    // a physical key. The copies show which keys: a key one end sent is
    // erased from the sender's copy (next_key) and from the receiver's copy
    // (take_key, when the receiver opens the COMMIT naming it, just before
    // it ratchets). So side a's first three keys gone from the server's copy
    // are the client's three opening keys, taken by the server, and side b's
    // first three gone from the client's copy are the reverse. Every other
    // key is untouched.
    assert_used(
        &[&client_copy, &server_copy],
        &generated,
        KEYS,
        CONNECTIONS,
        CONNECTIONS,
    );
    assert_eq!(client_pad.remaining(), (KEYS - CONNECTIONS) as u64);
    assert_eq!(server_pad.remaining(), (KEYS - CONNECTIONS) as u64);
}

/// Each end holds to its own policy, set through the path the relay uses
/// (`with_physical_keys`, then the attach in each connection). One key per
/// side; the side that has run out had its only key drawn up front. One
/// end's refusal can hide a downgrade at the other, so each Required end is
/// also run against a Preferred peer that, with no key left, sends it an
/// opening COMMIT without one (and its data after that), and the test looks
/// at what reached the backend as well as at the echo.
#[tokio::test]
async fn each_end_holds_to_its_own_policy() {
    use PhysicalKeyPolicy::{Preferred, Required};
    struct Case {
        what: &'static str,
        client: PhysicalKeyPolicy,
        server: PhysicalKeyPolicy,
        out_of_keys: PadSide,
        echo: bool,
        reaches_backend: bool,
    }
    let cases = [
        Case {
            what: "Required at both ends, the client out of keys: it sends nothing",
            client: Required,
            server: Required,
            out_of_keys: PadSide::A,
            echo: false,
            reaches_backend: false,
        },
        Case {
            what: "Preferred at both ends, the client out of keys: it goes without one",
            client: Preferred,
            server: Preferred,
            out_of_keys: PadSide::A,
            echo: true,
            reaches_backend: true,
        },
        Case {
            what: "a Required server refuses the opening COMMIT without a physical key that a \
                   Preferred client sends",
            client: Preferred,
            server: Required,
            out_of_keys: PadSide::A,
            echo: false,
            reaches_backend: false,
        },
        Case {
            what: "a Required client refuses the opening COMMIT without a physical key that a \
                   Preferred server sends",
            client: Required,
            server: Preferred,
            out_of_keys: PadSide::B,
            echo: false,
            reaches_backend: true,
        },
    ];
    for case in cases {
        let dir = TempDir::new("pqtg-pad-policy");
        let (_, client_copy, server_copy) = copies_of_a_new_pad(&dir, 1);
        let client_pad = Arc::new(PhysicalPad::open(&client_copy, PadSide::A).unwrap());
        let server_pad = Arc::new(PhysicalPad::open(&server_copy, PadSide::B).unwrap());
        let spent = match case.out_of_keys {
            PadSide::A => &client_pad,
            PadSide::B => &server_pad,
        };
        spent.next_key().expect("that side's only key");
        let (backend, received) = spawn_echo().await;
        let entry = spawn_relays(backend, server_pad, case.server, client_pad, case.client).await;

        let msg = b"data that must not ride on the handshake key alone".to_vec();
        let back = try_echo(entry, &msg).await;
        assert_eq!(back.is_some(), case.echo, "{}: echo", case.what);
        if let Some(back) = back {
            assert_eq!(back, msg, "{}", case.what);
        }
        // A refusal now comes at the peer's opening COMMIT, sent before any
        // data, so the echo can fail before the data the other direction
        // still carries has reached the backend. Give it time to arrive, and
        // give data that should not arrive time to show.
        let deadline = Instant::now() + Duration::from_secs(2);
        let reached = loop {
            let reached = received.lock().unwrap().len();
            if reached > 0 || Instant::now() >= deadline {
                break reached;
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
        };
        assert_eq!(
            reached > 0,
            case.reaches_backend,
            "{}: {reached} bytes reached the backend",
            case.what
        );
    }
}

/// A relay server reaches its backend before it answers the client, so a
/// backend that cannot be reached fails the handshake before either end draws
/// a key. A dead backend and a client that keeps redialling it cost nothing
/// from the pad, and leave no key erased from one copy and kept in the other.
#[tokio::test]
async fn an_unreachable_backend_costs_no_key_at_either_end() {
    const KEYS: usize = 4;
    let dir = TempDir::new("pqtg-pad-no-backend");
    let (generated, client_copy, server_copy) = copies_of_a_new_pad(&dir, KEYS);
    let client_pad = Arc::new(PhysicalPad::open(&client_copy, PadSide::A).unwrap());
    let server_pad = Arc::new(PhysicalPad::open(&server_copy, PadSide::B).unwrap());
    // Bound and released at once, so nothing listens there.
    let unreachable = TcpListener::bind("127.0.0.1:0")
        .await
        .unwrap()
        .local_addr()
        .unwrap();
    let entry = spawn_relays(
        unreachable,
        server_pad.clone(),
        PhysicalKeyPolicy::Required,
        client_pad.clone(),
        PhysicalKeyPolicy::Required,
    )
    .await;

    for attempt in 0..3 {
        assert_eq!(try_echo(entry, b"hello").await, None, "attempt {attempt}");
    }
    // A key is erased from its copy before it is used, so a draw at either
    // end would show by now; the pause lets a late one show as well.
    tokio::time::sleep(Duration::from_millis(200)).await;
    assert_used(&[&client_copy, &server_copy], &generated, KEYS, 0, 0);
    assert_eq!(client_pad.remaining(), KEYS as u64);
    assert_eq!(server_pad.remaining(), KEYS as u64);
}

/// A child process, killed and reaped on drop, so that a failing test leaves
/// no relay running.
struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// Start the binary as a standalone relay on the configuration at `config`,
/// its output going to `log`, and wait until it logs `marker` followed by the
/// address it listens on. Returns the process and that address.
async fn start_relay(config: &Path, log: &Path, marker: &str) -> (Running, SocketAddr) {
    let out = std::fs::File::create(log).unwrap();
    let child = Command::new(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
        .env("PQ_QKD_PROXY_CONFIG", config)
        .env("RUST_LOG", "pq_qkd_proxy=info")
        .env("NO_COLOR", "1")
        // A record path from the shell that runs the tests must not leak in.
        .env_remove("PQTG_FAULT_RECORD")
        .stdout(out.try_clone().unwrap())
        .stderr(out)
        .spawn()
        .unwrap();
    let mut running = Running(child);
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        let text = std::fs::read_to_string(log).unwrap_or_default();
        if let Some(at) = text.find(marker) {
            let addr = text[at + marker.len()..].split(',').next().unwrap().trim();
            return (running, addr.parse().unwrap());
        }
        if let Some(status) = running.0.try_wait().unwrap() {
            panic!("the relay exited ({status}) before it listened:\n{text}");
        }
        assert!(
            Instant::now() < deadline,
            "the relay did not listen in time:\n{text}"
        );
        tokio::time::sleep(Duration::from_millis(20)).await;
    }
}

/// The binary's own wiring (`spawn_relay` in `src/main.rs`), which the tests
/// above bypass: two processes, a standalone relay server and a standalone
/// relay client, each configured with `[relay.physical]` naming its copy of
/// one pad, Required at both ends, each keeping `READY` of its own keys drawn
/// ahead (`ready_keys`). The echo comes back, and each copy has erased
/// exactly, in its own end's stream, the opening key it sent and the keys its
/// pool drew ahead (erased before they entered the pool), and in the other
/// stream the peer's opening key, which it took. With either process not
/// handing its pad to its relay, the session fails at its first record. The
/// tests above open their pads without a pool, so their counts are the keys
/// used; the pool's own exact tests are in `src/physical_pad.rs`.
#[tokio::test]
async fn the_binary_hands_each_relay_its_copy_of_the_pad() {
    const KEYS: usize = 4;
    const READY: usize = 2;
    let dir = TempDir::new("pqtg-pad-binary");
    let (generated, client_copy, server_copy) = copies_of_a_new_pad(&dir, KEYS);
    let server_key = dir.join("server.key");
    let client_key = dir.join("client.key");
    let server_identity = PqKeyExchange::new().unwrap();
    let client_identity = PqKeyExchange::new().unwrap();
    server_identity.save(&server_key).unwrap();
    client_identity.save(&client_key).unwrap();
    let authorized_keys = dir.join("authorized_keys");
    std::fs::write(&authorized_keys, "").unwrap();
    let (backend, _) = spawn_echo().await;

    // Everything but [relay] only has to pass the checks at load; a
    // standalone relay starts no gateway. Port 0 for each listener: the
    // address each one got is read back from its log.
    let write_config = |name: &str, key: &Path, relay: String| {
        let path = dir.join(name);
        let text = format!(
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
{relay}
"#,
            authorized_keys.display(),
            key.display(),
            dir.join("unused.pub").display(),
        );
        std::fs::write(&path, text).unwrap();
        path
    };

    let server_config = write_config(
        "server.toml",
        &server_key,
        format!(
            r#"mode = "server"
listen = "127.0.0.1:0"
backend = "{backend}"
authorized_clients = ["{}"]

[relay.physical]
pad = '{}'
side = "b"
policy = "required"
ready_keys = {READY}
"#,
            ServerPin::of(&client_identity),
            server_copy.display()
        ),
    );
    let server_log = dir.join("server.log");
    let (_server, server_addr) =
        start_relay(&server_config, &server_log, "relay listening on ").await;

    let client_config = write_config(
        "client.toml",
        &client_key,
        format!(
            r#"mode = "client"
listen = "127.0.0.1:0"
remote = "{server_addr}"
pin = "{}"

[relay.physical]
pad = '{}'
side = "a"
policy = "required"
ready_keys = {READY}
"#,
            ServerPin::of(&server_identity),
            client_copy.display()
        ),
    );
    let client_log = dir.join("client.log");
    let (_client, entry) =
        start_relay(&client_config, &client_log, "relay client listening on ").await;

    let logs = || {
        format!(
            "server log:\n{}\nclient log:\n{}",
            std::fs::read_to_string(&server_log).unwrap_or_default(),
            std::fs::read_to_string(&client_log).unwrap_or_default()
        )
    };
    let msg = b"through two relay processes keyed from one pad".to_vec();
    assert_eq!(try_echo(entry, &msg).await, Some(msg), "{}", logs());

    // Each process opened its copy at startup and says so.
    for log in [&server_log, &client_log] {
        let text = std::fs::read_to_string(log).unwrap();
        assert!(text.contains("physical keys from the pad"), "{}", logs());
        assert!(
            text.contains(&format!("up to {READY} drawn ahead")),
            "{}",
            logs()
        );
    }
    // One key each way was used. The client sends from side a and the
    // server from side b, and each refill thread draws `READY` more of its
    // own side's keys once the first draw has started it; wait for both.
    let (client_erases, server_erases) = ((1 + READY, 1), (1, 1 + READY));
    for (copy, (a, b)) in [(&client_copy, client_erases), (&server_copy, server_erases)] {
        let deadline = Instant::now() + Duration::from_secs(10);
        while erased(copy, KEYS) != (a, b) && Instant::now() < deadline {
            tokio::time::sleep(Duration::from_millis(20)).await;
        }
        assert_used(&[copy], &generated, KEYS, a, b);
    }
}

/// How many of side a's and of side b's keys, from the first, are erased in
/// `copy`.
fn erased(copy: &Path, keys: usize) -> (usize, usize) {
    let now = std::fs::read(copy).unwrap();
    let count = |side| {
        (0..keys)
            .take_while(|&i| slot(&now, side, i) == [0u8; PAD_KEY_LEN])
            .count()
    };
    (count(PadSide::A), count(PadSide::B))
}
