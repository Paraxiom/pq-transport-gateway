//! The WireGuard key helper over real sockets (`src/wgkey.rs`).
//!
//! `renew` and `serve` run as they do in the program, on the loopback
//! address, with a stand-in for WireGuard that records what it is given and
//! can be told to refuse. No relay is in the path: for the helper the relay
//! is a connection that carries bytes, and its secrecy is the subject of
//! `formal/pqwg-handoff.vp`, not of these tests. No WireGuard either.
//!
//! What is checked is the order and the repair: B applies before A, A never
//! holds a key B does not hold, a failed step is finished or tried again
//! within the waits of `Renew::retry`, and no key reaches a log.

use pq_qkd_proxy::wgkey::{self, Apply, Key, Log, Renew, RETRY_DELAYS, UNSEEN_DIFFERENCE_S};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

/// What each stand-in WireGuard was given, in the order it happened.
#[derive(Default)]
struct Journal(Mutex<Vec<(char, String, String, Instant)>>);

impl Journal {
    /// (site, tag) in order.
    fn order(&self) -> Vec<(char, String)> {
        let j = self.0.lock().unwrap();
        j.iter().map(|(s, t, _, _)| (*s, t.clone())).collect()
    }
    fn keys(&self) -> Vec<String> {
        let j = self.0.lock().unwrap();
        j.iter().map(|(_, _, k, _)| k.clone()).collect()
    }
    fn when(&self, i: usize) -> Instant {
        self.0.lock().unwrap()[i].3
    }
}

/// A stand-in for WireGuard at one site.
struct Fake {
    site: char,
    journal: Arc<Journal>,
    /// Refuse this many keys before taking any.
    refuse: AtomicUsize,
}

impl Fake {
    fn new(site: char, journal: &Arc<Journal>, refuse: usize) -> Arc<Self> {
        Arc::new(Fake {
            site,
            journal: journal.clone(),
            refuse: AtomicUsize::new(refuse),
        })
    }
}

impl Apply for Fake {
    fn apply(&self, key: &Key) -> anyhow::Result<()> {
        // Count one refusal down, if any is left. A plain loop over
        // `compare_exchange`, which every version of Rust has under that name.
        let mut left = self.refuse.load(Ordering::SeqCst);
        while left > 0 {
            match self
                .refuse
                .compare_exchange(left, left - 1, Ordering::SeqCst, Ordering::SeqCst)
            {
                Ok(_) => anyhow::bail!("the stand-in refuses"),
                Err(now) => left = now,
            }
        }
        self.journal.0.lock().unwrap().push((
            self.site,
            key.tag(),
            key.to_base64().to_string(),
            Instant::now(),
        ));
        Ok(())
    }
}

/// A log kept in memory.
#[derive(Clone, Default)]
struct Lines(Arc<Mutex<Vec<u8>>>);

impl Write for Lines {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

impl Lines {
    fn log(&self) -> Log {
        Log::to(Box::new(self.clone()))
    }
    fn text(&self) -> String {
        String::from_utf8(self.0.lock().unwrap().clone()).unwrap()
    }
    fn events(&self) -> Vec<serde_json::Value> {
        self.text()
            .lines()
            .map(|l| serde_json::from_str(l).expect("a JSON line"))
            .collect()
    }
    /// (event, step) of each line.
    fn seen(&self) -> Vec<(String, String)> {
        self.events()
            .iter()
            .map(|e| {
                (
                    e["event"].as_str().unwrap_or("").to_string(),
                    e["step"].as_str().unwrap_or("").to_string(),
                )
            })
            .collect()
    }
}

/// Runs `body` and fails if it has not ended in time: a helper that loops
/// must fail the test, not hang it.
fn within<T: Send + 'static>(secs: u64, body: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let _ = tx.send(body());
    });
    rx.recv_timeout(Duration::from_secs(secs))
        .expect("the helpers did not end in time")
}

fn fast(relay: SocketAddr, rounds: u64) -> Renew {
    let mut r = Renew::new(relay.to_string());
    r.every = Duration::from_millis(40);
    r.rounds = Some(rounds);
    r.retry = vec![Duration::from_millis(30)];
    r
}

/// Something to put between A and B: it listens, forwards to the address,
/// for that many connections.
type Between = fn(TcpListener, SocketAddr, u64) -> thread::JoinHandle<()>;

struct Run {
    journal: Arc<Journal>,
    a_log: Lines,
    b_log: Lines,
}

/// One site B that serves `conns` connections, one site A that runs `opts`
/// against `relay` (B itself when `None`).
fn run(
    opts: impl FnOnce(SocketAddr) -> Renew + Send + 'static,
    conns: u64,
    a_refuses: usize,
    b_refuses: usize,
    between: Option<Between>,
) -> Run {
    within(60, move || {
        let journal = Arc::new(Journal::default());
        let (a_log, b_log) = (Lines::default(), Lines::default());
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let b_addr = listener.local_addr().unwrap();
        let (fake_b, log_b) = (Fake::new('B', &journal, b_refuses), b_log.log());
        let b = thread::spawn(move || {
            wgkey::serve(&listener, &*fake_b, &log_b, Some(conns)).unwrap();
        });
        let (relay, middle) = match between {
            None => (b_addr, None),
            Some(start) => {
                let l = TcpListener::bind("127.0.0.1:0").unwrap();
                let addr = l.local_addr().unwrap();
                (addr, Some(start(l, b_addr, conns)))
            }
        };
        let (fake_a, log_a) = (Fake::new('A', &journal, a_refuses), a_log.log());
        wgkey::renew(&opts(relay), &*fake_a, &log_a).unwrap();
        b.join().unwrap();
        if let Some(m) = middle {
            m.join().unwrap();
        }
        Run {
            journal,
            a_log,
            b_log,
        }
    })
}

/// No key, in base64, in any log line.
fn no_key_in_the_logs(r: &Run) {
    let logs = r.a_log.text() + &r.b_log.text();
    assert!(!logs.is_empty());
    for key in r.journal.keys() {
        assert!(!logs.contains(&key), "a key is in a log");
    }
}

#[test]
fn three_rounds_and_b_applies_before_a_each_time() {
    let r = run(|b| fast(b, 3), 3, 0, 0, None);
    let order = r.journal.order();
    assert_eq!(order.len(), 6, "{order:?}");
    for pair in order.chunks(2) {
        assert_eq!(pair[0].0, 'B');
        assert_eq!(pair[1].0, 'A');
        assert_eq!(pair[0].1, pair[1].1, "the same key at both ends");
    }
    assert!(
        order[0].1 != order[2].1 && order[2].1 != order[4].1,
        "a new key each round"
    );
    let a = r.a_log.events();
    assert_eq!(a.len(), 3);
    for (e, pair) in a.iter().zip(order.chunks(2)) {
        assert_eq!(e["event"], "applied");
        assert_eq!(e["role"], "initiator");
        assert_eq!(e["tag"], pair[1].1.as_str());
        assert!(e["took_ms"].is_u64() && e["apply_ms"].is_u64() && e["at"].is_string());
    }
    let rounds: Vec<u64> = a.iter().map(|e| e["round"].as_u64().unwrap()).collect();
    assert!(
        rounds[0] < rounds[1] && rounds[1] < rounds[2],
        "rounds rise"
    );
    let b = r.b_log.seen();
    assert_eq!(b[0].0, "listening");
    assert_eq!(b.iter().filter(|(e, _)| e == "applied").count(), 3);
    no_key_in_the_logs(&r);
}

#[test]
fn when_its_own_step_fails_a_finishes_alone_with_the_key_b_holds() {
    let r = run(|b| fast(b, 1), 1, 2, 0, None);
    let order = r.journal.order();
    assert_eq!(order.len(), 2, "one round at B, one key at A: {order:?}");
    assert_eq!((order[0].0, order[1].0), ('B', 'A'));
    assert_eq!(order[0].1, order[1].1);
    let a = r.a_log.seen();
    let own = "apply here, after the other end applied".to_string();
    assert_eq!(
        a,
        vec![
            ("failed".to_string(), own.clone()),
            ("failed".to_string(), own),
            ("applied alone".to_string(), String::new()),
        ]
    );
    let rounds: Vec<u64> = r
        .a_log
        .events()
        .iter()
        .map(|e| e["round"].as_u64().unwrap())
        .collect();
    assert!(
        rounds.iter().all(|x| *x == rounds[0]),
        "the same round throughout"
    );
    no_key_in_the_logs(&r);
}

#[test]
fn when_b_cannot_apply_a_does_not_and_a_new_round_follows() {
    let r = run(|b| fast(b, 1), 2, 0, 1, None);
    let order = r.journal.order();
    assert_eq!(order.len(), 2, "{order:?}");
    assert_eq!((order[0].0, order[1].0), ('B', 'A'));
    assert_eq!(order[0].1, order[1].1);
    let a = r.a_log.events();
    assert_eq!(a[0]["event"], "failed");
    assert_eq!(a[0]["step"], "commit");
    assert!(a[0]["why"]
        .as_str()
        .unwrap()
        .contains("could not give the key"));
    assert_eq!(a[1]["event"], "applied");
    assert!(a[1]["round"].as_u64() > a[0]["round"].as_u64());
    let b = r.b_log.seen();
    assert!(
        b.contains(&("failed".to_string(), "apply here".to_string())),
        "{b:?}"
    );
    no_key_in_the_logs(&r);
}

#[test]
fn the_relay_out_of_reach_then_back() {
    let r = within(60, || {
        let journal = Arc::new(Journal::default());
        let (a_log, b_log) = (Lines::default(), Lines::default());
        // a port nothing listens on yet
        let port = {
            let l = TcpListener::bind("127.0.0.1:0").unwrap();
            l.local_addr().unwrap()
        };
        let (fake_a, log_a) = (Fake::new('A', &journal, 0), a_log.log());
        let a = thread::spawn(move || wgkey::renew(&fast(port, 1), &*fake_a, &log_a).unwrap());
        let waited = a_log.clone();
        while waited.seen().len() < 3 {
            thread::sleep(Duration::from_millis(10));
        }
        let listener = TcpListener::bind(port).unwrap();
        let (fake_b, log_b) = (Fake::new('B', &journal, 0), b_log.log());
        wgkey::serve(&listener, &*fake_b, &log_b, Some(1)).unwrap();
        a.join().unwrap();
        Run {
            journal,
            a_log,
            b_log,
        }
    });
    let a = r.a_log.seen();
    assert!(a.len() >= 4, "{a:?}");
    assert!(a[..a.len() - 1]
        .iter()
        .all(|(e, s)| e == "failed" && s == "connect"));
    assert_eq!(a.last().unwrap().0, "applied");
    let order = r.journal.order();
    assert_eq!(order.len(), 2);
    assert_eq!(order[0].1, order[1].1);
}

/// Between A and B: carries everything, except that on the first connection
/// B's "applied" is dropped and the connection cut.
fn loses_the_first_applied(l: TcpListener, to: SocketAddr, conns: u64) -> thread::JoinHandle<()> {
    thread::spawn(move || {
        for i in 0..conns {
            let (a, _) = l.accept().unwrap();
            let b = TcpStream::connect(to).unwrap();
            let (mut a_in, mut b_out) = (a.try_clone().unwrap(), b.try_clone().unwrap());
            let up = thread::spawn(move || {
                let _ = std::io::copy(&mut a_in, &mut b_out);
                let _ = b_out.shutdown(Shutdown::Write);
            });
            let mut from_b = BufReader::new(b.try_clone().unwrap());
            let mut a_out = a.try_clone().unwrap();
            let mut line = String::new();
            loop {
                line.clear();
                if from_b.read_line(&mut line).unwrap_or(0) == 0 {
                    break;
                }
                if i == 0 && line.contains("\"applied\"") {
                    break;
                }
                if a_out.write_all(line.as_bytes()).is_err() {
                    break;
                }
            }
            let _ = a.shutdown(Shutdown::Both);
            let _ = b.shutdown(Shutdown::Both);
            let _ = up.join();
        }
    })
}

/// B applied and its "applied" never reached A: the state of the Lean file's
/// first statement. A holds nothing new, runs a new round after the first of
/// the real waits, and the two are in step well inside the 54 seconds.
#[test]
fn when_bs_applied_is_lost_b_is_ahead_until_the_next_try() {
    let r = run(
        |relay| {
            let mut o = Renew::new(relay.to_string());
            o.rounds = Some(1);
            o
        },
        2,
        0,
        0,
        Some(loses_the_first_applied),
    );
    let order = r.journal.order();
    let sites: Vec<char> = order.iter().map(|(s, _)| *s).collect();
    assert_eq!(
        sites,
        vec!['B', 'B', 'A'],
        "A never applied the key it was not told of"
    );
    assert_ne!(order[0].1, order[1].1);
    assert_eq!(order[1].1, order[2].1);
    let apart = r.journal.when(2) - r.journal.when(0);
    assert!(
        apart >= RETRY_DELAYS[0],
        "the first wait was taken: {apart:?}"
    );
    assert!(
        apart < Duration::from_secs(UNSEEN_DIFFERENCE_S),
        "B was ahead for {apart:?}"
    );
    let a = r.a_log.events();
    assert_eq!(a[0]["event"], "failed");
    assert_eq!(a[0]["step"], "commit");
    assert_eq!(a[1]["event"], "applied");
    no_key_in_the_logs(&r);
}

// ── The program itself ──────────────────────────────────────────────────────

const PROGRAM: &str = env!("CARGO_BIN_EXE_pqtg-wgkey");

#[cfg(unix)]
#[test]
fn the_program_runs_two_rounds_between_two_commands() {
    let dir = std::env::temp_dir().join(format!("pqtg-wgkey-cli-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (at_a, at_b) = (dir.join("a.key"), dir.join("b.key"));
    let port = {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        l.local_addr().unwrap()
    };
    let keep = |path: &std::path::Path| format!("cat > {}", path.display());
    let mut b = Command::new(PROGRAM)
        .args(["serve", "--listen", &port.to_string(), "--rounds", "2"])
        .args(["--", "/bin/sh", "-c", &keep(&at_b)])
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    // wait until B says it listens (a connection to find out would count as
    // one of its two rounds)
    let mut from_b = BufReader::new(b.stdout.take().unwrap());
    let mut log_b = String::new();
    from_b.read_line(&mut log_b).unwrap();
    assert!(log_b.contains("\"listening\""), "{log_b}");
    let a = Command::new(PROGRAM)
        .args(["renew", "--relay", &port.to_string(), "--every", "1"])
        .args(["--rounds", "2", "--", "/bin/sh", "-c", &keep(&at_a)])
        .output()
        .unwrap();
    assert!(a.status.success(), "{}", String::from_utf8_lossy(&a.stderr));
    from_b.read_to_string(&mut log_b).unwrap();
    assert!(b.wait().unwrap().success());

    let key_a = std::fs::read_to_string(&at_a).unwrap();
    let key_b = std::fs::read_to_string(&at_b).unwrap();
    assert_eq!(key_a, key_b, "both commands were given the same key last");
    assert_eq!(key_a.trim_end().len(), 44, "32 bytes in base64");
    assert!(key_a.ends_with('\n'));

    let log_a = String::from_utf8(a.stdout).unwrap();
    assert!(!log_a.contains(key_a.trim_end()) && !log_b.contains(key_a.trim_end()));
    let tags = |log: &str| -> Vec<String> {
        log.lines()
            .map(|l| serde_json::from_str::<serde_json::Value>(l).unwrap())
            .filter(|e| e["event"] == "applied")
            .map(|e| e["tag"].as_str().unwrap().to_string())
            .collect()
    };
    assert_eq!(tags(&log_a).len(), 2);
    assert_eq!(tags(&log_a), tags(&log_b), "the same tags, round by round");

    // `tag` says which key a WireGuard holds, without showing it
    let mut tag = Command::new(PROGRAM)
        .arg("tag")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    tag.stdin
        .take()
        .unwrap()
        .write_all(key_a.as_bytes())
        .unwrap();
    let out = tag.wait_with_output().unwrap();
    assert_eq!(
        String::from_utf8(out.stdout).unwrap().trim_end(),
        tags(&log_a)[1]
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_program_refuses_what_it_should() {
    let run = |args: &[&str]| {
        let o = Command::new(PROGRAM).args(args).output().unwrap();
        (
            o.status.code(),
            String::from_utf8_lossy(&o.stderr).to_string(),
        )
    };
    // B listens on the loopback address unless told otherwise
    let (code, why) = run(&["serve", "--listen", "0.0.0.0:1", "--", "true"]);
    assert_eq!(code, Some(1));
    assert!(why.contains("not a loopback address"), "{why}");
    // mistakes on the command line: exit code 2 and the usage
    let peer = &("A".repeat(43) + "=");
    for bad in [
        &[][..],
        &["renew"],
        &["renew", "--relay", "127.0.0.1:1"],
        &["renew", "--relay", "127.0.0.1:1", "--wg", "wg0"],
        &[
            "renew",
            "--relay",
            "127.0.0.1:1",
            "--wg",
            "wg0",
            "--peer",
            "not a key",
        ],
        &[
            "renew",
            "--relay",
            "127.0.0.1:1",
            "--wg",
            "-x",
            "--peer",
            peer,
        ],
        &[
            "renew",
            "--relay",
            "127.0.0.1:1",
            "--wg",
            "wg0; id",
            "--peer",
            peer,
        ],
        &[
            "renew",
            "--relay",
            "127.0.0.1:1",
            "--wg",
            "wg0",
            "--peer",
            peer,
            "--",
            "true",
        ],
        &[
            "renew",
            "--relay",
            "127.0.0.1:1",
            "--every",
            "0",
            "--",
            "true",
        ],
        &["renew", "--listen", "127.0.0.1:1", "--", "true"],
        &["serve", "--relay", "127.0.0.1:1", "--", "true"],
        &["serve", "--listen", "nowhere", "--", "true"],
        &["serve", "--listen", "127.0.0.1:1", "--"],
        &[
            "serve",
            "--listen",
            "127.0.0.1:1",
            "--nonsense",
            "--",
            "true",
        ],
        &["tag", "extra"],
    ] {
        let (code, why) = run(bad);
        assert_eq!(code, Some(2), "{bad:?}: {why}");
        assert!(
            why.contains("pqtg-wgkey renew --relay"),
            "{bad:?}: no usage"
        );
    }
}
