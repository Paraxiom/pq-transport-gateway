//! `pqtg-wgkey`: gives WireGuard its preshared key through the gateway's
//! relay, and renews it. The rounds, their order and their limits are in
//! `pq_qkd_proxy::wgkey`; how to set it up at two sites is in
//! `docs/WIREGUARD-KEY.md`.

use anyhow::{bail, Context, Result};
use base64::{engine::general_purpose::STANDARD as B64, Engine as _};
use pq_qkd_proxy::wgkey::{self, ApplyCommand, Key, Log, Renew, KEY_LEN};
use std::io::Read;
use std::net::{SocketAddr, TcpListener};
use std::process::ExitCode;
use std::time::Duration;
use zeroize::Zeroizing;

const USAGE: &str = "\
pqtg-wgkey renew --relay ADDRESS [--every SECONDS] [--rounds N] [--log FILE] APPLY
    Site A. Draws a key, sends it to the other site through the local relay
    client at ADDRESS, and gives it to WireGuard after the other site did.
    One round at start, then one every SECONDS (60 by default).

pqtg-wgkey serve --listen ADDRESS [--rounds N] [--log FILE] APPLY
    Site B. Listens where the relay server delivers, on the loopback address
    (--listen-beyond-loopback lifts that, see docs/WIREGUARD-KEY.md), and
    gives each key to WireGuard first.

pqtg-wgkey tag
    Reads a key in base64 on its standard input and prints its tag, the
    eight hex digits the two sites log. To compare with what WireGuard holds.

APPLY says how the key is given to WireGuard, one of:
    --wg INTERFACE --peer PUBLIC_KEY
        runs: wg set INTERFACE peer PUBLIC_KEY preshared-key /dev/stdin
    -- PROGRAM [ARGUMENT ...]
        runs it. Either way the key arrives in base64 on the program's
        standard input, never on a command line.";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) if e.is::<Usage>() => {
            eprintln!("{e}\n\n{USAGE}");
            ExitCode::from(2)
        }
        Err(e) => {
            eprintln!("pqtg-wgkey: {e:#}");
            ExitCode::FAILURE
        }
    }
}

/// A mistake on the command line, as opposed to something that failed.
#[derive(Debug)]
struct Usage(String);
impl std::fmt::Display for Usage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Usage {}

fn usage<T>(text: impl Into<String>) -> Result<T> {
    Err(Usage(text.into()).into())
}

fn run(args: &[String]) -> Result<()> {
    match args.first().map(String::as_str) {
        Some("renew") => {
            let o = Options::parse(&args[1..])?;
            let Some(relay) = o.relay else {
                return usage("renew needs --relay ADDRESS");
            };
            if o.listen.is_some() || o.beyond_loopback {
                return usage("--listen belongs to serve");
            }
            let mut renew = Renew::new(relay);
            renew.every = o.every.unwrap_or(renew.every);
            renew.rounds = o.rounds;
            wgkey::renew(&renew, &o.apply, &o.log)
        }
        Some("serve") => {
            let o = Options::parse(&args[1..])?;
            let Some(listen) = o.listen else {
                return usage("serve needs --listen ADDRESS");
            };
            if o.relay.is_some() || o.every.is_some() {
                return usage("--relay and --every belong to renew");
            }
            let addr: SocketAddr = listen
                .parse()
                .map_err(|_| Usage(format!("--listen {listen:?} is not an address and a port")))?;
            if !addr.ip().is_loopback() && !o.beyond_loopback {
                bail!(
                    "{addr} is not a loopback address. Whoever reaches this port can give \
                     WireGuard a key, so only the relay server may reach it. If the relay \
                     server runs elsewhere and the path to here is closed to everyone else, \
                     say --listen-beyond-loopback"
                );
            }
            let listener =
                TcpListener::bind(addr).with_context(|| format!("cannot listen on {addr}"))?;
            wgkey::serve(&listener, &o.apply, &o.log, o.rounds)
        }
        Some("tag") if args.len() == 1 => {
            let mut text = Zeroizing::new(String::new());
            std::io::stdin().read_to_string(&mut text)?;
            println!("{}", Key::from_base64(text.trim())?.tag());
            Ok(())
        }
        Some("--help") | Some("-h") | Some("help") => {
            println!("{USAGE}");
            Ok(())
        }
        _ => usage("pqtg-wgkey takes renew, serve or tag"),
    }
}

struct Options {
    relay: Option<String>,
    listen: Option<String>,
    beyond_loopback: bool,
    every: Option<Duration>,
    rounds: Option<u64>,
    apply: ApplyCommand,
    log: Log,
}

impl Options {
    fn parse(args: &[String]) -> Result<Self> {
        let (mut relay, mut listen, mut every, mut rounds) = (None, None, None, None);
        let (mut wg, mut peer, mut log_path, mut command) = (None, None, None, None);
        let mut beyond_loopback = false;
        let mut it = args.iter();
        while let Some(arg) = it.next() {
            let mut value = |name: &str| -> Result<String> {
                it.next()
                    .cloned()
                    .ok_or_else(|| Usage(format!("{name} needs a value")).into())
            };
            match arg.as_str() {
                "--relay" => relay = Some(value("--relay")?),
                "--listen" => listen = Some(value("--listen")?),
                "--listen-beyond-loopback" => beyond_loopback = true,
                "--every" => {
                    let text = value("--every")?;
                    let s: u64 = text
                        .parse()
                        .ok()
                        .filter(|s| (1..=86_400).contains(s))
                        .ok_or_else(|| {
                            Usage(format!(
                                "--every takes seconds, from 1 to 86400, got {text:?}"
                            ))
                        })?;
                    every = Some(Duration::from_secs(s));
                }
                "--rounds" => {
                    let text = value("--rounds")?;
                    rounds =
                        Some(text.parse::<u64>().ok().filter(|n| *n > 0).ok_or_else(|| {
                            Usage(format!(
                                "--rounds takes a whole number above 0, got {text:?}"
                            ))
                        })?);
                }
                "--wg" => wg = Some(value("--wg")?),
                "--peer" => peer = Some(value("--peer")?),
                "--log" => log_path = Some(value("--log")?),
                "--" => {
                    command = Some(it.by_ref().cloned().collect::<Vec<String>>());
                    break;
                }
                other => return usage(format!("pqtg-wgkey does not take {other:?}")),
            }
        }
        let argv = match (wg, peer, command) {
            (Some(interface), Some(peer), None) => wg_set(&interface, &peer)?,
            (None, None, Some(command)) if !command.is_empty() => command,
            _ => {
                return usage(
                    "say how the key is given to WireGuard: --wg INTERFACE --peer PUBLIC_KEY, \
                     or -- PROGRAM [ARGUMENT ...], and not both",
                )
            }
        };
        let log = match log_path {
            None => Log::to(Box::new(std::io::stdout())),
            Some(path) => Log::to(Box::new(
                std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(&path)
                    .with_context(|| format!("cannot write the log {path:?}"))?,
            )),
        };
        Ok(Options {
            relay,
            listen,
            beyond_loopback,
            every,
            rounds,
            apply: ApplyCommand::new(argv)?,
            log,
        })
    }
}

/// The `wg` command that reads a preshared key on its standard input. The
/// two names are checked, since they end on a command line.
fn wg_set(interface: &str, peer: &str) -> Result<Vec<String>> {
    let plain = |c: char| c.is_ascii_alphanumeric() || "_=+.-".contains(c);
    if interface.is_empty()
        || interface.len() > 15
        || interface.starts_with('-')
        || !interface.chars().all(plain)
    {
        return usage(format!(
            "--wg {interface:?} is not the name of an interface"
        ));
    }
    let public = B64
        .decode(peer.as_bytes())
        .map_err(|_| anyhow::Error::from(Usage(format!("--peer {peer:?} is not base64"))))?;
    if public.len() != KEY_LEN {
        return usage(format!("--peer {peer:?} is not a WireGuard public key"));
    }
    Ok([
        "wg",
        "set",
        interface,
        "peer",
        peer,
        "preshared-key",
        "/dev/stdin",
    ]
    .map(String::from)
    .to_vec())
}
