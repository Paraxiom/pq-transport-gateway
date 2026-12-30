//! The console: a page that shows what a gateway is doing.
//!
//! `pq-qkd-proxy --console [--listen ADDRESS:PORT]`
//!
//! It is a second process beside the gateway, and it only reads: the
//! gateway's configuration, for the path of its audit log, and that log.
//! It holds no key of the gateway, opens no key store, talks to no key
//! manager and sends the gateway nothing. Everything on the page is in the
//! audit log, so the page shows nothing a reader of that file could not
//! see, and never a key. Whoever took over the page or the browser that
//! shows it would have taken over a view, and nothing of the gateway.
//!
//! What it shows covers the gateway's last start. The page asks for
//! `/state.json` every two seconds.
//!
//! The page opens on an overview: a sentence that says what is being read,
//! a card for the gateway (the last key its key manager gave or a later
//! alarm, its counts, its last refusal) and, under it, the latest session
//! of each client told in numbered steps. The steps are built by the page
//! from one row per session that [`summarize`] ties together by the peer's
//! address: the key from the key manager that was mixed in, the keys
//! delivered, the alarms raised for it.
//!
//! `--site NAME --peer NAME=LOG` puts a second gateway on the same page: a
//! second card, read from that gateway's audit log by this process, on this
//! machine. It is for two gateways whose logs one machine can read, a bench
//! or a demonstration; nothing is fetched from another site. The page says
//! only what each gateway's log shows: the link between two key managers is
//! not seen from it.
//!
//! The page is in English or in French (the EN and FR buttons, or `+fr` at
//! the end of the address). The French is the page's own: two lists in its
//! script, one of the page's words and one of the sentences that come from
//! the log, the gateway's reasons for a refusal among them. The state this
//! module answers with is the same in both, in English, as the log is. What
//! has no line in the lists is shown as it was written: an alarm's record,
//! what a malformed hello or a refused offer was told, a reason of an
//! earlier wire version, the words of a network assessment. A test below
//! fails when a text of the page or a sentence built here has no French.
//!
//! What stands between the page and someone else:
//!
//! - **An access key.** At each start the console draws 32 random bytes and
//!   prints the page's address with them (`#key=...`). The state and the
//!   inventory are answered only to a request that carries the key; the
//!   page itself, which holds no data, is answered to anyone.
//! - **The `Host` of a request must be the console's own address.** A web
//!   site that points a name at this machine to read the page through the
//!   viewer's browser (DNS rebinding) is refused.
//! - **The page runs no code but its own.** Its script and its style are
//!   two files of this binary; the policy sent with every answer allows
//!   nothing inline and nothing from elsewhere, and every value from the
//!   log is written as text. A refusal reason that an attacker chose (it is
//!   in the log) cannot become markup or script.
//! - **GET for five paths and nothing else**, at most 8 kB of a request
//!   read, 16 requests at once, 10 seconds each.
//!
//! What does not: the page is served over plain HTTP. On 127.0.0.1 (the
//! default) nothing leaves the machine. On another address, the key and
//! the page cross the network in clear, and someone on that network can
//! read both: prefer an SSH tunnel to 127.0.0.1, or `--hud`, which opens
//! no port at all.
//!
//! The page does not check the log's hash chain or its signatures:
//! `--verify-audit-log` does. A line someone edited would be shown as
//! written.

use anyhow::{anyhow, bail, Context, Result};
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::io::{Read, Seek, SeekFrom};
use std::net::SocketAddr;
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

pub const USAGE: &str = "\
usage:
  pq-qkd-proxy --console [--listen ADDRESS:PORT] [--network FILE]
                         [--site NAME [--peer NAME=LOG]] [--label ADDRESS=NAME]...
                         [--key-manager NAME] [--application FILE]
      a page that shows what the gateway is doing, read from its audit log
      ADDRESS:PORT: where the page is served; 127.0.0.1:8480 unless given
      FILE: the assessment of a network scan (paraxiom-cbom assess --json),
            shown in the inventory beside the gateway's own
      --site NAME: what the page calls this gateway's site
      --peer NAME=LOG: a second gateway shown beside this one, by its site's
            name and the path of its audit log, read on this machine
      --label ADDRESS=NAME: what the diagram calls the place a client comes
            from, by the IP address the gateway sees it at (up to 16)
      --key-manager NAME: what the diagram calls this gateway's key manager
      --application FILE: what the application behind the tunnel last
            received, as that application wrote it for display: a JSON file
            with title, lines and received; shown as written
      It prints the page's address with an access key, new at each start.
      The page is in English or French: its EN and FR buttons, or +fr at
      the end of the address.
      On another address than this machine's own, the page and the key
      cross the network in clear: prefer an SSH tunnel, or --hud";

pub const DEFAULT_LISTEN: &str = "127.0.0.1:8480";
/// The most of the log read for one answer: its last bytes.
const MAX_LOG_BYTES: u64 = 32 * 1024 * 1024;
/// How many of the latest events, refusals and alarms the page lists.
const LISTED: usize = 40;

/// `--console`, as the command line asked for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsoleCommand {
    pub listen: SocketAddr,
    /// The assessment of a network scan to show, when one is given.
    pub network: Option<String>,
    /// What the page calls this gateway's site, when a name is given.
    pub site: Option<String>,
    /// A second gateway to show beside this one: its site's name and the
    /// path of its audit log.
    pub peer: Option<(String, String)>,
    /// What the diagram calls the place a client comes from, by IP address.
    pub labels: Vec<(String, String)>,
    /// What the diagram calls this gateway's key manager.
    pub key_manager: Option<String>,
    /// A file the application behind the tunnel writes for display.
    pub application: Option<String>,
}

fn refused(what: &str) -> anyhow::Error {
    anyhow!("--console {what}\n{USAGE}")
}

/// A site's name as the page will show it: 1 to 40 characters, none of
/// them a control character.
fn site_name(given: &str) -> Result<String> {
    let name = given.trim();
    if name.is_empty() || name.chars().count() > 40 || name.chars().any(char::is_control) {
        return Err(refused(&format!(
            "takes a site's name of 1 to 40 printable characters, not {given:?}"
        )));
    }
    Ok(name.to_string())
}

/// Reads the command line after the program's name. `Ok(None)`: this is
/// not the console command.
pub fn parse(args: &[String]) -> Result<Option<ConsoleCommand>> {
    if args.first().map(String::as_str) != Some("--console") {
        return Ok(None);
    }
    let mut listen: Option<SocketAddr> = None;
    let mut network: Option<String> = None;
    let mut site: Option<String> = None;
    let mut peer: Option<(String, String)> = None;
    let mut labels: Vec<(String, String)> = Vec::new();
    let mut key_manager: Option<String> = None;
    let mut application: Option<String> = None;
    let mut rest = args[1..].iter();
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "--network" => {
                let value = rest
                    .next()
                    .ok_or_else(|| refused("--network needs a file"))?;
                if network.replace(value.clone()).is_some() {
                    return Err(refused("takes --network once"));
                }
            }
            "--listen" => {
                let value = rest
                    .next()
                    .ok_or_else(|| refused("--listen needs a value"))?;
                if listen.is_some() {
                    return Err(refused("takes --listen once"));
                }
                listen = Some(value.parse().map_err(|_| {
                    refused(&format!("--listen takes ADDRESS:PORT, not {value:?}"))
                })?);
            }
            "--site" => {
                let value = rest.next().ok_or_else(|| refused("--site needs a name"))?;
                if site.replace(site_name(value)?).is_some() {
                    return Err(refused("takes --site once"));
                }
            }
            "--peer" => {
                let value = rest
                    .next()
                    .ok_or_else(|| refused("--peer needs NAME=LOG"))?;
                let (name, log) = value
                    .split_once('=')
                    .filter(|(_, log)| !log.trim().is_empty())
                    .ok_or_else(|| refused(&format!("--peer takes NAME=LOG, not {value:?}")))?;
                if peer.replace((site_name(name)?, log.to_string())).is_some() {
                    return Err(refused("takes --peer once"));
                }
            }
            "--label" => {
                let value = rest
                    .next()
                    .ok_or_else(|| refused("--label needs ADDRESS=NAME"))?;
                let (address, name) = value.split_once('=').ok_or_else(|| {
                    refused(&format!("--label takes ADDRESS=NAME, not {value:?}"))
                })?;
                let address: std::net::IpAddr = address.trim().parse().map_err(|_| {
                    refused(&format!("--label takes an IP address, not {address:?}"))
                })?;
                if labels.len() == 16 || labels.iter().any(|(a, _)| *a == address.to_string()) {
                    return Err(refused("takes up to 16 --label, one for an address"));
                }
                labels.push((address.to_string(), site_name(name)?));
            }
            "--key-manager" => {
                let value = rest
                    .next()
                    .ok_or_else(|| refused("--key-manager needs a name"))?;
                let name = value.trim();
                if name.is_empty()
                    || name.chars().count() > 80
                    || name.chars().any(char::is_control)
                {
                    return Err(refused(
                        "--key-manager takes a name of 1 to 80 printable characters",
                    ));
                }
                if key_manager.replace(name.to_string()).is_some() {
                    return Err(refused("takes --key-manager once"));
                }
            }
            "--application" => {
                let value = rest
                    .next()
                    .ok_or_else(|| refused("--application needs a file"))?;
                if application.replace(value.clone()).is_some() {
                    return Err(refused("takes --application once"));
                }
            }
            other => return Err(refused(&format!("does not take {other:?}"))),
        }
    }
    // Two gateways on one page are told apart by their sites' names.
    if let Some((other, _)) = &peer {
        match &site {
            None => return Err(refused("--peer needs --site: two sites, two names")),
            Some(own) if own == other => {
                return Err(refused("--site and --peer name the same site"))
            }
            Some(_) => {}
        }
    }
    let listen = match listen {
        Some(l) => l,
        None => DEFAULT_LISTEN.parse().expect("a literal address"),
    };
    Ok(Some(ConsoleCommand {
        listen,
        network,
        site,
        peer,
        labels,
        key_manager,
        application,
    }))
}

// ── From the log's lines to what the page shows: a pure function ─────────

fn text<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::as_str).unwrap_or("")
}

#[derive(Default)]
struct ClientRow {
    profile: String,
    keys: u64,
    may_ask_qkd: bool,
    registered: bool,
    sessions: u64,
    keys_delivered: u64,
    rate_limited: u64,
    last: Option<Value>,
}

/// One line of the feed: when, what kind, and one sentence.
fn feed_line(entry: &Value, peers: &BTreeMap<String, String>) -> Option<Value> {
    let d = &entry["details"];
    let who = |d: &Value| {
        let peer = text(d, "peer_address");
        match peers.get(peer) {
            Some(client) => format!("{client} ({peer})"),
            None => peer.to_string(),
        }
    };
    let (kind, line) = match text(entry, "event_type") {
        "startup" => (
            "start",
            format!(
                "gateway {} started on {}",
                text(d, "version"),
                text(d, "listen_address")
            ),
        ),
        "session" => (
            "session",
            format!(
                "{} agreed a session: {}, {}",
                who(d),
                text(d, "suite"),
                if text(d, "key_mode") == "Hybrid" {
                    "with a key from the key manager"
                } else {
                    "post-quantum only"
                }
            ),
        ),
        "key_delivered" => (
            "key",
            format!("{} was delivered key {}", who(d), text(d, "key_id")),
        ),
        "qkd_key_used" => (
            "key",
            format!(
                "a key from the key manager was mixed into the session of {}",
                who(d)
            ),
        ),
        "auth_failure" => (
            "refused",
            format!("{} refused: {}", who(d), text(d, "reason")),
        ),
        "rate_limited" => (
            "refused",
            format!(
                "{} went over its limit of {} {} a minute",
                text(d, "client_key"),
                d["limit_per_minute"],
                text(d, "what")
            ),
        ),
        "tunnel_open" => (
            "tunnel",
            format!(
                "tunnel open with {} (client {})",
                text(d, "peer_address"),
                text(d, "client")
            ),
        ),
        "tunnel_closed" => (
            "tunnel",
            match (
                d["bytes_from_client"].as_u64(),
                d["bytes_to_client"].as_u64(),
            ) {
                (Some(up), Some(down)) => format!(
                    "tunnel with {} closed: {up} bytes from it, {down} bytes to it",
                    text(d, "peer_address")
                ),
                _ => format!(
                    "tunnel with {} ended: {}",
                    text(d, "peer_address"),
                    text(d, "error")
                ),
            },
        ),
        "tunnel_refused" => (
            "refused",
            format!(
                "tunnel refused to {}: {}",
                text(d, "peer_address"),
                text(d, "reason")
            ),
        ),
        "alarm" => ("alarm", format!("alarm: {}", text(d, "kind"))),
        "signing_fault" => ("alarm", "a signing fault: the gateway stops".to_string()),
        "error" => (
            "alarm",
            format!("error in {}: {}", text(d, "context"), text(d, "error")),
        ),
        _ => return None,
    };
    Some(json!({ "time": text(entry, "timestamp"), "kind": kind, "text": line }))
}

/// What the page shows, from the log's lines in order. Lines that are not
/// JSON objects are counted and passed over. Only the lines from the last
/// `startup` on are used.
pub fn summarize<'a>(lines: impl Iterator<Item = &'a str>) -> Value {
    let mut entries: Vec<Value> = Vec::new();
    let mut unread = 0u64;
    for line in lines.filter(|l| !l.trim().is_empty()) {
        match serde_json::from_str::<Value>(line) {
            Ok(v) if v.is_object() => {
                let after_segment_start =
                    entries.len() == 1 && text(&entries[0], "event_type") == "segment_start";
                match text(&v, "event_type") {
                    "segment_start" => entries.clear(),
                    "startup" if !after_segment_start => entries.clear(),
                    _ => {}
                }
                entries.push(v);
            }
            _ => unread += 1,
        }
    }

    let mut gateway = Map::new();
    let mut clients: BTreeMap<String, ClientRow> = BTreeMap::new();
    let mut today_keys = 0u64;
    let mut peers: BTreeMap<String, String> = BTreeMap::new();
    let mut feed: Vec<Value> = Vec::new();
    let mut refusals: Vec<Value> = Vec::new();
    let mut alarms: Vec<Value> = Vec::new();
    let (mut sessions, mut hybrid, mut key_requests, mut qkd_keys) = (0u64, 0u64, 0u64, 0u64);
    let (mut refused_count, mut alarm_count, mut connections) = (0u64, 0u64, 0u64);
    let mut suites: BTreeMap<String, u64> = BTreeMap::new();
    // One row per session agreed, with what the log ties to it by the
    // peer's address: the key from the key manager that was mixed in (its
    // line comes before the session's), the keys delivered in it, and the
    // alarms raised for it (before or after its line).
    let mut session_rows: Vec<Value> = Vec::new();
    let mut session_of: BTreeMap<String, usize> = BTreeMap::new();
    let mut key_before: BTreeMap<String, String> = BTreeMap::new();
    let mut alarms_before: BTreeMap<String, Vec<String>> = BTreeMap::new();
    // One row per tunnel the gateway's tunnel server opened (relay mode),
    // closed by the line that names the same peer address.
    let mut tunnel_rows: Vec<Value> = Vec::new();
    let mut tunnel_of: BTreeMap<String, usize> = BTreeMap::new();
    let mut last_seq: Option<u64> = None;
    let mut last_time = String::new();

    for e in &entries {
        let d = &e["details"];
        if let Some(seq) = e["seq"].as_u64() {
            last_seq = Some(seq);
        }
        if !text(e, "timestamp").is_empty() {
            last_time = text(e, "timestamp").to_string();
        }
        match text(e, "event_type") {
            "startup" => {
                gateway.insert("version".into(), json!(text(d, "version")));
                gateway.insert("listen".into(), json!(text(d, "listen_address")));
                gateway.insert("started".into(), json!(text(e, "timestamp")));
            }
            "wire4_ready" => {
                gateway.insert("install_id".into(), json!(text(d, "install_id")));
                gateway.insert("handshake_keys".into(), d["handshake_keys"].clone());
            }
            "policy_loaded" => {
                // One line at the start and one at each reload of the
                // clients' file: the last one says who is let in now. A
                // client an earlier line had and this one has not keeps its
                // row, for what it did, and is no longer registered.
                for row in clients.values_mut() {
                    row.registered = false;
                    row.keys = 0;
                    row.may_ask_qkd = false;
                }
                gateway.insert("versions".into(), d["versions"].clone());
                today_keys = d["today"].as_array().map_or(0, |a| a.len() as u64);
                gateway.insert(
                    "lines_refused".into(),
                    json!(d["next"]["refused"].as_array().map_or(0, Vec::len)),
                );
                for c in d["next"]["clients"]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or_default()
                {
                    let keys = c["keys"].as_array().map(Vec::as_slice).unwrap_or_default();
                    let row = clients.entry(text(c, "name").to_string()).or_default();
                    row.registered = true;
                    row.profile = text(c, "profile").to_string();
                    row.keys = keys.len() as u64;
                    row.may_ask_qkd = keys
                        .iter()
                        .any(|k| k["sae_ids"].as_array().is_some_and(|a| !a.is_empty()));
                }
            }
            "connection" => {
                connections += 1;
                // A new connection from an address: nothing of an earlier
                // one from the same address is its own.
                let peer = text(d, "peer_address");
                session_of.remove(peer);
                key_before.remove(peer);
                alarms_before.remove(peer);
            }
            "session" => {
                sessions += 1;
                let peer = text(d, "peer_address").to_string();
                session_rows.push(json!({
                    "time": text(e, "timestamp"),
                    "client": text(d, "client"),
                    "peer": peer,
                    "suite": text(d, "suite"),
                    "key_mode": text(d, "key_mode"),
                    "key_manager_key": key_before.remove(&peer),
                    "keys_delivered": 0,
                    "alarms": alarms_before.remove(&peer).unwrap_or_default(),
                }));
                session_of.insert(peer, session_rows.len() - 1);
                let is_hybrid = text(d, "key_mode") == "Hybrid";
                hybrid += u64::from(is_hybrid);
                *suites.entry(text(d, "suite").to_string()).or_default() += 1;
                peers.insert(
                    text(d, "peer_address").to_string(),
                    text(d, "client").to_string(),
                );
                let row = clients.entry(text(d, "client").to_string()).or_default();
                row.sessions += 1;
                row.last = Some(json!({
                    "time": text(e, "timestamp"),
                    "suite": text(d, "suite"),
                    "key_mode": text(d, "key_mode"),
                    "wire": text(d, "wire"),
                }));
            }
            "key_delivered" => {
                key_requests += 1;
                if let Some(client) = peers.get(text(d, "peer_address")) {
                    clients.entry(client.clone()).or_default().keys_delivered += 1;
                }
                if let Some(row) = session_of
                    .get(text(d, "peer_address"))
                    .and_then(|i| session_rows.get_mut(*i))
                {
                    row["keys_delivered"] = json!(row["keys_delivered"].as_u64().unwrap_or(0) + 1);
                }
            }
            "qkd_key_used" => {
                qkd_keys += 1;
                key_before.insert(
                    text(d, "peer_address").to_string(),
                    text(d, "qkd_key_id").to_string(),
                );
            }
            "auth_failure" | "tunnel_refused" => {
                refused_count += 1;
                refusals.push(json!({
                    "time": text(e, "timestamp"),
                    "peer": text(d, "peer_address"),
                    "reason": text(d, "reason"),
                }));
            }
            "tunnel_open" => {
                let peer = text(d, "peer_address").to_string();
                tunnel_rows.push(json!({
                    "time": text(e, "timestamp"),
                    "peer": peer,
                    "client": text(d, "client"),
                    "wire": text(d, "wire"),
                    "key_exchange": text(d, "key_exchange"),
                    "signature": text(d, "signature"),
                    // The suite, for a tunnel opened under wire 4.0.
                    "suite": d["suite"].clone(),
                    "open": true,
                    "closed": Value::Null,
                    "bytes_from_client": Value::Null,
                    "bytes_to_client": Value::Null,
                    "error": Value::Null,
                }));
                tunnel_of.insert(peer, tunnel_rows.len() - 1);
            }
            "tunnel_closed" => {
                if let Some(row) = tunnel_of
                    .remove(text(d, "peer_address"))
                    .and_then(|i| tunnel_rows.get_mut(i))
                {
                    row["open"] = json!(false);
                    row["closed"] = json!(text(e, "timestamp"));
                    row["bytes_from_client"] = d["bytes_from_client"].clone();
                    row["bytes_to_client"] = d["bytes_to_client"].clone();
                    row["error"] = d["error"].clone();
                }
            }
            "rate_limited" => {
                refused_count += 1;
                let name = text(d, "client_key")
                    .trim_start_matches("client:")
                    .to_string();
                if let Some(row) = clients.get_mut(&name) {
                    row.rate_limited += 1;
                }
                refusals.push(json!({
                    "time": text(e, "timestamp"),
                    "peer": text(d, "peer_address"),
                    "reason": format!(
                        "{} went over its limit of {} {} a minute",
                        text(d, "client_key"), d["limit_per_minute"], text(d, "what")
                    ),
                }));
            }
            "alarm" | "signing_fault" | "error" => {
                alarm_count += 1;
                let (peer, kind) = (text(d, "peer_address"), text(d, "kind"));
                if text(e, "event_type") == "alarm" && !peer.is_empty() {
                    match session_of.get(peer).and_then(|i| session_rows.get_mut(*i)) {
                        Some(row) => {
                            if let Some(list) = row["alarms"].as_array_mut() {
                                list.push(json!(kind));
                            }
                        }
                        None => alarms_before
                            .entry(peer.to_string())
                            .or_default()
                            .push(kind.to_string()),
                    }
                }
                alarms.push(json!({
                    "time": text(e, "timestamp"),
                    "kind": if text(e, "event_type") == "alarm" { text(d, "kind") } else { text(e, "event_type") },
                    "details": d,
                }));
            }
            _ => {}
        }
        if let Some(line) = feed_line(e, &peers) {
            feed.push(line);
        }
    }

    let latest = |mut v: Vec<Value>| {
        let skip = v.len().saturating_sub(LISTED);
        v.drain(..skip);
        v.reverse();
        v
    };
    json!({
        "gateway": gateway,
        "started": !gateway_is_empty(&entries),
        "totals": {
            "connections": connections,
            "sessions": sessions,
            "sessions_hybrid": hybrid,
            "sessions_pqc_only": sessions - hybrid,
            "keys_delivered": key_requests,
            "key_manager_keys_mixed": qkd_keys,
            "refused": refused_count,
            "alarms": alarm_count,
            "suites": suites,
            "clients_of_earlier_versions": today_keys,
            "tunnels": tunnel_rows.len(),
            "tunnels_open": tunnel_of.len(),
        },
        "clients": clients.iter().map(|(name, r)| json!({
            "name": name,
            "registered": r.registered,
            "profile": r.profile,
            "keys": r.keys,
            "may_ask_key_manager": r.may_ask_qkd,
            "sessions": r.sessions,
            "keys_delivered": r.keys_delivered,
            "rate_limited": r.rate_limited,
            "last": r.last,
        })).collect::<Vec<_>>(),
        "sessions": latest(session_rows),
        "tunnels": latest(tunnel_rows),
        "refusals": latest(refusals),
        "alarms": latest(alarms),
        "feed": latest(feed),
        "inventory": inventory(&entries, &suites, sessions),
        "traffic": latest(traffic(&entries)),
        "log": {
            "lines": entries.len(),
            "lines_not_read": unread,
            "last_seq": last_seq,
            "last_time": last_time,
        },
    })
}

// ── What each link carried ───────────────────────────────────────────────

/// The messages of each link, in the log's order, as the gateway recorded
/// them. It is a reading of the log, not a capture of the wire: one line
/// per message the log implies, with who sent it, whether someone on the
/// path could read it, and its size where the log has one.
///
/// `seen`: "clear" (signed and readable by anyone on the path), "sealed"
/// (AES-256-GCM under the session's keys: ciphertext on the path) or
/// "local" (between the gateway and the key manager on the same machine).
/// A key is named by its identifier and its length. Its bytes are not in
/// the log and are never shown.
fn traffic(entries: &[Value]) -> Vec<Value> {
    let mut out = Vec::new();
    let mut peers: BTreeMap<String, String> = BTreeMap::new();
    let who = |peers: &BTreeMap<String, String>, peer: &str| {
        peers.get(peer).cloned().unwrap_or_else(|| peer.to_string())
    };
    let size = |v: &Value| v.as_u64().filter(|n| *n > 0);
    for e in entries {
        let d = &e["details"];
        let peer = text(d, "peer_address");
        let mut put = |link: &str,
                       from: String,
                       to: String,
                       name: &str,
                       seen: &str,
                       bytes: Option<u64>,
                       detail: String| {
            out.push(json!({
                "time": text(e, "timestamp"), "link": link, "from": from, "to": to,
                "name": name, "seen": seen, "bytes": bytes, "detail": detail,
            }));
        };
        match text(e, "event_type") {
            "session" => {
                peers.insert(peer.to_string(), text(d, "client").to_string());
                let client = text(d, "client").to_string();
                put(
                    "clients",
                    client.clone(),
                    "gateway".into(),
                    "ClientHello",
                    "clear",
                    size(&d["client_hello_bytes"]),
                    "signed by the client: suites offered, a key share, its public key, the time"
                        .into(),
                );
                put(
                    "clients",
                    "gateway".into(),
                    client,
                    "ServerHello",
                    "clear",
                    size(&d["server_hello_bytes"]),
                    format!(
                        "signed by the gateway: suite {} chosen, {}",
                        text(d, "suite"),
                        if text(d, "key_mode") == "Hybrid" {
                            "the identifier of a key at the key manager"
                        } else {
                            "no key from the key manager"
                        }
                    ),
                );
            }
            "qkd_key_used" => put(
                "key-manager",
                "key manager".into(),
                "gateway".into(),
                "key for a session",
                "local",
                None,
                format!(
                    "key {} mixed into the session's keys; its bytes are never shown",
                    text(d, "qkd_key_id")
                ),
            ),
            "key_request" => put(
                "clients",
                who(&peers, peer),
                "gateway".into(),
                "KeyRequest",
                "sealed",
                None,
                format!("asks for a key of {} bytes", d["size"]),
            ),
            "key_delivered" => {
                put(
                    "key-manager",
                    "key manager".into(),
                    "gateway".into(),
                    "key to deliver",
                    "local",
                    None,
                    format!(
                        "key {} ({} bytes); its bytes are never shown",
                        text(d, "key_id"),
                        d["key_bytes"]
                    ),
                );
                put(
                    "clients",
                    "gateway".into(),
                    who(&peers, peer),
                    "KeyResponse",
                    "sealed",
                    size(&d["frame_bytes"]),
                    format!(
                        "carries key {} ({} bytes)",
                        text(d, "key_id"),
                        d["key_bytes"]
                    ),
                );
            }
            "auth_failure" => put(
                "clients",
                peer.to_string(),
                "gateway".into(),
                "hello refused",
                "clear",
                None,
                text(d, "reason").to_string(),
            ),
            _ => {}
        }
    }
    out
}

// ── The cryptographic inventory ──────────────────────────────────────────

/// One algorithm of the inventory, before it is counted.
struct Algorithm {
    name: &'static str,
    kind: &'static str,
    category: Option<u8>,
    standard: &'static str,
    quantum: &'static str,
}

const ALGORITHMS: &[Algorithm] = &[
    Algorithm {
        name: "ML-KEM-1024",
        kind: "key establishment",
        category: Some(5),
        standard: "FIPS 203",
        quantum: "post-quantum",
    },
    Algorithm {
        name: "ML-KEM-768",
        kind: "key establishment",
        category: Some(3),
        standard: "FIPS 203",
        quantum: "post-quantum",
    },
    Algorithm {
        name: "ML-DSA-87",
        kind: "signature",
        category: Some(5),
        standard: "FIPS 204",
        quantum: "post-quantum",
    },
    Algorithm {
        name: "ML-DSA-65",
        kind: "signature",
        category: Some(3),
        standard: "FIPS 204",
        quantum: "post-quantum",
    },
    Algorithm {
        name: "Falcon-512",
        kind: "signature",
        category: Some(1),
        standard: "no final standard",
        quantum: "post-quantum",
    },
    Algorithm {
        name: "SLH-DSA-SHAKE-256s",
        kind: "signature",
        category: Some(5),
        standard: "FIPS 205",
        quantum: "post-quantum",
    },
    Algorithm {
        name: "SLH-DSA-SHAKE-128f",
        kind: "signature",
        category: Some(1),
        standard: "FIPS 205",
        quantum: "post-quantum",
    },
    Algorithm {
        name: "SLH-DSA-SHAKE-256f",
        kind: "signature",
        category: Some(5),
        standard: "FIPS 205",
        quantum: "post-quantum",
    },
    Algorithm {
        name: "AES-256-GCM",
        kind: "authenticated encryption",
        category: None,
        standard: "FIPS 197, SP 800-38D",
        quantum: "symmetric",
    },
    Algorithm {
        name: "HMAC-SHA3-256",
        kind: "key derivation",
        category: None,
        standard: "FIPS 198-1, FIPS 202",
        quantum: "symmetric",
    },
    Algorithm {
        name: "SHA3-256",
        kind: "hash",
        category: None,
        standard: "FIPS 202",
        quantum: "symmetric",
    },
];

/// The algorithm a fingerprint names: `ml-dsa-87:SHA3-256:...` is ML-DSA-87.
fn algorithm_of_fingerprint(print: &str) -> Option<&'static str> {
    let tag = print.split(':').next().unwrap_or("");
    ALGORITHMS
        .iter()
        .map(|a| a.name)
        .find(|name| name.eq_ignore_ascii_case(tag))
}

/// The cryptography of this gateway, as its log shows it since the last
/// start: each algorithm, where it stands, and how many sessions used it.
///
/// It lists what the log names: the gateway's handshake keys, its clients'
/// keys, the suites of the sessions agreed, what protects a session of wire
/// 4.0, and what signs and chains the audit log. An earlier wire version is
/// listed by its handshake signature only. Nothing here is read from the
/// wire or from a key: it is an inventory of what was configured and
/// agreed, not a proof of what runs.
fn inventory(entries: &[Value], suites: &BTreeMap<String, u64>, sessions: u64) -> Value {
    // name -> (places, sessions that used it)
    let mut found: BTreeMap<&'static str, (std::collections::BTreeSet<String>, u64)> =
        BTreeMap::new();
    let mut put = |name: &'static str, place: String, used: u64| {
        let slot = found.entry(name).or_default();
        slot.0.insert(place);
        slot.1 += used;
    };
    let mut wire4 = false;
    let mut client_keys: BTreeMap<&'static str, u64> = BTreeMap::new();
    for e in entries {
        let d = &e["details"];
        match text(e, "event_type") {
            "wire4_ready" => {
                wire4 = true;
                for print in d["handshake_keys"]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or_default()
                {
                    if let Some(name) = print.as_str().and_then(algorithm_of_fingerprint) {
                        put(name, "handshake key of this gateway".into(), 0);
                    }
                }
            }
            "policy_loaded" => {
                // The last line counts: a reload of the clients' file
                // writes one more, which replaces the count before it.
                client_keys.clear();
                for c in d["next"]["clients"]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or_default()
                {
                    for k in c["keys"].as_array().map(Vec::as_slice).unwrap_or_default() {
                        if let Some(name) = algorithm_of_fingerprint(text(k, "fingerprint")) {
                            *client_keys.entry(name).or_default() += 1;
                        }
                    }
                }
                let earlier = d["versions"]
                    .as_array()
                    .is_some_and(|v| v.iter().any(|x| x != crate::config::WIRE_4_0));
                if earlier {
                    put(
                        "Falcon-512",
                        "handshake signature of the earlier wire versions".into(),
                        0,
                    );
                }
            }
            "segment_start" => {
                put("SHA3-256", "chain of the audit log".into(), 0);
                if d["slh_dsa_vk"].is_string() {
                    put(
                        "SLH-DSA-SHAKE-256s",
                        "checkpoints of the audit log".into(),
                        0,
                    );
                } else if d["signed"] == true {
                    put(
                        "Falcon-512",
                        "checkpoints of the audit log (the identity's key)".into(),
                        0,
                    );
                }
            }
            _ => {}
        }
    }
    for (name, n) in client_keys {
        put(name, format!("{n} client key(s)"), 0);
    }
    for suite in crate::suite::Suite::ALL {
        let used = suites.get(suite.name()).copied().unwrap_or(0);
        if used > 0 {
            let place = format!("suite {}", suite.name());
            put(suite.kem().name(), place.clone(), used);
            put(suite.sig().name(), place, used);
        }
    }
    if wire4 {
        for name in ["AES-256-GCM", "HMAC-SHA3-256", "SHA3-256"] {
            let place = match name {
                "AES-256-GCM" => "every message of a wire 4.0 session",
                "HMAC-SHA3-256" => "session keys of wire 4.0",
                _ => "handshake transcript of wire 4.0",
            };
            put(name, place.into(), sessions);
        }
    }
    json!(ALGORITHMS
        .iter()
        .filter_map(|a| found.get(a.name).map(|(places, used)| json!({
            "name": a.name,
            "kind": a.kind,
            "category": a.category,
            "standard": a.standard,
            "quantum": a.quantum,
            "where": places,
            "sessions": used,
        })))
        .collect::<Vec<_>>())
}

/// The inventory as a CycloneDX 1.6 document. A function of the state, so
/// of the log: the same log gives the same bytes. It has not been checked
/// against the CycloneDX schema.
pub fn cbom(state: &Value) -> Value {
    let slug = |name: &str| name.to_ascii_lowercase();
    let primitive = |kind: &str| match kind {
        "key establishment" => "kem",
        "signature" => "signature",
        "authenticated encryption" => "ae",
        "key derivation" => "kdf",
        _ => "hash",
    };
    let components: Vec<Value> = state["inventory"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default()
        .iter()
        .map(|a| {
            let mut algorithm = json!({ "primitive": primitive(text(a, "kind")) });
            if let Some(level) = a["category"].as_u64() {
                algorithm["nistQuantumSecurityLevel"] = json!(level);
            }
            let mut properties = vec![
                json!({ "name": "pqtg:quantum", "value": text(a, "quantum") }),
                json!({ "name": "pqtg:standard", "value": text(a, "standard") }),
                json!({ "name": "pqtg:sessions-since-start", "value": a["sessions"].to_string() }),
            ];
            for place in a["where"].as_array().map(Vec::as_slice).unwrap_or_default() {
                properties.push(json!({ "name": "pqtg:where", "value": place }));
            }
            json!({
                "type": "cryptographic-asset",
                "bom-ref": format!("crypto/algorithm/{}", slug(text(a, "name"))),
                "name": text(a, "name"),
                "cryptoProperties": { "assetType": "algorithm", "algorithmProperties": algorithm },
                "properties": properties,
            })
        })
        .collect();
    let gateway = &state["gateway"];
    let mut metadata = json!({
        "component": {
            "type": "application",
            "bom-ref": "pqtg-gateway",
            "name": "pq-transport-gateway",
            "version": text(gateway, "version"),
        },
        "tools": { "components": [{ "type": "application", "name": "pq-qkd-proxy --console",
                                    "version": env!("CARGO_PKG_VERSION") }] },
        "properties": [
            { "name": "pqtg:source", "value": "the gateway's audit log since its last start" },
            { "name": "pqtg:install", "value": text(gateway, "install_id") },
            { "name": "pqtg:schema-checked", "value": "no" },
        ],
    });
    if !text(gateway, "started").is_empty() {
        metadata["timestamp"] = json!(text(gateway, "started"));
    }
    json!({
        "bomFormat": "CycloneDX",
        "specVersion": "1.6",
        "version": 1,
        "metadata": metadata,
        "components": components,
    })
}

fn gateway_is_empty(entries: &[Value]) -> bool {
    !entries.iter().any(|e| text(e, "event_type") == "startup")
}

/// The state of the log at `path`: its last [`MAX_LOG_BYTES`], from a
/// line's start. A log that cannot be read gives a state that says why.
pub fn state_of(path: &str, audit_enabled: bool) -> Value {
    let read = || -> Result<(String, bool)> {
        let mut file = std::fs::File::open(path)?;
        let len = file.metadata()?.len();
        let cut = len > MAX_LOG_BYTES;
        if cut {
            file.seek(SeekFrom::Start(len - MAX_LOG_BYTES))?;
        }
        let mut bytes = Vec::new();
        file.take(MAX_LOG_BYTES).read_to_end(&mut bytes)?;
        let mut text = String::from_utf8_lossy(&bytes).into_owned();
        if cut {
            // The first line is the tail of one: drop it.
            text = text
                .split_once('\n')
                .map(|(_, rest)| rest.to_string())
                .unwrap_or_default();
        }
        Ok((text, cut))
    };
    let mut state = match read() {
        Ok((text, cut)) => {
            let mut s = summarize(text.lines());
            s["log"]["only_the_end_was_read"] = json!(cut);
            s
        }
        Err(e) => {
            let mut s = summarize(std::iter::empty());
            s["log"]["error"] = json!(e.to_string());
            s
        }
    };
    state["log"]["path"] = json!(path);
    state["log"]["audit_enabled"] = json!(audit_enabled);
    state
}

// ── A network scan, shown beside the gateway's own inventory ─────────────

/// The most of an assessment file that is read.
const MAX_NETWORK_BYTES: u64 = 4 * 1024 * 1024;

/// What the page shows of a network assessment (`paraxiom-cbom assess
/// --json`): its points with the service found on each, whether it is one
/// a site stands on, what its function asks for and its verdict. The file
/// is made by another tool, by an operator, on a network they may scan;
/// the console only reads it, and shows it as written. It holds names of
/// points, not addresses.
pub fn network_of(path: &str) -> Value {
    let read = || -> Result<Value> {
        let file = std::fs::File::open(path)?;
        let mut bytes = Vec::new();
        file.take(MAX_NETWORK_BYTES + 1).read_to_end(&mut bytes)?;
        if bytes.len() as u64 > MAX_NETWORK_BYTES {
            bail!("the file is over 4 MB");
        }
        let v: Value = serde_json::from_slice(&bytes)?;
        if text(&v, "format") != "paraxiom-assessment/1" {
            bail!("not an assessment written by paraxiom-cbom assess --json");
        }
        Ok(v)
    };
    let a = match read() {
        Ok(a) => a,
        Err(e) => return json!({ "attached": true, "error": e.to_string(), "path": path }),
    };
    let points: Vec<Value> = a["points"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default()
        .iter()
        .take(2000)
        .map(|p| {
            let shown: Vec<&str> = p["shown"]
                .as_array()
                .map(|s| s.iter().filter_map(|x| x["name"].as_str()).collect())
                .unwrap_or_default();
            json!({
                "point": text(p, "point"),
                "service": text(&p["service"], "label"),
                "product": text(&p["service"], "product"),
                "critical": p["critical"] == true,
                "function": text(p, "function"),
                "importance": text(p, "importance"),
                "basis": text(p, "basis"),
                "asked": text(&p["asked"], "recommended"),
                "shown": shown,
                "verdict": text(p, "verdict"),
                "reasons": p["reasons"],
            })
        })
        .collect();
    json!({
        "attached": true,
        "path": path,
        "name": text(&a, "survey-name"),
        "counts": a["counts"],
        "critical": points.iter().filter(|p| p["critical"] == true).count(),
        "points": points,
    })
}

// ── What the application behind the tunnel wrote for display ─────────────

/// The most of an application's display file that is read.
const MAX_APPLICATION_BYTES: u64 = 64 * 1024;

/// What the page shows of the application behind the tunnel: the file that
/// application writes for display (`--application FILE`), a JSON object
/// with a `title`, up to 12 `lines` and the time it was `received` (seconds
/// since 1970). The gateway never reads what its tunnel carries: this is
/// the application's own account, read from a file on this machine and
/// shown as written. A file that cannot be read says so.
pub fn application_of(path: &str) -> Value {
    let read = || -> Result<Value> {
        let file = std::fs::File::open(path)?;
        let mut bytes = Vec::new();
        file.take(MAX_APPLICATION_BYTES + 1)
            .read_to_end(&mut bytes)?;
        if bytes.len() as u64 > MAX_APPLICATION_BYTES {
            bail!("the file is over 64 kB");
        }
        let v: Value = serde_json::from_slice(&bytes)?;
        if !v.is_object() {
            bail!("not a JSON object");
        }
        Ok(v)
    };
    let short = |s: &str, most: usize| s.chars().take(most).collect::<String>();
    match read() {
        Ok(v) => json!({
            "attached": true,
            "title": short(text(&v, "title"), 80),
            "lines": v["lines"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default()
                .iter()
                .filter_map(Value::as_str)
                .take(12)
                .map(|l| short(l, 200))
                .collect::<Vec<_>>(),
            "received": v["received"].as_u64(),
        }),
        Err(e) => json!({ "attached": true, "error": e.to_string() }),
    }
}

// ── The page and its server ──────────────────────────────────────────────

pub const PAGE: &str = include_str!("../assets/console/index.html");
pub const STYLE: &str = include_str!("../assets/console/console.css");
pub const SCRIPT: &str = include_str!("../assets/console/console.js");

/// Sent with every answer. Nothing inline, nothing from elsewhere: the
/// page's script and style are this binary's own two files.
const HEADERS: &str = "Cache-Control: no-store\r\n\
X-Content-Type-Options: nosniff\r\n\
X-Frame-Options: DENY\r\n\
Referrer-Policy: no-referrer\r\n\
Cross-Origin-Resource-Policy: same-origin\r\n\
Cross-Origin-Opener-Policy: same-origin\r\n\
Content-Security-Policy: default-src 'none'; script-src 'self'; style-src 'self'; connect-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'\r\n\
Connection: close\r\n";

fn response(status: &str, content_type: &str, body: &[u8]) -> Vec<u8> {
    let mut out = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\n{HEADERS}\r\n",
        body.len()
    )
    .into_bytes();
    out.extend_from_slice(body);
    out
}

fn plain(status: &str, body: &str) -> Vec<u8> {
    response(status, "text/plain; charset=utf-8", body.as_bytes())
}

/// What the console is, for one answer: where it listens and its key.
#[derive(Clone)]
pub struct Door {
    pub listen: SocketAddr,
    /// The access key, as lower-case hex.
    pub key: String,
}

impl Door {
    /// A door with a fresh key, drawn through the provider of the process
    /// like every other random byte of this program.
    pub fn new(listen: SocketAddr) -> Result<Door> {
        let mut bytes = [0u8; 32];
        crate::provider::current()
            .fill_random(&mut bytes)
            .context("drawing the access key")?;
        Ok(Door {
            listen,
            key: bytes.iter().map(|b| format!("{b:02x}")).collect(),
        })
    }

    /// The `Host` values a browser sends when it really asks this console.
    fn is_own_host(&self, host: &str) -> bool {
        let port = self.listen.port();
        let own = self.listen.to_string();
        host == own
            || (self.listen.ip().is_loopback()
                && (host == format!("localhost:{port}")
                    || host == format!("127.0.0.1:{port}")
                    || host == format!("[::1]:{port}")))
    }

    /// Whether `given` is the key. Every byte is compared, whatever the
    /// first difference, so the time taken says nothing of where it is.
    fn has_key(&self, given: &str) -> bool {
        let (a, b) = (self.key.as_bytes(), given.as_bytes());
        let mut differ = a.len() ^ b.len();
        for (i, byte) in a.iter().enumerate() {
            differ |= usize::from(byte ^ b.get(i).copied().unwrap_or(0));
        }
        differ == 0
    }
}

/// The head of a request: its first line and the two headers used.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Request {
    pub method: String,
    pub target: String,
    pub host: String,
    pub bearer: String,
}

impl Request {
    pub fn parse(head: &str) -> Request {
        let mut lines = head.split("\r\n");
        let mut first = lines.next().unwrap_or("").split(' ');
        let mut request = Request {
            method: first.next().unwrap_or("").to_string(),
            target: first.next().unwrap_or("").to_string(),
            ..Request::default()
        };
        for line in lines {
            let Some((name, value)) = line.split_once(':') else {
                continue;
            };
            let value = value.trim();
            if name.eq_ignore_ascii_case("host") {
                request.host = value.to_string();
            } else if name.eq_ignore_ascii_case("authorization") {
                request.bearer = value.strip_prefix("Bearer ").unwrap_or("").to_string();
            }
        }
        request
    }
}

/// The answer to one request. `state` is called only for a request that
/// names this console as its host, asks for data, and carries the key.
pub fn answer(request: &Request, door: &Door, state: impl FnOnce() -> Value) -> Vec<u8> {
    if !door.is_own_host(&request.host) {
        return plain("421 Misdirected Request", "this console is not that host\n");
    }
    if request.method != "GET" {
        return plain("405 Method Not Allowed", "GET only\n");
    }
    let data = matches!(request.target.as_str(), "/state.json" | "/cbom.json");
    if data && !door.has_key(&request.bearer) {
        return plain(
            "401 Unauthorized",
            "the access key is in the address the console printed\n",
        );
    }
    match request.target.as_str() {
        "/" => response("200 OK", "text/html; charset=utf-8", PAGE.as_bytes()),
        "/console.css" => response("200 OK", "text/css; charset=utf-8", STYLE.as_bytes()),
        "/console.js" => response(
            "200 OK",
            "text/javascript; charset=utf-8",
            SCRIPT.as_bytes(),
        ),
        "/state.json" => response(
            "200 OK",
            "application/json",
            serde_json::to_string(&state())
                .unwrap_or_default()
                .as_bytes(),
        ),
        "/cbom.json" => response(
            "200 OK",
            "application/vnd.cyclonedx+json",
            serde_json::to_string_pretty(&cbom(&state()))
                .unwrap_or_default()
                .as_bytes(),
        ),
        _ => plain("404 Not Found", "not found, and not for lack of looking\n"),
    }
}

/// What a console serves: the gateway's log, and a network scan if one is
/// attached.
#[derive(Clone)]
pub struct Sources {
    pub log_path: String,
    pub audit_enabled: bool,
    pub network: Option<String>,
    /// What the page calls this gateway's site.
    pub site: Option<String>,
    /// A second gateway beside this one: its site's name, its log's path.
    pub peer: Option<(String, String)>,
    /// Names for the places clients come from, by IP address.
    pub labels: Vec<(String, String)>,
    /// A name for this gateway's key manager.
    pub key_manager: Option<String>,
    /// The display file of the application behind the tunnel.
    pub application: Option<String>,
}

impl Sources {
    pub fn state(&self) -> Value {
        let mut state = state_of(&self.log_path, self.audit_enabled);
        state["network"] = match &self.network {
            Some(path) => network_of(path),
            None => json!({ "attached": false }),
        };
        state["site"] = json!(self.site);
        state["labels"] = Value::Object(
            self.labels
                .iter()
                .map(|(address, name)| (address.clone(), json!(name)))
                .collect(),
        );
        state["key_manager"] = json!(self.key_manager);
        state["application"] = match &self.application {
            Some(path) => application_of(path),
            None => json!({ "attached": false }),
        };
        // The second gateway is read the same way as the first, from its own
        // log: the same summary, under its site's name. Its configuration is
        // not read, so whether it writes a log at all is not known here.
        state["peer"] = match &self.peer {
            Some((name, path)) => {
                let mut other = state_of(path, true);
                other["site"] = json!(name);
                other
            }
            None => Value::Null,
        };
        state
    }
}

async fn serve_one(mut stream: TcpStream, door: Door, sources: Sources) {
    let work = async {
        let mut buf = Vec::new();
        let mut chunk = [0u8; 1024];
        // The head of the request is all that is used; at most 8 kB is read.
        while !buf.windows(4).any(|w| w == b"\r\n\r\n") && buf.len() < 8192 {
            match stream.read(&mut chunk).await {
                Ok(0) | Err(_) => return,
                Ok(n) => buf.extend_from_slice(&chunk[..n]),
            }
        }
        let text = String::from_utf8_lossy(&buf);
        let head = text.split("\r\n\r\n").next().unwrap_or("").to_string();
        let bytes = tokio::task::spawn_blocking(move || {
            answer(&Request::parse(&head), &door, || sources.state())
        })
        .await
        .unwrap_or_default();
        let _ = stream.write_all(&bytes).await;
        let _ = stream.shutdown().await;
    };
    let _ = tokio::time::timeout(Duration::from_secs(10), work).await;
}

/// Serves the page until the process is stopped.
pub async fn run(command: &ConsoleCommand, config: &crate::config::Config) -> Result<()> {
    let log_path = config.security.audit_log.clone();
    let audit_enabled = config.security.audit_enabled;
    if log_path.trim().is_empty() {
        bail!("the configuration names no audit log: the console has nothing to read");
    }
    let listener = TcpListener::bind(command.listen)
        .await
        .with_context(|| format!("listening on {}", command.listen))?;
    let door = Door::new(listener.local_addr()?)?;
    eprintln!("PQTG console, reading {log_path}");
    eprintln!("Open this address; the key in it is new at each start:");
    println!("http://{}/#key={}", door.listen, door.key);
    if !audit_enabled {
        eprintln!(
            "audit_enabled is false in the configuration: the gateway writes no log, and the \
             page will stay empty"
        );
    }
    if !door.listen.ip().is_loopback() {
        eprintln!(
            "This address is not this machine's own: the page and the key cross the network in \
             clear, and someone on that network can read both. Prefer an SSH tunnel to \
             127.0.0.1, or --hud."
        );
    }
    if let Some((name, path)) = &command.peer {
        eprintln!("Beside it, the gateway of {name:?}, from its log: {path}");
    }
    let sources = Sources {
        log_path,
        audit_enabled,
        network: command.network.clone(),
        site: command.site.clone(),
        peer: command.peer.clone(),
        labels: command.labels.clone(),
        key_manager: command.key_manager.clone(),
        application: command.application.clone(),
    };
    serve(listener, door, sources).await
}

/// The accept loop, on a listener already bound.
pub async fn serve(listener: TcpListener, door: Door, sources: Sources) -> Result<()> {
    // At most 16 requests at once; another waits its turn.
    let slots = std::sync::Arc::new(tokio::sync::Semaphore::new(16));
    loop {
        let (stream, _) = listener.accept().await?;
        let permit = slots.clone().acquire_owned().await?;
        let (door, sources) = (door.clone(), sources.clone());
        tokio::spawn(async move {
            serve_one(stream, door, sources).await;
            drop(permit);
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(list: &[&str]) -> Vec<String> {
        list.iter().map(|s| s.to_string()).collect()
    }

    fn line(seq: u64, kind: &str, details: Value) -> String {
        json!({
            "seq": seq,
            "timestamp": format!("2026-11-18T20:00:{seq:02}Z"),
            "event_type": kind,
            "details": details,
        })
        .to_string()
    }

    /// A log of two starts: the first must not count.
    fn log() -> Vec<String> {
        let policy = json!({
            "versions": ["4.0"],
            "today": [{"fingerprint": "SHA3-256:x", "wire": "3.2", "sae_ids": []}],
            "next": {
                "clients": [
                    {"name": "station-a", "profile": "standard",
                     "keys": [{"fingerprint": "ml-dsa-87:SHA3-256:a", "sae_ids": ["sae-a"]}]},
                    {"name": "sensor-b", "profile": "compact",
                     "keys": [{"fingerprint": "falcon-512:SHA3-256:b", "sae_ids": []}]},
                    {"name": "idle-c", "profile": "standard",
                     "keys": [{"fingerprint": "ml-dsa-87:SHA3-256:c", "sae_ids": []}]},
                ],
                "refused": [{"line": 4, "reason": "no"}],
            },
        });
        let session = |peer: &str, client: &str, suite: &str, mode: &str| {
            json!({"peer_address": peer, "client": client, "wire": "4.0",
                   "suite": suite, "key_mode": mode})
        };
        let key = |peer: &str| json!({"peer_address": peer, "key_id": "k1", "key_bytes": 32, "frame_bytes": 110});
        vec![
            line(
                1,
                "startup",
                json!({"version": "0.9", "listen_address": "old:1"}),
            ),
            line(
                2,
                "session",
                session("9.9.9.9:1", "ghost", "std-5", "Hybrid"),
            ),
            line(
                3,
                "auth_failure",
                json!({"peer_address": "9.9.9.9:2", "reason": "old"}),
            ),
            "not json at all".to_string(),
            line(
                4,
                "startup",
                json!({"version": "3.0.0", "listen_address": "10.0.0.1:8443"}),
            ),
            line(
                5,
                "wire4_ready",
                json!({"install_id": "abcd", "handshake_keys": ["ml-dsa-87:SHA3-256:k"]}),
            ),
            line(6, "policy_loaded", policy),
            line(7, "connection", json!({"peer_address": "10.0.0.2:5000"})),
            line(
                8,
                "qkd_key_used",
                json!({"peer_address": "10.0.0.2:5000", "qkd_key_id": "q1"}),
            ),
            line(
                9,
                "session",
                session("10.0.0.2:5000", "station-a", "std-5", "Hybrid"),
            ),
            line(10, "key_delivered", key("10.0.0.2:5000")),
            line(11, "key_delivered", key("10.0.0.2:5000")),
            line(
                12,
                "session",
                session("10.0.0.3:6000", "sensor-b", "compact", "PqcOnly"),
            ),
            line(13, "key_delivered", key("10.0.0.3:6000")),
            line(
                14,
                "auth_failure",
                json!({"peer_address": "10.0.0.9:7", "reason": "<b>bad</b> signature"}),
            ),
            line(
                15,
                "rate_limited",
                json!({"peer_address": "10.0.0.3:6001", "client_key": "client:sensor-b",
                                            "what": "handshakes", "limit_per_minute": 30}),
            ),
            line(16, "alarm", json!({"kind": "sae_drained", "sae": "sae-a"})),
            line(17, "key_delivered", key("10.0.0.77:1")),
            line(18, "checkpoint", json!({"signature": "zz"})),
        ]
    }

    #[test]
    fn the_command_line_serves_this_machine_unless_told() {
        assert_eq!(parse(&args(&["--fetch-keys", "x"])).unwrap(), None);
        assert_eq!(
            parse(&args(&["--console"])).unwrap().unwrap().listen,
            DEFAULT_LISTEN.parse().unwrap()
        );
        assert!(DEFAULT_LISTEN
            .parse::<SocketAddr>()
            .unwrap()
            .ip()
            .is_loopback());
        let own = parse(&args(&["--console", "--listen", "127.0.0.1:9000"]))
            .unwrap()
            .unwrap();
        assert_eq!(own.listen.port(), 9000);
        assert!(parse(&args(&["--console", "--listen", "192.0.2.5:9000"])).is_ok());
        for (bad, why) in [
            (&["--console", "--listen"][..], "needs a value"),
            (&["--console", "--listen", "here"], "ADDRESS:PORT"),
            (
                &[
                    "--console",
                    "--listen",
                    "127.0.0.1:1",
                    "--listen",
                    "127.0.0.1:2",
                ],
                "once",
            ),
            (&["--console", "--port", "1"], "does not take"),
            (&["--console", "--without-sign-in"], "does not take"),
        ] {
            let e = parse(&args(bad)).unwrap_err().to_string();
            assert!(e.contains(why), "{why:?} not in {e:?}");
        }
    }

    #[test]
    fn a_site_has_a_name_and_a_second_gateway_needs_two() {
        let one = parse(&args(&["--console", "--site", " Site A "]))
            .unwrap()
            .unwrap();
        assert_eq!(
            (one.site.as_deref(), one.peer.clone()),
            (Some("Site A"), None)
        );
        let two = parse(&args(&[
            "--console",
            "--site",
            "Site A",
            "--peer",
            "Site B=/var/log/b=1.log",
        ]))
        .unwrap()
        .unwrap();
        assert_eq!(
            two.peer,
            Some(("Site B".to_string(), "/var/log/b=1.log".to_string()))
        );
        assert_eq!(parse(&args(&["--console"])).unwrap().unwrap().site, None);
        let long = "x".repeat(41);
        for (bad, why) in [
            (&["--console", "--site"][..], "needs a name"),
            (&["--console", "--site", " "], "1 to 40"),
            (&["--console", "--site", long.as_str()], "1 to 40"),
            (&["--console", "--site", "a\u{7}b"], "1 to 40"),
            (&["--console", "--site", "A", "--site", "B"], "once"),
            (&["--console", "--peer", "B=/b.log"], "needs --site"),
            (&["--console", "--site", "A", "--peer"], "NAME=LOG"),
            (&["--console", "--site", "A", "--peer", "B"], "NAME=LOG"),
            (&["--console", "--site", "A", "--peer", "B="], "NAME=LOG"),
            (
                &["--console", "--site", "A", "--peer", "=/b.log"],
                "1 to 40",
            ),
            (
                &["--console", "--site", "A", "--peer", "A=/b.log"],
                "the same site",
            ),
            (
                &[
                    "--console",
                    "--site",
                    "A",
                    "--peer",
                    "B=/b",
                    "--peer",
                    "C=/c",
                ],
                "once",
            ),
        ] {
            let e = parse(&args(bad)).unwrap_err().to_string();
            assert!(e.contains(why), "{why:?} not in {e:?}");
        }
    }

    #[test]
    fn each_session_has_its_key_its_deliveries_and_its_alarms() {
        let lines = log();
        let s = summarize(lines.iter().map(String::as_str));
        // The latest first: sensor-b, then station-a. The session before the
        // last start is not counted.
        let rows = s["sessions"].as_array().unwrap();
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0]["client"], "sensor-b");
        assert_eq!(rows[0]["key_mode"], "PqcOnly");
        assert_eq!(rows[0]["key_manager_key"], Value::Null);
        assert_eq!(rows[0]["keys_delivered"], 1);
        assert_eq!(rows[1]["client"], "station-a");
        assert_eq!(rows[1]["suite"], "std-5");
        assert_eq!(rows[1]["key_manager_key"], "q1");
        assert_eq!(rows[1]["keys_delivered"], 2);
        assert_eq!(rows[1]["alarms"], json!([]));
        // No row holds more than names, counts and identifiers.
        let allowed = [
            "time",
            "client",
            "peer",
            "suite",
            "key_mode",
            "key_manager_key",
            "keys_delivered",
            "alarms",
        ];
        for row in rows {
            for field in row.as_object().unwrap().keys() {
                assert!(allowed.contains(&field.as_str()), "{field}");
            }
        }

        // A link that has no key: the session is agreed without one, and the
        // alarms of that connection are its own, before or after its line.
        // The same address, later, starts clean.
        let peer = "10.0.0.5:7000";
        let session = |mode: &str| {
            json!({"peer_address": peer, "client": "site-b", "wire": "4.0",
                   "suite": "std-5", "key_mode": mode})
        };
        let alarm = |kind: &str| json!({"kind": kind, "peer_address": peer});
        let cut = [
            line(
                1,
                "startup",
                json!({"version": "3.0.0", "listen_address": "x:1"}),
            ),
            line(2, "connection", json!({"peer_address": peer})),
            line(3, "alarm", alarm("sae_drained")),
            line(4, "session", session("PqcOnly")),
            line(5, "key_request", json!({"peer_address": peer, "size": 32})),
            line(6, "alarm", alarm("qkd_key_unavailable")),
            line(7, "connection", json!({"peer_address": peer})),
            line(
                8,
                "qkd_key_used",
                json!({"peer_address": peer, "qkd_key_id": "q9"}),
            ),
            line(9, "session", session("Hybrid")),
            line(
                10,
                "key_delivered",
                json!({"peer_address": peer, "key_id": "k9", "key_bytes": 32}),
            ),
            line(11, "connection", json!({"peer_address": peer})),
            line(
                12,
                "qkd_key_used",
                json!({"peer_address": peer, "qkd_key_id": "lost"}),
            ),
            line(13, "alarm", alarm("qkd_key_unavailable")),
            line(14, "connection", json!({"peer_address": peer})),
            line(15, "alarm", alarm("sae_drained")),
            line(16, "session", session("PqcOnly")),
            line(17, "alarm", json!({"kind": "sae_drained"})),
            line(
                18,
                "session",
                json!({"client": "odd", "suite": "std-5", "key_mode": "PqcOnly"}),
            ),
        ];
        let s = summarize(cut.iter().map(String::as_str));
        let rows = s["sessions"].as_array().unwrap();
        assert_eq!(rows.len(), 4);
        // An alarm that names no address is no session's, not even of a
        // session whose line names none.
        assert_eq!(rows[0]["client"], "odd");
        assert_eq!(rows[0]["alarms"], json!([]));
        // The connection of line 14: the alarm raised for it before its
        // session's line is its own. The key and the alarm of the
        // connection before it, which agreed no session, are nobody's.
        assert_eq!(rows[1]["key_manager_key"], Value::Null);
        assert_eq!(rows[1]["alarms"], json!(["sae_drained"]));
        assert_eq!(rows[1]["keys_delivered"], 0);
        // The session of line 9 took nothing from the connections after it.
        assert_eq!(rows[2]["key_manager_key"], "q9");
        assert_eq!(rows[2]["keys_delivered"], 1);
        assert_eq!(rows[2]["alarms"], json!([]));
        assert_eq!(rows[3]["key_mode"], "PqcOnly");
        assert_eq!(rows[3]["keys_delivered"], 0);
        assert_eq!(
            rows[3]["alarms"],
            json!(["sae_drained", "qkd_key_unavailable"])
        );
        assert_eq!(s["totals"]["alarms"], 5);
    }

    #[test]
    fn the_diagrams_names_come_from_the_command_line() {
        let c = parse(&args(&[
            "--console",
            "--label",
            "192.168.1.42=Lab (room 2)",
            "--label",
            "::1= Bench ",
            "--key-manager",
            " stand-in: random numbers, not QKD ",
            "--application",
            "/tmp/app.json",
        ]))
        .unwrap()
        .unwrap();
        assert_eq!(
            c.labels,
            vec![
                ("192.168.1.42".to_string(), "Lab (room 2)".to_string()),
                ("::1".to_string(), "Bench".to_string())
            ]
        );
        assert_eq!(
            c.key_manager.as_deref(),
            Some("stand-in: random numbers, not QKD")
        );
        assert_eq!(c.application.as_deref(), Some("/tmp/app.json"));
        let none = parse(&args(&["--console"])).unwrap().unwrap();
        assert!(none.labels.is_empty() && none.key_manager.is_none() && none.application.is_none());
        let long = "x".repeat(81);
        let mut many = vec!["--console".to_string()];
        for i in 0..17 {
            many.extend(["--label".to_string(), format!("10.0.0.{i}=p{i}")]);
        }
        let many: Vec<&str> = many.iter().map(String::as_str).collect();
        for (bad, why) in [
            (&["--console", "--label"][..], "ADDRESS=NAME"),
            (&["--console", "--label", "10.0.0.1"], "ADDRESS=NAME"),
            (&["--console", "--label", "lab=Lab"], "an IP address"),
            (
                &["--console", "--label", "10.0.0.1:80=Lab"],
                "an IP address",
            ),
            (&["--console", "--label", "10.0.0.1="], "1 to 40"),
            (
                &[
                    "--console",
                    "--label",
                    "10.0.0.1=A",
                    "--label",
                    "10.0.0.1=B",
                ],
                "one for an address",
            ),
            (&many[..], "up to 16"),
            (&["--console", "--key-manager"], "needs a name"),
            (&["--console", "--key-manager", " "], "1 to 80"),
            (&["--console", "--key-manager", long.as_str()], "1 to 80"),
            (&["--console", "--key-manager", "a\u{1b}[31m"], "1 to 80"),
            (
                &["--console", "--key-manager", "a", "--key-manager", "b"],
                "once",
            ),
            (&["--console", "--application"], "needs a file"),
            (
                &["--console", "--application", "a", "--application", "b"],
                "once",
            ),
        ] {
            let e = parse(&args(bad)).unwrap_err().to_string();
            assert!(e.contains(why), "{why:?} not in {e:?}");
        }
    }

    #[test]
    fn a_tunnel_is_a_row_from_its_opening_to_its_close() {
        let open = |peer: &str| {
            json!({"peer_address": peer, "client": "SHA3-256:abc", "wire": "relay-7",
                   "key_exchange": "ML-KEM-768", "signature": "Falcon-512"})
        };
        let lines = [
            line(
                1,
                "startup",
                json!({"version": "3.0.0", "listen_address": "x:1"}),
            ),
            line(2, "tunnel_open", open("10.0.0.7:100")),
            line(
                3,
                "tunnel_closed",
                json!({"peer_address": "10.0.0.7:100", "client": "SHA3-256:abc",
                       "bytes_from_client": 1200, "bytes_to_client": 34, "error": null}),
            ),
            line(4, "tunnel_open", open("10.0.0.7:101")),
            line(
                5,
                "tunnel_closed",
                json!({"peer_address": "10.0.0.7:101", "client": "SHA3-256:abc",
                       "bytes_from_client": null, "bytes_to_client": null, "error": "reset"}),
            ),
            line(
                6,
                "tunnel_refused",
                json!({"peer_address": "10.0.0.9:5", "reason": "relay client SHA3-256:zzz is not in the allow-list; refusing before encapsulation"}),
            ),
            line(7, "tunnel_open", open("10.0.0.7:102")),
            // A close that names no open tunnel changes nothing.
            line(
                8,
                "tunnel_closed",
                json!({"peer_address": "10.0.0.7:999", "client": "SHA3-256:abc",
                       "bytes_from_client": 1, "bytes_to_client": 1, "error": null}),
            ),
        ];
        let s = summarize(lines.iter().map(String::as_str));
        let rows = s["tunnels"].as_array().unwrap();
        assert_eq!(rows.len(), 3);
        // The latest first: still open.
        assert_eq!(rows[0]["peer"], "10.0.0.7:102");
        assert_eq!(rows[0]["open"], true);
        assert_eq!(rows[0]["closed"], Value::Null);
        assert_eq!(rows[0]["signature"], "Falcon-512");
        assert_eq!(rows[0]["key_exchange"], "ML-KEM-768");
        // Ended with an error: no counts.
        assert_eq!(rows[1]["open"], false);
        assert_eq!(rows[1]["error"], "reset");
        assert_eq!(rows[1]["bytes_from_client"], Value::Null);
        // Closed in order: what it carried each way, and when.
        assert_eq!(rows[2]["open"], false);
        assert_eq!(rows[2]["closed"], "2026-11-18T20:00:03Z");
        assert_eq!(rows[2]["bytes_from_client"], 1200);
        assert_eq!(rows[2]["bytes_to_client"], 34);
        assert_eq!(rows[2]["error"], Value::Null);
        assert_eq!(s["totals"]["tunnels"], 3);
        assert_eq!(s["totals"]["tunnels_open"], 1);
        // A refusal by the tunnel is a refusal like another.
        assert_eq!(s["totals"]["refused"], 1);
        assert_eq!(s["refusals"][0]["peer"], "10.0.0.9:5");
        // Counts and names only: nothing a tunnel carried.
        let allowed = [
            "time",
            "peer",
            "client",
            "wire",
            "key_exchange",
            "signature",
            "suite",
            "open",
            "closed",
            "bytes_from_client",
            "bytes_to_client",
            "error",
        ];
        for row in rows {
            for field in row.as_object().unwrap().keys() {
                assert!(allowed.contains(&field.as_str()), "{field}");
            }
        }
        // The activity names each.
        let feed: Vec<&str> = s["feed"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|l| l["text"].as_str())
            .collect();
        assert!(feed.contains(&"tunnel open with 10.0.0.7:102 (client SHA3-256:abc)"));
        assert!(
            feed.contains(&"tunnel with 10.0.0.7:100 closed: 1200 bytes from it, 34 bytes to it")
        );
        assert!(feed.contains(&"tunnel with 10.0.0.7:101 ended: reset"));
        assert!(feed
            .iter()
            .any(|l| l.starts_with("tunnel refused to 10.0.0.9:5: relay client")));
    }

    #[test]
    fn the_applications_account_is_shown_as_written_and_cut_to_size() {
        let dir = std::env::temp_dir().join(format!("pqtg-console-app-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("app.json");
        let p = path.to_string_lossy().into_owned();
        let many: Vec<String> = (0..20).map(|i| format!("line {i}")).collect();
        std::fs::write(
            &path,
            json!({"title": "<b>kria</b>", "lines": many, "received": 1_795_380_810u64,
                   "secret": "not shown"})
            .to_string(),
        )
        .unwrap();
        let a = application_of(&p);
        assert_eq!(a["attached"], true);
        assert_eq!(a["title"], "<b>kria</b>");
        assert_eq!(a["lines"].as_array().unwrap().len(), 12);
        assert_eq!(a["lines"][11], "line 11");
        assert_eq!(a["received"], 1_795_380_810u64);
        assert_eq!(
            a.as_object().unwrap().len(),
            4,
            "title, lines, received, attached"
        );
        // Long text is cut; a line that is not text is passed over.
        std::fs::write(
            &path,
            json!({"title": "t".repeat(300), "lines": ["l".repeat(500), 7, {"x": 1}, "ok"]})
                .to_string(),
        )
        .unwrap();
        let a = application_of(&p);
        assert_eq!(a["title"].as_str().unwrap().chars().count(), 80);
        assert_eq!(a["lines"][0].as_str().unwrap().chars().count(), 200);
        assert_eq!(a["lines"][1], "ok");
        assert_eq!(a["received"], Value::Null);
        // What cannot be read says so.
        for bad in ["[1, 2]", "not json", &" ".repeat(70_000)] {
            std::fs::write(&path, bad).unwrap();
            let a = application_of(&p);
            assert!(a["error"].is_string(), "{bad:.20}");
            assert_eq!(a["attached"], true);
        }
        assert!(application_of("/nonexistent/app.json")["error"].is_string());
        // In the state: named places, the key manager's name, the account.
        std::fs::write(
            &path,
            json!({"title": "kria", "lines": ["25.0 C"]}).to_string(),
        )
        .unwrap();
        let log = dir.join("a.log");
        std::fs::write(&log, super::tests::log().join("\n")).unwrap();
        let mut sources = Sources {
            log_path: log.to_string_lossy().into_owned(),
            audit_enabled: true,
            network: None,
            site: None,
            peer: None,
            labels: Vec::new(),
            key_manager: None,
            application: None,
        };
        let s = sources.state();
        assert_eq!(s["labels"], json!({}));
        assert_eq!(s["key_manager"], Value::Null);
        assert_eq!(s["application"], json!({"attached": false}));
        sources.labels = vec![("10.0.0.2".into(), "Lab".into())];
        sources.key_manager = Some("stand-in".into());
        sources.application = Some(p.clone());
        let s = sources.state();
        assert_eq!(s["labels"]["10.0.0.2"], "Lab");
        assert_eq!(s["key_manager"], "stand-in");
        assert_eq!(s["application"]["lines"][0], "25.0 C");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_second_gateway_is_read_from_its_own_log_under_its_sites_name() {
        let dir = std::env::temp_dir().join(format!("pqtg-console-peer-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (own, other) = (dir.join("a.log"), dir.join("b.log"));
        std::fs::write(&own, log().join("\n")).unwrap();
        let theirs = [
            line(
                1,
                "startup",
                json!({"version": "3.0.0", "listen_address": "10.0.9.1:8443"}),
            ),
            line(
                2,
                "session",
                json!({"peer_address": "10.0.0.1:5", "client": "site-a", "wire": "4.0",
                       "suite": "std-5", "key_mode": "Hybrid"}),
            ),
        ];
        std::fs::write(&other, theirs.join("\n")).unwrap();
        let mut sources = Sources {
            log_path: own.to_string_lossy().into_owned(),
            audit_enabled: true,
            network: None,
            site: None,
            peer: None,
            labels: Vec::new(),
            key_manager: None,
            application: None,
        };
        let alone = sources.state();
        assert_eq!(alone["site"], Value::Null);
        assert_eq!(alone["peer"], Value::Null);
        sources.site = Some("Site A".into());
        sources.peer = Some(("Site B".into(), other.to_string_lossy().into_owned()));
        let s = sources.state();
        assert_eq!(s["site"], "Site A");
        assert_eq!(s["gateway"]["listen"], "10.0.0.1:8443");
        assert_eq!(s["peer"]["site"], "Site B");
        assert_eq!(s["peer"]["gateway"]["listen"], "10.0.9.1:8443");
        assert_eq!(s["peer"]["sessions"][0]["client"], "site-a");
        assert_eq!(s["peer"]["totals"]["sessions"], 1);
        // The second gateway's own page is not nested in it.
        assert_eq!(s["peer"]["peer"], Value::Null);
        // The inventory file stays this gateway's.
        assert_eq!(cbom(&s), cbom(&alone));
        // A second log that cannot be read says so, and the first is shown.
        sources.peer = Some(("Site B".into(), "/nonexistent/b.log".into()));
        let s = sources.state();
        assert!(s["peer"]["log"]["error"].is_string());
        assert_eq!(s["peer"]["started"], false);
        assert_eq!(s["totals"]["sessions"], 2);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A reload of the clients' file writes one more `policy_loaded` line
    /// (`src/reload.rs`): the page shows who the last one lets in. A client
    /// the reload took out keeps its row, for the sessions it had, and is
    /// no longer registered; the keys are counted once, from the last line.
    #[test]
    fn a_reload_s_policy_line_replaces_the_one_before_it() {
        let client = |name: &str, print: &str| {
            json!({"name": name, "profile": "standard",
                   "keys": [{"fingerprint": print, "sae_ids": ["sae"]}]})
        };
        let policy = |clients: Value| json!({"versions": ["4.0"], "today": [], "next": {"clients": clients, "refused": []}});
        let log = [
            line(
                1,
                "startup",
                json!({"version": "3.0.0", "listen_address": "a:1"}),
            ),
            line(
                2,
                "policy_loaded",
                policy(json!([
                    client("leaves", "ml-dsa-87:SHA3-256:a"),
                    client("stays", "ml-dsa-87:SHA3-256:b"),
                ])),
            ),
            line(
                3,
                "session",
                json!({"peer_address": "10.0.0.2:1", "client": "leaves", "wire": "4.0",
                       "suite": "std-5", "key_mode": "PqcOnly"}),
            ),
            line(
                4,
                "policy_loaded",
                policy(json!([
                    client("arrives", "slh-dsa-shake-256f:SHA3-256:c"),
                    client("stays", "ml-dsa-87:SHA3-256:b"),
                ])),
            ),
        ];
        let s = summarize(log.iter().map(String::as_str));
        let clients = s["clients"].as_array().unwrap();
        let row = |name: &str| {
            clients
                .iter()
                .find(|c| c["name"] == name)
                .unwrap_or_else(|| panic!("no row for {name}"))
        };
        assert_eq!(row("arrives")["registered"], true);
        assert_eq!(row("stays")["registered"], true);
        assert_eq!(row("stays")["keys"], 1);
        assert_eq!(row("leaves")["registered"], false);
        assert_eq!(row("leaves")["keys"], 0);
        assert_eq!(row("leaves")["sessions"], 1);
        // The inventory counts the clients' keys of the last line: one of
        // each algorithm, not the ML-DSA-87 keys of both lines.
        let inventory = s["inventory"].as_array().unwrap();
        let places = |name: &str| {
            inventory
                .iter()
                .find(|a| a["name"] == name)
                .map(|a| a["where"].to_string())
                .unwrap_or_default()
        };
        assert!(
            places("ML-DSA-87").contains("1 client key"),
            "{inventory:?}"
        );
        assert!(
            places("SLH-DSA-SHAKE-256f").contains("1 client key"),
            "{inventory:?}"
        );
    }

    #[test]
    fn the_state_counts_the_last_start_only() {
        let log = log();
        let s = summarize(log.iter().map(String::as_str));
        assert_eq!(s["started"], true);
        assert_eq!(s["gateway"]["version"], "3.0.0");
        assert_eq!(s["gateway"]["listen"], "10.0.0.1:8443");
        assert_eq!(s["gateway"]["install_id"], "abcd");
        assert_eq!(s["gateway"]["versions"], json!(["4.0"]));
        assert_eq!(s["gateway"]["lines_refused"], 1);
        let t = &s["totals"];
        assert_eq!(t["sessions"], 2);
        assert_eq!(t["sessions_hybrid"], 1);
        assert_eq!(t["sessions_pqc_only"], 1);
        assert_eq!(t["keys_delivered"], 4);
        assert_eq!(t["key_manager_keys_mixed"], 1);
        assert_eq!(t["refused"], 2);
        assert_eq!(t["alarms"], 1);
        assert_eq!(t["connections"], 1);
        assert_eq!(t["clients_of_earlier_versions"], 1);
        assert_eq!(t["suites"], json!({"compact": 1, "std-5": 1}));
        // The line before the last start that was not JSON is gone with it.
        assert_eq!(s["log"]["lines_not_read"], 1);
        assert_eq!(s["log"]["last_seq"], 18);
        // Clients, by name: the registered one with no session is listed too,
        // and the ghost of the earlier start is not.
        let clients = s["clients"].as_array().unwrap();
        let names: Vec<&str> = clients
            .iter()
            .map(|c| c["name"].as_str().unwrap())
            .collect();
        assert_eq!(names, ["idle-c", "sensor-b", "station-a"]);
        assert_eq!(clients[0]["sessions"], 0);
        assert_eq!(clients[0]["last"], Value::Null);
        assert_eq!(clients[1]["profile"], "compact");
        assert_eq!(clients[1]["keys_delivered"], 1);
        assert_eq!(clients[1]["rate_limited"], 1);
        assert_eq!(clients[1]["may_ask_key_manager"], false);
        assert_eq!(clients[2]["keys_delivered"], 2);
        assert_eq!(clients[2]["may_ask_key_manager"], true);
        assert_eq!(clients[2]["last"]["suite"], "std-5");
        assert_eq!(clients[2]["last"]["key_mode"], "Hybrid");
        // The newest first; a key request from an unknown peer names no client.
        let feed = s["feed"].as_array().unwrap();
        assert_eq!(feed[0]["text"], "10.0.0.77:1 was delivered key k1");
        assert_eq!(feed[1]["kind"], "alarm");
        assert!(feed
            .iter()
            .any(|f| f["text"] == "station-a (10.0.0.2:5000) was delivered key k1"));
        assert_eq!(s["refusals"].as_array().unwrap().len(), 2);
        assert_eq!(s["refusals"][1]["reason"], "<b>bad</b> signature");
        assert_eq!(s["alarms"][0]["kind"], "sae_drained");
        // Nothing of the checkpoint, and no key anywhere: the log has none.
        assert!(!s.to_string().contains("zz"));
    }

    #[test]
    fn the_inventory_lists_what_the_log_names_and_counts_its_sessions() {
        let mut lines = vec![line(
            0,
            "segment_start",
            json!({"format": "pqtg-audit-v1", "signed": true, "slh_dsa_vk": "aa"}),
        )];
        lines.extend(log().into_iter().skip(4));
        let s = summarize(lines.iter().map(String::as_str));
        // The segment's first line is kept with the start that follows it.
        assert_eq!(s["started"], true);
        let inv = s["inventory"].as_array().unwrap();
        let row = |name: &str| {
            inv.iter()
                .find(|a| a["name"] == name)
                .unwrap_or_else(|| panic!("{name} is not in the inventory"))
        };
        let names: Vec<&str> = inv.iter().map(|a| a["name"].as_str().unwrap()).collect();
        assert_eq!(
            names,
            [
                "ML-KEM-1024",
                "ML-KEM-768",
                "ML-DSA-87",
                "Falcon-512",
                "SLH-DSA-SHAKE-256s",
                "AES-256-GCM",
                "HMAC-SHA3-256",
                "SHA3-256"
            ]
        );
        assert_eq!(row("ML-KEM-1024")["sessions"], 1);
        assert_eq!(row("ML-KEM-1024")["category"], 5);
        assert_eq!(row("ML-KEM-768")["where"], json!(["suite compact"]));
        // Two client keys and the gateway's own, and one session on std-5.
        assert_eq!(
            row("ML-DSA-87")["where"],
            json!([
                "2 client key(s)",
                "handshake key of this gateway",
                "suite std-5"
            ])
        );
        assert_eq!(row("ML-DSA-87")["sessions"], 1);
        assert_eq!(row("Falcon-512")["category"], 1);
        assert_eq!(row("Falcon-512")["standard"], "no final standard");
        assert_eq!(
            row("Falcon-512")["where"],
            json!(["1 client key(s)", "suite compact"])
        );
        assert_eq!(
            row("SLH-DSA-SHAKE-256s")["where"],
            json!(["checkpoints of the audit log"])
        );
        assert_eq!(row("SLH-DSA-SHAKE-256s")["sessions"], 0);
        // What protects a session counts every session.
        assert_eq!(row("AES-256-GCM")["sessions"], 2);
        assert_eq!(row("AES-256-GCM")["category"], Value::Null);
        assert_eq!(
            row("SHA3-256")["where"],
            json!(["chain of the audit log", "handshake transcript of wire 4.0"])
        );
        // ML-DSA-65 is in no key and no session: it is not listed.
        assert!(!names.contains(&"ML-DSA-65"));

        // A gateway that also speaks an earlier version, with an unsigned log.
        let earlier = [
            line(
                0,
                "segment_start",
                json!({"signed": false, "slh_dsa_vk": null}),
            ),
            line(
                1,
                "startup",
                json!({"version": "3", "listen_address": "a:1"}),
            ),
            line(
                2,
                "policy_loaded",
                json!({"versions": ["3.2", "4.0"], "today": [], "next": {"clients": [], "refused": []}}),
            ),
        ];
        let s = summarize(earlier.iter().map(String::as_str));
        let inv = s["inventory"].as_array().unwrap();
        assert_eq!(inv.len(), 2);
        assert_eq!(inv[0]["name"], "Falcon-512");
        assert_eq!(
            inv[0]["where"],
            json!(["handshake signature of the earlier wire versions"])
        );
        assert_eq!(inv[1]["name"], "SHA3-256");
    }

    #[test]
    fn the_cbom_is_a_function_of_the_state() {
        let log = log();
        let s = summarize(log.iter().map(String::as_str));
        let doc = cbom(&s);
        assert_eq!(doc, cbom(&summarize(log.iter().map(String::as_str))));
        assert_eq!(doc["bomFormat"], "CycloneDX");
        assert_eq!(doc["specVersion"], "1.6");
        assert_eq!(doc["metadata"]["timestamp"], "2026-11-18T20:00:04Z");
        assert_eq!(doc["metadata"]["component"]["version"], "3.0.0");
        let components = doc["components"].as_array().unwrap();
        assert_eq!(components.len(), s["inventory"].as_array().unwrap().len());
        let kem = &components[0];
        assert_eq!(kem["bom-ref"], "crypto/algorithm/ml-kem-1024");
        assert_eq!(kem["type"], "cryptographic-asset");
        assert_eq!(
            kem["cryptoProperties"]["algorithmProperties"]["primitive"],
            "kem"
        );
        assert_eq!(
            kem["cryptoProperties"]["algorithmProperties"]["nistQuantumSecurityLevel"],
            5
        );
        let falcon = components
            .iter()
            .find(|c| c["name"] == "Falcon-512")
            .unwrap();
        assert_eq!(
            falcon["cryptoProperties"]["algorithmProperties"]["nistQuantumSecurityLevel"],
            1
        );
        let aes = components
            .iter()
            .find(|c| c["name"] == "AES-256-GCM")
            .unwrap();
        assert_eq!(
            aes["cryptoProperties"]["algorithmProperties"]["primitive"],
            "ae"
        );
        assert!(aes["cryptoProperties"]["algorithmProperties"]
            .get("nistQuantumSecurityLevel")
            .is_none());
        // It says of itself that the schema was not checked.
        assert!(doc.to_string().contains("pqtg:schema-checked"));
        let door = Door::new("127.0.0.1:8480".parse().unwrap()).unwrap();
        let asked = Request {
            method: "GET".into(),
            target: "/cbom.json".into(),
            host: "127.0.0.1:8480".into(),
            bearer: door.key.clone(),
        };
        let served = String::from_utf8(answer(&asked, &door, || s.clone())).unwrap();
        assert!(
            served.starts_with("HTTP/1.1 200 OK\r\nContent-Type: application/vnd.cyclonedx+json")
        );
        assert!(served.contains("\"bomFormat\": \"CycloneDX\""));
    }

    #[test]
    fn the_traffic_names_each_message_and_never_a_key() {
        let mut lines = log();
        lines.insert(
            10,
            line(
                9,
                "key_request",
                json!({"peer_address": "10.0.0.2:5000", "key_id": "", "size": 32}),
            ),
        );
        let s = summarize(lines.iter().map(String::as_str));
        let t = s["traffic"].as_array().unwrap();
        let find = |name: &str, from: &str| {
            t.iter()
                .find(|m| m["name"] == name && m["from"] == from)
                .unwrap_or_else(|| panic!("no {name} from {from}"))
        };
        // The newest first.
        assert_eq!(t[0]["name"], "KeyResponse");
        // The two hellos are in clear, with the sizes the log holds or none.
        let hello = find("ClientHello", "station-a");
        assert_eq!(
            (&hello["link"], &hello["seen"], &hello["to"]),
            (&json!("clients"), &json!("clear"), &json!("gateway"))
        );
        assert_eq!(hello["bytes"], Value::Null);
        let answer = find("ServerHello", "gateway");
        assert_eq!(answer["seen"], "clear");
        // What follows the handshake is sealed; a key is an identifier and a length.
        let asked = find("KeyRequest", "station-a");
        assert_eq!(asked["seen"], "sealed");
        assert_eq!(asked["detail"], "asks for a key of 32 bytes");
        let delivered = find("KeyResponse", "gateway");
        assert_eq!(delivered["seen"], "sealed");
        assert_eq!(delivered["bytes"], 110);
        assert_eq!(delivered["detail"], "carries key k1 (32 bytes)");
        // The other link: from the key manager, on this machine.
        let mixed = find("key for a session", "key manager");
        assert_eq!(
            (&mixed["link"], &mixed["seen"]),
            (&json!("key-manager"), &json!("local"))
        );
        assert!(mixed["detail"].as_str().unwrap().contains("key q1"));
        assert_eq!(find("key to deliver", "key manager")["link"], "key-manager");
        // A refusal shows what the stranger sent, as text.
        let refused = find("hello refused", "10.0.0.9:7");
        assert_eq!(refused["detail"], "<b>bad</b> signature");
        // Every message is on one of the two links, seen one of three ways.
        for m in t {
            assert!(["clients", "key-manager"].contains(&m["link"].as_str().unwrap()));
            assert!(["clear", "sealed", "local"].contains(&m["seen"].as_str().unwrap()));
        }
        // A hello with its sizes.
        let sized = [
            line(0, "startup", json!({})),
            line(
                1,
                "session",
                json!({
            "peer_address": "p:1", "client": "c", "suite": "std-5", "key_mode": "PqcOnly",
            "client_hello_bytes": 8903, "server_hello_bytes": 6300}),
            ),
        ];
        let s = summarize(sized.iter().map(String::as_str));
        assert_eq!(s["traffic"][1]["bytes"], 8903);
        assert_eq!(s["traffic"][0]["bytes"], 6300);
        assert!(s["traffic"][0]["detail"]
            .as_str()
            .unwrap()
            .contains("no key from the key manager"));
    }

    fn assessment() -> Value {
        json!({
            "format": "paraxiom-assessment/1",
            "survey-name": "site",
            "counts": {"quantum-vulnerable": 1, "no-cryptography": 1, "meets": 1},
            "points": [
                {"point": "gateway/22", "critical": true, "function": "administration", "importance": "high",
                 "basis": "identified from the service", "verdict": "quantum-vulnerable",
                 "service": {"label": "remote administration (SSH)", "product": "OpenSSH 10.6"},
                 "asked": {"recommended": "ML-DSA-65"}, "shown": [{"name": "ssh-ed25519"}, {"name": "rsa-sha2-512"}],
                 "reasons": ["ssh-ed25519 is not a post-quantum signature (vulnerable)"]},
                {"point": "undeclared-1/53", "critical": true, "function": "none", "importance": "critical",
                 "verdict": "no-cryptography", "service": {"label": "name resolution (DNS)", "product": "<i>x</i>"},
                 "shown": [], "reasons": []},
                {"point": "gateway/8443", "critical": false, "function": "key-delivery", "importance": "normal",
                 "verdict": "meets", "shown": [{"name": "ML-DSA-87"}], "reasons": []},
            ],
        })
    }

    #[test]
    fn a_network_assessment_is_shown_as_written_or_said_to_be_unreadable() {
        let dir = std::env::temp_dir().join(format!("pqtg-console-net-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("assessment.json");
        std::fs::write(&path, assessment().to_string()).unwrap();
        let n = network_of(&path.to_string_lossy());
        assert_eq!(n["attached"], true);
        assert_eq!(n["name"], "site");
        assert_eq!(n["critical"], 2);
        let points = n["points"].as_array().unwrap();
        assert_eq!(points.len(), 3);
        assert_eq!(points[0]["service"], "remote administration (SSH)");
        assert_eq!(points[0]["shown"], json!(["ssh-ed25519", "rsa-sha2-512"]));
        assert_eq!(points[0]["asked"], "ML-DSA-65");
        assert_eq!(points[1]["verdict"], "no-cryptography");
        // Text from the file stays text: the page writes it as such.
        assert_eq!(points[1]["product"], "<i>x</i>");
        assert_eq!(points[2]["critical"], false);
        // Another file than an assessment, or none, is said, and nothing is shown of it.
        std::fs::write(
            &path,
            "{\"format\":\"other\",\"points\":[{\"point\":\"x\"}]}",
        )
        .unwrap();
        let n = network_of(&path.to_string_lossy());
        assert!(n["error"].as_str().unwrap().contains("not an assessment"));
        assert!(n.get("points").is_none());
        std::fs::write(&path, "not json").unwrap();
        assert!(network_of(&path.to_string_lossy())["error"].is_string());
        assert!(network_of("/nonexistent/assessment.json")["error"].is_string());
        std::fs::remove_dir_all(&dir).unwrap();
        // With none attached, the state says so.
        let none = Sources {
            log_path: "/nonexistent".into(),
            audit_enabled: true,
            network: None,
            site: None,
            peer: None,
            labels: Vec::new(),
            key_manager: None,
            application: None,
        };
        assert_eq!(none.state()["network"], json!({"attached": false}));
        let parsed = parse(&args(&["--console", "--network", "a.json"]))
            .unwrap()
            .unwrap();
        assert_eq!(parsed.network.as_deref(), Some("a.json"));
        assert!(parse(&args(&["--console", "--network"])).is_err());
        assert!(parse(&args(&["--console", "--network", "a", "--network", "b"])).is_err());
    }

    #[test]
    fn an_empty_or_missing_log_says_so() {
        let s = summarize(std::iter::empty());
        assert_eq!(s["started"], false);
        assert_eq!(s["totals"]["sessions"], 0);
        let s = state_of("/nonexistent/audit.log", true);
        assert!(s["log"]["error"].is_string());
        assert_eq!(s["log"]["path"], "/nonexistent/audit.log");
        assert_eq!(
            state_of("/nonexistent/audit.log", false)["log"]["audit_enabled"],
            false
        );
    }

    #[test]
    fn the_lists_keep_the_latest_forty() {
        let mut lines = vec![line(
            0,
            "startup",
            json!({"version": "3", "listen_address": "a:1"}),
        )];
        for i in 1..=60u64 {
            lines.push(line(
                i % 60,
                "auth_failure",
                json!({"peer_address": format!("p:{i}"), "reason": "r"}),
            ));
        }
        let s = summarize(lines.iter().map(String::as_str));
        assert_eq!(s["totals"]["refused"], 60);
        let listed = s["refusals"].as_array().unwrap();
        assert_eq!(listed.len(), LISTED);
        assert_eq!(listed[0]["peer"], "p:60");
        assert_eq!(listed[LISTED - 1]["peer"], "p:21");
    }

    fn door() -> Door {
        Door::new("127.0.0.1:8480".parse().unwrap()).unwrap()
    }

    fn request(method: &str, target: &str, host: &str, key: &str) -> Request {
        Request {
            method: method.into(),
            target: target.into(),
            host: host.into(),
            bearer: key.into(),
        }
    }

    fn text(bytes: Vec<u8>) -> String {
        String::from_utf8(bytes).unwrap()
    }

    #[test]
    fn a_key_is_fresh_long_and_compared_whole() {
        let (a, b) = (door(), door());
        assert_eq!(a.key.len(), 64);
        assert!(a.key.bytes().all(|c| c.is_ascii_hexdigit()));
        assert_ne!(a.key, b.key);
        assert!(a.has_key(&a.key));
        assert!(!a.has_key(""));
        assert!(!a.has_key(&b.key));
        assert!(!a.has_key(&a.key[..63]));
        assert!(!a.has_key(&format!("{}0", a.key)));
        let mut one_off = a.key.clone().into_bytes();
        one_off[63] = if one_off[63] == b'0' { b'1' } else { b'0' };
        assert!(!a.has_key(std::str::from_utf8(&one_off).unwrap()));
    }

    #[test]
    fn the_head_of_a_request_is_read_for_three_things() {
        let r = Request::parse(
            "GET /state.json HTTP/1.1\r\nhOsT:  127.0.0.1:8480 \r\nAccept: */*\r\nAUTHORIZATION: Bearer abc\r\n",
        );
        assert_eq!(r, request("GET", "/state.json", "127.0.0.1:8480", "abc"));
        assert_eq!(Request::parse(""), Request::default());
        // Another scheme than Bearer carries no key.
        assert_eq!(
            Request::parse("GET / HTTP/1.1\r\nAuthorization: Basic abc").bearer,
            ""
        );
    }

    #[test]
    fn the_page_is_for_anyone_and_the_data_for_the_key() {
        let door = door();
        let state = || json!({"ok": true});
        let host = "127.0.0.1:8480";
        let page = text(answer(&request("GET", "/", host, ""), &door, state));
        assert!(page.starts_with("HTTP/1.1 200 OK\r\nContent-Type: text/html"));
        assert!(page.ends_with(PAGE));
        assert!(page.contains("Content-Security-Policy: default-src 'none'; script-src 'self'; style-src 'self'; connect-src 'self';"));
        assert!(!page.contains("unsafe-inline"));
        assert!(page.contains("X-Frame-Options: DENY"));
        assert!(page.contains("Cross-Origin-Resource-Policy: same-origin"));
        let css = text(answer(
            &request("GET", "/console.css", host, ""),
            &door,
            state,
        ));
        assert!(
            css.starts_with("HTTP/1.1 200 OK\r\nContent-Type: text/css") && css.ends_with(STYLE)
        );
        let js = text(answer(
            &request("GET", "/console.js", host, ""),
            &door,
            state,
        ));
        assert!(
            js.starts_with("HTTP/1.1 200 OK\r\nContent-Type: text/javascript")
                && js.ends_with(SCRIPT)
        );
        // The data: with the key, and with nothing else.
        let json = text(answer(
            &request("GET", "/state.json", host, &door.key),
            &door,
            state,
        ));
        assert!(json.starts_with("HTTP/1.1 200 OK\r\nContent-Type: application/json"));
        assert!(json.ends_with("{\"ok\":true}"));
        for target in ["/state.json", "/cbom.json"] {
            for key in [
                "",
                "0",
                &door.key[1..],
                &door.key.to_uppercase().replace('0', "o"),
            ] {
                let called = std::cell::Cell::new(false);
                let got = text(answer(&request("GET", target, host, key), &door, || {
                    called.set(true);
                    json!({})
                }));
                assert!(got.starts_with("HTTP/1.1 401"), "{target} {key:?}: {got}");
                assert!(!called.get(), "{target} with a wrong key read the log");
                assert!(!got.contains(&door.key));
            }
        }
    }

    #[test]
    fn a_request_for_another_host_or_another_thing_reads_nothing() {
        let door = door();
        let key = door.key.clone();
        for (r, status) in [
            // Another name for this machine, as a hostile site would use.
            (
                request("GET", "/state.json", "evil.example:8480", &key),
                "421",
            ),
            (request("GET", "/", "evil.example", ""), "421"),
            (request("GET", "/state.json", "127.0.0.1:9999", &key), "421"),
            (request("GET", "/state.json", "", &key), "421"),
            (
                request("POST", "/state.json", "127.0.0.1:8480", &key),
                "405",
            ),
            (request("DELETE", "/", "localhost:8480", &key), "405"),
            (request("GET", "/audit.log", "127.0.0.1:8480", &key), "404"),
            (
                request("GET", "/../../etc/passwd", "127.0.0.1:8480", &key),
                "404",
            ),
            (
                request("GET", "/state.json?x=1", "127.0.0.1:8480", &key),
                "404",
            ),
            (
                request("GET", "/console.html", "127.0.0.1:8480", &key),
                "404",
            ),
            (request("", "", "127.0.0.1:8480", &key), "405"),
        ] {
            let called = std::cell::Cell::new(false);
            let got = text(answer(&r, &door, || {
                called.set(true);
                json!({})
            }));
            assert!(
                got.starts_with(&format!("HTTP/1.1 {status}")),
                "{r:?}: {got}"
            );
            assert!(!called.get(), "{r:?} read the log");
        }
        // The names of this machine are accepted on a loopback door only.
        assert!(door.is_own_host("localhost:8480") && door.is_own_host("[::1]:8480"));
        let lan = Door::new("192.0.2.5:8480".parse().unwrap()).unwrap();
        assert!(lan.is_own_host("192.0.2.5:8480"));
        assert!(!lan.is_own_host("localhost:8480") && !lan.is_own_host("127.0.0.1:8480"));
    }

    #[test]
    fn the_page_loads_nothing_from_elsewhere_and_writes_no_markup_from_the_log() {
        for (name, file) in [("page", PAGE), ("style", STYLE), ("script", SCRIPT)] {
            for forbidden in [
                "http://",
                "https://",
                "//cdn",
                "innerHTML",
                "outerHTML",
                "insertAdjacentHTML",
                "document.write",
                "eval(",
                "new Function",
                "@import",
                "url(",
                "javascript:",
            ] {
                assert!(
                    !file.contains(forbidden),
                    "the {name} contains {forbidden:?}"
                );
            }
        }
        // Nothing inline in the page: no script body, no style block, no
        // style or event attribute. The policy would refuse them anyway.
        assert_eq!(PAGE.matches("<script").count(), 1);
        assert!(PAGE.contains("<script src=\"console.js\"></script>"));
        assert!(!PAGE.contains("<style") && !PAGE.contains(" style="));
        let event_attribute = PAGE
            .split_whitespace()
            .find(|word| word.starts_with("on") && word.contains("=\""));
        assert_eq!(event_attribute, None);
        assert!(SCRIPT.contains("textContent"));
        // The key leaves the address bar, and stays out of lasting storage.
        assert!(SCRIPT.contains("history.replaceState") && SCRIPT.contains("sessionStorage"));
        assert!(!SCRIPT.contains("localStorage.setItem(\"pqtg-console-key\""));
    }

    /// One of the script's two lists of French, as (English, French).
    fn french_list(name: &str) -> Vec<(String, String)> {
        let start = format!("const {name} = [\n");
        let list = SCRIPT
            .split_once(&start)
            .unwrap_or_else(|| panic!("the script has no list {name}"))
            .1
            .split_once("\n];")
            .expect("the list ends")
            .0;
        list.lines()
            .filter(|l| !l.trim_start().starts_with("//"))
            .map(|l| {
                let (en, fr) = l
                    .trim()
                    .strip_prefix("[\"")
                    .and_then(|l| l.strip_suffix("\"],"))
                    .and_then(|l| l.split_once("\", \""))
                    .unwrap_or_else(|| panic!("not a line of {name}: {l}"));
                assert!(!en.contains('"') && !fr.contains('"'), "a quote in {l}");
                (en.to_string(), fr.to_string())
            })
            .collect()
    }

    /// The fixed parts of a sentence of the list, and its {names}.
    fn parts_and_names(sentence: &str) -> (Vec<&str>, Vec<&str>) {
        let (mut parts, mut names, mut rest) = (Vec::new(), Vec::new(), sentence);
        while let Some(open) = rest.find('{') {
            let close = open + rest[open..].find('}').expect("a {name} closes");
            parts.push(&rest[..open]);
            names.push(&rest[open + 1..close]);
            rest = &rest[close + 1..];
        }
        parts.push(rest);
        (parts, names)
    }

    /// Whether `text` is a sentence of this English: its fixed parts in
    /// order, from end to end, with anything where a {name} stands. It is
    /// what the script's own matching accepts.
    fn is_said_by(english: &str, text: &str) -> bool {
        let (parts, _) = parts_and_names(english);
        let (first, last) = (parts[0], parts[parts.len() - 1]);
        if parts.len() == 1 {
            return english == text;
        }
        if text.len() < first.len() + last.len()
            || !text.starts_with(first)
            || !text.ends_with(last)
        {
            return false;
        }
        let mut middle = &text[first.len()..text.len() - last.len()];
        for part in &parts[1..parts.len() - 1] {
            match middle.find(part) {
                Some(at) => middle = &middle[at + part.len()..],
                None => return false,
            }
        }
        true
    }

    #[test]
    fn every_text_of_the_page_and_every_sentence_of_the_console_has_its_french() {
        // (The tests' own `text` reads an answer's bytes: the log's is `super::text`.)
        let (page, log) = (french_list("FR_PAGE"), french_list("FR_LOG"));
        let all: Vec<&(String, String)> = page.iter().chain(&log).collect();
        for (i, (en, fr)) in all.iter().enumerate() {
            assert!(!all[..i].iter().any(|(e, _)| e == en), "twice: {en:?}");
            let (mut a, mut b) = (parts_and_names(en).1, parts_and_names(fr).1);
            a.sort_unstable();
            b.sort_unstable();
            assert_eq!(a, b, "the names of {en:?} and of its French");
        }
        let has_line = |text: &str| all.iter().any(|(en, _)| en == text);
        // What the script does with a sentence from the log: its own line
        // in either list, or a pattern of the second.
        let translated = |text: &str| {
            has_line(text)
                || log
                    .iter()
                    .any(|(en, _)| en.contains('{') && is_said_by(en, text))
        };

        // The fixed texts of the page: each is marked, and holds text only.
        let mut marked = 0;
        for piece in PAGE.split("data-t>").skip(1) {
            let (text, after) = piece.split_once('<').expect("a marked element closes");
            assert!(after.starts_with('/'), "more than text in: {text}");
            let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
            assert!(has_line(&text), "no French for the page's {text:?}");
            marked += 1;
        }
        assert!(marked >= 50, "{marked} marked texts");

        // What the script writes itself goes through T("...").
        let mut written = 0;
        for piece in SCRIPT.split("T(\"").skip(1) {
            let english = piece.split_once('"').expect("a sentence closes").0;
            assert!(has_line(english), "no French for the script's {english:?}");
            written += 1;
        }
        assert!(written >= 50, "{written} sentences of the script");

        // What the console says of the log: one entry of every kind it
        // reads, and both forms where a sentence has two.
        let entry = |kind: &str, details: Value| json!({"timestamp": "2026-11-22T10:00:00Z", "event_type": kind, "details": details});
        let peer = "10.0.0.2:5000";
        let session = |suite: &str, mode: &str| {
            json!({"peer_address": peer, "client": "station-a", "wire": "4.0", "suite": suite,
                   "key_mode": mode, "client_hello_bytes": 10, "server_hello_bytes": 10})
        };
        let limited = |what: &str| {
            json!({"peer_address": peer, "client_key": "client:station-a",
                   "what": what, "limit_per_minute": 30})
        };
        let entries = vec![
            entry("segment_start", json!({"signed": true, "slh_dsa_vk": "aa"})),
            entry("segment_start", json!({"signed": true, "slh_dsa_vk": null})),
            entry(
                "startup",
                json!({"version": "3.0.0", "listen_address": "10.0.0.1:8443"}),
            ),
            entry(
                "wire4_ready",
                json!({"install_id": "abcd", "handshake_keys": ["ml-dsa-87:SHA3-256:k"]}),
            ),
            entry(
                "policy_loaded",
                json!({"versions": ["3.2", "4.0"], "today": [], "next": {"refused": [], "clients": [
                    {"name": "station-a", "profile": "standard",
                     "keys": [{"fingerprint": "ml-dsa-87:SHA3-256:a", "sae_ids": []}]}]}}),
            ),
            entry(
                "qkd_key_used",
                json!({"peer_address": peer, "qkd_key_id": "q1"}),
            ),
            entry("session", session("std-5", "Hybrid")),
            entry("session", session("compact", "PqcOnly")),
            entry("key_request", json!({"peer_address": peer, "size": 32})),
            entry(
                "key_delivered",
                json!({"peer_address": peer, "key_id": "k1", "key_bytes": 32, "frame_bytes": 110}),
            ),
            entry(
                "auth_failure",
                json!({"peer_address": "10.0.0.9:7", "reason": "the hello was already admitted"}),
            ),
            entry("rate_limited", limited("handshakes")),
            entry("rate_limited", limited("key requests")),
            entry("alarm", json!({"kind": "sae_drained"})),
            entry("signing_fault", json!({})),
            entry("error", json!({"context": "relay", "error": "x"})),
            entry(
                "tunnel_open",
                json!({"peer_address": "10.0.0.7:9", "client": "SHA3-256:abc", "wire": "relay-7",
                       "key_exchange": "ML-KEM-768", "signature": "Falcon-512"}),
            ),
            entry(
                "tunnel_closed",
                json!({"peer_address": "10.0.0.7:9", "client": "SHA3-256:abc",
                       "bytes_from_client": 10, "bytes_to_client": 20, "error": null}),
            ),
            entry(
                "tunnel_closed",
                json!({"peer_address": "10.0.0.7:8", "client": "SHA3-256:abc",
                       "bytes_from_client": null, "bytes_to_client": null, "error": "reset"}),
            ),
            entry(
                "tunnel_refused",
                json!({"peer_address": "10.0.0.7:7", "reason": "relay client SHA3-256:zzz is not in the allow-list; refusing before encapsulation"}),
            ),
        ];
        let peers = BTreeMap::from([(peer.to_string(), "station-a".to_string())]);
        let mut sentences: Vec<String> = entries
            .iter()
            .filter_map(|e| feed_line(e, &peers))
            .map(|line| super::text(&line, "text").to_string())
            .collect();
        assert_eq!(sentences.len(), 15, "one line of activity per kind");
        // What the tunnel says when it refuses a client that is not listed.
        sentences.push(
            "relay client SHA3-256:zzz is not in the allow-list; refusing before encapsulation"
                .into(),
        );
        assert!(include_str!("relay.rs")
            .contains("is not in the allow-list; refusing before encapsulation"));
        let messages = traffic(&entries);
        assert_eq!(messages.len(), 9, "the messages of the two links");
        // The names of the wire's own messages are not translated.
        let wire_names = ["ClientHello", "ServerHello", "KeyRequest", "KeyResponse"];
        for m in &messages {
            for field in ["name", "seen", "detail"] {
                if !(field == "name" && wire_names.contains(&super::text(m, field))) {
                    sentences.push(super::text(m, field).to_string());
                }
            }
        }
        let suites = BTreeMap::from([("std-5".to_string(), 1), ("compact".to_string(), 1)]);
        let listed = inventory(&entries, &suites, 2);
        let listed = listed.as_array().unwrap();
        assert_eq!(
            listed.len(),
            ALGORITHMS.len() - 3,
            "all but ML-DSA-65, SLH-DSA-SHAKE-128f and SLH-DSA-SHAKE-256f"
        );
        for a in listed {
            sentences.push(super::text(a, "kind").to_string());
            for place in a["where"].as_array().unwrap() {
                sentences.push(place.as_str().unwrap().to_string());
            }
        }
        sentences.push("no final standard".into());
        assert!(ALGORITHMS.iter().any(|a| a.standard == "no final standard"));

        // The gateway's reasons for refusing a hello, as its log has them.
        use crate::handshake4::Refused;
        let refusals = [
            Refused::Malformed(crate::wire4::WireError::NotWire4),
            Refused::WrongTarget,
            Refused::UnknownClient,
            Refused::TunnelNotAllowed,
            Refused::ClientAlgorithm(crate::suite::SigAlg::MlDsa65),
            Refused::SaeNotBound,
            Refused::Offer("no suite in common".into()),
            Refused::Retired {
                suite: crate::suite::Suite::Std3,
                order: 4,
            },
            Refused::BadSignature,
            Refused::Stale { skew_secs: 400 },
            Refused::Replay,
            Refused::ReplayCacheFull,
        ];
        for refusal in &refusals {
            // A reason added to the gateway stops this test from building
            // until it is listed above, and so given its French.
            match refusal {
                Refused::Malformed(_)
                | Refused::WrongTarget
                | Refused::UnknownClient
                | Refused::TunnelNotAllowed
                | Refused::ClientAlgorithm(_)
                | Refused::SaeNotBound
                | Refused::Offer(_)
                | Refused::Retired { .. }
                | Refused::BadSignature
                | Refused::Stale { .. }
                | Refused::Replay
                | Refused::ReplayCacheFull => {}
            }
            sentences.push(refusal.to_string());
        }
        // How the gateway's log opens a reason of wire 4.0 (src/proxy.rs).
        let proxy = include_str!("proxy.rs");
        for who in ["a registered client", "unauthenticated"] {
            assert!(proxy.contains(&format!("\"{who}\"")), "{who}");
            sentences.push(format!("wire 4.0, {who}: the replay guard is full"));
        }
        assert!(proxy.contains("format!(\"wire {WIRE_4_0}, {who}: {refusal}\")"));

        for sentence in &sentences {
            assert!(
                translated(sentence),
                "no French for the console's {sentence:?}"
            );
        }
        // The matching itself: a pattern is the whole sentence, in order.
        assert!(is_said_by("{who} refused: {reason}", "a refused: b: c"));
        assert!(!is_said_by("{who} refused: {reason}", "a refused"));
        assert!(!is_said_by("suite {name}", "a suite std-5"));
        assert!(!is_said_by(
            "key {id} ({n} bytes)",
            "key k1 (32 bytes) more"
        ));
    }

    #[tokio::test]
    async fn over_a_socket_the_page_and_the_state_come_back() {
        let dir = std::env::temp_dir().join(format!("pqtg-console-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("audit.log");
        std::fs::write(&path, log().join("\n")).unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let door = Door::new(addr).unwrap();
        let key = door.key.clone();
        let network = dir.join("assessment.json");
        std::fs::write(&network, assessment().to_string()).unwrap();
        let sources = Sources {
            log_path: path.to_string_lossy().into_owned(),
            audit_enabled: true,
            network: Some(network.to_string_lossy().into_owned()),
            site: None,
            peer: None,
            labels: Vec::new(),
            key_manager: None,
            application: None,
        };
        let server = tokio::spawn(serve(listener, door, sources));
        let get = |target: &'static str, host: String, key: String| async move {
            let mut s = TcpStream::connect(addr).await.unwrap();
            s.write_all(
                format!(
                    "GET {target} HTTP/1.1\r\nHost: {host}\r\nAuthorization: Bearer {key}\r\n\r\n"
                )
                .as_bytes(),
            )
            .await
            .unwrap();
            let mut out = Vec::new();
            s.read_to_end(&mut out).await.unwrap();
            String::from_utf8(out).unwrap()
        };
        let own = addr.to_string();
        assert!(get("/", own.clone(), String::new())
            .await
            .contains("<title>PQTG console</title>"));
        let answer = get("/state.json", own.clone(), key.clone()).await;
        let body = answer.split("\r\n\r\n").nth(1).unwrap();
        let state: Value = serde_json::from_str(body).unwrap();
        assert_eq!(state["totals"]["sessions"], 2);
        assert_eq!(state["log"]["audit_enabled"], true);
        assert_eq!(state["network"]["critical"], 2);
        assert!(get("/cbom.json", own.clone(), key.clone())
            .await
            .contains("CycloneDX"));
        assert!(get("/state.json", own.clone(), "wrong".into())
            .await
            .starts_with("HTTP/1.1 401"));
        assert!(get("/state.json", "evil.example".into(), key.clone())
            .await
            .starts_with("HTTP/1.1 421"));
        assert!(get("/nothing", own, key).await.starts_with("HTTP/1.1 404"));
        server.abort();
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
