//! PQTG: Post-quantum secure proxy for QKD hardware APIs.

use anyhow::Result;
use std::path::Path;
use std::sync::Arc;
use std::time::Duration;
use tokio::net::TcpListener;
use tracing::{error, info, warn};
use tracing_subscriber::{layer::SubscriberExt, util::SubscriberInitExt};

mod audit;
mod auth;
mod client4;
mod config;
mod console;
mod crypto;
mod fault_record;
mod hud;
// Wire 4.0: what each end checks. The gateway uses the server's end
// (`proxy::ProxyServer::handshake_v4`) and `--fetch-keys` the client's;
// what neither calls is kept for the library, hence the allow.
#[allow(dead_code)]
mod handshake4;
// The record of an install. The binary reaches it through the record
// commands (`src/recordcli.rs`).
#[allow(dead_code)]
mod install_record;
mod kdf;
mod keycli;
// The key store. The binary reaches it through the key commands
// (`src/keycli.rs`), and the gateway signs its wire 4.0 handshakes and its
// audit log with keys of it; the parts nothing in the binary calls are kept
// for the library, hence the allow.
#[allow(dead_code)]
mod keystore;
// A value a reload replaces whole: who the clients' file lets in. What the
// binary does not call is kept for the library, hence the allow.
#[allow(dead_code)]
mod live;
mod physical_pad;
// The policy per peer. The binary loads the client registry at start,
// prints it (`--print-policy`) and judges every wire 4.0 hello against it;
// what it does not call is kept for the library, hence the allow.
#[allow(dead_code)]
mod policy;
mod provider;
mod proxy;
mod qkd_client;
mod ratelimit;
mod recordcli;
mod relay;
mod relay_position;
// Reading the clients' file again while the gateway runs (SIGHUP).
mod reload;
mod replay;
// Wire 4.0: its session, which `handshake_v4` opens. What the binary does
// not call is kept for the library, hence the allow.
#[allow(dead_code)]
mod session4;
mod signing;
// The status log. The binary uses only how it writes values (the record of
// an install is written the same way); nothing in the gateway or the relay
// runs or checks a log yet, hence the allow.
#[allow(dead_code)]
mod statuslog;
// The registry of algorithms, the suites and the choice rule of wire 4.0.
// The binary reads the sizes of its keys and ciphertexts from it
// (`src/crypto.rs`) and chooses a suite with it; what it does not call is
// kept for the library, hence the allow.
#[allow(dead_code)]
mod suite;
// The orders of the root (`security.suite_order_root`). The binary opens the
// order book and hands the order in force to its servers; what it does not
// call (writing an order, for one) is kept for the library, hence the allow.
#[allow(dead_code)]
mod suite_order;
#[cfg(test)]
mod test_log;
// The switch of suite inside an open tunnel (`src/relay.rs`).
mod tunnel_switch;
// Wire 4.0: its two hello messages and its key schedule, which the gateway
// and `--fetch-keys` speak. What the binary does not call is kept for the
// library, hence the allow.
#[allow(dead_code)]
mod wire4;

use config::Config;
use proxy::ProxyServer;

#[tokio::main]
async fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().collect();
    // The key commands of the key store: `--generate-keys` with options,
    // `--migrate-identity`, `--print-keys` (`src/keycli.rs`). Before the
    // plain `--generate-keys` below, which stays as it was.
    if let Some(command) = keycli::parse(args.get(1..).unwrap_or_default())? {
        return run_key_command(&command);
    }
    // The record commands: `--print-install-request`,
    // `--sign-install-record`, `--check-install-record`
    // (`src/recordcli.rs`).
    if let Some(command) = recordcli::parse(args.get(1..).unwrap_or_default())? {
        return run_record_command(&command);
    }
    // The console: `--console [--listen ADDRESS:PORT]` (`src/console.rs`).
    // It reads the configuration for the path of the audit log, and that
    // log; it loads no key and makes no signature.
    if let Some(command) = console::parse(args.get(1..).unwrap_or_default())? {
        let path = config::daemon_config_path();
        let content = std::fs::read_to_string(&path)
            .map_err(|e| anyhow::anyhow!("reading the configuration file {path}: {e}"))?;
        let config = Config::parse(&content)
            .map_err(|e| anyhow::anyhow!("the configuration file {path}: {e:#}"))?;
        return console::run(&command, &config).await;
    }
    // The same reading in a terminal: `--hud` (`src/hud.rs`). No port.
    if let Some(command) = hud::parse(args.get(1..).unwrap_or_default())? {
        let path = config::daemon_config_path();
        let content = std::fs::read_to_string(&path)
            .map_err(|e| anyhow::anyhow!("reading the configuration file {path}: {e}"))?;
        let config = Config::parse(&content)
            .map_err(|e| anyhow::anyhow!("the configuration file {path}: {e:#}"))?;
        return hud::run(&command, &config).await;
    }
    // The client of wire 4.0: `--fetch-keys SETTINGS [--count N]`
    // (`src/client4.rs`).
    if let Some(command) = client4::parse(args.get(1..).unwrap_or_default())? {
        return run_fetch_keys(&command).await;
    }
    if args.len() > 1 && args[1] == "--generate-keys" {
        return generate_proxy_keys();
    }
    if args.len() > 1 && args[1] == "--print-fingerprint" {
        return print_identity_fingerprint();
    }
    if args.len() > 1 && args[1] == "--print-policy" {
        return print_policy(&args[2..]);
    }
    if args.len() > 1 && args[1] == "--verify-audit-log" {
        return verify_audit_log(&args[2..]);
    }
    if args.len() > 1 && args[1] == "--generate-pad" {
        return generate_pad(&args[2..]);
    }

    tracing_subscriber::registry()
        .with(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| "pq_qkd_proxy=info,tower=warn".into()),
        )
        .with(tracing_subscriber::fmt::layer())
        .init();

    info!("Starting PQTG v{}", env!("CARGO_PKG_VERSION"));

    // A signing fault in an earlier run leaves a record where
    // PQTG_FAULT_RECORD says (src/signing.rs, SPECS.md section 10). While one
    // exists this process makes no signature, accepts no connection and draws
    // no pad key: the check stops it here with exit code 86. With no record,
    // it stops the start with an error (exit code 1) where a record could not
    // be written. It comes before the configuration is read, so every mode
    // that signs is covered: the gateway, the relay server and the relay
    // client (tests/fault_record_cli.rs runs this binary to check that). Of
    // the commands above, the key commands sign, a key being tried when it
    // is loaded, and make the same check first (`run_key_command`); the
    // others make no signature and do not check.
    signing::check_fault_record_at_startup()?;

    // The cryptographic provider says what it is, and shows that it signs
    // and verifies with every algorithm it offers, before anything is served
    // (src/provider.rs). After the fault record check, so that a process
    // stopped by a signing fault makes no trial signature either.
    signing::provider_startup_check()?;

    let config_path = config::daemon_config_path();
    let config = Config::load(&config_path)?;
    let config = Arc::new(config);
    info!("Loaded configuration from {}", config_path);

    // Standalone relay: a drop-in post-quantum sidecar in front of any TCP
    // service, with no ETSI-014 gateway. It binds no proxy port and never calls
    // a QKD vendor, so a chain can put it in front of validator or RPC traffic
    // without running (or configuring) the gateway half at all.
    // The orders of the root, if this gateway trusts one
    // (`src/suite_order.rs`): opened before anything is served, and a root
    // key or an order that does not read stops the start.
    let order_book = open_order_book(&config)?;
    let orders = order_book.as_ref().map(|(book, _)| book.in_force());

    if config.relay.is_enabled() && config.relay.standalone {
        info!("PQTG relay standalone mode (no ETSI-014 gateway)");
        let order_book = order_book.map(|(book, at_start)| {
            book.say(&Ok(at_start));
            book
        });
        let tunnel_clients = spawn_relay(config.clone(), orders)?;
        reload_on_hangup(
            reload::ClientsFile::new(config.clone(), None, tunnel_clients),
            order_book,
        )?;
        // Park forever; the relay runs in its own task.
        loop {
            tokio::time::sleep(tokio::time::Duration::from_secs(3600)).await;
        }
    }

    // Load the identity once: the gateway and the audit-log signer share it.
    let (host_key, persisted) = ProxyServer::load_identity(&config.security.proxy_private_key)?;
    let host_key = Arc::new(host_key);
    // `audit_enabled = false` used to be ignored: the log was written anyway.
    // With the log never initialised, every audit::log_* call is a no-op.
    if config.security.audit_enabled {
        let audit_log = audit::init_with(
            &config.security.audit_log,
            audit_signer(&config, &host_key, persisted)?,
            config.security.audit_checkpoint_events,
        )?;
        audit::log_startup(&config);
        audit_log.spawn_checkpointer(Duration::from_secs(config.security.audit_checkpoint_secs));
    } else {
        warn!("Audit logging is disabled (audit_enabled = false): no control-plane events are recorded.");
    }

    // Relay mode runs alongside the ETSI-014 gateway, not instead of it. A
    // deployment can front QKD key delivery, relay arbitrary TCP, or both.
    // Said once the audit log is there to keep it.
    let order_book = order_book.map(|(book, at_start)| {
        book.say(&Ok(at_start));
        book
    });

    let tunnel_clients = if config.relay.is_enabled() {
        spawn_relay(config.clone(), orders.clone())?
    } else {
        None
    };

    let proxy = ProxyServer::with_identity(config.clone(), host_key).await?;
    let proxy = match orders {
        Some(orders) => proxy.obeying(orders),
        None => proxy,
    };
    // From here a SIGHUP reads the clients' file again, for key delivery
    // and for the tunnel (`src/reload.rs`), and the order file of the root
    // (`src/suite_order.rs`).
    reload_on_hangup(
        reload::ClientsFile::new(config.clone(), Some(proxy.clients()), tunnel_clients),
        order_book,
    )?;
    let listener = TcpListener::bind(&config.proxy.listen).await?;
    info!("PQTG listening on {}", config.proxy.listen);

    proxy.check_vendor_api().await?;

    // Holds at most `proxy.max_connections` connections, and bounds what one
    // source can take of them.
    proxy.serve(listener).await
}

/// Read the clients' file again at each SIGHUP, without a restart
/// (`src/reload.rs`): who it lets in is put in force for the hellos that
/// arrive from then on, and a file that does not read is refused whole. The
/// signal's default is to stop the process; from here on it no longer does,
/// also where nothing is served from the clients' file, so that a reload
/// asked of such a gateway by habit does not stop it.
#[cfg(unix)]
fn reload_on_hangup(
    clients: reload::ClientsFile,
    orders: Option<Arc<suite_order::OrderBook>>,
) -> Result<()> {
    use anyhow::Context;
    use tokio::signal::unix::{signal, SignalKind};

    let mut hangup =
        signal(SignalKind::hangup()).context("listening for SIGHUP (reload the clients' file)")?;
    if clients.serves_anyone() {
        info!(
            "Reload: SIGHUP reads the clients' file again without a restart (kill -HUP {})",
            std::process::id()
        );
    }
    tokio::spawn(async move {
        while hangup.recv().await.is_some() {
            // The order file first: a reload that brings both an order and
            // the lines it needs puts the order in force, then the lines.
            if let Some(orders) = &orders {
                orders.read_again_and_say();
            }
            if clients.serves_anyone() {
                // Said in the log and in the audit log, done or refused.
                let _ = clients.reload();
            } else if orders.is_some() {
                // Nothing but the order file is read again here.
            } else {
                warn!(
                    "Reload: SIGHUP received, and nothing here is served from the clients'                      file (a tunnel under relay-7 reads its clients from the configuration                      file, at the start). Nothing changed."
                );
            }
        }
    });
    Ok(())
}

/// Where there is no SIGHUP there is no reload: a change of the clients'
/// file takes a restart, as before.
#[cfg(not(unix))]
fn reload_on_hangup(
    _clients: reload::ClientsFile,
    _orders: Option<Arc<suite_order::OrderBook>>,
) -> Result<()> {
    Ok(())
}

/// Open the orders of the root, when the configuration names one
/// (`security.suite_order_root`, `src/suite_order.rs`): the book, and what
/// reading the order file at the start did. An error stops the start.
fn open_order_book(
    config: &Config,
) -> Result<Option<(Arc<suite_order::OrderBook>, suite_order::ReadOrder)>> {
    use anyhow::Context;
    let Some((root, order, obeyed)) = config.security.suite_order_paths() else {
        return Ok(None);
    };
    let folder = config
        .security
        .key_store
        .as_deref()
        .expect("validated at config load");
    let install_id = keystore::KeyStore::install_id_of(Path::new(folder)).with_context(|| {
        format!("reading the install identifier of the key store {folder} for the suite orders")
    })?;
    let (book, at_start) = suite_order::OrderBook::open(
        Path::new(&root),
        Path::new(&order),
        Path::new(&obeyed),
        &install_id,
    )
    .map_err(|why| anyhow::anyhow!("suite orders (security.suite_order_root): {why}"))?;
    Ok(Some((Arc::new(book), at_start)))
}

/// What signs the audit log's checkpoints in this run (`src/audit.rs`).
///
/// - With a key store (`security.key_store`) that holds an audit key: that
///   key, SLH-DSA-SHAKE-256s, category 5. The store is opened here, which
///   loads and tries every key in it; a store that does not open stops the
///   start. If every audit key has ended, the one that ended last still
///   signs, and a line at each start says so.
/// - Otherwise the SLH-DSA-SHAKE-128f key of the persisted identity,
///   category 1, as before, and a line at each start says so. Signatures by
///   an identity made for this run alone could never be checked against a
///   published `proxy.pub`, so such an identity does not sign.
/// - With neither, the log is chained and not signed.
fn audit_signer(
    config: &Config,
    host_key: &Arc<crypto::PqKeyExchange>,
    persisted: bool,
) -> Result<Option<audit::CheckpointSigner>> {
    use anyhow::Context;
    use audit::{AuditKeyChoice, CheckpointSigner};

    const MAKE: &str =
        "--generate-keys --alg slh-dsa-shake-256s --role audit (SPECS.md section 4.1)";
    let with_the_identity = |why: &str, to_do: &str| {
        if persisted {
            warn!(
                "Audit log: checkpoints are signed with the identity's SLH-DSA-SHAKE-128f key, \
                 category 1, because {why}. For category 5, {to_do}."
            );
            Some(CheckpointSigner::Identity(Arc::clone(host_key)))
        } else {
            warn!("The audit log will not be signed: there is no persisted identity, and {why}.");
            None
        }
    };
    let Some(folder) = config
        .security
        .key_store
        .as_deref()
        .filter(|folder| !folder.trim().is_empty())
    else {
        return Ok(with_the_identity(
            "the configuration names no key store",
            &format!("set key_store under [security] and make an audit key: {MAKE}"),
        ));
    };
    let store = Arc::new(
        keystore::KeyStore::open(Path::new(folder))
            .with_context(|| format!("opening the key store {folder} (security.key_store)"))?,
    );
    info!(
        "Key store {folder}: install {}, {} key(s), each loaded and tried",
        store.printed_install_id(),
        store.keys().len()
    );
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .context("the clock reads a time before 1970")?
        .as_secs();
    Ok(match audit::choose_audit_key(&store, now) {
        AuditKeyChoice::Current(key) => {
            info!(
                "Audit log: checkpoints are signed with the audit key {} (category 5)",
                key.printed_fingerprint()
            );
            Some(CheckpointSigner::AuditKey(key))
        }
        AuditKeyChoice::Ended(key) => {
            let ended = i64::try_from(key.not_after())
                .ok()
                .and_then(|s| chrono::DateTime::from_timestamp(s, 0))
                .map_or_else(
                    || format!("second {} since 1970", key.not_after()),
                    |t| t.format("%Y-%m-%d").to_string(),
                );
            warn!(
                "Audit log: the audit key {} ended on {ended}. It still signs the checkpoints \
                 (category 5): a log signed by a key past its date is worth more than one \
                 that is not signed. Make the next audit key: {MAKE}.",
                key.printed_fingerprint()
            );
            Some(CheckpointSigner::AuditKey(key))
        }
        AuditKeyChoice::None => with_the_identity(
            "the key store holds no audit key",
            &format!("make one: {MAKE}"),
        ),
    })
}

/// Start the post-quantum relay in whichever mode the config selects.
///
/// The relay uses the SAME appliance identity as the gateway, so a client that
/// has pinned this appliance's fingerprint recognises it on either path. The
/// config was validated at load, so the unwraps below cannot fire.
///
/// Returns the clients' file of the tunnel server when it answers wire 4.0,
/// as a reload replaces it (`src/reload.rs`); `None` in every other mode.
fn spawn_relay(
    config: Arc<Config>,
    orders: Option<Arc<suite_order::Orders>>,
) -> Result<Option<Arc<live::Live<policy::ClientRegistry>>>> {
    use crate::crypto::PqKeyExchange;
    use crate::relay::{RelayClient, RelayServer, Wire4Dial};
    use anyhow::Context;

    // The identity of two keys, which `relay-7` signs with. A tunnel under
    // wire 4.0 signs with keys of the key store and needs none.
    let identity = || -> Result<Arc<PqKeyExchange>> {
        Ok(Arc::new(
            PqKeyExchange::load_if_present(&config.security.proxy_private_key)?.ok_or_else(
                || {
                    anyhow::anyhow!(
                        "relay is enabled but there is no persisted identity at {}. \
                         Run --generate-keys first: a relay that regenerates its identity \
                         on every restart cannot be pinned by its peers.",
                        config.security.proxy_private_key
                    )
                },
            )?,
        ))
    };
    // Validated at config load.
    let wire4 = config.relay.wire4()?;

    let listen = config.relay.listen.expect("validated at config load");

    // Validated at config load too; opened again here and kept for the life
    // of the process. The open takes the pad's lock, so no other process can
    // use this copy while the relay runs.
    let physical = config.relay.physical_keys()?;
    if let Some((pad, policy)) = &physical {
        info!(
            "relay: physical keys from the pad {} (pad id {}, side {}, policy {policy:?}): {} of \
             {} keys left on this side; up to {} drawn ahead, which a restart loses",
            pad.path().display(),
            crate::physical_pad::hex(&pad.pad_id()),
            pad.side(),
            pad.remaining(),
            pad.keys_per_side(),
            pad.ready_keys()
        );
        warn!(
            "relay: the pad is a bench stand-in for a physical link, not a link: its keys are \
             only as secret as the file and every copy of it"
        );
    }
    // Validated at config load too. The relay logs it when it starts serving,
    // with a WARN if it is 0.
    let window = crate::relay::CommitWindow::new(config.relay.commit_window()?);
    let mut tunnel_clients = None;

    match config.relay.mode.as_str() {
        "server" => {
            let backend = config.relay.backend.expect("validated at config load");
            let max = config.relay.max_connections;
            // Built before anything is spawned: a server that cannot answer
            // stops the start.
            let server = if wire4 {
                // The key store and the clients' file of key delivery: the
                // same keys sign, and the same lines name the clients.
                let folder = config
                    .security
                    .key_store
                    .as_deref()
                    .expect("validated at config load");
                let keys = keystore::KeyStore::open(Path::new(folder)).with_context(|| {
                    format!("opening the key store {folder} for the tunnel (security.key_store)")
                })?;
                let registry = Arc::new(live::Live::new(policy::ClientRegistry::load(
                    &config.security.authorized_keys,
                )?));
                tunnel_clients = Some(registry.clone());
                RelayServer::for_wire4_obeying(
                    Arc::new(keys),
                    registry,
                    orders.unwrap_or_else(suite_order::no_orders),
                    backend,
                    max,
                )?
            } else {
                // Validated at config load too; parsed again here so the
                // policy handed to the server is the one the operator wrote.
                let clients = config.relay.client_policy()?;
                RelayServer::new(identity()?, backend, max, clients)
            };
            let mut server = server
                .with_commit_window(window)
                .with_client_handshakes_per_minute(config.relay.client_handshakes_per_minute);
            if let Some((pad, policy)) = physical {
                server = server.with_physical_keys(pad, policy);
            }
            tokio::spawn(async move {
                let listener = match TcpListener::bind(listen).await {
                    Ok(l) => l,
                    Err(e) => {
                        error!("relay could not bind {listen}: {e}");
                        return;
                    }
                };
                if let Err(e) = server.serve(listener).await {
                    error!("relay server exited: {e:#}");
                }
            });
            info!("relay: server mode, {listen} -> {backend}");
        }
        "client" => {
            let (client, remote) = if wire4 {
                let settings = config.relay.tunnel_settings()?;
                let keys = keystore::KeyStore::open(Path::new(&settings.key_store))
                    .with_context(|| format!("opening the key store {}", settings.key_store))?;
                let dial = Wire4Dial::new(
                    settings.client_config(0)?,
                    Arc::new(keys),
                    settings.serial_file.clone(),
                )?;
                let dial = if config.relay.answer_switch {
                    dial.answering_switches()
                } else {
                    dial
                };
                let remote = settings.gateway.clone();
                (RelayClient::for_wire4(dial, remote.clone()), remote)
            } else {
                let remote = config.relay.remote.expect("validated at config load");
                // Validated at config load too, but parse again here so the
                // policy handed to the client is the one the operator wrote,
                // not a default.
                let policy = config.relay.pin_policy()?;
                (
                    RelayClient::new(identity()?, remote, policy),
                    remote.to_string(),
                )
            };
            let mut client = client.with_commit_window(window);
            if let Some((pad, policy)) = physical {
                client = client.with_physical_keys(pad, policy);
            }
            tokio::spawn(async move {
                let listener = match TcpListener::bind(listen).await {
                    Ok(l) => l,
                    Err(e) => {
                        error!("relay client could not bind {listen}: {e}");
                        return;
                    }
                };
                if let Err(e) = client.serve(listener).await {
                    error!("relay client exited: {e:#}");
                }
            });
            info!("relay: client mode, {listen} -> {remote}");
        }
        other => anyhow::bail!(
            "unreachable relay mode {other}: config validation should have caught this"
        ),
    }
    Ok(tunnel_clients)
}

/// `--print-policy`: print who the allowed-keys file lets in, read as the
/// gateway reads it (`policy::print_policy`). It reads the daemon's own
/// configuration file, parsed and not validated, and makes no signature.
fn print_policy(args: &[String]) -> Result<()> {
    use anyhow::Context;

    if let Some(extra) = args.first() {
        anyhow::bail!("--print-policy takes no argument, and got {extra:?}");
    }
    let config_path = config::daemon_config_path();
    let content = std::fs::read_to_string(&config_path)
        .with_context(|| format!("reading the configuration file {config_path}"))?;
    let config =
        Config::parse(&content).with_context(|| format!("the configuration file {config_path}"))?;
    print!("{}", policy::print_policy(&config)?);
    Ok(())
}

/// Run one of the key commands of the key store (`src/keycli.rs`) and print
/// what it answers.
///
/// A key signs once when it is loaded, and each of these commands loads
/// keys. So the signing fault record is looked for first, as before serving:
/// while one exists this process makes no signature, a trial one included,
/// and stops with exit code 86.
///
/// The configuration is the daemon's own file, parsed and not validated:
/// validating opens the relay's pad and takes its lock, which a running
/// relay holds, and these commands read only where the keys are.
fn run_key_command(command: &keycli::KeyCommand) -> Result<()> {
    use anyhow::Context;

    signing::check_fault_record_at_startup()?;
    let config_path = config::daemon_config_path();
    let content = std::fs::read_to_string(&config_path)
        .with_context(|| format!("reading the configuration file {config_path}"))?;
    let config =
        Config::parse(&content).with_context(|| format!("the configuration file {config_path}"))?;
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .context("the clock reads a time before 1970")?
        .as_secs();
    print!("{}", keycli::run(&config, command, now)?);
    Ok(())
}

/// Run the client of wire 4.0 (`src/client4.rs`) and print its report.
///
/// It opens the client's key store, and a key signs once when it is
/// loaded: the signing fault record is looked for first, as for the key
/// commands. It reads the settings file it is given and not the daemon's
/// configuration.
async fn run_fetch_keys(command: &client4::FetchCommand) -> Result<()> {
    use anyhow::Context;

    signing::check_fault_record_at_startup()?;
    let content = std::fs::read_to_string(&command.settings)
        .with_context(|| format!("reading the settings file {}", command.settings))?;
    let settings = client4::ClientSettings::parse(&content)
        .with_context(|| format!("the settings file {}", command.settings))?;
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .context("the clock reads a time before 1970")?
        .as_secs();
    print!(
        "{}",
        client4::fetch(&settings, command.count, now)
            .await?
            .render()
    );
    Ok(())
}

/// Run one of the record commands (`src/recordcli.rs`) and print what it
/// answers.
///
/// The two that read a key store load its keys, and a key signs once when
/// it is loaded: for them the signing fault record is looked for first, as
/// for the key commands, and the daemon's configuration is read, parsed and
/// not validated. The third, which checks a record, reads the files it is
/// given and nothing else, makes no signature, and runs with no
/// configuration at all.
fn run_record_command(command: &recordcli::RecordCommand) -> Result<()> {
    use anyhow::Context;

    let config = if recordcli::opens_a_key_store(command) {
        signing::check_fault_record_at_startup()?;
        let config_path = config::daemon_config_path();
        let content = std::fs::read_to_string(&config_path)
            .with_context(|| format!("reading the configuration file {config_path}"))?;
        Some(
            Config::parse(&content)
                .with_context(|| format!("the configuration file {config_path}"))?,
        )
    } else {
        None
    };
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .context("the clock reads a time before 1970")?
        .as_secs();
    print!("{}", recordcli::run(config.as_ref(), command, now)?);
    Ok(())
}

/// Check an audit log against the keys given.
/// Usage: `--verify-audit-log <audit.log> [proxy.pub] [--audit-key FINGERPRINT]...`
///
/// - `proxy.pub` is the gateway's public bundle, for the segments its
///   identity signed. It defaults to `PQTG_IDENTITY_PUB`, then
///   `/etc/pq-qkd-proxy/proxy.pub`; with an audit key given, that last
///   default may be absent.
/// - `--audit-key` gives the fingerprint of an audit key, as `--print-keys`
///   prints it (`slh-dsa-shake-256s:SHA3-256:...`), for the segments it
///   signed. The public key itself is in the log; it counts only when its
///   fingerprint is one given here.
///
/// Exits 0 when no check failed and every segment has a verified checkpoint,
/// 1 when a check fails, and 2 when part of the log cannot be verified (a
/// run without a signing key, a run with no checkpoint, or a file that
/// starts mid-run). Events after a segment's last checkpoint are reported,
/// not failed: nothing has signed them yet.
fn verify_audit_log(args: &[String]) -> Result<()> {
    use crate::crypto::{FALCON_512_VK_LEN, SLH_DSA_SHAKE128F_VK_LEN};
    use anyhow::Context;
    use std::io::BufReader;

    const USAGE: &str =
        "usage: --verify-audit-log <audit.log> [proxy.pub] [--audit-key FINGERPRINT]...";
    let mut args = args.iter();
    let log_path = args.next().ok_or_else(|| anyhow::anyhow!(USAGE))?;
    let mut given_bundle: Option<String> = None;
    let mut audit_keys: Vec<[u8; 32]> = Vec::new();
    let mut audit_printed: Vec<String> = Vec::new();
    while let Some(arg) = args.next() {
        if arg == "--audit-key" {
            let text = args
                .next()
                .ok_or_else(|| anyhow::anyhow!("--audit-key needs a fingerprint\n{USAGE}"))?;
            let (algorithm, print) = keystore::parse_fingerprint(text)
                .with_context(|| format!("--audit-key {text:?}"))?;
            if algorithm != keystore::KeyAlg::SlhDsaShake256s {
                anyhow::bail!(
                    "--audit-key {text:?} is the fingerprint of a {} key, and an audit key is \
                     slh-dsa-shake-256s",
                    algorithm.name()
                );
            }
            if !audit_keys.contains(&print) {
                audit_keys.push(print);
                audit_printed.push(keystore::format_fingerprint(algorithm, &print));
            }
        } else if arg.starts_with("--") {
            anyhow::bail!("--verify-audit-log does not take {arg:?}\n{USAGE}");
        } else if given_bundle.replace(arg.clone()).is_some() {
            anyhow::bail!("--verify-audit-log takes one public bundle\n{USAGE}");
        }
    }
    // The identity's bundle: the one given, or the one PQTG_IDENTITY_PUB
    // names, must be there. The built-in default may be absent when an audit
    // key was given: a log an audit key signs needs no bundle.
    const DEFAULT_BUNDLE: &str = "/etc/pq-qkd-proxy/proxy.pub";
    let bundle_path = given_bundle
        .or_else(|| std::env::var("PQTG_IDENTITY_PUB").ok())
        .or_else(|| {
            (audit_keys.is_empty() || Path::new(DEFAULT_BUNDLE).exists())
                .then(|| DEFAULT_BUNDLE.to_string())
        });
    let identity_slh_dsa_vk = match &bundle_path {
        None => None,
        Some(path) => {
            let bundle =
                std::fs::read(path).with_context(|| format!("reading the public bundle {path}"))?;
            if bundle.len() != FALCON_512_VK_LEN + SLH_DSA_SHAKE128F_VK_LEN {
                anyhow::bail!(
                    "{path} is not a PQTG public bundle ({} bytes, expected {})",
                    bundle.len(),
                    FALCON_512_VK_LEN + SLH_DSA_SHAKE128F_VK_LEN
                );
            }
            Some(bundle[FALCON_512_VK_LEN..].to_vec())
        }
    };
    let trusted = audit::TrustedKeys {
        identity_slh_dsa_vk,
        audit_keys,
    };
    let report = audit::verify_log_with(BufReader::new(std::fs::File::open(log_path)?), &trusted)?;

    println!("Audit log:  {log_path}");
    if let Some(path) = &bundle_path {
        println!("Key:        {path}");
    }
    for printed in &audit_printed {
        println!("Audit key:  {printed}");
    }
    if report.legacy_lines > 0 {
        println!(
            "{} line(s) before the first segment use the older, unchained format and cannot be verified.",
            report.legacy_lines
        );
    }
    if report.unanchored_lines > 0 {
        println!(
            "{} line(s) at the start belong to a run whose first line is missing and cannot be verified.",
            report.unanchored_lines
        );
    }
    for (i, s) in report.segments.iter().enumerate() {
        let id = &s.log_id[..12];
        print!(
            "Segment {} (line {}, log {id}…): {} line(s); ",
            i + 1,
            s.first_line,
            s.lines
        );
        if !s.signed {
            println!("written without a signing key: chained, not signed, nothing verified.");
            continue;
        }
        print!("{}; ", s.signer.describe());
        match s.signed_through {
            Some(seq) => print!(
                "{} checkpoint(s) verified, signed through seq {seq}",
                s.checkpoints
            ),
            None => print!("no verified checkpoint"),
        }
        if let Some(line) = s.broken_at {
            print!("; chain broken at line {line}, nothing after it checked");
        }
        if s.unsigned_events > 0 {
            print!(
                "; {} event(s) after the last checkpoint are not signed",
                s.unsigned_events
            );
        }
        println!(".");
    }
    match report.verdict() {
        audit::Verdict::Verified => {
            let category_1 = report.signed_at_category_1();
            if category_1 > 0 {
                println!(
                    "Note: {category_1} segment(s) are signed with an identity's \
                     SLH-DSA-SHAKE-128f key, category 1. An audit key signs at category 5."
                );
            }
            println!(
                "Result: OK. No check failed and every segment has a verified checkpoint. \
                 Older-format lines and events after a segment's last checkpoint are not covered."
            );
            Ok(())
        }
        audit::Verdict::NotVerified => {
            println!("Result: NOT VERIFIED. No check failed, but nothing verifies:");
            for r in report.unverified() {
                println!("  - {r}");
            }
            std::process::exit(2);
        }
        audit::Verdict::Failed => {
            println!("Result: FAILED, {} problem(s):", report.problems.len());
            for p in &report.problems {
                println!("  - {p}");
            }
            std::process::exit(1);
        }
    }
}

/// Write a new pad file, a bench stand-in for a physical link
/// (`docs/PHYSICAL-PAD.md`). Usage: `--generate-pad <path> --pad-keys <n>`,
/// n keys per side. The keys come from the operating system's random source;
/// the file is created with mode 0o600 and never overwrites an existing one.
fn generate_pad(args: &[String]) -> Result<()> {
    use crate::physical_pad::{generate, hex, pad_file_len};

    let (path, keys) = match args {
        [path, flag, keys] if flag == "--pad-keys" => (path, keys),
        _ => anyhow::bail!("usage: --generate-pad <path> --pad-keys <n>"),
    };
    let keys_per_side = keys
        .parse::<u32>()
        .ok()
        .filter(|&n| n >= 1)
        .ok_or_else(|| {
            anyhow::anyhow!(
                "--pad-keys takes a whole number from 1 to {}, got {keys:?}",
                u32::MAX
            )
        })?;
    let pad_id = generate(path, keys_per_side)?;

    println!("Pad written:    {path}");
    println!("Pad id:         {}", hex(&pad_id));
    println!(
        "Keys per side:  {keys_per_side} (side a and side b; {} bytes)",
        pad_file_len(keys_per_side)
    );
    println!();
    println!("A pad is a bench stand-in for a physical link, not a link: its keys are only");
    println!("as secret as this file and every copy of it. Copy it to the other end over a");
    println!("channel you trust, and keep no copy but the two in use. At each end, set");
    println!("[relay.physical] pad to that end's copy, side = \"a\" at one end and side = \"b\"");
    println!("at the other, and the same policy at both. Each relay erases a key from its");
    println!("copy as it uses it: never restore an older copy of a pad.");
    Ok(())
}

/// Print the identity fingerprint for vk pinning (issue #2).
/// Emits `SHA3-256:<base64-no-pad>` to stdout — distribute this string
/// out-of-band to authorized clients so they can pin the legitimate
/// PQTG and reject MITM substitution.
fn print_identity_fingerprint() -> Result<()> {
    use crate::crypto::{format_fingerprint, PqKeyExchange};

    let key_path = std::env::var("PQTG_IDENTITY_KEY")
        .unwrap_or_else(|_| "/etc/pq-qkd-proxy/proxy.key".to_string());

    let identity = PqKeyExchange::load_if_present(&key_path)?
        .ok_or_else(|| anyhow::anyhow!("No identity at {key_path}. Run --generate-keys first."))?;

    let fp = identity.identity_fingerprint();
    let formatted = format_fingerprint(&fp);
    println!("{formatted}");
    eprintln!();
    eprintln!("Distribute this fingerprint to clients out-of-band.");
    eprintln!("Clients pin it and reject any handshake whose ServerHello");
    eprintln!("does not produce a matching SHA3-256 of (falcon_vk || slh_dsa_vk).");
    eprintln!("See docs/CLIENT-INTEGRATION.md for the pinning protocol.");
    Ok(())
}

/// Generate long-lived proxy identity (Falcon-512 + SLH-DSA-Shake128f).
/// Persists both signing and verification key material to
/// `/etc/pq-qkd-proxy/proxy.key` (0o600) and a public bundle to
/// `proxy.pub` (0o644). ML-KEM keys remain ephemeral per handshake.
///
/// If `proxy.key` already exists the function refuses to overwrite —
/// regenerating identity invalidates every client's pinned trust anchor.
/// Operators must explicitly delete the existing file to force rotation.
fn generate_proxy_keys() -> Result<()> {
    use crate::crypto::PqKeyExchange;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;

    // Respect PQTG_IDENTITY_KEY so the appliance can be provisioned without root
    // (the loader already honours it). generate-keys used to hardcode /etc, so a
    // non-root deploy could never create an identity — a real deployment bug for
    // a drop-in sidecar. The directory of the key path is created below.
    let key_path = std::env::var("PQTG_IDENTITY_KEY")
        .unwrap_or_else(|_| "/etc/pq-qkd-proxy/proxy.key".to_string());
    let base_dir = Path::new(&key_path)
        .parent()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|| "/etc/pq-qkd-proxy".to_string());
    let cert_path = format!("{base_dir}/proxy.pub");
    let auth_keys_path = format!("{base_dir}/authorized_keys");

    if Path::new(&key_path).exists() {
        return Err(anyhow::anyhow!(
            "Identity already exists at {key_path}; refusing to overwrite. \
             Delete the file explicitly to force rotation (this invalidates \
             every client's pinned vk)."
        ));
    }

    println!("Generating PQTG identity (Falcon-512 + SLH-DSA-Shake128f)...");

    let kex = PqKeyExchange::new()?;

    // Persist signing + verification keys (issue #3).
    fs::create_dir_all(&base_dir)?;
    kex.save(&key_path)?;

    // Public bundle for distribution to clients (for vk pinning, issue #2).
    let mut public_bundle = Vec::with_capacity(929);
    public_bundle.extend_from_slice(kex.falcon_pk_bytes());
    public_bundle.extend_from_slice(kex.slh_dsa_pk_bytes());
    fs::write(&cert_path, &public_bundle)?;
    let mut perms = fs::metadata(&cert_path)?.permissions();
    perms.set_mode(0o644);
    fs::set_permissions(&cert_path, perms)?;

    if !Path::new(&auth_keys_path).exists() {
        let template = r#"# PQTG Authorized Keys
# Format: algorithm base64(falcon_vk(897) || slh_dsa_shake128f_vk(32)) [perm=a,b] [wire=2.1] [sae=a,b] comment
#
# Example:
# falcon512+slh-dsa-shake128f <base64-encoded-public-keys> perm=read,write client@example.com
#
# A key speaks wire 3.2. For a client that still speaks wire 2.1, add wire=2.1
# to its line AND list "2.1" in proxy.versions; that key is then refused on
# 3.2. Wire 2.1 is off by default: its hello is not signed.
# falcon512+slh-dsa-shake128f <base64-encoded-public-keys> perm=read wire=2.1 legacy@example.com
#
# A client gets a QKD key only under an SAE ID its line lists with sae=.
# A key with no list gets none; sessions without QKD need no list.
# falcon512+slh-dsa-shake128f <base64-encoded-public-keys> perm=read sae=sae-102 site-102@example.com
#
# Clients of wire 4.0, one key per line. A gateway judges them when its
# proxy.versions lists "4.0"; --print-policy shows how it reads them.
# Format: algorithm base64(public key) client=<name> [profile=<name>] [suites=a,b] [sae=a,b] comment
# ml-dsa-87 and ml-dsa-65 keys are of the standard profile, falcon-512 keys of
# the compact one, and a client has one profile. Without suites= a client has
# its profile's default suite alone: std-5 (ML-KEM-1024 with ML-DSA-87), or
# compact. The lighter suite, std-3 (ML-KEM-768 with ML-DSA-65), is for a
# client whose line says suites=std-3, or suites=std-5,std-3 while it moves.
# An ml-dsa-65 key with no suites= for its client is refused at the handshake.
# slh-dsa-shake-256s, slh-dsa-shake-256f and slh-dsa-shake-128f keys are of the
# hash profile: the signature rests on a hash function alone, and is far larger
# and slower to make. Its default suite is hash-5 (ML-KEM-1024 with
# SLH-DSA-SHAKE-256s). hash-5f (ML-KEM-1024 with SLH-DSA-SHAKE-256f: category 5
# too, signed about ten times faster, 50 kB a signature) is for a client whose
# line says suites=hash-5f, and hash-1 (ML-KEM-768 with SLH-DSA-SHAKE-128f,
# category 1) for one whose line says suites=hash-1.
# ml-dsa-87 <base64-encoded-public-key> client=site-102 sae=sae-102 the site's gateway client
# ml-dsa-65 <base64-encoded-public-key> client=sensor-7 suites=std-3 a client on the lighter suite
"#;
        fs::write(&auth_keys_path, template)?;
        let mut perms = fs::metadata(&auth_keys_path)?.permissions();
        perms.set_mode(0o600);
        fs::set_permissions(&auth_keys_path, perms)?;
    }

    println!("Identity (signing + verify):   {key_path}");
    println!("Public verify bundle:          {cert_path}");
    println!("Authorized keys template:      {auth_keys_path}");
    println!();
    println!("Identity will be loaded on next startup. Distribute the public");
    println!("bundle (proxy.pub) to clients out-of-band for vk pinning.");

    Ok(())
}
