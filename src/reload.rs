//! Reading the clients' file again while the gateway runs.
//!
//! The clients' file (`security.authorized_keys`) says who is let in. It
//! was read at the start alone, so that a new client, a client taken out or
//! a change of a client's suites took a restart, which closes every tunnel
//! and every session of key delivery, those of the clients the change does
//! not concern too. A reload reads the file again and puts it in force
//! without a restart: the process, its listeners and its keys stay as they
//! are.
//!
//! **How it is asked for.** The signal SIGHUP, sent to the gateway's
//! process (`kill -HUP <pid>`, or `systemctl reload` where the unit says
//! `ExecReload=/bin/kill -HUP $MAINPID`). `src/main.rs` listens for it.
//! Until this module, SIGHUP stopped the process.
//!
//! **What a reload does, in order.**
//!
//! 1. It reads the file once. A file that is not there, or cannot be read,
//!    refuses the reload: the clients in force stay. (At a start, a file
//!    that is not there lets nobody in. At a reload it would take everybody
//!    out, and a file that is being replaced is not there for a moment. To
//!    let nobody in, leave an empty file.)
//! 2. It reads the lines as the start reads them
//!    (`auth::Authenticator::read`). If one line does not read, of either
//!    kind, the reload is refused whole and the clients in force stay: the
//!    log names each such line and why. (At a start such a line lets nobody
//!    in and the others stand. At a reload the gateway is serving, and a
//!    mistyped line would close the tunnel of the client it names: the
//!    operator corrects the line and asks again.)
//! 3. It puts what it read in force, for key delivery and for the tunnel,
//!    each in one step (`live::Live::replace`).
//! 4. It writes a `policy_loaded` line in the audit log, as the start
//!    does, with a `reload` part that names the clients of wire 4.0 that
//!    came in, went out and changed. A refused reload writes an alarm,
//!    `clients_file_reload_refused`, with the reason.
//!
//! **What it means for who is being served.**
//!
//! - A hello that arrives after step 3 is judged against the new file. One
//!   that arrived before is judged against the file before, whole.
//! - A tunnel under wire 4.0 that is open stays open if the new file would
//!   still open it: same client, same key, the suite still in the client's
//!   list, `tunnel=yes` still there. If not, the gateway closes it at the
//!   reload and the audit log says why (`relay::let_in_no_longer`).
//! - A session of key delivery that is open is not judged again: it ends
//!   when its client closes it or when it is idle too long. Its client can
//!   open no other once its line is gone. See "Not here".
//!
//! **Not here.**
//!
//! - The configuration file is not read again: the wire versions, the
//!   listeners, the limits, and the clients of a `relay-7` tunnel
//!   (`relay.authorized_clients`, which is in that file) change at a restart.
//! - The key store is not read again: a new handshake key of the gateway
//!   is used after a restart.
//! - An open session of key delivery is not closed when its client's line
//!   goes. To end one at once, restart the gateway.
//! - A key of today's wire versions is named in the limits by the number of
//!   its line (`key-<n>`): a reload that moves lines moves those counts for
//!   up to a minute.
//! - A client may not have keys of two profiles for the time of a move
//!   from one signature family to another (`src/policy.rs`, rule 4): the
//!   reload puts a move in force without a restart, it does not make the
//!   move one step.

use crate::auth::Authenticator;
use crate::config::Config;
use crate::live::Live;
use crate::policy::ClientRegistry;
use anyhow::{anyhow, Context, Result};
use serde_json::json;
use std::collections::BTreeSet;
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tracing::{error, info};

/// The clients' file of a running gateway, and who is served from it.
pub struct ClientsFile {
    config: Arc<Config>,
    /// Key delivery, when the gateway serves it (all its wire versions).
    key_delivery: Option<Arc<Live<Authenticator>>>,
    /// The tunnel server, when it answers wire 4.0.
    tunnel: Option<Arc<Live<ClientRegistry>>>,
}

/// What a reload changed, for the logs.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Reloaded {
    /// Clients of wire 4.0 the file has now and had not before, by name.
    pub added: Vec<String>,
    /// Clients of wire 4.0 the file had before and has no more.
    pub removed: Vec<String>,
    /// Clients of wire 4.0 in both, whose suites, tunnel right, keys or
    /// SAE IDs differ.
    pub changed: Vec<String>,
    /// Keys of today's wire versions that came in, and that went out.
    pub today_added: usize,
    pub today_removed: usize,
    /// How long the reload took, the reading of the file included.
    pub took: Duration,
}

impl Reloaded {
    /// Did the reload change who is let in?
    pub fn changed_anything(&self) -> bool {
        !(self.added.is_empty()
            && self.removed.is_empty()
            && self.changed.is_empty()
            && self.today_added == 0
            && self.today_removed == 0)
    }

    fn sentence(&self) -> String {
        if !self.changed_anything() {
            return "nothing changed".to_string();
        }
        let list = |names: &[String]| {
            if names.is_empty() {
                "none".to_string()
            } else {
                names.join(", ")
            }
        };
        format!(
            "wire 4.0 clients added: {}; taken out: {}; changed: {}; keys of the earlier wire \
             versions: {} added, {} taken out",
            list(&self.added),
            list(&self.removed),
            list(&self.changed),
            self.today_added,
            self.today_removed
        )
    }
}

impl ClientsFile {
    /// `key_delivery` and `tunnel` are what the gateway's two servers judge
    /// their hellos against (`proxy::ProxyServer::clients`,
    /// `relay::RelayServer::for_wire4_reloaded`); either may be absent.
    pub fn new(
        config: Arc<Config>,
        key_delivery: Option<Arc<Live<Authenticator>>>,
        tunnel: Option<Arc<Live<ClientRegistry>>>,
    ) -> Self {
        Self {
            config,
            key_delivery,
            tunnel,
        }
    }

    /// Is anything served from the clients' file? If not, a reload has
    /// nothing to replace (a relay of `relay-7` alone, or a relay client).
    pub fn serves_anyone(&self) -> bool {
        self.key_delivery.is_some() || self.tunnel.is_some()
    }

    /// Read the file again and put it in force, or refuse and leave in
    /// force what was. With what changed comes what the audit log keeps of
    /// the file now in force (`policy::loaded_record`). Nothing is written
    /// to the audit log here: see [`ClientsFile::reload`].
    pub fn try_reload(&self) -> Result<(Reloaded, serde_json::Value)> {
        let started = Instant::now();
        let path = &self.config.security.authorized_keys;
        if !Path::new(path).exists() {
            return Err(anyhow!(
                "the clients' file {path} is not there. The clients in force stay. To let \
                 nobody in, leave an empty file"
            ));
        }
        let content = std::fs::read_to_string(path)
            .with_context(|| format!("reading the clients' file {path}"))?;
        let next = Authenticator::read(&self.config, &content);
        let refused = next.refused_lines();
        if !refused.is_empty() {
            let lines: Vec<String> = refused
                .iter()
                .map(|refusal| format!("line {}: {}", refusal.line, refusal.reason))
                .collect();
            return Err(anyhow!(
                "the clients' file {path} has {} line(s) that do not read, so none of it is \
                 put in force and the clients in force stay ({})",
                refused.len(),
                lines.join("; ")
            ));
        }

        let mut reloaded = match (&self.key_delivery, &self.tunnel) {
            (Some(before), _) => difference(&before.now(), &next),
            (None, Some(before)) => {
                let mut d = Reloaded::default();
                clients_difference(&before.now(), next.client_registry(), &mut d);
                d
            }
            (None, None) => Reloaded::default(),
        };
        // What the audit log keeps of it, built before the value moves.
        let record = crate::policy::loaded_record(&self.config, &next);
        if let Some(tunnel) = &self.tunnel {
            tunnel.replace(next.client_registry().clone());
        }
        if let Some(key_delivery) = &self.key_delivery {
            key_delivery.replace(next);
        }
        reloaded.took = started.elapsed();
        Ok((reloaded, record))
    }

    /// [`ClientsFile::try_reload`], said in the log and in the audit log:
    /// a `policy_loaded` line when the file is put in force, an alarm when
    /// it is refused.
    pub fn reload(&self) -> Result<Reloaded> {
        let path = &self.config.security.authorized_keys;
        match self.try_reload() {
            Ok((reloaded, mut record)) => {
                info!(
                    "Reload: the clients' file {path} is in force, read in {:?}: {}",
                    reloaded.took,
                    reloaded.sentence()
                );
                if let serde_json::Value::Object(map) = &mut record {
                    map.insert(
                        "reload".to_string(),
                        json!({
                            "added": reloaded.added,
                            "removed": reloaded.removed,
                            "changed": reloaded.changed,
                            "today_added": reloaded.today_added,
                            "today_removed": reloaded.today_removed,
                        }),
                    );
                }
                crate::audit::log_policy_loaded(record);
                Ok(reloaded)
            }
            Err(e) => {
                error!("Reload refused: {e:#}");
                crate::audit::log_alarm(
                    "clients_file_reload_refused",
                    json!({
                        "authorized_keys": path,
                        "reason": format!("{e:#}"),
                    }),
                );
                Err(e)
            }
        }
    }
}

/// A key of today's wire versions, as far as a reload can change it: its
/// two public keys, its wire version and its SAE IDs.
type TodayKey = (Vec<u8>, Vec<u8>, String, Vec<String>);

/// What differs between who `before` lets in and who `after` lets in.
fn difference(before: &Authenticator, after: &Authenticator) -> Reloaded {
    let mut d = Reloaded::default();
    clients_difference(before.client_registry(), after.client_registry(), &mut d);
    let pairs = |a: &Authenticator| -> BTreeSet<TodayKey> {
        a.keys()
            .map(|key| {
                (
                    key.falcon_public_key.clone(),
                    key.sphincs_public_key.clone(),
                    format!("{:?}", key.wire),
                    key.sae_ids.clone(),
                )
            })
            .collect()
    };
    let (was, is) = (pairs(before), pairs(after));
    d.today_added = is.difference(&was).count();
    d.today_removed = was.difference(&is).count();
    d
}

/// The clients of wire 4.0 that came in, went out, and changed.
fn clients_difference(before: &ClientRegistry, after: &ClientRegistry, d: &mut Reloaded) {
    for client in after.clients() {
        match before.client(&client.name) {
            None => d.added.push(client.name.clone()),
            Some(was) => {
                // A client is its line's options and each of its keys with
                // what the key may ask for. The line a key stands on is not
                // part of it: a line moved changes nobody.
                let keys = |registry: &ClientRegistry, c: &crate::policy::Client| {
                    registry
                        .keys_of(c)
                        .map(|k| (k.algorithm, k.public.clone(), k.sae_ids.clone()))
                        .collect::<Vec<_>>()
                };
                if was.profile != client.profile
                    || was.suites != client.suites
                    || was.tunnel != client.tunnel
                    || keys(before, was) != keys(after, client)
                {
                    d.changed.push(client.name.clone());
                }
            }
        }
    }
    for client in before.clients() {
        if after.client(&client.name).is_none() {
            d.removed.push(client.name.clone());
        }
    }
}
