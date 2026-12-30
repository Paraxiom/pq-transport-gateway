//! The policy per peer: who may connect on the next wire version, with
//! which key, in which profile, for which SAE IDs.
//!
//! **This file is the first part: the client registry.** It reads the lines
//! of wire 4.0 from `authorized_keys`, one key per line:
//!
//! ```text
//! <algorithm> <base64 public key> client=<name> [profile=<name>] [suites=<names>] [sae=<ids>] [tunnel=yes] [comment]
//! ```
//!
//! for example
//!
//! ```text
//! ml-dsa-87 MIIK...Aw== client=site-102 sae=sae-102 the Montréal site
//! ml-dsa-65 MIIH...Bg== client=sensor-7 suites=std-3 a client on the lighter suite
//! ```
//!
//! A gateway whose `proxy.versions` lists `"4.0"` judges every 4.0 hello
//! against it (`handshake4::Gateway::admit`, called by
//! `ProxyServer::handshake_v4`). The gateway loads the registry at start and
//! says what it holds, and `--print-policy` prints it. The lines of wire 2.1
//! and 3.2 (`falcon512+slh-dsa-shake128f ...`, `src/auth.rs`) are read as
//! before and serve those versions.
//!
//! The rules:
//!
//! 1. **One key, one line, one client.** A key is found by its fingerprint,
//!    version 2 (`keystore::fingerprint`): the algorithm is inside the
//!    hash, so a key is never taken for one of another algorithm.
//! 2. **Nothing is guessed.** A line that does not read is refused whole and
//!    its key authorizes nobody. That includes an option this file does not
//!    know: a mistyped `profle=compact` refuses the line, it is not taken
//!    for a comment with the default profile applied.
//! 3. **The algorithm fixes the profile; `suites=` lists the client's
//!    suites.** An ML-DSA-87 key and an ML-DSA-65 key are of the standard
//!    profile, a Falcon-512 key of the compact one, and an SLH-DSA key
//!    (SHAKE-256s, SHAKE-256f or SHAKE-128f) of the hash one
//!    (`suite::SigAlg::profile`). `profile=` may say so, and must then say
//!    the same. A client's suites are those of `suites=`, in the order the
//!    gateway prefers them (`suite::choose_suite` takes the first that the
//!    client offers): `suites=std-3`, or `suites=std-5,std-3` for a client
//!    that moves from one to the other. Without `suites=` a client has the
//!    default suite of its profile and no other: `std-5` (ML-KEM-1024 with
//!    ML-DSA-87) in the standard profile, `compact` in the compact one,
//!    `hash-5` (ML-KEM-1024 with SLH-DSA-SHAKE-256s) in the hash one. So
//!    nobody gets the lighter suite, `std-3`, unless a line of that client
//!    says so, and the registry says which clients do
//!    ([`ClientRegistry::lighter_clients`]). A client whose list holds both
//!    standard suites is only as strong as the lighter one. The hash
//!    profile has the same rule: `hash-1` (SLH-DSA-SHAKE-128f, category 1)
//!    only where a line lists it. Its third suite, `hash-5f`
//!    (SLH-DSA-SHAKE-256f), is of category 5 like the default and is no
//!    lighter suite; it too is given only where a line lists it, so an
//!    SLH-DSA-SHAKE-256f key needs `suites=hash-5f` on a line of its
//!    client.
//!
//!    `suites=` is said once for a client: a line without it takes the list
//!    another line of the same client gives. Two lines of one client that
//!    give different lists refuse the client whole.
//!
//!    A key signs in only with a suite of its client's list. A key whose
//!    algorithm is the signature of none of them is registered and useless:
//!    the handshake refuses it (`handshake4::Refused::ClientAlgorithm`), and
//!    the registry says so at start and in `--print-policy`
//!    ([`ClientRegistry::keys_that_cannot_sign_in`]). An `ml-dsa-65` line
//!    with no `suites=` anywhere for its client is such a key.
//! 4. **One profile per client.** A client whose lines hold keys of both
//!    profiles is refused whole: none of its keys is registered. Whoever
//!    accepts both profiles from one client gives it the strength of the
//!    weaker. (Moving a client from one profile to the other, for a bounded
//!    time, is a later part.)
//! 5. **No key twice.** A key listed on two lines is refused on both: the
//!    file does not say which client it belongs to.
//! 6. **SAE IDs are bound to the key,** as on today's lines: a key with no
//!    `sae=` gets no QKD key.
//! 7. **A tunnel is opened only by a client whose line says so:**
//!    `tunnel=yes`. Without it a client is served keys and opens no tunnel
//!    (`handshake4::Refused::TunnelNotAllowed`). Like `suites=`, it is said
//!    once for a client: a line without it takes what another line of the
//!    same client says, and two lines of one client that say `yes` and `no`
//!    refuse the client whole. It concerns a gateway whose tunnel answers
//!    wire 4.0 (`relay.handshake = "4.0"`); the tunnel of `relay-7` has its
//!    own list of clients (`relay.authorized_clients`).
//!
//! A refusal never stops the gateway: it is reported, with its line number,
//! and the rest of the file is read. That is how today's lines behave too,
//! and it fails closed: what is refused authorizes nobody.

use crate::keystore::{self, KeyAlg};
use crate::suite::{Profile, SigAlg, Suite};
use anyhow::{anyhow, bail, Context, Result};
use base64::{engine::general_purpose, Engine as _};
use std::collections::{BTreeMap, HashMap};
use std::path::Path;

/// The longest client name, in bytes.
pub const MAX_CLIENT_NAME_BYTES: usize = 64;

/// One key of the next wire version that the file allows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClientKey {
    pub algorithm: SigAlg,
    pub public: Vec<u8>,
    /// The key's fingerprint, version 2 (`keystore::fingerprint`).
    pub fingerprint: [u8; 32],
    /// The client the key belongs to.
    pub client: String,
    /// The SAE IDs this key may name. Empty: it gets no QKD key.
    pub sae_ids: Vec<String>,
    pub comment: String,
    /// The line of the file it was read from, counted from 1.
    pub line: usize,
}

impl ClientKey {
    /// The fingerprint as it is printed: `ml-dsa-87:SHA3-256:...`.
    pub fn printed_fingerprint(&self) -> String {
        keystore::format_fingerprint(key_alg(self.algorithm), &self.fingerprint)
    }

    /// May this key name `sae_id`? Exact match with an entry of its list.
    pub fn may_name_sae(&self, sae_id: &str) -> bool {
        self.sae_ids.iter().any(|s| s == sae_id)
    }
}

/// One client: a name, its one profile, its suites, and its keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Client {
    pub name: String,
    pub profile: Profile,
    /// The suites the client may use, in the order the gateway prefers
    /// them: those of `suites=`, or the default suite of the profile alone.
    /// Never empty, never a suite of another profile, never one twice.
    pub suites: Vec<Suite>,
    /// Whether the client may open a tunnel: a line of it says
    /// `tunnel=yes`.
    pub tunnel: bool,
    /// The fingerprints of its keys, in the order of their lines.
    pub keys: Vec<[u8; 32]>,
}

/// A line that was refused, or a client refused whole.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    /// The line, counted from 1.
    pub line: usize,
    pub reason: String,
}

/// The clients of the next wire version, as the file lists them.
#[derive(Clone, Debug, Default)]
pub struct ClientRegistry {
    keys: HashMap<[u8; 32], ClientKey>,
    clients: BTreeMap<String, Client>,
    refused: Vec<Refusal>,
}

/// The key store's name for a handshake algorithm: the name a line starts
/// with, and the one a fingerprint is printed with.
const fn key_alg(algorithm: SigAlg) -> KeyAlg {
    crate::wire4::key_alg(algorithm)
}

/// Whether a line that starts with `first` is one this registry reads: a
/// line of the next wire version starts with the name of a key algorithm
/// (`ml-dsa-87`, `ml-dsa-65`, `falcon-512`, `slh-dsa-shake-256s`,
/// `slh-dsa-shake-256f`, `slh-dsa-shake-128f`). The name of a key algorithm that no handshake
/// uses, should the key store gain one, is claimed too, so that it gets a
/// refusal that says why and not "unsupported" from the reader of today's
/// lines.
pub fn claims_line(first: &str) -> bool {
    KeyAlg::from_name(first).is_ok()
}

/// The handshake algorithm a line starts with.
fn line_algorithm(name: &str) -> Result<SigAlg> {
    let algorithm = KeyAlg::from_name(name)?;
    SigAlg::ALL
        .into_iter()
        .find(|sig| key_alg(*sig) == algorithm)
        .ok_or_else(|| {
            anyhow!(
                "{name} is not a handshake algorithm: a client's key is ml-dsa-87, ml-dsa-65, \
                 falcon-512, slh-dsa-shake-256s, slh-dsa-shake-256f or slh-dsa-shake-128f"
            )
        })
}

/// A client name: 1 to [`MAX_CLIENT_NAME_BYTES`] ASCII letters, digits,
/// `.`, `_` or `-`, the first a letter or a digit.
fn check_client_name(name: &str) -> Result<()> {
    if name.is_empty() {
        bail!("client= names no client");
    }
    if name.len() > MAX_CLIENT_NAME_BYTES {
        bail!(
            "the client name is {} bytes long (at most {MAX_CLIENT_NAME_BYTES})",
            name.len()
        );
    }
    if !name.as_bytes()[0].is_ascii_alphanumeric() {
        bail!("a client name starts with a letter or a digit, not {name:?}");
    }
    if let Some(bad) = name
        .chars()
        .find(|c| !(c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-')))
    {
        bail!("a client name holds letters, digits, '.', '_' and '-', not {bad:?}");
    }
    Ok(())
}

/// What one line says, before the rules that span lines are applied.
struct ParsedLine {
    algorithm: SigAlg,
    public: Vec<u8>,
    client: String,
    /// What `suites=` lists, when the line has it.
    suites: Option<Vec<Suite>>,
    /// What `tunnel=` says, when the line has it.
    tunnel: Option<bool>,
    sae_ids: Vec<String>,
    comment: String,
}

/// The suites of a client whose lines name none: the default suite of its
/// profile, and no other.
pub fn default_suites(profile: Profile) -> Vec<Suite> {
    match profile {
        Profile::Standard => vec![Suite::DEFAULT],
        Profile::Compact => vec![Suite::Compact],
        Profile::Hash => vec![Suite::Hash5],
    }
}

/// A list of suites as `suites=` writes it and `--print-policy` prints it.
pub fn suite_names(suites: &[Suite]) -> String {
    suites
        .iter()
        .map(|s| s.name())
        .collect::<Vec<_>>()
        .join(",")
}

/// Read the value of `suites=` on a line whose key is of `profile`: one or
/// more suite names separated by commas, each of that profile, none twice.
fn parse_suites(value: &str, profile: Profile) -> Result<Vec<Suite>> {
    let mut suites: Vec<Suite> = Vec::new();
    for name in value.split(',') {
        let suite = Suite::from_name(name).map_err(|e| anyhow!("suites={value}: {e}"))?;
        if suite.profile() != profile {
            bail!(
                "suites={value}: {} is of the {} profile, and this line's key is of the {} one",
                suite.name(),
                suite.profile().name(),
                profile.name()
            );
        }
        if suites.contains(&suite) {
            bail!("suites={value}: {} is listed twice", suite.name());
        }
        suites.push(suite);
    }
    Ok(suites)
}

/// Read one line of the next wire version. `tokens` is the line split on
/// white space; the first token is the algorithm.
fn parse_line(tokens: &[&str]) -> Result<ParsedLine> {
    let algorithm = line_algorithm(tokens[0])?;
    let stored = key_alg(algorithm);
    let encoded = tokens
        .get(1)
        .ok_or_else(|| anyhow!("the line has no public key"))?;
    let public = general_purpose::STANDARD
        .decode(encoded)
        .map_err(|e| anyhow!("the public key is not base64 ({e})"))?;
    keystore::check_public_key(stored, &public)?;

    let (mut client, mut profile, mut sae_ids, mut suites) = (None, None, None, None);
    let mut tunnel = None;
    let mut consumed = 2;
    for token in &tokens[2..] {
        // The comment starts at the first word that is not `name=value`.
        let Some((name, value)) = token.split_once('=') else {
            break;
        };
        match name {
            "client" => {
                if client.is_some() {
                    bail!("client= is given twice");
                }
                check_client_name(value)?;
                client = Some(value.to_owned());
            }
            "profile" => {
                if profile.is_some() {
                    bail!("profile= is given twice");
                }
                profile = Some(Profile::from_name(value)?);
            }
            "sae" => {
                if sae_ids.is_some() {
                    bail!("sae= is given twice");
                }
                let mut ids: Vec<String> = Vec::new();
                for id in value.split(',') {
                    crate::qkd_client::validate_sae_id(id)
                        .map_err(|e| anyhow!("sae={value}: {id:?} is not an SAE ID ({e})"))?;
                    if !ids.iter().any(|known| known == id) {
                        ids.push(id.to_owned());
                    }
                }
                sae_ids = Some(ids);
            }
            "suites" => {
                if suites.is_some() {
                    bail!("suites= is given twice");
                }
                suites = Some(parse_suites(value, algorithm.profile())?);
            }
            "tunnel" => {
                if tunnel.is_some() {
                    bail!("tunnel= is given twice");
                }
                tunnel = Some(match value {
                    "yes" => true,
                    "no" => false,
                    other => bail!("tunnel={other}: tunnel= takes yes or no"),
                });
            }
            "perm" | "wire" => bail!(
                "{name}= belongs to today's lines (falcon512+slh-dsa-shake128f ...), not to a \
                 line of the next wire version"
            ),
            other => bail!(
                "{other}= is not an option of this line (client=, profile=, suites=, sae=, tunnel=); a \
                 comment starts with a word that has no '='"
            ),
        }
        consumed += 1;
    }
    let client = client.ok_or_else(|| anyhow!("the line names no client (client=<name>)"))?;
    // Rule 3: the algorithm fixes the profile.
    if let Some(named) = profile {
        if named != algorithm.profile() {
            bail!(
                "profile={} on a {} key, which is of the {} profile",
                named.name(),
                stored.name(),
                algorithm.profile().name()
            );
        }
    }
    Ok(ParsedLine {
        algorithm,
        public,
        client,
        suites,
        tunnel,
        sae_ids: sae_ids.unwrap_or_default(),
        comment: tokens[consumed..].join(" "),
    })
}

impl ClientRegistry {
    /// Read the lines of the next wire version from the text of an
    /// `authorized_keys` file. Never fails: what does not read is in
    /// [`ClientRegistry::refused`], and authorizes nobody.
    pub fn parse(content: &str) -> ClientRegistry {
        let mut refused: Vec<Refusal> = Vec::new();
        // In the order of the lines, each with its line number.
        let mut read: Vec<(usize, [u8; 32], ParsedLine)> = Vec::new();
        for (index, line) in content.lines().enumerate() {
            let number = index + 1;
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let tokens: Vec<&str> = line.split_whitespace().collect();
            if !claims_line(tokens[0]) {
                continue; // one of today's lines, or not a line at all
            }
            let parsed = parse_line(&tokens).and_then(|parsed| {
                let print = keystore::fingerprint(key_alg(parsed.algorithm), &parsed.public)?;
                Ok((print, parsed))
            });
            match parsed {
                Ok((print, parsed)) => read.push((number, print, parsed)),
                Err(e) => refused.push(Refusal {
                    line: number,
                    reason: format!("{e:#}"),
                }),
            }
        }

        // Rule 5: no key twice. Every line that lists such a key is refused.
        let mut lines_of_key: HashMap<[u8; 32], Vec<usize>> = HashMap::new();
        for (number, print, _) in &read {
            lines_of_key.entry(*print).or_default().push(*number);
        }
        read.retain(|(number, print, parsed)| {
            let lines = &lines_of_key[print];
            if lines.len() == 1 {
                return true;
            }
            let others: Vec<String> = lines
                .iter()
                .filter(|l| *l != number)
                .map(usize::to_string)
                .collect();
            refused.push(Refusal {
                line: *number,
                reason: format!(
                    "this key is also on line {}: a key is listed once, for one client \
                     (here {})",
                    others.join(" and "),
                    parsed.client
                ),
            });
            false
        });

        // Rule 4: one profile per client. A client with both is refused
        // whole.
        let mut profiles: BTreeMap<String, Vec<Profile>> = BTreeMap::new();
        for (_, _, parsed) in &read {
            let seen = profiles.entry(parsed.client.clone()).or_default();
            if !seen.contains(&parsed.algorithm.profile()) {
                seen.push(parsed.algorithm.profile());
            }
        }
        read.retain(|(number, _, parsed)| {
            if profiles[&parsed.client].len() == 1 {
                return true;
            }
            refused.push(Refusal {
                line: *number,
                reason: format!(
                    "client {} has keys of both profiles, standard and compact: a client has \
                     one profile, so none of its keys is registered",
                    parsed.client
                ),
            });
            false
        });

        // Rule 3: one list of suites per client. It is said once: a line
        // without `suites=` takes the list of another line of its client.
        // Lines that give different lists refuse the client whole.
        let mut lists: BTreeMap<String, Vec<(usize, Vec<Suite>)>> = BTreeMap::new();
        for (number, _, parsed) in &read {
            if let Some(suites) = &parsed.suites {
                lists
                    .entry(parsed.client.clone())
                    .or_default()
                    .push((*number, suites.clone()));
            }
        }
        read.retain(|(number, _, parsed)| {
            let Some(given) = lists.get(&parsed.client) else {
                return true;
            };
            if given.iter().all(|(_, suites)| suites == &given[0].1) {
                return true;
            }
            let said: Vec<String> = given
                .iter()
                .map(|(line, suites)| format!("{} on line {line}", suite_names(suites)))
                .collect();
            refused.push(Refusal {
                line: *number,
                reason: format!(
                    "client {} has lines that list different suites ({}): a client has one \
                     list, so none of its keys is registered",
                    parsed.client,
                    said.join("; ")
                ),
            });
            false
        });

        // Rule 7: `tunnel=` is said once for a client too. Lines that say
        // `yes` and `no` refuse the client whole.
        let mut tunnels: BTreeMap<String, Vec<(usize, bool)>> = BTreeMap::new();
        for (number, _, parsed) in &read {
            if let Some(tunnel) = parsed.tunnel {
                tunnels
                    .entry(parsed.client.clone())
                    .or_default()
                    .push((*number, tunnel));
            }
        }
        read.retain(|(number, _, parsed)| {
            let Some(said) = tunnels.get(&parsed.client) else {
                return true;
            };
            if said.iter().all(|(_, tunnel)| *tunnel == said[0].1) {
                return true;
            }
            let said: Vec<String> = said
                .iter()
                .map(|(line, tunnel)| {
                    format!(
                        "tunnel={} on line {line}",
                        if *tunnel { "yes" } else { "no" }
                    )
                })
                .collect();
            refused.push(Refusal {
                line: *number,
                reason: format!(
                    "client {} has lines that disagree on the tunnel ({}): it is said once, so \
                     none of its keys is registered",
                    parsed.client,
                    said.join("; ")
                ),
            });
            false
        });

        let mut registry = ClientRegistry::default();
        for (number, print, parsed) in read {
            let profile = parsed.algorithm.profile();
            registry
                .clients
                .entry(parsed.client.clone())
                .or_insert_with(|| Client {
                    name: parsed.client.clone(),
                    profile,
                    suites: lists
                        .get(&parsed.client)
                        .map_or_else(|| default_suites(profile), |given| given[0].1.clone()),
                    tunnel: tunnels.get(&parsed.client).is_some_and(|said| said[0].1),
                    keys: Vec::new(),
                })
                .keys
                .push(print);
            registry.keys.insert(
                print,
                ClientKey {
                    algorithm: parsed.algorithm,
                    public: parsed.public,
                    fingerprint: print,
                    client: parsed.client,
                    sae_ids: parsed.sae_ids,
                    comment: parsed.comment,
                    line: number,
                },
            );
        }
        refused.sort_by_key(|r| r.line);
        registry.refused = refused;
        registry
    }

    /// Read the registry from the `authorized_keys` file at `path`. A file
    /// that is not there gives an empty registry, as for today's lines.
    pub fn load(path: &str) -> Result<ClientRegistry> {
        if !Path::new(path).exists() {
            return Ok(ClientRegistry::default());
        }
        let content = std::fs::read_to_string(path)
            .with_context(|| format!("reading the authorized keys file {path}"))?;
        Ok(ClientRegistry::parse(&content))
    }

    /// The key with this algorithm and public key, if the file allows it.
    /// Found by its fingerprint; the bytes are then compared too.
    pub fn find(&self, algorithm: SigAlg, public: &[u8]) -> Option<&ClientKey> {
        let print = keystore::fingerprint(key_alg(algorithm), public).ok()?;
        self.keys
            .get(&print)
            .filter(|key| key.algorithm == algorithm && key.public == public)
    }

    /// Would this file still let in what an earlier file let in? `key` is a
    /// key as the earlier file had it, `suite` the suite of the handshake it
    /// signed, and `tunnel` whether that handshake opened a tunnel. `Err`
    /// says what the file no longer grants.
    ///
    /// It judges what a reload of the file can change, as the handshake
    /// judges it (`handshake4::Gateway::admit`): the key is in the file; it
    /// belongs to the same client; that client may open a tunnel, if it
    /// opened one; that client's list has the suite. So a client taken out,
    /// a key taken out, a suite taken out of a client's list and a
    /// `tunnel=yes` taken out all end what they had allowed, and a line
    /// added for somebody else ends nothing.
    pub fn still_lets_in(&self, key: &ClientKey, suite: Suite, tunnel: bool) -> Result<(), String> {
        let Some(now) = self.find(key.algorithm, &key.public) else {
            return Err(format!(
                "the key {} of client {} is no longer in the clients' file",
                key.printed_fingerprint(),
                key.client
            ));
        };
        if now.client != key.client {
            return Err(format!(
                "the key {} now belongs to client {}, and was let in as client {}",
                key.printed_fingerprint(),
                now.client,
                key.client
            ));
        }
        let Some(client) = self.client(&now.client) else {
            return Err(format!(
                "client {} is no longer in the clients' file",
                key.client
            ));
        };
        if tunnel && !client.tunnel {
            return Err(format!(
                "client {} may no longer open a tunnel (no tunnel=yes)",
                client.name
            ));
        }
        if !client.suites.contains(&suite) {
            return Err(format!(
                "the suite {} is no longer in the list of client {} ({})",
                suite.name(),
                client.name,
                suite_names(&client.suites)
            ));
        }
        Ok(())
    }

    /// The clients, in the order of their names.
    pub fn clients(&self) -> impl Iterator<Item = &Client> {
        self.clients.values()
    }

    /// The client with this name.
    pub fn client(&self, name: &str) -> Option<&Client> {
        self.clients.get(name)
    }

    /// The keys of a client, in the order of their lines.
    pub fn keys_of<'a>(&'a self, client: &'a Client) -> impl Iterator<Item = &'a ClientKey> {
        client.keys.iter().filter_map(|print| self.keys.get(print))
    }

    /// How many keys are registered.
    pub fn key_count(&self) -> usize {
        self.keys.len()
    }

    /// What was refused, in the order of the lines.
    pub fn refused(&self) -> &[Refusal] {
        &self.refused
    }

    /// The SAE IDs that more than one client lists, each with those
    /// clients' names, sorted. Each of those clients can use up that SAE's
    /// keys. Two keys of one client that list the same SAE ID are not
    /// reported: they are one client.
    pub fn shared_sae_ids(&self) -> Vec<(String, Vec<String>)> {
        let mut owners: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for key in self.keys.values() {
            for sae in &key.sae_ids {
                let names = owners.entry(sae.as_str()).or_default();
                if !names.contains(&key.client.as_str()) {
                    names.push(key.client.as_str());
                }
            }
        }
        owners
            .into_iter()
            .filter(|(_, names)| names.len() > 1)
            .map(|(sae, mut names)| {
                names.sort_unstable();
                (
                    sae.to_owned(),
                    names.into_iter().map(str::to_owned).collect(),
                )
            })
            .collect()
    }

    /// The clients that are let in with the lighter suite of their profile:
    /// those whose list of suites holds `std-3` (standard profile) or
    /// `hash-1` (hash profile), in the order of their names, each with that
    /// suite and whether its list holds the profile's default (`std-5`,
    /// `hash-5`) as well. The default is that suite alone; a client with
    /// both is only as strong as the lighter one.
    pub fn lighter_clients(&self) -> Vec<(&str, Suite, bool)> {
        self.clients
            .values()
            .filter_map(|client| {
                let lighter = [Suite::Std3, Suite::Hash1]
                    .into_iter()
                    .find(|s| client.suites.contains(s))?;
                let default = default_suites(lighter.profile())[0];
                Some((
                    client.name.as_str(),
                    lighter,
                    client.suites.contains(&default),
                ))
            })
            .collect()
    }

    /// The clients that may open a tunnel (`tunnel=yes`), in the order of
    /// their names.
    pub fn tunnel_clients(&self) -> Vec<&str> {
        self.clients
            .values()
            .filter(|client| client.tunnel)
            .map(|client| client.name.as_str())
            .collect()
    }

    /// The registered keys that cannot sign in: a key whose algorithm is the
    /// signature of no suite of its client's list. The handshake refuses
    /// such a key (`handshake4::Refused::ClientAlgorithm`). In the order of
    /// the lines, each with its client.
    pub fn keys_that_cannot_sign_in(&self) -> Vec<(&Client, &ClientKey)> {
        let mut found: Vec<(&Client, &ClientKey)> = self
            .clients
            .values()
            .flat_map(|client| {
                self.keys_of(client)
                    .filter(|key| !client.suites.iter().any(|s| s.sig() == key.algorithm))
                    .map(move |key| (client, key))
            })
            .collect();
        found.sort_by_key(|(_, key)| key.line);
        found
    }

    /// What `--print-policy` prints about the registry.
    pub fn describe(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        if self.clients.is_empty() {
            let _ = writeln!(out, "  no client");
        }
        for client in self.clients.values() {
            let _ = writeln!(
                out,
                "  client {}, profile {}, suites {}, {} key(s){}",
                client.name,
                client.profile.name(),
                suite_names(&client.suites),
                client.keys.len(),
                if client.tunnel {
                    ", may open a tunnel"
                } else {
                    ""
                }
            );
            for key in self.keys_of(client) {
                let _ = writeln!(out, "      {}", key.printed_fingerprint());
                let _ = writeln!(
                    out,
                    "          line {}, SAE IDs: {}",
                    key.line,
                    if key.sae_ids.is_empty() {
                        "none (this key gets no QKD key)".to_owned()
                    } else {
                        key.sae_ids.join(", ")
                    }
                );
            }
        }
        for (sae, names) in self.shared_sae_ids() {
            let _ = writeln!(
                out,
                "  SAE ID {sae} is listed by {}: each can use up its keys",
                names.join(" and ")
            );
        }
        for (name, lighter, both) in self.lighter_clients() {
            let _ = writeln!(out, "  {}", lighter_note(name, lighter, both));
        }
        for (client, key) in self.keys_that_cannot_sign_in() {
            let _ = writeln!(out, "  {}", cannot_sign_in_note(client, key));
        }
        for refusal in &self.refused {
            let _ = writeln!(out, "  REFUSED, line {}: {}", refusal.line, refusal.reason);
        }
        out
    }
}

/// What is said, at start and by `--print-policy`, about a client of
/// [`ClientRegistry::lighter_clients`].
pub fn lighter_note(name: &str, lighter: Suite, both: bool) -> String {
    let profile = lighter.profile();
    let default = default_suites(profile)[0];
    let key = |s: Suite| key_alg(s.sig()).name();
    if both {
        format!(
            "client {name} may use both suites of the {} profile, {} and {}: it is \
             only as strong as the lighter one, {} ({})",
            profile.name(),
            default.name(),
            lighter.name(),
            lighter.name(),
            key(lighter)
        )
    } else {
        format!(
            "client {name} may use the lighter suite, {} ({}); the default is \
             {} ({})",
            lighter.name(),
            key(lighter),
            default.name(),
            key(default)
        )
    }
}

/// What is said, at start and by `--print-policy`, about a key of
/// [`ClientRegistry::keys_that_cannot_sign_in`].
pub fn cannot_sign_in_note(client: &Client, key: &ClientKey) -> String {
    let needed = Suite::ALL
        .into_iter()
        .find(|s| s.sig() == key.algorithm)
        .map_or("a suite", |s| s.name());
    format!(
        "line {}: the {} key of client {} CANNOT SIGN IN: it signs for {needed}, and the client's \
         suites are {}. Add suites= with {needed} to a line of that client, or remove the line",
        key.line,
        key_alg(key.algorithm).name(),
        client.name,
        suite_names(&client.suites)
    )
}

/// `--print-policy`: who the allowed-keys file lets in, read as the gateway
/// reads it. Today's lines are counted by wire version; the clients of the
/// next wire version are listed with their profile, their keys'
/// fingerprints and their SAE IDs, and every refused line with its reason.
pub fn print_policy(config: &crate::config::Config) -> Result<String> {
    use crate::crypto::HandshakeVersion;
    use std::fmt::Write as _;

    let path = &config.security.authorized_keys;
    let mut out = String::new();
    let _ = writeln!(out, "Authorized keys: {path}");
    if !Path::new(path).exists() {
        let _ = writeln!(out, "  the file is not there: nobody is authorized");
        return Ok(out);
    }
    let authenticator = crate::auth::Authenticator::new(config)?;
    let _ = writeln!(out, "Today's wire versions:");
    let _ = writeln!(
        out,
        "  {} key(s) for wire 3.2, {} for wire 2.1; {} may ask for a QKD key",
        authenticator.count_for_wire(HandshakeVersion::V3),
        authenticator.count_for_wire(HandshakeVersion::V2),
        authenticator.count_with_sae_ids()
    );
    let listed: Vec<String> = config.proxy.versions.clone();
    let _ = writeln!(
        out,
        "  the gateway speaks: {} (proxy.versions)",
        listed.join(", ")
    );
    let _ = writeln!(
        out,
        "Wire 4.0 ({}):",
        if config.proxy.accepts_wire(crate::config::WIRE_4_0) {
            "on: proxy.versions lists it"
        } else {
            "off: proxy.versions does not list it"
        }
    );
    out.push_str(&authenticator.client_registry().describe());
    Ok(out)
}

/// What the `policy_loaded` line of the audit log holds: who the gateway
/// lets in, as it read its allowed-keys file at this start.
///
/// - `versions`: the wire versions the gateway speaks (`proxy.versions`).
/// - `today`: each of today's keys by the fingerprint its client pins and
///   presents (`SHA3-256:...`, over its two public keys), with its wire
///   version and its SAE IDs, in the order of the fingerprints.
/// - `next`: each client of wire 4.0 with its profile, its suites, and each
///   of its keys by fingerprint (`ml-dsa-87:SHA3-256:...`) with its SAE IDs;
///   then what was refused, by line.
///
/// No key is written, only fingerprints: the line says who was allowed, to
/// whoever checks the log later, without the file.
pub fn loaded_record(
    config: &crate::config::Config,
    authenticator: &crate::auth::Authenticator,
) -> serde_json::Value {
    use crate::crypto::{compute_identity_fingerprint, format_fingerprint, HandshakeVersion};
    use serde_json::json;

    let mut today: Vec<(String, &crate::auth::AuthorizedKey)> = authenticator
        .keys()
        .map(|key| {
            let print =
                compute_identity_fingerprint(&key.falcon_public_key, &key.sphincs_public_key);
            (format_fingerprint(&print), key)
        })
        .collect();
    today.sort_by(|a, b| a.0.cmp(&b.0));
    let registry = authenticator.client_registry();
    json!({
        "authorized_keys": config.security.authorized_keys,
        "versions": config.proxy.versions,
        "today": today
            .iter()
            .map(|(print, key)| json!({
                "fingerprint": print,
                "wire": match key.wire {
                    HandshakeVersion::V2 => crate::config::WIRE_2_1,
                    HandshakeVersion::V3 => crate::config::WIRE_3_2,
                },
                "sae_ids": key.sae_ids,
            }))
            .collect::<Vec<_>>(),
        "next": {
            "clients": registry
                .clients()
                .map(|client| json!({
                    "name": client.name,
                    "profile": client.profile.name(),
                    "suites": client.suites.iter().map(|s| s.name()).collect::<Vec<_>>(),
                    "keys": registry
                        .keys_of(client)
                        .map(|key| json!({
                            "fingerprint": key.printed_fingerprint(),
                            "sae_ids": key.sae_ids,
                        }))
                        .collect::<Vec<_>>(),
                }))
                .collect::<Vec<_>>(),
            "refused": registry
                .refused()
                .iter()
                .map(|refusal| json!({ "line": refusal.line, "reason": refusal.reason }))
                .collect::<Vec<_>>(),
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::provider;

    /// A real public key of `algorithm`, in base64.
    fn public_key(algorithm: SigAlg) -> (Vec<u8>, String) {
        let (_, public) = provider::current()
            .generate_signing_key(key_alg(algorithm).sign_algorithm())
            .unwrap();
        let encoded = general_purpose::STANDARD.encode(&public);
        (public, encoded)
    }

    fn reasons(registry: &ClientRegistry) -> Vec<(usize, &str)> {
        registry
            .refused()
            .iter()
            .map(|r| (r.line, r.reason.as_str()))
            .collect()
    }

    #[test]
    fn a_line_of_the_next_wire_version_registers_one_key_for_one_client() {
        let (mldsa, mldsa_b64) = public_key(SigAlg::MlDsa65);
        let (falcon, falcon_b64) = public_key(SigAlg::Falcon512);
        let file = format!(
            "# clients of the next wire version\n\
             \n\
             ml-dsa-65 {mldsa_b64} client=site-102 sae=sae-102,sae-103 the Montréal site\n\
             \tfalcon-512   {falcon_b64}   sae=sat-1   profile=compact   client=sat.link_7\n"
        );
        let registry = ClientRegistry::parse(&file);
        assert_eq!(reasons(&registry), []);
        assert_eq!(registry.key_count(), 2);

        let key = registry.find(SigAlg::MlDsa65, &mldsa).expect("the key");
        assert_eq!(key.client, "site-102");
        assert_eq!(key.sae_ids, ["sae-102", "sae-103"]);
        assert_eq!(key.comment, "the Montréal site");
        assert_eq!(key.line, 3);
        assert!(key.may_name_sae("sae-103") && !key.may_name_sae("sae-10"));
        assert!(key.printed_fingerprint().starts_with("ml-dsa-65:SHA3-256:"));
        assert_eq!(
            key.fingerprint,
            keystore::fingerprint(KeyAlg::MlDsa65, &mldsa).unwrap()
        );
        let client = registry.client("site-102").unwrap();
        assert_eq!(client.profile, Profile::Standard);
        assert_eq!(registry.keys_of(client).count(), 1);

        // Options in any order, tabs and runs of spaces, no comment.
        let key = registry.find(SigAlg::Falcon512, &falcon).expect("the key");
        assert_eq!((key.client.as_str(), key.line), ("sat.link_7", 4));
        assert_eq!(key.sae_ids, ["sat-1"]);
        assert_eq!(key.comment, "");
        assert_eq!(
            registry.client("sat.link_7").unwrap().profile,
            Profile::Compact
        );
        // In the order of the names.
        let names: Vec<&str> = registry.clients().map(|c| c.name.as_str()).collect();
        assert_eq!(names, ["sat.link_7", "site-102"]);

        // A key is found under its own algorithm only, and whole.
        assert!(registry.find(SigAlg::Falcon512, &mldsa).is_none());
        assert!(registry.find(SigAlg::MlDsa65, &mldsa[1..]).is_none());
        let mut other = mldsa.clone();
        other[100] ^= 1;
        assert!(registry.find(SigAlg::MlDsa65, &other).is_none());
        // A key with no sae= gets no SAE ID.
        let (_, bare) = public_key(SigAlg::MlDsa65);
        let registry = ClientRegistry::parse(&format!("ml-dsa-65 {bare} client=a\n"));
        let client = registry.client("a").unwrap();
        let key = registry.keys_of(client).next().unwrap();
        assert!(key.sae_ids.is_empty() && !key.may_name_sae(""));
    }

    #[test]
    fn a_line_that_does_not_read_is_refused_whole_with_its_reason() {
        let (_, good) = public_key(SigAlg::MlDsa65);
        let (falcon, falcon_b64) = public_key(SigAlg::Falcon512);
        let short = general_purpose::STANDARD.encode(&falcon[..896]);
        let mut headless = falcon.clone();
        headless[0] = 0x00;
        let headless = general_purpose::STANDARD.encode(&headless);
        let long_name = "n".repeat(MAX_CLIENT_NAME_BYTES + 1);
        for (line, why) in [
            // The key.
            ("ml-dsa-65".to_owned(), "no public key"),
            ("ml-dsa-65 not*base64 client=a".to_owned(), "not base64"),
            (
                format!("ml-dsa-65 {falcon_b64} client=a"),
                "public key is 1952 bytes, not 897",
            ),
            (
                format!("falcon-512 {short} client=a"),
                "public key is 897 bytes, not 896",
            ),
            (format!("falcon-512 {headless} client=a"), "header byte"),
            // The algorithm.
            (
                format!("ml-dsa-87 {good} client=a"),
                "public key is 2592 bytes, not 1952",
            ),
            (
                format!("slh-dsa-shake-256s {good} client=a"),
                "public key is 64 bytes, not 1952",
            ),
            (
                format!("slh-dsa-shake-128f {good} client=a"),
                "public key is 32 bytes, not 1952",
            ),
            // The client.
            (format!("ml-dsa-65 {good}"), "names no client"),
            (
                format!("ml-dsa-65 {good} sae=x a comment"),
                "names no client",
            ),
            (format!("ml-dsa-65 {good} client="), "names no client"),
            (
                format!("ml-dsa-65 {good} client=-a"),
                "starts with a letter or a digit",
            ),
            (format!("ml-dsa-65 {good} client=a/b"), "not '/'"),
            (format!("ml-dsa-65 {good} client=é"), "starts with a letter"),
            (
                format!("ml-dsa-65 {good} client={long_name}"),
                "65 bytes long",
            ),
            (
                format!("ml-dsa-65 {good} client=a client=b"),
                "client= is given twice",
            ),
            // The profile.
            (
                format!("ml-dsa-65 {good} client=a profile=compact"),
                "profile=compact on a ml-dsa-65 key, which is of the standard profile",
            ),
            (
                format!("falcon-512 {falcon_b64} client=a profile=standard"),
                "profile=standard on a falcon-512 key, which is of the compact profile",
            ),
            (
                format!("ml-dsa-65 {good} client=a profile=fast"),
                "unknown profile",
            ),
            (
                format!("ml-dsa-65 {good} client=a profile=standard profile=standard"),
                "profile= is given twice",
            ),
            // The SAE IDs.
            (
                format!("ml-dsa-65 {good} client=a sae="),
                "is not an SAE ID",
            ),
            (
                format!("ml-dsa-65 {good} client=a sae=a,,b"),
                "is not an SAE ID",
            ),
            (
                format!("ml-dsa-65 {good} client=a sae=../x"),
                "is not an SAE ID",
            ),
            (
                format!("ml-dsa-65 {good} client=a sae=x sae=y"),
                "sae= is given twice",
            ),
            // What is not an option of this line.
            (
                format!("ml-dsa-65 {good} client=a profle=compact"),
                "profle= is not an option",
            ),
            (
                format!("ml-dsa-65 {good} client=a perm=read"),
                "perm= belongs to today's lines",
            ),
            (
                format!("ml-dsa-65 {good} client=a wire=2.1"),
                "wire= belongs to today's lines",
            ),
            (
                format!("ml-dsa-65 {good} client=a =x"),
                "= is not an option",
            ),
        ] {
            let registry = ClientRegistry::parse(&format!("# first line\n{line}\n"));
            assert_eq!(registry.key_count(), 0, "{line}");
            assert_eq!(registry.clients().count(), 0, "{line}");
            let [refusal] = registry.refused() else {
                panic!("one refusal for {line:?}, got {:?}", registry.refused());
            };
            assert_eq!(refusal.line, 2, "{line}");
            assert!(refusal.reason.contains(why), "{line:?}: {}", refusal.reason);
        }
    }

    /// The hash profile: an SLH-DSA key is a client's key like another. Its
    /// client has `hash-5` unless a line says otherwise, the fast suite
    /// `hash-1` only where a line lists it, and no suite of another
    /// profile.
    #[test]
    fn a_client_of_the_hash_profile_has_hash_5_unless_its_line_says_otherwise() {
        let (_, strong) = public_key(SigAlg::SlhDsaShake256s);
        let (_, fast) = public_key(SigAlg::SlhDsaShake128f);
        let (_, both_256) = public_key(SigAlg::SlhDsaShake256s);
        let (_, both_128) = public_key(SigAlg::SlhDsaShake128f);
        let (_, alone) = public_key(SigAlg::SlhDsaShake128f);
        let (_, mixed_slh) = public_key(SigAlg::SlhDsaShake256s);
        let (_, mixed_ml) = public_key(SigAlg::MlDsa87);
        let (_, wrong) = public_key(SigAlg::SlhDsaShake256s);
        let (_, board) = public_key(SigAlg::SlhDsaShake256f);
        let (_, board_plain) = public_key(SigAlg::SlhDsaShake256f);
        // The fast form of category 5: its own suite, where a line lists it.
        let fast_form = ClientRegistry::parse(&format!(
            "slh-dsa-shake-256f {board} client=board suites=hash-5f tunnel=yes\n\
             slh-dsa-shake-256f {board_plain} client=board-plain\n"
        ));
        assert!(fast_form.refused().is_empty(), "{:?}", fast_form.refused());
        assert_eq!(fast_form.client("board").unwrap().suites, [Suite::Hash5f]);
        assert_eq!(fast_form.client("board").unwrap().profile, Profile::Hash);
        // Category 5 both: `hash-5f` is not a lighter suite.
        assert!(fast_form.lighter_clients().is_empty());
        // Without `suites=`, hash-5 alone: an SLH-DSA-SHAKE-256f key then
        // signs for no suite of its client.
        assert_eq!(
            fast_form.client("board-plain").unwrap().suites,
            [Suite::Hash5]
        );
        let stuck_fast: Vec<&str> = fast_form
            .keys_that_cannot_sign_in()
            .iter()
            .map(|(client, _)| client.name.as_str())
            .collect();
        assert_eq!(stuck_fast, ["board-plain"]);
        let registry = ClientRegistry::parse(&format!(
            "slh-dsa-shake-256s {strong} client=vault profile=hash tunnel=yes\n\
             slh-dsa-shake-128f {fast} client=meter suites=hash-1\n\
             slh-dsa-shake-256s {both_256} client=moving suites=hash-5,hash-1\n\
             slh-dsa-shake-128f {both_128} client=moving\n\
             slh-dsa-shake-128f {alone} client=stuck\n\
             slh-dsa-shake-256s {mixed_slh} client=mixed\n\
             ml-dsa-87 {mixed_ml} client=mixed\n\
             slh-dsa-shake-256s {wrong} client=wrong suites=std-5\n"
        ));
        let suites = |name: &str| registry.client(name).unwrap().suites.clone();
        assert_eq!(suites("vault"), [Suite::Hash5]);
        assert_eq!(registry.client("vault").unwrap().profile, Profile::Hash);
        assert!(registry.client("vault").unwrap().tunnel);
        assert_eq!(suites("meter"), [Suite::Hash1]);
        assert_eq!(suites("moving"), [Suite::Hash5, Suite::Hash1]);
        // With no `suites=`, the default of the profile and no other: a
        // 128f key then signs for no suite of its client.
        assert_eq!(suites("stuck"), [Suite::Hash5]);
        let stuck: Vec<&str> = registry
            .keys_that_cannot_sign_in()
            .iter()
            .map(|(client, _)| client.name.as_str())
            .collect();
        assert_eq!(stuck, ["stuck"]);
        assert_eq!(
            registry.lighter_clients(),
            [
                ("meter", Suite::Hash1, false),
                ("moving", Suite::Hash1, true)
            ]
        );
        assert_eq!(
            lighter_note("meter", Suite::Hash1, false),
            "client meter may use the lighter suite, hash-1 (slh-dsa-shake-128f); the default \
             is hash-5 (slh-dsa-shake-256s)"
        );
        assert_eq!(
            lighter_note("moving", Suite::Hash1, true),
            "client moving may use both suites of the hash profile, hash-5 and hash-1: it is \
             only as strong as the lighter one, hash-1 (slh-dsa-shake-128f)"
        );
        // One profile per client, and a suite of the key's own profile.
        assert!(registry.client("mixed").is_none());
        assert!(registry.client("wrong").is_none());
        let why: Vec<&str> = registry
            .refused()
            .iter()
            .map(|r| r.reason.as_str())
            .collect();
        assert_eq!(registry.refused().len(), 3, "{why:?}");
    }

    #[test]
    fn a_word_without_an_equals_sign_starts_the_comment() {
        let (_, key) = public_key(SigAlg::MlDsa65);
        // After the comment has started, anything goes, an option's look
        // included: it is a comment.
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-65 {key} client=a note: profile=compact sae=x client=b\n"
        ));
        assert_eq!(reasons(&registry), []);
        let client = registry.client("a").unwrap();
        let key = registry.keys_of(client).next().unwrap();
        assert_eq!(key.comment, "note: profile=compact sae=x client=b");
        assert!(key.sae_ids.is_empty());
        assert!(registry.client("b").is_none());
    }

    #[test]
    fn a_key_on_two_lines_is_refused_on_both() {
        let (_, twice) = public_key(SigAlg::MlDsa65);
        let (kept, kept_b64) = public_key(SigAlg::MlDsa65);
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-65 {twice} client=a\n\
             ml-dsa-65 {kept_b64} client=a\n\
             ml-dsa-65 {twice} client=b\n"
        ));
        assert_eq!(
            reasons(&registry),
            [
                (
                    1,
                    "this key is also on line 3: a key is listed once, for one client (here a)"
                ),
                (
                    3,
                    "this key is also on line 1: a key is listed once, for one client (here b)"
                ),
            ]
        );
        // The client's other key stays; the client named only on the refused
        // line does not exist.
        assert_eq!(registry.key_count(), 1);
        assert!(registry.find(SigAlg::MlDsa65, &kept).is_some());
        assert!(registry.client("b").is_none());
        // The same key twice for the same client is refused too.
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-65 {twice} client=a\nml-dsa-65 {twice} client=a\n"
        ));
        assert_eq!((registry.key_count(), registry.refused().len()), (0, 2));
    }

    #[test]
    fn a_client_with_keys_of_both_profiles_is_refused_whole() {
        let (_, standard) = public_key(SigAlg::MlDsa65);
        let (_, compact) = public_key(SigAlg::Falcon512);
        let (other, other_b64) = public_key(SigAlg::Falcon512);
        let (_, second) = public_key(SigAlg::MlDsa65);
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-65 {standard} client=mixed\n\
             falcon-512 {other_b64} client=sat\n\
             falcon-512 {compact} client=mixed\n\
             ml-dsa-65 {second} client=mixed\n"
        ));
        let refused: Vec<usize> = registry.refused().iter().map(|r| r.line).collect();
        assert_eq!(refused, [1, 3, 4]);
        for refusal in registry.refused() {
            assert!(
                refusal
                    .reason
                    .contains("client mixed has keys of both profiles"),
                "{}",
                refusal.reason
            );
        }
        assert!(registry.client("mixed").is_none());
        // The other client is untouched.
        assert_eq!(registry.key_count(), 1);
        assert!(registry.find(SigAlg::Falcon512, &other).is_some());

        // Two keys of one profile are one client with two keys.
        let (_, a) = public_key(SigAlg::MlDsa65);
        let (_, b) = public_key(SigAlg::MlDsa65);
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-65 {a} client=two\nml-dsa-65 {b} client=two\n"
        ));
        assert_eq!(reasons(&registry), []);
        let client = registry.client("two").unwrap();
        let lines: Vec<usize> = registry.keys_of(client).map(|k| k.line).collect();
        assert_eq!(lines, [1, 2]);
    }

    /// The default is ML-DSA-87: its lines register like any other, in the
    /// standard profile, with the default suite alone. An ML-DSA-65 key
    /// whose client names no suites is registered and cannot sign in, and
    /// that is said: nobody is on the lighter suite without `suites=`. A
    /// client with keys of both sizes is one client of the standard
    /// profile. ML-DSA-87 with Falcon is two profiles, refused whole.
    #[test]
    fn ml_dsa_87_lines_are_the_default_and_a_key_that_cannot_sign_in_is_said() {
        let (strong, strong_b64) = public_key(SigAlg::MlDsa87);
        let (light, light_b64) = public_key(SigAlg::MlDsa65);
        let (_, moving_87) = public_key(SigAlg::MlDsa87);
        let (_, moving_65) = public_key(SigAlg::MlDsa65);
        let (_, mixed_87) = public_key(SigAlg::MlDsa87);
        let (_, mixed_falcon) = public_key(SigAlg::Falcon512);
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-87 {strong_b64} client=site-102 profile=standard sae=sae-102\n\
             ml-dsa-65 {light_b64} client=site-light\n\
             ml-dsa-87 {moving_87} client=site-moving\n\
             ml-dsa-65 {moving_65} client=site-moving\n\
             ml-dsa-87 {mixed_87} client=mixed\n\
             falcon-512 {mixed_falcon} client=mixed\n"
        ));
        let refused: Vec<usize> = registry.refused().iter().map(|r| r.line).collect();
        assert_eq!(refused, [5, 6]);
        for refusal in registry.refused() {
            assert!(
                refusal
                    .reason
                    .contains("client mixed has keys of both profiles"),
                "{}",
                refusal.reason
            );
        }
        assert!(registry.client("mixed").is_none());
        assert_eq!(registry.key_count(), 4);

        let key = registry.find(SigAlg::MlDsa87, &strong).expect("the key");
        assert_eq!((key.client.as_str(), key.line), ("site-102", 1));
        assert_eq!(key.sae_ids, ["sae-102"]);
        assert!(key.printed_fingerprint().starts_with("ml-dsa-87:SHA3-256:"));
        assert_eq!(
            key.fingerprint,
            keystore::fingerprint(KeyAlg::MlDsa87, &strong).unwrap()
        );
        assert_eq!(
            registry.client("site-102").unwrap().profile,
            Profile::Standard
        );
        // A key is found under its own algorithm only.
        assert!(registry.find(SigAlg::MlDsa65, &strong).is_none());
        assert!(registry.find(SigAlg::MlDsa87, &light).is_none());
        assert!(registry.find(SigAlg::MlDsa65, &light).is_some());

        // Keys of both sizes are one client of the standard profile.
        let moving = registry.client("site-moving").unwrap();
        assert_eq!(moving.profile, Profile::Standard);
        let algorithms: Vec<SigAlg> = registry.keys_of(moving).map(|k| k.algorithm).collect();
        assert_eq!(algorithms, [SigAlg::MlDsa87, SigAlg::MlDsa65]);

        // No line names suites, so every client has the default suite
        // alone and nobody is on the lighter one. The two ML-DSA-65 keys
        // are registered and cannot sign in, which is said with the line.
        for name in ["site-102", "site-light", "site-moving"] {
            assert_eq!(
                registry.client(name).unwrap().suites,
                [Suite::Std5],
                "{name}"
            );
        }
        assert!(registry.lighter_clients().is_empty());
        let stuck: Vec<(&str, usize)> = registry
            .keys_that_cannot_sign_in()
            .iter()
            .map(|(client, key)| (client.name.as_str(), key.line))
            .collect();
        assert_eq!(stuck, [("site-light", 2), ("site-moving", 4)]);
        let said = registry.describe();
        for needle in [
            "  client site-light, profile standard, suites std-5, 1 key(s)\n",
            "  line 2: the ml-dsa-65 key of client site-light CANNOT SIGN IN: it signs for std-3, \
             and the client's suites are std-5. Add suites= with std-3 to a line of that client, \
             or remove the line\n",
            "  line 4: the ml-dsa-65 key of client site-moving CANNOT SIGN IN",
        ] {
            assert!(said.contains(needle), "{needle:?} missing in:\n{said}");
        }
        assert!(!said.contains("may use the lighter suite"), "{said}");
        assert!(!said.contains("site-102 CANNOT"), "{said}");

        // The profile a line names must be its key's, and a key on a line
        // of the other size is refused by its length.
        for (line, why) in [
            (
                format!("ml-dsa-87 {strong_b64} client=a profile=compact"),
                "profile=compact on a ml-dsa-87 key, which is of the standard profile",
            ),
            (
                format!("ml-dsa-65 {strong_b64} client=a"),
                "public key is 1952 bytes, not 2592",
            ),
            (
                format!("ml-dsa-87 {light_b64} client=a"),
                "public key is 2592 bytes, not 1952",
            ),
        ] {
            let registry = ClientRegistry::parse(&format!("{line}\n"));
            assert_eq!(registry.key_count(), 0, "{line}");
            let [refusal] = registry.refused() else {
                panic!("one refusal for {line:?}, got {:?}", registry.refused());
            };
            assert!(refusal.reason.contains(why), "{line:?}: {}", refusal.reason);
            assert!(registry.lighter_clients().is_empty(), "{line}");
        }
        // No client, nobody on the lighter suite.
        assert!(ClientRegistry::default().lighter_clients().is_empty());
    }

    #[test]
    fn today_s_lines_and_what_is_not_a_line_are_left_to_their_own_reader() {
        let (_, key) = public_key(SigAlg::MlDsa65);
        let registry = ClientRegistry::parse(&format!(
            "falcon512+slh-dsa-shake128f AAAA perm=read wire=2.1 old@example.com\n\
             falcon512+sphincs+ AAAA older@example.com\n\
             rsa-2048 AAAA client=a\n\
             ML-DSA-65 {key} client=a\n\
             ml-dsa-65 {key} client=a\n"
        ));
        // Only the last line is one of this registry's.
        assert_eq!(reasons(&registry), []);
        assert_eq!(registry.key_count(), 1);
        assert_eq!(registry.client("a").unwrap().keys.len(), 1);
        for (first, claimed) in [
            ("ml-dsa-87", true),
            ("ml-dsa-65", true),
            ("falcon-512", true),
            ("ml-dsa-44", false),
            ("slh-dsa-shake-256s", true),
            ("slh-dsa-shake-128f", true),
            ("falcon512+slh-dsa-shake128f", false),
            ("falcon512+sphincs+", false),
            ("ML-DSA-65", false),
            ("rsa-2048", false),
            ("", false),
        ] {
            assert_eq!(claims_line(first), claimed, "{first:?}");
        }
        // No file is an empty registry.
        let none = ClientRegistry::load("/no/such/dir/authorized_keys").unwrap();
        assert_eq!((none.key_count(), none.refused().len()), (0, 0));
    }

    #[test]
    fn an_sae_id_listed_by_two_clients_is_reported_and_one_client_s_two_keys_are_not() {
        let keys: Vec<String> = (0..4).map(|_| public_key(SigAlg::MlDsa65).1).collect();
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-65 {} client=b sae=shared,own-b\n\
             ml-dsa-65 {} client=a sae=shared\n\
             ml-dsa-65 {} client=a sae=shared,own-a\n\
             ml-dsa-65 {} client=c sae=own-c\n",
            keys[0], keys[1], keys[2], keys[3]
        ));
        assert_eq!(reasons(&registry), []);
        assert_eq!(
            registry.shared_sae_ids(),
            [("shared".to_owned(), vec!["a".to_owned(), "b".to_owned()])]
        );
        let said = registry.describe();
        assert!(
            said.contains("SAE ID shared is listed by a and b: each can use up its keys"),
            "{said}"
        );
    }

    #[test]
    fn what_is_printed_names_each_client_its_profile_its_keys_and_what_was_refused() {
        let (public, standard) = public_key(SigAlg::MlDsa65);
        let (_, compact) = public_key(SigAlg::Falcon512);
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-65 {standard} client=site-102 sae=sae-102\n\
             falcon-512 {compact} client=sat\n\
             ml-dsa-65 broken client=x\n"
        ));
        let print = registry
            .find(SigAlg::MlDsa65, &public)
            .unwrap()
            .printed_fingerprint();
        let said = registry.describe();
        for needle in [
            "  client sat, profile compact, suites compact, 1 key(s)\n",
            "  client site-102, profile standard, suites std-5, 1 key(s)\n",
            &format!("      {print}\n"),
            "          line 1, SAE IDs: sae-102\n",
            "          line 2, SAE IDs: none (this key gets no QKD key)\n",
            "  REFUSED, line 3: the public key is not base64",
        ] {
            assert!(said.contains(needle), "{needle:?} missing in:\n{said}");
        }
        // No key byte is printed beyond the fingerprint.
        assert!(!said.contains(&standard[..40]), "{said}");
        assert_eq!(ClientRegistry::default().describe(), "  no client\n");
    }

    /// The audit record of a start: every allowed key by its fingerprint,
    /// with what it may do, and every refused line; no key bytes.
    #[test]
    fn the_record_of_a_start_names_who_is_let_in_by_fingerprint() {
        use crate::crypto::{compute_identity_fingerprint, format_fingerprint, PqKeyExchange};
        use serde_json::json;

        let pair = |identity: &PqKeyExchange| {
            let mut bytes = identity.falcon_pk_bytes().to_vec();
            bytes.extend_from_slice(identity.slh_dsa_pk_bytes());
            general_purpose::STANDARD.encode(bytes)
        };
        let print = |identity: &PqKeyExchange| {
            format_fingerprint(&compute_identity_fingerprint(
                identity.falcon_pk_bytes(),
                identity.slh_dsa_pk_bytes(),
            ))
        };
        let (new, old) = (PqKeyExchange::new().unwrap(), PqKeyExchange::new().unwrap());
        let (public, next) = public_key(SigAlg::MlDsa65);
        let file = format!(
            "falcon512+slh-dsa-shake128f {} perm=read sae=sae-7,sae-8 a client of today\n\
             falcon512+slh-dsa-shake128f {} wire=2.1 an older client\n\
             ml-dsa-65 {next} client=site-102 sae=sae-102\n\
             ml-dsa-65 broken client=x\n",
            pair(&new),
            pair(&old),
        );
        let path = std::env::temp_dir().join(format!("pqtg-policy-{}", uuid::Uuid::new_v4()));
        std::fs::write(&path, &file).unwrap();
        let mut config = crate::config::Config::default();
        config.security.authorized_keys = path.display().to_string();
        config.proxy.versions = vec!["3.2".to_owned(), "2.1".to_owned()];
        let authenticator = crate::auth::Authenticator::new(&config).unwrap();
        std::fs::remove_file(&path).ok();

        let record = loaded_record(&config, &authenticator);
        let mut today = vec![
            json!({ "fingerprint": print(&new), "wire": "3.2", "sae_ids": ["sae-7", "sae-8"] }),
            json!({ "fingerprint": print(&old), "wire": "2.1", "sae_ids": [] }),
        ];
        today.sort_by_key(|entry| entry["fingerprint"].as_str().unwrap().to_owned());
        let next_print = keystore::format_fingerprint(
            KeyAlg::MlDsa65,
            &keystore::fingerprint(KeyAlg::MlDsa65, &public).unwrap(),
        );
        // The reason of the refused line is the registry's own; its wording
        // past the first words is the base64 library's.
        let [refusal] = authenticator.client_registry().refused() else {
            panic!("one refused line");
        };
        assert!(
            refusal.reason.starts_with("the public key is not base64"),
            "{}",
            refusal.reason
        );
        assert_eq!(
            record,
            json!({
                "authorized_keys": path.display().to_string(),
                "versions": ["3.2", "2.1"],
                "today": today,
                "next": {
                    "clients": [{
                        "name": "site-102",
                        "profile": "standard",
                        "suites": ["std-5"],
                        "keys": [{ "fingerprint": next_print, "sae_ids": ["sae-102"] }],
                    }],
                    "refused": [{ "line": 4, "reason": refusal.reason }],
                },
            })
        );
        // Fingerprints only: no public key of the file is in the record.
        let text = record.to_string();
        assert!(!text.contains(&next[..40]) && !text.contains(&pair(&new)[..40]));
    }

    /// `tunnel=yes` lets a client open a tunnel. Without it a client opens
    /// none, and it is said once for a client.
    /// What a reload judges of somebody an earlier file let in
    /// (`ClientRegistry::still_lets_in`): each of the four things a file
    /// can take away ends it, and a change that concerns somebody else, or
    /// a line that moved, ends nothing.
    #[test]
    fn a_later_file_still_lets_in_only_what_it_would_let_in_itself() {
        let key = |algorithm| public_key(algorithm).1;
        let (site, other, light) = (
            key(SigAlg::MlDsa87),
            key(SigAlg::MlDsa87),
            key(SigAlg::MlDsa65),
        );
        let before = ClientRegistry::parse(&format!(
            "ml-dsa-87 {site} client=site tunnel=yes\n\
             ml-dsa-65 {light} client=sensor suites=std-5,std-3 tunnel=yes\n"
        ));
        assert!(before.refused().is_empty(), "{:?}", before.refused());
        let find = |name: &str| {
            let client = before.client(name).unwrap();
            before.keys_of(client).next().unwrap().clone()
        };
        let (site_key, sensor_key) = (find("site"), find("sensor"));

        // The same file: both stay, each for what it was let in for.
        before.still_lets_in(&site_key, Suite::Std5, true).unwrap();
        before
            .still_lets_in(&sensor_key, Suite::Std3, true)
            .unwrap();

        // A line added for somebody else, in front, so that every line
        // moves: nobody is concerned.
        let moved = ClientRegistry::parse(&format!(
            "ml-dsa-87 {other} client=newcomer\n\
             ml-dsa-87 {site} client=site tunnel=yes\n\
             ml-dsa-65 {light} client=sensor suites=std-5,std-3 tunnel=yes\n"
        ));
        moved.still_lets_in(&site_key, Suite::Std5, true).unwrap();
        moved.still_lets_in(&sensor_key, Suite::Std3, true).unwrap();

        // 1. The key is gone, the client's other line stays.
        let said = ClientRegistry::parse(&format!("ml-dsa-87 {other} client=site tunnel=yes\n"))
            .still_lets_in(&site_key, Suite::Std5, true)
            .unwrap_err();
        assert!(said.contains("is no longer in the clients' file"), "{said}");

        // 2. The key is there, under another client's name.
        let said = ClientRegistry::parse(&format!("ml-dsa-87 {site} client=renamed tunnel=yes\n"))
            .still_lets_in(&site_key, Suite::Std5, true)
            .unwrap_err();
        assert!(said.contains("now belongs to client renamed"), "{said}");

        // 3. The client may no longer open a tunnel. What it was let in
        //    for without a tunnel stands.
        let no_tunnel = ClientRegistry::parse(&format!("ml-dsa-87 {site} client=site\n"));
        let said = no_tunnel
            .still_lets_in(&site_key, Suite::Std5, true)
            .unwrap_err();
        assert!(said.contains("may no longer open a tunnel"), "{said}");
        no_tunnel
            .still_lets_in(&site_key, Suite::Std5, false)
            .unwrap();

        // 4. The suite is out of the client's list.
        let said = ClientRegistry::parse(&format!(
            "ml-dsa-65 {light} client=sensor suites=std-5 tunnel=yes\n"
        ))
        .still_lets_in(&sensor_key, Suite::Std3, true)
        .unwrap_err();
        assert!(
            said.contains("the suite std-3 is no longer in the list of client sensor"),
            "{said}"
        );
    }

    #[test]
    fn tunnel_says_who_may_open_a_tunnel_and_is_said_once() {
        let key = |algorithm| public_key(algorithm).1;
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-87 {} client=plain\n\
             ml-dsa-87 {} client=opens tunnel=yes sae=sae-1\n\
             ml-dsa-87 {} client=two tunnel=yes\n\
             ml-dsa-65 {} client=two suites=std-5,std-3\n\
             falcon-512 {} client=said-no tunnel=no\n\
             ml-dsa-87 {} client=torn tunnel=yes\n\
             ml-dsa-87 {} client=torn tunnel=no\n",
            key(SigAlg::MlDsa87),
            key(SigAlg::MlDsa87),
            key(SigAlg::MlDsa87),
            key(SigAlg::MlDsa65),
            key(SigAlg::Falcon512),
            key(SigAlg::MlDsa87),
            key(SigAlg::MlDsa87),
        ));
        let tunnel = |name: &str| registry.client(name).unwrap().tunnel;
        assert!(
            !tunnel("plain"),
            "nobody opens a tunnel unless a line says so"
        );
        assert!(tunnel("opens"));
        assert!(tunnel("two"), "a line without it takes what the other says");
        assert_eq!(registry.client("two").unwrap().keys.len(), 2);
        assert!(!tunnel("said-no"));
        assert_eq!(registry.tunnel_clients(), ["opens", "two"]);

        // Two lines that disagree refuse the client whole.
        assert!(registry.client("torn").is_none());
        let refused = reasons(&registry);
        assert_eq!(refused.len(), 2, "{refused:?}");
        for (line, reason) in refused {
            assert!(line == 6 || line == 7, "{line}");
            assert!(
                reason.contains(
                    "client torn has lines that disagree on the tunnel (tunnel=yes on line 6; \
                     tunnel=no on line 7)"
                ),
                "{reason}"
            );
        }

        let printed = registry.describe();
        assert!(
            printed.contains(
                "  client opens, profile standard, suites std-5, 1 key(s), may open a tunnel\n"
            ),
            "{printed}"
        );
        assert!(
            printed.contains("  client plain, profile standard, suites std-5, 1 key(s)\n"),
            "{printed}"
        );

        // What does not read refuses its line.
        for (option, word) in [
            ("tunnel=", "tunnel= takes yes or no"),
            ("tunnel=maybe", "tunnel= takes yes or no"),
            ("tunnel=YES", "tunnel= takes yes or no"),
            ("tunnel=yes tunnel=yes", "tunnel= is given twice"),
            ("tunel=yes", "tunel= is not an option"),
        ] {
            let registry = ClientRegistry::parse(&format!(
                "ml-dsa-87 {} client=a {option}\n",
                key(SigAlg::MlDsa87)
            ));
            assert_eq!(registry.key_count(), 0, "{option}");
            let reason = reasons(&registry)[0].1.to_owned();
            assert!(reason.contains(word), "{option}: {reason}");
        }
    }

    /// `suites=` lists a client's suites, in the gateway's order. It is how
    /// a client gets the lighter suite, and it is said once for a client.
    #[test]
    fn suites_lists_what_a_client_may_use_and_is_said_once() {
        let (light, light_b64) = public_key(SigAlg::MlDsa65);
        let (_, moving_87) = public_key(SigAlg::MlDsa87);
        let (_, moving_65) = public_key(SigAlg::MlDsa65);
        let (_, left_87) = public_key(SigAlg::MlDsa87);
        let (_, left_65) = public_key(SigAlg::MlDsa65);
        let (_, falcon) = public_key(SigAlg::Falcon512);
        let (_, plain) = public_key(SigAlg::MlDsa87);
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-65 {light_b64} client=sensor suites=std-3 sae=sae-7\n\
             ml-dsa-87 {moving_87} client=moving\n\
             ml-dsa-65 {moving_65} client=moving suites=std-5,std-3\n\
             ml-dsa-87 {left_87} client=left suites=std-3\n\
             ml-dsa-65 {left_65} client=left suites=std-3\n\
             falcon-512 {falcon} client=small suites=compact\n\
             ml-dsa-87 {plain} client=plain suites=std-5\n"
        ));
        assert!(registry.refused().is_empty(), "{:?}", registry.refused());
        let suites = |name: &str| registry.client(name).unwrap().suites.clone();
        assert_eq!(suites("sensor"), [Suite::Std3]);
        // Said on one line of the client, taken by its other line.
        assert_eq!(suites("moving"), [Suite::Std5, Suite::Std3]);
        assert_eq!(suites("left"), [Suite::Std3]);
        assert_eq!(suites("small"), [Suite::Compact]);
        assert_eq!(suites("plain"), [Suite::Std5]);
        assert_eq!(
            registry.find(SigAlg::MlDsa65, &light).unwrap().sae_ids,
            ["sae-7"]
        );

        // Who is on the lighter suite, in the order of the names, and
        // whether the default is in the list too.
        assert_eq!(
            registry.lighter_clients(),
            [
                ("left", Suite::Std3, false),
                ("moving", Suite::Std3, true),
                ("sensor", Suite::Std3, false)
            ]
        );
        // `left` finished its move: its ML-DSA-87 key no longer signs in.
        let stuck: Vec<(&str, usize)> = registry
            .keys_that_cannot_sign_in()
            .iter()
            .map(|(client, key)| (client.name.as_str(), key.line))
            .collect();
        assert_eq!(stuck, [("left", 4)]);
        let said = registry.describe();
        for needle in [
            "  client moving, profile standard, suites std-5,std-3, 2 key(s)\n",
            "  client sensor may use the lighter suite, std-3 (ml-dsa-65); the default \
             is std-5 (ml-dsa-87)\n",
            "  client moving may use both suites of the standard profile, std-5 and std-3: it \
             is only as strong as the lighter one, std-3 (ml-dsa-65)\n",
            "  line 4: the ml-dsa-87 key of client left CANNOT SIGN IN: it signs for std-5, and \
             the client's suites are std-3.",
        ] {
            assert!(said.contains(needle), "{needle:?} missing in:\n{said}");
        }
        assert!(!said.contains("client plain may use"), "{said}");
        assert!(!said.contains("client small may use"), "{said}");

        // The order is the gateway's, and it is kept.
        let (_, key) = public_key(SigAlg::MlDsa65);
        let registry =
            ClientRegistry::parse(&format!("ml-dsa-65 {key} client=a suites=std-3,std-5\n"));
        assert_eq!(
            registry.client("a").unwrap().suites,
            [Suite::Std3, Suite::Std5]
        );
    }

    /// A `suites=` that does not read refuses its line, and two lines of one
    /// client that give different lists refuse the client whole.
    #[test]
    fn a_list_of_suites_that_does_not_read_is_refused() {
        let (_, standard) = public_key(SigAlg::MlDsa87);
        let (_, falcon) = public_key(SigAlg::Falcon512);
        for (line, why) in [
            (
                format!("ml-dsa-87 {standard} client=a suites="),
                "unknown suite \"\"",
            ),
            (
                format!("ml-dsa-87 {standard} client=a suites=std-5,"),
                "unknown suite \"\"",
            ),
            (
                format!("ml-dsa-87 {standard} client=a suites=std-9"),
                "unknown suite \"std-9\"",
            ),
            (
                format!("ml-dsa-87 {standard} client=a suites=ml-dsa-65"),
                "unknown suite \"ml-dsa-65\"",
            ),
            (
                format!("ml-dsa-87 {standard} client=a suites=std-5,std-5"),
                "std-5 is listed twice",
            ),
            (
                format!("ml-dsa-87 {standard} client=a suites=std-5,compact"),
                "compact is of the compact profile, and this line's key is of the standard one",
            ),
            (
                format!("falcon-512 {falcon} client=a suites=std-3"),
                "std-3 is of the standard profile, and this line's key is of the compact one",
            ),
            (
                format!("ml-dsa-87 {standard} client=a suites=std-5 suites=std-3"),
                "suites= is given twice",
            ),
            (
                format!("ml-dsa-87 {standard} client=a suite=std-5"),
                "suite= is not an option of this line (client=, profile=, suites=, sae=, tunnel=)",
            ),
        ] {
            let registry = ClientRegistry::parse(&format!("{line}\n"));
            assert_eq!(registry.key_count(), 0, "{line}");
            let [refusal] = registry.refused() else {
                panic!("one refusal for {line:?}, got {:?}", registry.refused());
            };
            assert!(refusal.reason.contains(why), "{line:?}: {}", refusal.reason);
        }

        // Two lists for one client: none of its keys is registered, and the
        // other client of the file is untouched. The same list twice is one
        // list.
        let (_, a1) = public_key(SigAlg::MlDsa87);
        let (_, a2) = public_key(SigAlg::MlDsa65);
        let (_, a3) = public_key(SigAlg::MlDsa87);
        let (_, b1) = public_key(SigAlg::MlDsa65);
        let (_, b2) = public_key(SigAlg::MlDsa65);
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-87 {a1} client=two-lists suites=std-5\n\
             ml-dsa-65 {a2} client=two-lists suites=std-5,std-3\n\
             ml-dsa-87 {a3} client=two-lists\n\
             ml-dsa-65 {b1} client=one-list suites=std-3\n\
             ml-dsa-65 {b2} client=one-list suites=std-3\n"
        ));
        let refused: Vec<usize> = registry.refused().iter().map(|r| r.line).collect();
        assert_eq!(refused, [1, 2, 3]);
        for refusal in registry.refused() {
            assert!(
                refusal.reason.contains(
                    "client two-lists has lines that list different suites (std-5 on line 1; \
                     std-5,std-3 on line 2)"
                ),
                "{}",
                refusal.reason
            );
        }
        assert!(registry.client("two-lists").is_none());
        assert_eq!(registry.key_count(), 2);
        assert_eq!(registry.client("one-list").unwrap().suites, [Suite::Std3]);
        // The order of a list is part of it.
        let (_, c1) = public_key(SigAlg::MlDsa87);
        let (_, c2) = public_key(SigAlg::MlDsa65);
        let registry = ClientRegistry::parse(&format!(
            "ml-dsa-87 {c1} client=c suites=std-5,std-3\n\
             ml-dsa-65 {c2} client=c suites=std-3,std-5\n"
        ));
        assert_eq!(registry.key_count(), 0);
        assert_eq!(registry.refused().len(), 2);
    }
}
