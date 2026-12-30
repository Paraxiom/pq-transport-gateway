//! A client of wire 4.0, as a command: `--fetch-keys SETTINGS [--count N]`.
//!
//! It is the other end of `ProxyServer::handshake_v4`: it connects to one
//! gateway, runs the handshake of `src/handshake4.rs` with a
//! `gateway-client` key of its own key store, and asks for keys in the
//! session of `src/session4.rs`. It prints what was agreed (the suite, the
//! key mode, the policy serial) and, for each key, its identifier, its
//! length and the first bytes of its SHA3-256. **It prints no key.**
//!
//! One gateway, one version, one profile: the settings name the gateway by
//! its install identifier, pin its keys by fingerprint, and list the suites
//! to offer. Nothing here retries with less after a refusal.
//!
//! The settings file:
//!
//! ```toml
//! gateway   = "192.168.1.110:8443"
//! target    = "<the gateway's install identifier, 64 hexadecimal characters>"
//! pins      = ["ml-dsa-87:SHA3-256:..."]     # the gateway's handshake keys
//! key_store = "/etc/pqtg-client/keys"        # holds this client's gateway-client key
//! suites    = ["std-5"]                      # the default; or ["compact"]
//!
//! # All optional:
//! sae_id          = "sae-site-102"   # with it the client asks for a QKD key
//! accept_pqc_only = true             # false: refuse a session with no QKD key
//! serial_file     = "/var/lib/pqtg-client/serial"
//! timeout_secs    = 20
//!
//! [key_manager]                      # needed with sae_id: where the client
//! url        = "https://127.0.0.1:8443"   # fetches the QKD key the gateway names
//! cert       = "/etc/pqtg-client/kme-root.pem"
//! api_key    = "..."
//! tls_verify = true
//! ```
//!
//! `serial_file` holds the highest policy serial this client has seen from
//! the gateway. A lower one refuses the handshake and says ALARM. Without
//! the file nothing is remembered between two runs.

use crate::config::Config;
use crate::handshake4::{ClientConfig, ClientHandshake, ServerPin};
use crate::keystore::{self, KeyStore, Role, StoredKey};
use crate::provider;
use crate::proxy::{KeyMode, KeyRequest, KeyResponse};
use crate::qkd_client::QkdClient;
use crate::session4::Session4;
use crate::suite::Suite;
use crate::wire4;
use anyhow::{anyhow, bail, Context, Result};
use serde::Deserialize;
use std::fmt::Write as _;
use std::path::Path;
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpStream;

/// What the command says when its options are not understood.
pub const USAGE: &str = "\
usage:
  pq-qkd-proxy --fetch-keys SETTINGS [--count N]
      connect to the gateway SETTINGS names, with wire 4.0, and ask for N keys (1 unless
      given, 1000 at most). Prints what was agreed and, for each key, its identifier, its
      length and the start of its SHA3-256. Prints no key.";

/// The most keys one run asks for.
pub const MAX_COUNT: usize = 1000;

/// The largest server hello, and the largest response in a session: the
/// limits the gateway holds its clients to.
const MAX_HELLO_BYTES: usize = wire4::MAX_HELLO_BYTES;
const MAX_RESPONSE_BYTES: usize = 1024 * 1024;

/// `--fetch-keys SETTINGS [--count N]`, as the command line asked for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FetchCommand {
    pub settings: String,
    pub count: usize,
}

/// Read the arguments that follow the program's name. `Ok(None)` when the
/// first is not `--fetch-keys`. Nothing is guessed: an option given twice,
/// left without its value or not known is refused.
pub fn parse(args: &[String]) -> Result<Option<FetchCommand>> {
    let Some((first, rest)) = args.split_first() else {
        return Ok(None);
    };
    if first != "--fetch-keys" {
        return Ok(None);
    }
    let refused = |why: &str| anyhow!("--fetch-keys {why}\n{USAGE}");
    let (settings, mut rest) = rest
        .split_first()
        .filter(|(settings, _)| !settings.starts_with("--"))
        .ok_or_else(|| refused("needs the settings file"))?;
    let mut count = None;
    while let Some((option, after)) = rest.split_first() {
        if option != "--count" {
            return Err(refused(&format!("does not take {option:?}")));
        }
        if count.is_some() {
            return Err(refused("takes --count once"));
        }
        let (value, after) = after
            .split_first()
            .ok_or_else(|| refused("--count needs a value"))?;
        let n: usize = value
            .parse()
            .map_err(|_| refused(&format!("--count takes a number, not {value:?}")))?;
        if n == 0 || n > MAX_COUNT {
            return Err(refused(&format!("asks for 1 to {MAX_COUNT} keys, not {n}")));
        }
        count = Some(n);
        rest = after;
    }
    Ok(Some(FetchCommand {
        settings: settings.clone(),
        count: count.unwrap_or(1),
    }))
}

fn default_suites() -> Vec<String> {
    vec![Suite::DEFAULT.name().to_owned()]
}

fn yes() -> bool {
    true
}

fn default_timeout_secs() -> u64 {
    20
}

/// The client's key manager: where it fetches the QKD key a gateway names.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KeyManagerSettings {
    pub url: String,
    #[serde(default)]
    pub cert: Option<String>,
    #[serde(default)]
    pub api_key: Option<String>,
    #[serde(default = "yes")]
    pub tls_verify: bool,
}

/// The settings file. A key it does not know is refused, so a misspelled
/// one is not passed over.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClientSettings {
    pub gateway: String,
    pub target: String,
    pub pins: Vec<String>,
    pub key_store: String,
    #[serde(default = "default_suites")]
    pub suites: Vec<String>,
    #[serde(default)]
    pub sae_id: String,
    #[serde(default = "yes")]
    pub accept_pqc_only: bool,
    #[serde(default)]
    pub serial_file: Option<String>,
    #[serde(default = "default_timeout_secs")]
    pub timeout_secs: u64,
    #[serde(default)]
    pub key_manager: Option<KeyManagerSettings>,
}

/// An install identifier as a key store prints it: 64 lowercase
/// hexadecimal characters.
fn parse_install_id(text: &str) -> Result<[u8; 32]> {
    let ok = text.len() == 64
        && text
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
    if !ok {
        bail!("target is the gateway's install identifier: 64 lowercase hexadecimal characters");
    }
    let mut id = [0u8; 32];
    for (i, byte) in id.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).expect("checked above");
    }
    Ok(id)
}

impl ClientSettings {
    pub fn parse(text: &str) -> Result<ClientSettings> {
        let settings: ClientSettings = toml::from_str(text)?;
        // Everything the handshake would refuse later is refused here.
        settings.client_config(0)?;
        if settings.timeout_secs == 0 || settings.timeout_secs > 600 {
            bail!("timeout_secs is from 1 to 600");
        }
        Ok(settings)
    }

    /// The suites to offer, in the file's order.
    pub fn offer(&self) -> Result<Vec<Suite>> {
        self.suites
            .iter()
            .map(|name| Suite::from_name(name))
            .collect()
    }

    /// What the handshake is set up with, given the highest policy serial
    /// seen so far.
    pub fn client_config(&self, highest_serial_seen: u64) -> Result<ClientConfig> {
        let mut pins = Vec::with_capacity(self.pins.len());
        for text in &self.pins {
            let (algorithm, fingerprint) =
                keystore::parse_fingerprint(text).with_context(|| format!("the pin {text:?}"))?;
            let algorithm = wire4::sig_alg(algorithm)
                .ok_or_else(|| anyhow!("the pin {text:?} is not of a handshake key's algorithm"))?;
            pins.push(ServerPin {
                algorithm,
                fingerprint,
            });
        }
        if pins.is_empty() {
            bail!("pins lists no key: a client pins at least one key of the gateway");
        }
        let offer = self.offer()?;
        let first = offer
            .first()
            .ok_or_else(|| anyhow!("suites is empty: a client offers at least one suite"))?;
        // One profile, no suite twice: the rules of a peer's policy.
        crate::suite::PeerPolicy::new(first.profile(), &offer).context("suites")?;
        if !self.sae_id.is_empty() {
            crate::qkd_client::validate_sae_id(&self.sae_id).context("sae_id")?;
            if self.key_manager.is_none() {
                bail!(
                    "sae_id asks for a QKD key, and the settings name no [key_manager] to \
                     fetch it from"
                );
            }
        }
        if self.sae_id.is_empty() && !self.accept_pqc_only {
            bail!("accept_pqc_only = false requires a QKD key, and the settings name no sae_id");
        }
        Ok(ClientConfig {
            target: parse_install_id(&self.target)?,
            offer,
            pins,
            sae_id: self.sae_id.clone(),
            qkd_capable: !self.sae_id.is_empty(),
            requested_key_size: 32,
            accept_pqc_only: self.accept_pqc_only,
            highest_serial_seen,
        })
    }
}

/// The highest serial the file remembers. No file: 0.
pub(crate) fn read_serial(path: Option<&str>) -> Result<u64> {
    let Some(path) = path else {
        return Ok(0);
    };
    match std::fs::read_to_string(path) {
        Ok(text) => text
            .trim()
            .parse()
            .with_context(|| format!("{path} does not hold a serial number")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(0),
        Err(e) => Err(e).with_context(|| format!("reading {path}")),
    }
}

/// Remember `serial`: written beside the file, then moved over it.
pub(crate) fn write_serial(path: &str, serial: u64) -> Result<()> {
    let next = format!("{path}.next");
    std::fs::write(&next, format!("{serial}\n")).with_context(|| format!("writing {next}"))?;
    std::fs::rename(&next, path).with_context(|| format!("replacing {path}"))
}

/// The client's key for this offer: the current `gateway-client` key of
/// the signature algorithm of the first suite offered that the store has.
pub(crate) fn client_key<'a>(
    store: &'a KeyStore,
    offer: &[Suite],
    now: u64,
) -> Result<&'a StoredKey> {
    offer
        .iter()
        .find_map(|suite| store.signer(Role::GatewayClient, wire4::key_alg(suite.sig()), now))
        .ok_or_else(|| {
            anyhow!(
                "the key store {} has no gateway-client key that still signs for the suites \
                 offered: make one with --generate-keys --alg {} --role gateway-client",
                store.folder().display(),
                offer
                    .first()
                    .map_or("ml-dsa-87", |s| wire4::key_alg(s.sig()).name())
            )
        })
}

/// One key the gateway delivered, as the report shows it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Delivered {
    pub key_id: String,
    pub len: usize,
    /// The first 8 bytes of the key's SHA3-256: enough to compare two ends,
    /// and nothing of the key.
    pub sha3_start: [u8; 8],
}

/// What one run did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub gateway: String,
    pub client_key: String,
    pub suite: Suite,
    pub key_mode: KeyMode,
    pub policy_serial: u64,
    pub session_id: [u8; 32],
    pub keys: Vec<Delivered>,
}

impl Report {
    /// The report as the command prints it.
    pub fn render(&self) -> String {
        let hex = |bytes: &[u8]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
        let mut out = String::new();
        let _ = writeln!(out, "Gateway:       {}", self.gateway);
        let _ = writeln!(out, "Wire:          {}", wire4::WIRE_4_0);
        let _ = writeln!(
            out,
            "Suite:         {} ({} with {})",
            self.suite.name(),
            self.suite.kem().name(),
            self.suite.sig().name()
        );
        // The client fetched the key from its key manager and cannot know
        // how that key was made: the line says where the key came from and
        // does not call it a QKD key. On a bench the key manager may be a
        // stand-in that serves random numbers.
        let _ = writeln!(
            out,
            "Key mode:      {}",
            match self.key_mode {
                KeyMode::Hybrid =>
                    "Hybrid: a key from the key manager is mixed into the session's keys",
                KeyMode::PqcOnly => "PqcOnly: no key from a key manager in the session's keys",
            }
        );
        let _ = writeln!(out, "Client key:    {}", self.client_key);
        let _ = writeln!(out, "Policy serial: {}", self.policy_serial);
        let _ = writeln!(out, "Session:       {}", hex(&self.session_id[..8]));
        let _ = writeln!(out, "Keys delivered: {}", self.keys.len());
        for key in &self.keys {
            let _ = writeln!(
                out,
                "  {}  {} bytes  sha3-256 {}...",
                key.key_id,
                key.len,
                hex(&key.sha3_start)
            );
        }
        out
    }
}

async fn write_frame(stream: &mut TcpStream, payload: &[u8]) -> Result<()> {
    let mut frame = Vec::with_capacity(4 + payload.len());
    frame.extend_from_slice(&(payload.len() as u32).to_be_bytes());
    frame.extend_from_slice(payload);
    stream.write_all(&frame).await?;
    stream.flush().await?;
    Ok(())
}

async fn read_frame(stream: &mut TcpStream, max: usize, what: &str) -> Result<Vec<u8>> {
    let mut len = [0u8; 4];
    stream.read_exact(&mut len).await.with_context(|| {
        format!("the gateway closed the connection before {what}: it refused, and says why in its own log")
    })?;
    let len = u32::from_be_bytes(len) as usize;
    if len > max {
        bail!("{what} is {len} bytes, over the limit of {max}");
    }
    let mut buf = vec![0u8; len];
    stream.read_exact(&mut buf).await?;
    Ok(buf)
}

/// The QKD key the gateway named, from the client's key manager.
async fn fetch_qkd_key(
    manager: &KeyManagerSettings,
    master_sae_id: &str,
    key_id: &str,
    timeout_secs: u64,
) -> Result<zeroize::Zeroizing<Vec<u8>>> {
    let mut config = Config::default();
    config.qkd.vendor_api = manager.url.clone();
    config.qkd.vendor_cert = manager.cert.clone();
    config.qkd.vendor_api_key = manager.api_key.clone();
    config.qkd.tls_verify = manager.tls_verify;
    config.qkd.key_timeout = timeout_secs;
    config.qkd.default_master_sae_id = master_sae_id.to_owned();
    let mut keys = QkdClient::new(&config)?
        .get_keys_by_id(&[key_id.to_owned()])
        .await
        .with_context(|| format!("fetching QKD key {key_id} from the key manager"))?;
    if keys.len() != 1 || keys[0].key_id() != key_id {
        bail!("the key manager did not answer with the one key {key_id}");
    }
    Ok(keys.remove(0).into_material())
}

/// Connect, shake hands, ask for `count` keys. `now` is the clock in
/// seconds since 1970-01-01 00:00:00 UTC.
pub async fn fetch(settings: &ClientSettings, count: usize, now: u64) -> Result<Report> {
    if count == 0 || count > MAX_COUNT {
        bail!("a run asks for 1 to {MAX_COUNT} keys, not {count}");
    }
    let seen = read_serial(settings.serial_file.as_deref())?;
    let config = settings.client_config(seen)?;
    let store = KeyStore::open(Path::new(&settings.key_store))
        .with_context(|| format!("opening the key store {}", settings.key_store))?;
    let key = client_key(&store, &config.offer, now)?;
    let handshake = ClientHandshake::start_with_key(&config, key, now)?;

    let timeout = Duration::from_secs(settings.timeout_secs);
    let work = async {
        let mut stream = TcpStream::connect(&settings.gateway)
            .await
            .with_context(|| format!("connecting to {}", settings.gateway))?;
        let _ = stream.set_nodelay(true);
        write_frame(&mut stream, &handshake.hello_bytes()?).await?;
        let answer = read_frame(&mut stream, MAX_HELLO_BYTES, "its hello").await?;
        let accepted = handshake.finish(&answer)?;
        let (suite, key_mode, policy_serial) = (
            accepted.suite(),
            accepted.key_mode(),
            accepted.policy_serial(),
        );
        let qkd = match (key_mode, &settings.key_manager) {
            (KeyMode::Hybrid, Some(manager)) => Some(
                fetch_qkd_key(
                    manager,
                    accepted.master_sae_id(),
                    accepted.qkd_key_id(),
                    settings.timeout_secs,
                )
                .await?,
            ),
            (KeyMode::Hybrid, None) => bail!("a Hybrid session, and no key manager is named"),
            (KeyMode::PqcOnly, _) => None,
        };
        let mut session: Session4 = accepted.session(qkd.as_ref().map(|k| k.as_slice()))?;
        let session_id = *session.id();

        let mut keys = Vec::with_capacity(count);
        for _ in 0..count {
            let request = bincode::serialize(&KeyRequest {
                key_id: String::new(),
                size: 32,
                purpose: "fetch-keys".to_owned(),
            })?;
            write_frame(&mut stream, &session.seal(&request)?).await?;
            let frame = read_frame(&mut stream, MAX_RESPONSE_BYTES, "its response").await?;
            let response: KeyResponse = bincode::deserialize(&session.open(&frame)?)
                .context("the gateway's response is not a key response")?;
            let digest = provider::current().sha3_256(&[&response.key_data]);
            let mut sha3_start = [0u8; 8];
            sha3_start.copy_from_slice(&digest[..8]);
            keys.push(Delivered {
                key_id: response.key_id,
                len: response.key_data.len(),
                sha3_start,
            });
        }
        Ok(Report {
            gateway: settings.gateway.clone(),
            client_key: key.printed_fingerprint(),
            suite,
            key_mode,
            policy_serial,
            session_id,
            keys,
        })
    };
    let report = tokio::time::timeout(timeout, work)
        .await
        .map_err(|_| anyhow!("no answer in {} s", settings.timeout_secs))??;
    if let Some(path) = &settings.serial_file {
        if report.policy_serial > seen {
            write_serial(path, report.policy_serial)?;
        }
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(list: &[&str]) -> Vec<String> {
        list.iter().map(|s| s.to_string()).collect()
    }

    const PIN: &str = "ml-dsa-87:SHA3-256:AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA";

    fn settings(more: &str) -> String {
        format!(
            "gateway = \"127.0.0.1:8443\"\ntarget = \"{}\"\npins = [\"{PIN}\"]\n\
             key_store = \"/nowhere\"\n{more}",
            "7a".repeat(32)
        )
    }

    #[test]
    fn the_command_line_is_read_strictly() {
        assert_eq!(parse(&args(&[])).unwrap(), None);
        assert_eq!(parse(&args(&["--print-keys"])).unwrap(), None);
        assert_eq!(
            parse(&args(&["--fetch-keys", "c.toml"])).unwrap(),
            Some(FetchCommand {
                settings: "c.toml".to_owned(),
                count: 1
            })
        );
        assert_eq!(
            parse(&args(&["--fetch-keys", "c.toml", "--count", "5"]))
                .unwrap()
                .unwrap()
                .count,
            5
        );
        for (bad, word) in [
            (&["--fetch-keys"][..], "needs the settings file"),
            (&["--fetch-keys", "--count", "2"], "needs the settings file"),
            (&["--fetch-keys", "c", "--count"], "needs a value"),
            (&["--fetch-keys", "c", "--count", "x"], "takes a number"),
            (&["--fetch-keys", "c", "--count", "0"], "1 to 1000"),
            (&["--fetch-keys", "c", "--count", "1001"], "1 to 1000"),
            (
                &["--fetch-keys", "c", "--count", "1", "--count", "2"],
                "once",
            ),
            (&["--fetch-keys", "c", "--force"], "does not take"),
            (&["--fetch-keys", "c", "d"], "does not take"),
        ] {
            let said = parse(&args(bad)).unwrap_err().to_string();
            assert!(said.contains(word), "{bad:?}: {said}");
        }
    }

    #[test]
    fn the_settings_are_read_strictly() {
        let good = ClientSettings::parse(&settings("")).unwrap();
        assert_eq!(good.suites, ["std-5"]);
        assert!(good.accept_pqc_only);
        assert_eq!(good.timeout_secs, 20);
        let config = good.client_config(9).unwrap();
        assert_eq!(config.target, [0x7a; 32]);
        assert_eq!(config.offer, [Suite::Std5]);
        assert_eq!(config.highest_serial_seen, 9);
        assert!(!config.qkd_capable);
        assert_eq!(config.pins.len(), 1);

        let with_qkd = ClientSettings::parse(&settings(
            "sae_id = \"sae-1\"\naccept_pqc_only = false\n[key_manager]\nurl = \"https://127.0.0.1:1\"\n",
        ))
        .unwrap();
        let config = with_qkd.client_config(0).unwrap();
        assert!(config.qkd_capable && !config.accept_pqc_only);

        for (more, word) in [
            ("gatway = \"x\"\n", "unknown field"),
            ("suites = [\"std-9\"]\n", "unknown suite"),
            ("suites = []\n", "at least one suite"),
            ("suites = [\"std-5\", \"compact\"]\n", "one profile"),
            ("suites = [\"std-5\", \"std-5\"]\n", "listed twice"),
            ("sae_id = \"sae-1\"\n", "no [key_manager]"),
            (
                "sae_id = \"../x\"\n[key_manager]\nurl = \"https://127.0.0.1:1\"\n",
                "sae_id",
            ),
            ("accept_pqc_only = false\n", "no sae_id"),
            ("timeout_secs = 0\n", "1 to 600"),
            ("[key_manager]\nurl = \"u\"\nurls = 1\n", "unknown field"),
        ] {
            let said = match ClientSettings::parse(&settings(more)) {
                Ok(_) => panic!("{more:?} was taken"),
                Err(e) => format!("{e:#}"),
            };
            assert!(said.contains(word), "{more:?}: {said}");
        }
        // The target and the pins.
        let bad_target = settings("").replace(&"7a".repeat(32), &"7A".repeat(32));
        assert!(ClientSettings::parse(&bad_target).is_err());
        let short_target = settings("").replace(&"7a".repeat(32), "7a7a");
        assert!(ClientSettings::parse(&short_target).is_err());
        let no_pin = settings("").replace(&format!("\"{PIN}\""), "");
        assert!(format!("{:#}", ClientSettings::parse(&no_pin).unwrap_err()).contains("no key"));
        // A pin names an algorithm a gateway signs its hello with. Since
        // the hash profile SLH-DSA is one; a name that is none is refused.
        let hash_pin = settings("").replace("ml-dsa-87:", "slh-dsa-shake-256s:");
        assert!(ClientSettings::parse(&hash_pin).is_ok());
        let no_such_pin = settings("").replace("ml-dsa-87:", "ml-dsa-44:");
        assert!(ClientSettings::parse(&no_such_pin).is_err());
    }

    #[test]
    fn the_serial_file_remembers_the_highest_serial() {
        let dir = std::env::temp_dir().join(format!("pqtg-client4-{}", uuid::Uuid::new_v4()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("serial");
        let path = path.to_str().unwrap();
        assert_eq!(read_serial(None).unwrap(), 0);
        assert_eq!(read_serial(Some(path)).unwrap(), 0, "no file yet");
        write_serial(path, 41).unwrap();
        assert_eq!(read_serial(Some(path)).unwrap(), 41);
        std::fs::write(path, "not a number\n").unwrap();
        assert!(read_serial(Some(path)).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_report_shows_no_key() {
        let report = Report {
            gateway: "g:1".to_owned(),
            client_key: "ml-dsa-87:SHA3-256:x".to_owned(),
            suite: Suite::Std5,
            key_mode: KeyMode::Hybrid,
            policy_serial: 0,
            session_id: [0xab; 32],
            keys: vec![Delivered {
                key_id: "id-1".to_owned(),
                len: 32,
                sha3_start: [0xcd; 8],
            }],
        };
        let said = report.render();
        assert!(
            said.contains("std-5 (ML-KEM-1024 with ML-DSA-87)"),
            "{said}"
        );
        assert!(
            said.contains(
                "Key mode:      Hybrid: a key from the key manager is mixed into the session's \
                 keys\n"
            ),
            "{said}"
        );
        // The command does not know how its key manager made the key, and
        // says nothing of it, in either mode.
        assert!(!said.contains("QKD"), "{said}");
        let without = Report {
            key_mode: KeyMode::PqcOnly,
            ..report.clone()
        }
        .render();
        assert!(
            without.contains(
                "Key mode:      PqcOnly: no key from a key manager in the session's keys\n"
            ),
            "{without}"
        );
        assert!(!without.contains("QKD"), "{without}");
        assert!(
            said.contains("id-1  32 bytes  sha3-256 cdcdcdcdcdcdcdcd..."),
            "{said}"
        );
        assert!(said.contains("Session:       abababababababab\n"), "{said}");
    }
}
