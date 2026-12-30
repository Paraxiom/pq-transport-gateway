//! Runs ACVP vector sets for AES-256-GCM, SHA3-256 and HMAC-SHA3-256 through the interface the
//! gateway itself uses (`CryptoProvider`, `src/provider.rs`), not through the crates behind it.
//!
//! ```text
//! acvp-symmetric answer <prompt.json> <response.json>
//! acvp-symmetric check  <response.json> <expectedResults.json>
//! ```
//!
//! `answer` never reads expected results. A case the provider's interface cannot express (another
//! key, nonce or tag length, associated data, a message that is not whole bytes) is left out and
//! counted, with the reason. `check` compares every answered case and exits 1 on a difference, on
//! an answer NIST has no case for, or when nothing was compared.
//!
//! The input is untrusted data: lengths are checked before use, and a malformed file is an error.

use pq_qkd_proxy::provider::{CryptoProvider, ParaxiomPqc};
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::process::ExitCode;

type Res<T> = Result<T, String>;

/// Why a case has no answer: outside the provider's interface, or a broken file.
enum No {
    Unsupported(&'static str),
    Bad(String),
}

impl From<String> for No {
    fn from(e: String) -> Self {
        No::Bad(e)
    }
}

fn unhex(s: &str) -> Res<Vec<u8>> {
    if !s.len().is_multiple_of(2) || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("not hex".into());
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|e| e.to_string()))
        .collect()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02X}")).collect()
}

fn text<'a>(v: &'a Value, k: &str) -> Res<&'a str> {
    v[k].as_str().ok_or_else(|| format!("no string field {k}"))
}

fn num(v: &Value, k: &str) -> Res<usize> {
    v[k].as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| format!("no number field {k}"))
}

fn bytes(v: &Value, k: &str) -> Res<Vec<u8>> {
    unhex(text(v, k)?).map_err(|e| format!("{k}: {e}"))
}

/// The set itself: the second element of `[{"acvVersion"}, {...}]`, or the bare object.
fn body(v: &Value) -> &Value {
    match v.as_array() {
        Some(a) => a.last().unwrap_or(&Value::Null),
        None => v,
    }
}

fn list<'a>(v: &'a Value, k: &str) -> Res<&'a Vec<Value>> {
    v[k].as_array().ok_or_else(|| format!("no list {k}"))
}

fn gcm(p: &dyn CryptoProvider, g: &Value, t: &Value) -> Result<Value, No> {
    if num(g, "keyLen")? != 256 {
        return Err(No::Unsupported("key is not 256 bits"));
    }
    if num(g, "ivLen")? != 96 || g["ivGen"].as_str() == Some("internal") {
        return Err(No::Unsupported("nonce is not a given 96-bit nonce"));
    }
    if num(g, "tagLen")? != 128 {
        return Err(No::Unsupported("tag is not 128 bits"));
    }
    if num(g, "aadLen")? != 0 {
        return Err(No::Unsupported("associated data: PQTG uses none"));
    }
    if num(g, "payloadLen")? % 8 != 0 {
        return Err(No::Unsupported("message is not whole bytes"));
    }
    let key: [u8; 32] = bytes(t, "key")?
        .try_into()
        .map_err(|_| "key length".to_string())?;
    let iv: [u8; 12] = bytes(t, "iv")?
        .try_into()
        .map_err(|_| "iv length".to_string())?;
    let aead = p.aead_key(&key);
    match text(g, "direction")? {
        "encrypt" => {
            let sealed = aead
                .seal(&iv, &bytes(t, "pt")?)
                .map_err(|_| "seal refused".to_string())?;
            let cut = sealed
                .len()
                .checked_sub(16)
                .ok_or("sealed too short".to_string())?;
            Ok(json!({"ct": hex(&sealed[..cut]), "tag": hex(&sealed[cut..])}))
        }
        "decrypt" => {
            let mut sealed = bytes(t, "ct")?;
            let tag = bytes(t, "tag")?;
            if tag.len() != 16 {
                return Err(No::Bad("tag length".into()));
            }
            sealed.extend_from_slice(&tag);
            Ok(match aead.open(&iv, &sealed) {
                Ok(pt) => json!({"pt": hex(&pt)}),
                Err(_) => json!({"testPassed": false}),
            })
        }
        d => Err(No::Bad(format!("direction {d}"))),
    }
}

fn hmac(p: &dyn CryptoProvider, g: &Value, t: &Value) -> Result<Value, No> {
    // Revision 1.0 gives the lengths per group, 2.0 per case.
    let len = |k: &str| {
        if t.get(k).is_some() {
            num(t, k)
        } else {
            num(g, k)
        }
    };
    let (key_len, msg_len, mac_len) = (len("keyLen")?, len("msgLen")?, len("macLen")?);
    if key_len % 8 != 0 || msg_len % 8 != 0 || mac_len % 8 != 0 {
        return Err(No::Unsupported("a length is not whole bytes"));
    }
    if mac_len > 256 {
        return Err(No::Bad("macLen over 256".into()));
    }
    let (key, msg) = (bytes(t, "key")?, bytes(t, "msg")?);
    if key.len() * 8 != key_len || msg.len() * 8 != msg_len {
        return Err(No::Bad("field length differs from the stated one".into()));
    }
    // Cut in two: the gateway passes its messages in parts.
    let (a, b) = msg.split_at(msg.len() / 2);
    let mac = p.hmac_sha3_256(&key, &[a, b]);
    Ok(json!({"mac": hex(&mac[..mac_len / 8])}))
}

fn sha3(p: &dyn CryptoProvider, g: &Value, t: &Value) -> Result<Value, No> {
    match text(g, "testType")? {
        "AFT" => {
            let bits = num(t, "len")?;
            if bits % 8 != 0 {
                return Err(No::Unsupported("message is not whole bytes"));
            }
            let msg = bytes(t, "msg")?;
            // A zero-length message may be written as one byte of zeros.
            let msg = msg
                .get(..bits / 8)
                .ok_or("msg shorter than len".to_string())?;
            let (a, b) = msg.split_at(msg.len() / 2);
            Ok(json!({"md": hex(&p.sha3_256(&[a, b]))}))
        }
        "MCT" => {
            let mut md = bytes(t, "msg")?;
            if md.len() != 32 {
                return Err(No::Unsupported("Monte Carlo seed is not 256 bits"));
            }
            let mut out = Vec::new();
            for _ in 0..100 {
                for _ in 0..1000 {
                    md = p.sha3_256(&[&md]).to_vec();
                }
                out.push(json!({"md": hex(&md)}));
            }
            Ok(json!({"resultsArray": out}))
        }
        "LDT" => {
            let m = &t["largeMsg"];
            if text(m, "expansionTechnique")? != "repeating" {
                return Err(No::Unsupported("unknown expansion"));
            }
            let content = bytes(m, "content")?;
            let full = num(m, "fullLength")?;
            if content.is_empty() || content.len() * 8 != num(m, "contentLength")? || full % 8 != 0
            {
                return Err(No::Unsupported("large message is not whole bytes"));
            }
            let full = full / 8;
            // Gigabytes, never held in memory: one block, passed again and again.
            let block = content.repeat((1 << 20) / content.len() + 1);
            let mut parts: Vec<&[u8]> = vec![&block; full / block.len()];
            parts.push(&block[..full % block.len()]);
            Ok(json!({"md": hex(&p.sha3_256(&parts))}))
        }
        _ => Err(No::Unsupported("unknown test type")),
    }
}

fn answer(prompt: &Value) -> Res<Value> {
    let set = body(prompt);
    let p: &dyn CryptoProvider = &ParaxiomPqc;
    let algorithm = text(set, "algorithm")?;
    let run: fn(&dyn CryptoProvider, &Value, &Value) -> Result<Value, No> = match algorithm {
        "ACVP-AES-GCM" => gcm,
        "HMAC-SHA3-256" => hmac,
        "SHA3-256" => sha3,
        a => return Err(format!("{a}: not one of the three")),
    };
    let (mut groups, mut answered) = (Vec::new(), 0usize);
    let mut left: BTreeMap<&str, usize> = BTreeMap::new();
    for g in list(set, "testGroups")? {
        let mut tests = Vec::new();
        for t in list(g, "tests")? {
            let id = num(t, "tcId")?;
            match run(p, g, t) {
                Ok(Value::Object(fields)) => {
                    let mut case = Map::new();
                    case.insert("tcId".into(), json!(id));
                    case.extend(fields);
                    tests.push(Value::Object(case));
                    answered += 1;
                }
                Ok(_) => return Err("internal: an answer is an object".into()),
                Err(No::Unsupported(why)) => *left.entry(why).or_default() += 1,
                Err(No::Bad(e)) => return Err(format!("case {id}: {e}")),
            }
        }
        if !tests.is_empty() {
            groups.push(json!({"tgId": num(g, "tgId")?, "tests": tests}));
        }
    }
    println!("{algorithm}: answered {answered}");
    for (why, n) in left {
        println!("  left out {n}: {why}");
    }
    Ok(json!([{"acvVersion": "1.0"}, {
        "vsId": set["vsId"], "algorithm": algorithm, "revision": set["revision"],
        "isSample": set["isSample"], "testGroups": groups
    }]))
}

fn cases(v: &Value) -> Res<BTreeMap<(usize, usize), &Value>> {
    let mut out = BTreeMap::new();
    for g in list(body(v), "testGroups")? {
        for t in list(g, "tests")? {
            let id = (num(g, "tgId")?, num(t, "tcId")?);
            if out.insert(id, t).is_some() {
                return Err(format!("case {id:?} twice"));
            }
        }
    }
    Ok(out)
}

/// Hex is compared without regard to case; everything else exactly, field for field.
fn same(a: &Value, b: &Value) -> bool {
    a.to_string().eq_ignore_ascii_case(&b.to_string())
}

fn check(ours: &Value, nist: &Value) -> Res<bool> {
    let (ours, nist) = (cases(ours)?, cases(nist)?);
    let mut wrong = 0;
    for (id, a) in &ours {
        if !nist.get(id).is_some_and(|e| same(a, e)) {
            wrong += 1;
            if wrong <= 3 {
                println!("  DIFFERENT: group {} case {}", id.0, id.1);
            }
        }
    }
    let refused = ours
        .values()
        .filter(|a| a["testPassed"] == json!(false))
        .count();
    println!(
        "  compared {}, equal {}, different {wrong}, refusals {refused}, not compared {}",
        ours.len(),
        ours.len() - wrong,
        nist.keys().filter(|id| !ours.contains_key(id)).count()
    );
    Ok(wrong == 0 && !ours.is_empty())
}

fn read(path: &str) -> Res<Value> {
    let s = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    serde_json::from_str(&s).map_err(|e| format!("{path}: {e}"))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let done = match args[..] {
        ["answer", prompt, response] => read(prompt).and_then(|v| answer(&v)).and_then(|r| {
            std::fs::write(response, r.to_string()).map_err(|e| format!("{response}: {e}"))?;
            Ok(true)
        }),
        ["check", response, expected] => {
            read(response).and_then(|r| read(expected).and_then(|e| check(&r, &e)))
        }
        _ => Err(
            "usage: acvp-symmetric answer <prompt> <response> | check <response> <expected>".into(),
        ),
    };
    match done {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(2)
        }
    }
}
