//! The head-up display: what a gateway is doing, in a terminal.
//!
//! `pq-qkd-proxy --hud [--once] [--plain] [--width N]`
//!
//! The same reading as the console's page (`src/console.rs`), drawn with
//! characters. It opens no port and runs no browser: it reads the gateway's
//! configuration for the path of the audit log, reads that log, and writes
//! to the terminal it was started in. Whoever may see it is whoever may
//! open a shell on the machine and read the log. It holds no key and sends
//! the gateway nothing.
//!
//! One thing a terminal adds to guard against: the log holds text that a
//! stranger chose (the reason of a refusal quotes what was sent), and a
//! terminal obeys escape sequences. Every character from the log that is
//! not printable is replaced before it is written (`clean`), so a line of
//! the log cannot move the cursor, change the title or rewrite the screen.
//!
//! Like the page, it shows the log as written and does not check its chain
//! or its signatures: `--verify-audit-log` does.

use crate::console;
use anyhow::{anyhow, Result};
use serde_json::Value;
use std::io::{IsTerminal, Write};
use std::time::Duration;

pub const USAGE: &str = "\
usage:
  pq-qkd-proxy --hud [--once] [--plain] [--width N]
      what the gateway is doing, drawn in this terminal from its audit log;
      it opens no port. Ctrl-C ends it.
      --once: draw one time and return (for a file or a pipe)
      --plain: no colour and no movement
      --width N: columns to draw on, 80 to 240; the terminal's unless given";

/// `--hud`, as the command line asked for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HudCommand {
    pub once: bool,
    pub plain: bool,
    pub width: Option<usize>,
}

fn refused(what: &str) -> anyhow::Error {
    anyhow!("--hud {what}\n{USAGE}")
}

/// Reads the command line after the program's name. `Ok(None)`: this is
/// not the display's command.
pub fn parse(args: &[String]) -> Result<Option<HudCommand>> {
    if args.first().map(String::as_str) != Some("--hud") {
        return Ok(None);
    }
    let mut command = HudCommand {
        once: false,
        plain: false,
        width: None,
    };
    let mut rest = args[1..].iter();
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "--once" => command.once = true,
            "--plain" => command.plain = true,
            "--width" => {
                let value = rest
                    .next()
                    .ok_or_else(|| refused("--width needs a value"))?;
                let n: usize = value
                    .parse()
                    .ok()
                    .filter(|n| (80..=240).contains(n))
                    .ok_or_else(|| refused(&format!("--width takes 80 to 240, not {value:?}")))?;
                command.width = Some(n);
            }
            other => return Err(refused(&format!("does not take {other:?}"))),
        }
    }
    Ok(Some(command))
}

/// Text from the log, made safe for a terminal: every control character
/// (the escape character among them), every character of the C1 range and
/// the characters that reorder or hide text become `?`.
pub fn clean(text: &str) -> String {
    text.chars()
        .map(|c| {
            let hidden = matches!(c, '\u{200B}'..='\u{200F}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}' | '\u{FEFF}');
            if c.is_control() || hidden {
                '?'
            } else {
                c
            }
        })
        .collect()
}

/// How one frame is drawn.
#[derive(Clone, Copy, Debug)]
pub struct View {
    pub width: usize,
    pub colour: bool,
    /// Counts the frames drawn: what moves, moves by it.
    pub frame: usize,
    /// The clock, in seconds since 1970, for "7 s ago".
    pub now: i64,
}

const CYAN: u8 = 80;
const VIOLET: u8 = 141;
const AMBER: u8 = 214;
const ROSE: u8 = 204;
const SOFT: u8 = 245;
const FAINT: u8 = 240;
const INK: u8 = 255;

impl View {
    fn paint(&self, text: &str, colour: u8) -> String {
        if !self.colour {
            return text.to_string();
        }
        format!("\x1b[38;5;{colour}m{text}\x1b[0m")
    }
    fn bold(&self, text: &str, colour: u8) -> String {
        if !self.colour {
            return text.to_string();
        }
        format!("\x1b[1m{}", self.paint(text, colour))
    }
}

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::as_str).unwrap_or("")
}

fn n(v: &Value, key: &str) -> u64 {
    v.get(key).and_then(Value::as_u64).unwrap_or(0)
}

/// The first `width` characters of `text`, with `…` when it was longer.
fn fit(text: &str, width: usize) -> String {
    if text.chars().count() <= width {
        return text.to_string();
    }
    let mut out: String = text.chars().take(width.saturating_sub(1)).collect();
    out.push('…');
    out
}

fn pad(text: &str, width: usize) -> String {
    let fitted = fit(text, width);
    let len = fitted.chars().count();
    format!("{fitted}{}", " ".repeat(width - len))
}

fn seconds_of(time: &str) -> Option<i64> {
    chrono::DateTime::parse_from_rfc3339(time)
        .ok()
        .map(|t| t.timestamp())
}

fn ago(time: &str, now: i64) -> String {
    match seconds_of(time).map(|t| (now - t).max(0)) {
        None => String::new(),
        Some(d) if d < 60 => format!("{d} s ago"),
        Some(d) if d < 3600 => format!("{} min ago", d / 60),
        Some(d) if d < 86400 => format!("{} h ago", d / 3600),
        Some(d) => format!("{} d ago", d / 86400),
    }
}

/// The time of day of a log line, as written in it (UTC).
fn clock(time: &str) -> String {
    clean(time.get(11..19).unwrap_or(""))
}

fn key_mode(mode: &str) -> &'static str {
    match mode {
        "Hybrid" => "with a key from the key manager",
        "PqcOnly" => "post-quantum only",
        _ => "",
    }
}

/// A lane of the display: a line with what is on its way. Something moves
/// on it while the log's last line is recent, and nothing when it is plain.
fn lane(
    view: &View,
    width: usize,
    live: bool,
    towards_gateway: bool,
    glyph: char,
    colour: u8,
) -> String {
    let mut cells: Vec<char> = vec!['─'; width];
    if view.colour && live && width > 4 {
        let at = view.frame % width;
        cells[if towards_gateway { at } else { width - 1 - at }] = glyph;
    }
    cells
        .iter()
        .map(|c| {
            if *c == '─' {
                view.paint("─", FAINT)
            } else {
                view.bold(&c.to_string(), colour)
            }
        })
        .collect()
}

/// One frame, as lines. A pure function of the state and the view.
pub fn render(state: &Value, view: &View) -> Vec<String> {
    let w = view.width.clamp(80, 240);
    let (g, t, log) = (&state["gateway"], &state["totals"], &state["log"]);
    let mut out: Vec<String> = Vec::new();
    let last = s(log, "last_time");
    let age = seconds_of(last).map(|x| view.now - x);
    let live = age.is_some_and(|a| a < 120);
    let started = state["started"] == true;

    // Header.
    let status = if log.get("error").is_some() {
        view.paint("● no log", ROSE)
    } else if !started {
        view.paint("● not started", ROSE)
    } else {
        view.paint(
            &format!("● last line {}", ago(last, view.now)),
            if live { CYAN } else { AMBER },
        )
    };
    let install: String = clean(s(g, "install_id")).chars().take(16).collect();
    let versions: Vec<String> = g["versions"]
        .as_array()
        .map(|a| a.iter().filter_map(Value::as_str).map(clean).collect())
        .unwrap_or_default();
    let logo = [
        " ┌─┐ ┌─┐ ┌┬┐ ┌─┐ ",
        " ├─┘ │ │  │  │ ┬ ",
        " ┴   └─┼  ┴  └─┘ ",
    ];
    let title = "POST-QUANTUM TRANSPORT GATEWAY";
    out.push(format!(
        "{}  {}",
        view.paint(logo[0], CYAN),
        view.paint(title, SOFT)
    ));
    out.push(format!("{}  {status}", view.paint(logo[1], CYAN)));
    let who = if install.is_empty() {
        String::new()
    } else {
        format!(
            "install {install}…  listens on {}  wire {}",
            clean(s(g, "listen")),
            versions.join(", ")
        )
    };
    out.push(format!(
        "{}  {}",
        view.paint(logo[2], CYAN),
        view.paint(&fit(&who, w - 20), SOFT)
    ));

    // Notes, as on the page.
    if let Some(e) = log.get("error").and_then(Value::as_str) {
        out.push(view.paint(
            &fit(
                &format!(
                    " ! the audit log cannot be read ({}): {}",
                    clean(e),
                    clean(s(log, "path"))
                ),
                w,
            ),
            AMBER,
        ));
    } else if log["audit_enabled"] == false {
        out.push(view.paint(
            " ! audit_enabled is false in the gateway's configuration: it writes no log",
            AMBER,
        ));
    } else if !started {
        out.push(view.paint(" ! the log holds no start of the gateway yet", AMBER));
    }

    // The display itself: the readings on the path they describe.
    let corner = ('┌', '┐');
    let inner = w - 2;
    out.push(format!(
        "{}{}{}",
        view.paint(&corner.0.to_string(), CYAN),
        " ".repeat(inner),
        view.paint(&corner.1.to_string(), CYAN)
    ));
    // Two boxes of 9, one of 11, and the spaces between: 39 columns, and
    // the two links share the rest. Under 31 columns a link cannot carry
    // its readings, and the display is drawn stacked.
    let quiet = age.is_some_and(|a| a > 300);
    let link = (w - 39) / 2;
    let wide = link >= 31;
    let registered = state["clients"]
        .as_array()
        .map_or(0, |c| c.iter().filter(|x| x["registered"] == true).count());
    let num = |v: u64| format!("{v:02}");
    let left_up = format!(
        "{} {}",
        view.bold(&num(n(t, "sessions")), INK),
        view.paint("SESSIONS AGREED ▶", SOFT)
    );
    let left_up_len = 2 + 1 + 17;
    let right_up_text = "◀ KEYS FROM THE KEY MANAGER";
    let right_up = format!(
        "{} {}",
        view.paint(right_up_text, SOFT),
        view.bold(&num(n(t, "key_manager_keys_mixed")), INK)
    );
    let right_up_len = right_up_text.chars().count() + 3;
    let left_down_text = "◀ KEYS DELIVERED";
    let left_down = format!(
        "{} {}",
        view.paint(left_down_text, SOFT),
        view.bold(&num(n(t, "keys_delivered")), INK)
    );
    let left_down_len = left_down_text.chars().count() + 3;
    let right_down = format!(
        "{} {}",
        view.bold(&num(n(t, "sessions_pqc_only")), INK),
        view.paint("POST-QUANTUM ONLY", SOFT)
    );
    let right_down_len = 2 + 1 + 17;
    let gap = |used: usize| " ".repeat(link.saturating_sub(used));
    if wide {
        out.push(format!(
            "  {}  {left_up}{}  {}  {}{right_up}  {}",
            view.paint("╭───────╮", INK),
            gap(left_up_len),
            view.paint("╔═════════╗", INK),
            gap(right_up_len),
            view.paint("╭───────╮", INK)
        ));
        out.push(format!(
            "  {}  {}  {}  {}  {}",
            view.paint("│ ◌ ◌ ◌ │", INK),
            lane(view, link, live, true, '▸', CYAN),
            view.bold("║ GATEWAY ║", INK),
            lane(
                view,
                link,
                live && n(t, "sessions_hybrid") > 0,
                false,
                '◆',
                VIOLET
            ),
            view.paint("│  ◈ ◈  │", INK)
        ));
        out.push(format!(
            "  {}  {}{left_down}  {}  {right_down}{}  {}",
            view.paint("╰───────╯", INK),
            gap(left_down_len),
            view.paint("╚═════════╝", INK),
            gap(right_down_len),
            view.paint("╰───────╯", INK)
        ));
        out.push(format!(
            "  {}  {}  {}  {}  {}",
            view.paint(&pad("CLIENTS", 9), SOFT),
            view.paint(&pad(&format!("{registered} registered"), link), FAINT),
            view.paint(&pad(&format!("wire {}", versions.join(", ")), 11), FAINT),
            view.paint(&pad(if quiet { "quiet line" } else { "" }, link - 2), FAINT),
            view.paint("KEY MANAGER", SOFT)
        ));
    } else {
        let _ = (
            left_up_len,
            right_up_len,
            left_down_len,
            right_down_len,
            &gap,
        );
        out.push(format!("  {left_up}    {left_down}"));
        out.push(format!("  {right_down}    {right_up}"));
        let lane_width = (w - 2 - 8 - 11 - 13 - 6) / 2;
        out.push(format!(
            "  {} {} {} {} {}",
            view.paint("clients", SOFT),
            lane(view, lane_width, live, true, '▸', CYAN),
            view.bold("║ GATEWAY ║", INK),
            lane(
                view,
                lane_width,
                live && n(t, "sessions_hybrid") > 0,
                false,
                '◆',
                VIOLET
            ),
            view.paint("key manager", SOFT)
        ));
        out.push(view.paint(
            &format!(
                "  {registered} client(s) registered{}",
                if quiet { " · quiet line" } else { "" }
            ),
            FAINT,
        ));
    }
    let refused_n = n(t, "refused");
    let alarms_n = n(t, "alarms");
    let mut foot = format!(
        "  {}   {}   ",
        view.paint(
            &format!("● REFUSED {refused_n}"),
            if refused_n > 0 { AMBER } else { FAINT }
        ),
        view.paint(
            &format!("● ALARMS {alarms_n}"),
            if alarms_n > 0 { ROSE } else { FAINT }
        )
    );
    let suites: Vec<(String, u64)> = t["suites"]
        .as_object()
        .map(|m| {
            m.iter()
                .map(|(k, v)| (clean(k), v.as_u64().unwrap_or(0)))
                .collect()
        })
        .unwrap_or_default();
    let total: u64 = suites.iter().map(|x| x.1).sum();
    if total == 0 {
        foot.push_str(&view.paint("no session yet", FAINT));
    } else {
        foot.push_str(&view.paint("suites ", SOFT));
        let bar = if wide { 24usize } else { 12 };
        let mut used = 0usize;
        for (i, (_, count)) in suites.iter().enumerate() {
            let cells = if i + 1 == suites.len() {
                bar.saturating_sub(used)
            } else {
                ((bar as u64 * count).checked_div(total).unwrap_or(0) as usize).max(1)
            };
            used += cells;
            foot.push_str(&view.paint(&"▮".repeat(cells), [CYAN, VIOLET, AMBER][i % 3]));
        }
        for (name, count) in &suites {
            foot.push_str(&format!(
                "  {} {}",
                view.bold(&count.to_string(), INK),
                view.paint(name, SOFT)
            ));
        }
    }
    out.push(foot);
    let corner = ('└', '┘');
    out.push(format!(
        "{}{}{}",
        view.paint(&corner.0.to_string(), CYAN),
        " ".repeat(inner),
        view.paint(&corner.1.to_string(), CYAN)
    ));

    // Clients.
    out.push(view.paint(" // CLIENTS", SOFT));
    let clients = state["clients"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    if clients.is_empty() {
        out.push(view.paint("    no client of wire 4.0 is registered", FAINT));
    }
    for c in clients {
        let lastv = &c["last"];
        let middle = if c["registered"] == true {
            format!(
                "{} {} {}",
                pad(&clean(s(c, "profile")), 9),
                pad(&clean(s(lastv, "suite")), 8),
                pad(key_mode(s(lastv, "key_mode")), 32)
            )
        } else {
            pad("(not in the clients' file)", 51)
        };
        let line = format!(
            "    {} {middle} {:>3} sessions {:>4} keys  {}",
            pad(&clean(s(c, "name")), 18),
            n(c, "sessions"),
            n(c, "keys_delivered"),
            if s(lastv, "time").is_empty() {
                "none yet".to_string()
            } else {
                ago(s(lastv, "time"), view.now)
            }
        );
        out.push(view.paint(&fit(&line, w), INK));
    }

    // Activity, refusals, alarms.
    let mut listed = |title: &str,
                      key: &str,
                      max: usize,
                      colour: u8,
                      empty: &str,
                      line: &dyn Fn(&Value) -> String| {
        out.push(view.paint(&format!(" // {title}"), SOFT));
        let rows = state[key].as_array().map(Vec::as_slice).unwrap_or_default();
        if rows.is_empty() {
            out.push(view.paint(&format!("    {empty}"), FAINT));
        }
        for r in rows.iter().take(max) {
            let text = fit(
                &format!("    {}  {}", clock(s(r, "time")), clean(&line(r))),
                w,
            );
            out.push(view.paint(&text, colour));
        }
    };
    listed("ACTIVITY", "feed", 8, INK, "nothing yet", &|r| {
        s(r, "text").to_string()
    });
    listed(
        "TRAFFIC (the gateway's record, not a capture; no key is ever shown)",
        "traffic",
        6,
        SOFT,
        "nothing on either link",
        &|r| {
            let bytes = r["bytes"]
                .as_u64()
                .map(|b| format!(" {b} bytes"))
                .unwrap_or_default();
            format!(
                "{} ▸ {}  {} [{}]{bytes}  {}",
                s(r, "from"),
                s(r, "to"),
                s(r, "name"),
                s(r, "seen"),
                s(r, "detail")
            )
        },
    );
    listed(
        "REFUSED",
        "refusals",
        4,
        ROSE,
        "no refusal since the last start",
        &|r| format!("{}: {}", s(r, "peer"), s(r, "reason")),
    );
    listed(
        "ALARMS",
        "alarms",
        4,
        ROSE,
        "no alarm since the last start. Noted without comment.",
        &|r| format!("{} {}", s(r, "kind"), r["details"]),
    );

    // Inventory.
    out.push(view.paint(" // CRYPTOGRAPHIC INVENTORY", SOFT));
    for a in state["inventory"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default()
    {
        let category = match a["category"].as_u64() {
            Some(c) => format!(
                "{}{} {c}",
                "▮".repeat(c as usize),
                "▯".repeat(5usize.saturating_sub(c as usize))
            ),
            None => "symmetric".to_string(),
        };
        let places: Vec<String> = a["where"]
            .as_array()
            .map(|p| p.iter().filter_map(Value::as_str).map(clean).collect())
            .unwrap_or_default();
        let line = format!(
            "    {} {} {} {} {:>3} sessions  {}",
            pad(s(a, "name"), 19),
            pad(s(a, "kind"), 25),
            pad(&category, 9),
            pad(s(a, "standard"), 21),
            n(a, "sessions"),
            places.join("; ")
        );
        let colour = if s(a, "standard") == "no final standard" {
            AMBER
        } else {
            INK
        };
        out.push(view.paint(&fit(&line, w), colour));
    }

    out.push(view.paint(
        &fit(
            &format!(
                " read from {} · {} line(s) since the last start · shown as written: --verify-audit-log checks it · no key is shown here, and none was seen",
                clean(s(log, "path")),
                n(log, "lines")
            ),
            w,
        ),
        FAINT,
    ));
    out
}

/// The terminal's width: `COLUMNS` when it is set, else what `stty` says of
/// the terminal, else 100.
fn terminal_width() -> usize {
    let from_env = std::env::var("COLUMNS")
        .ok()
        .and_then(|c| c.parse::<usize>().ok());
    let from_stty = || {
        let tty = std::fs::File::open("/dev/tty").ok()?;
        let out = std::process::Command::new("stty")
            .arg("size")
            .stdin(tty)
            .stderr(std::process::Stdio::null())
            .output()
            .ok()?;
        String::from_utf8_lossy(&out.stdout)
            .split_whitespace()
            .nth(1)?
            .parse::<usize>()
            .ok()
    };
    from_env.or_else(from_stty).unwrap_or(100).clamp(80, 240)
}

fn now() -> i64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0)
}

/// Draws until Ctrl-C, or once.
pub async fn run(command: &HudCommand, config: &crate::config::Config) -> Result<()> {
    let path = config.security.audit_log.clone();
    let audit_enabled = config.security.audit_enabled;
    let is_terminal = std::io::stdout().is_terminal();
    let colour = !command.plain && is_terminal && std::env::var_os("NO_COLOR").is_none();
    let once = command.once || !is_terminal;
    let mut view = View {
        width: command.width.unwrap_or_else(terminal_width),
        colour,
        frame: 0,
        now: now(),
    };
    let read = |path: String| async move {
        tokio::task::spawn_blocking(move || console::state_of(&path, audit_enabled))
            .await
            .unwrap_or(Value::Null)
    };
    let mut state = read(path.clone()).await;
    if once {
        println!("{}", render(&state, &view).join("\n"));
        return Ok(());
    }
    // Hide the cursor while drawing, and give it back on the way out.
    print!("\x1b[?25l\x1b[2J");
    let drawing = async {
        loop {
            view.now = now();
            if command.width.is_none() && view.frame.is_multiple_of(20) {
                view.width = terminal_width();
            }
            let mut frame = String::from("\x1b[H");
            for line in render(&state, &view) {
                frame.push_str(&line);
                frame.push_str("\x1b[K\r\n");
            }
            frame.push_str("\x1b[J");
            let mut out = std::io::stdout().lock();
            if out
                .write_all(frame.as_bytes())
                .and_then(|()| out.flush())
                .is_err()
            {
                return;
            }
            drop(out);
            tokio::time::sleep(Duration::from_millis(200)).await;
            view.frame += 1;
            if view.frame.is_multiple_of(10) {
                state = read(path.clone()).await;
            }
        }
    };
    tokio::select! {
        () = drawing => {}
        _ = tokio::signal::ctrl_c() => {}
    }
    print!("\x1b[?25h\x1b[0m\r\n");
    let _ = std::io::stdout().flush();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn args(list: &[&str]) -> Vec<String> {
        list.iter().map(|s| s.to_string()).collect()
    }

    fn view(width: usize, colour: bool) -> View {
        View {
            width,
            colour,
            frame: 3,
            now: 1_795_032_100,
        }
    }

    fn state(hostile: &str) -> Value {
        json!({
            "started": true,
            "gateway": {"version": "3.0.0", "listen": "10.0.0.1:8443", "install_id": "abcdef0123456789ffff",
                        "versions": ["4.0"], "started": "2026-11-18T20:00:00Z"},
            "totals": {"sessions": 6, "sessions_hybrid": 4, "sessions_pqc_only": 2, "keys_delivered": 11,
                       "key_manager_keys_mixed": 4, "refused": 1, "alarms": 0,
                       "suites": {"compact": 2, "std-5": 4}},
            "clients": [
                {"name": "station-a", "registered": true, "profile": "standard", "sessions": 4, "keys_delivered": 7,
                 "last": {"time": "2026-11-18T20:01:31Z", "suite": "std-5", "key_mode": "Hybrid"}},
                {"name": hostile, "registered": false, "profile": hostile, "sessions": 0, "keys_delivered": 0, "last": null},
            ],
            "feed": [{"time": "2026-11-18T20:01:31Z", "kind": "key", "text": "station-a was delivered a key"}],
            "refusals": [{"time": "2026-11-18T20:01:00Z", "peer": hostile, "reason": hostile}],
            "alarms": [],
            "inventory": [
                {"name": "ML-KEM-1024", "kind": "key establishment", "category": 5, "standard": "FIPS 203",
                 "where": ["suite std-5"], "sessions": 4},
                {"name": "Falcon-512", "kind": "signature", "category": 1, "standard": "no final standard",
                 "where": [hostile], "sessions": 2},
                {"name": "AES-256-GCM", "kind": "authenticated encryption", "category": null,
                 "standard": "FIPS 197, SP 800-38D", "where": ["every message"], "sessions": 6},
            ],
            "log": {"path": "/var/log/audit.log", "lines": 40, "last_time": "2026-11-18T20:01:31Z", "audit_enabled": true},
        })
    }

    #[test]
    fn the_command_line_is_read_whole() {
        assert_eq!(parse(&args(&["--console"])).unwrap(), None);
        let plain = parse(&args(&["--hud"])).unwrap().unwrap();
        assert_eq!(
            plain,
            HudCommand {
                once: false,
                plain: false,
                width: None
            }
        );
        let all = parse(&args(&["--hud", "--once", "--width", "120"]))
            .unwrap()
            .unwrap();
        assert_eq!(
            all,
            HudCommand {
                once: true,
                plain: false,
                width: Some(120)
            }
        );
        for (bad, why) in [
            (&["--hud", "--width"][..], "needs a value"),
            (&["--hud", "--width", "79"], "80 to 240"),
            (&["--hud", "--width", "241"], "80 to 240"),
            (&["--hud", "--width", "wide"], "80 to 240"),
            (&["--hud", "--listen", "x"], "does not take"),
            (&["--hud", "--ludicrous"], "does not take"),
        ] {
            let e = parse(&args(bad)).unwrap_err().to_string();
            assert!(e.contains(why), "{why:?} not in {e:?}");
        }
    }

    #[test]
    fn text_from_the_log_cannot_drive_the_terminal() {
        // Escape sequences that clear the screen, set the title, and move
        // the cursor; a C1 control; a newline; a right-to-left override.
        let hostile = "x\x1b[2J\x1b]0;owned\x07\x1b[10A\u{9b}31m\r\ny\u{202e}z";
        assert_eq!(clean(hostile), "x?[2J?]0;owned??[10A?31m??y?z");
        for colour in [false, true] {
            let lines = render(&state(hostile), &view(120, colour));
            let joined = lines.join("\n");
            // Without colour no escape character is written at all; with
            // colour, every one starts a colour or a reset of this module.
            if !colour {
                assert!(!joined.contains('\x1b'), "an escape character got through");
            }
            for (i, _) in joined.match_indices('\x1b') {
                let rest = &joined[i + 1..];
                assert!(
                    rest.starts_with("[38;5;")
                        || rest.starts_with("[0m")
                        || rest.starts_with("[1m"),
                    "an escape sequence that is not ours: {:?}",
                    &rest[..rest.len().min(12)]
                );
            }
            assert!(
                !joined.contains('\u{9b}')
                    && !joined.contains('\r')
                    && !joined.contains('\u{202e}')
            );
            assert!(!joined.contains('\x07'));
            // A line of the log stays one line of the display.
            assert!(lines.iter().all(|l| !l.contains('\n')));
            assert!(joined.contains("x?[2J"));
        }
    }

    #[test]
    fn a_frame_says_what_the_state_says() {
        let lines = render(&state("plain"), &view(120, false));
        let all = lines.join("\n");
        for wanted in [
            "06 SESSIONS AGREED",
            "KEYS FROM THE KEY MANAGER 04",
            "KEYS DELIVERED 11",
            "02 POST-QUANTUM ONLY",
            "● REFUSED 1",
            "● ALARMS 0",
            "last line 9 s ago",
            "install abcdef0123456789…",
            "listens on 10.0.0.1:8443",
            "1 registered",
            "station-a",
            "with a key from the key manager",
            "(not in the clients' file)",
            "ML-KEM-1024",
            "▮▮▮▮▮ 5",
            "▮▯▯▯▯ 1",
            "no final standard",
            "symmetric",
            "no alarm since the last start",
            "20:01:31  station-a was delivered a key",
        ] {
            assert!(
                all.contains(wanted),
                "{wanted:?} is not on the display:\n{all}"
            );
        }
        // The suites share 24 cells between them.
        assert_eq!(all.matches('▮').count() - 5 - 1, 24);
        // No line is wider than asked, at any width.
        for width in [80, 100, 120, 200] {
            for line in render(&state("plain"), &view(width, false)) {
                assert!(
                    line.chars().count() <= width,
                    "{} > {width}: {line}",
                    line.chars().count()
                );
            }
        }
    }

    #[test]
    fn nothing_moves_when_it_is_plain_and_the_same_view_gives_the_same_frame() {
        let s = state("plain");
        let a = render(&s, &view(100, false));
        let mut later = view(100, false);
        later.frame = 99;
        assert_eq!(a, render(&s, &later));
        // With colour, a pulse moves along the lane while the log is fresh.
        let moving = render(&s, &view(100, true));
        let mut next = view(100, true);
        next.frame = 4;
        assert_ne!(moving, render(&s, &next));
        assert_eq!(moving, render(&s, &view(100, true)));
        // An old log: the lane is still, and the line says so.
        let mut old = view(100, true);
        old.now += 3600;
        let quiet = render(&s, &old).join("\n");
        assert!(!quiet.contains('▸') && quiet.contains("quiet line") && quiet.contains("1 h ago"));
    }

    #[test]
    fn an_empty_state_is_drawn_and_says_why() {
        let empty = console::summarize(std::iter::empty());
        let all = render(&empty, &view(100, false)).join("\n");
        assert!(all.contains("● not started") && all.contains("no start of the gateway yet"));
        let missing = console::state_of("/nonexistent/audit.log", true);
        let all = render(&missing, &view(100, false)).join("\n");
        assert!(all.contains("● no log") && all.contains("cannot be read"));
        // A state that is not an object at all is drawn too.
        assert!(!render(&Value::Null, &view(80, false)).is_empty());
    }
}
