//! PQTG: Post-Quantum Transport Gateway for QKD infrastructure.
//!
//! Post-quantum primitives come from `paraxiom-pqc` (pure Rust). The gateway
//! sits on the QKD hardware, exposes a quantum-safe API to clients, and
//! translates internally to the vendor's classical TLS API on localhost.

// Two compiler features that only Verus uses, on only while it checks the
// library (`verus_only` is a flag Verus sets while it runs): an invariant
// written on a loop (`src/replay.rs`), and the statement of what the standard
// queue's `front` answers (`src/assumed_spec.rs`). A normal build has neither
// line.
#![cfg_attr(verus_only, feature(proc_macro_hygiene))]
#![cfg_attr(verus_only, feature(allocator_api))]

// Verus reads its own names from here when it checks the library
// (`src/session_spec.rs`). `verus_only` is a flag Verus sets while it runs.
#[cfg(verus_only)]
#[allow(unused_imports)]
use vstd::prelude::*;

// What Verus is told without checking it, for the specifications of the
// session code, of the relay's record position and of the hello replay guard.
#[cfg(verus_only)]
pub(crate) mod assumed_spec;
pub mod audit;
pub mod auth;
pub mod client4;
pub mod config;
pub mod console;
pub mod crypto;
mod fault_record;
pub mod handshake4;
pub mod hud;
pub mod install_record;
pub mod kdf;
pub mod keycli;
pub mod keystore;
pub mod live;
pub mod physical_pad;
pub mod policy;
pub mod provider;
pub mod proxy;
pub mod qkd_client;
pub mod ratelimit;
pub mod recordcli;
pub mod relay;
mod relay_position;
pub mod reload;
pub mod replay;
pub mod session4;
pub mod signing;
pub mod statuslog;
pub mod suite;
pub mod suite_order;
#[cfg(test)]
mod test_log;
pub mod tunnel_switch;
pub mod wire4;

pub use auth::Authenticator as AuthManager;
pub use config::Config as ProxyConfig;
pub use crypto::{EphemeralKemKey, PqKeyExchange, PqSession};
pub use proxy::{ClientHello, ProxyServer, ServerHello};
pub use qkd_client::QkdClient;

pub type Result<T> = anyhow::Result<T>;
