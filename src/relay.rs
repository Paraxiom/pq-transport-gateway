//! Post-quantum TCP relay.
//!
//! PQTG's original mode is an ETSI GS QKD 014 *application gateway*: it parses
//! what it carries. This module adds a second mode where it parses nothing. It
//! accepts a TCP connection, performs the same post-quantum handshake (dialling
//! its backend after admitting the client and before answering it), and
//! splices raw bytes in both directions with AES-256-GCM in between. Because
//! it never interprets the payload, it can carry any TCP protocol, including
//! libp2p validator traffic.
//!
//! # Why a per-connection relay and not a tunnel
//!
//! The earlier attempt at post-quantum validator transport multiplexed several
//! forwards over one qssh connection. Every forward terminated on the peer's
//! loopback, so a node asked to accept two inbound forwards failed the second,
//! and a full mesh at N >= 4 always asks some node to do exactly that.
//!
//! Here each connection is an independent socket, task and key schedule. There
//! is no shared transport, no channel registry, and no channel-accept
//! round-trip, so the failure mode does not exist and the design scales to any
//! N.
//!
//! # Directional keys, not a shared cipher
//!
//! Full duplex means two tasks touching the session at once. Rather than put
//! one cipher behind a mutex on the hot path, the handshake derives **two**
//! keys from the shared secret, one per direction. Each task owns its cipher
//! outright. That removes the lock, and it removes any possibility of the two
//! directions colliding on a nonce, which a shared counter would risk.
//!
//! # Record format
//!
//! ```text
//! [u32 BE length][12-byte nonce][AES-256-GCM ciphertext + tag]
//! ```
//!
//! Inside the encryption, since `relay-6`, every record is
//! `type ‖ control ‖ data length ‖ data ‖ zero padding`, padded so that its
//! size depends only on the data length and the public record schedule (see
//! "Uniform, padded records" below).
//!
//! Falcon signs the handshake transcript only. It is deliberately **not**
//! applied per record: measured on this machine, a Falcon-512 signature costs
//! about 326 microseconds against 250 nanoseconds for the symmetric path, which
//! would cap a single-threaded relay near 3,000 records per second. See
//! `docs/BENCHMARKS-2026-09-08.md`.
//!
//! # Server identity pinning
//!
//! The client verifies the server's transcript signature under the Falcon key
//! the server just sent. On its own that authenticates nobody: an on-path
//! attacker sends its own key and signs with it (Verifpal finding F2,
//! `formal/VERIFICATION-RESULTS-2026-09-12.md`). The relay client therefore
//! **requires a pin**, the server's identity fingerprint obtained out of band
//! (`--print-fingerprint`, or `relay_wan fingerprint`), and refuses any server
//! that presents a different one, before the signature is even checked.
//! Running unpinned is an explicit choice (`PinPolicy::Unpinned`) and is logged
//! at WARN on every handshake. The relay carries no QKD key, so without the pin
//! there is no second leg to fall back on.
//!
//! # Client authentication
//!
//! Until `relay-2` the server accepted any `RelayHello`: the client's
//! `falcon_vk` was bound into the transcript but checked against nothing, and
//! the hello was signed by nobody, so anyone who could reach a relay server
//! port could open a post-quantum tunnel to its backend (Verifpal finding R1,
//! `formal/RELAY-RESULTS-2026-09-12.md`). Now the server holds an allow-list
//! of client fingerprints (`ClientPolicy::Authorized`, the mirror of the
//! client's pin) and the client signs a time-stamped hello with its identity
//! key; the server checks allow-list, signature, freshness and a replay guard
//! before it encapsulates. `ClientPolicy::AnyClient` is the explicit,
//! WARN-logged opt-out for a backend that gates its own peers (QuantumHarmony
//! validators do, via libp2p `--reserved-only`). The authenticated model
//! (`formal/pqtg-relay-handshake-clientauth.vp`) passes every confidentiality
//! and server-authentication query; the replay guard is a stateful measure the
//! symbolic model does not express.
//!
//! # Key schedule (`relay-7`)
//!
//! Every relay hash takes a domain constant from the tree in `crate::kdf` and
//! every secret goes through a keyed PRF, never a bare hash: the two
//! directional keys are `HMAC-SHA3-256(kem_ss, D[relay/v4/key/dir] ‖
//! transcript)` and each ratchet step is `HMAC-SHA3-256(k_n,
//! D[relay/v5/ratchet] ‖ n+1 ‖ fresh ‖ physical)`, every part after the
//! domain length-prefixed, which keeps the two fresh inputs apart. Since
//! `relay-7` the hello digest the client signs covers its version string,
//! and the transcript the server signs covers both versions and every other
//! field of both hellos but the server's own signature, under the labels
//! `relay/v7/hello` and `relay/v7/transcript` ([`relay_hello_digest`],
//! [`relay_transcript`]); the directional key and ratchet rules did not
//! change. The construction is specified in `docs/KEY-SCHEDULE.md` and
//! pinned by `tests/kdf_kat.rs` against vectors from an independent
//! implementation (`tests/vectors/relay-v7.json`, and the frozen
//! `relay-v5.json` for the rules `relay-7` kept).
//!
//! # Physical keys in the ratchet (`relay-5`)
//!
//! A ratchet step can absorb a second fresh secret besides the ML-KEM one: 32
//! bytes that both ends took from a physical link, named on the wire by a
//! 16-byte id ([`PhysicalKeySource`]). An epoch key that absorbed both stays
//! secret as long as either one does (`formal/pqtg-relay-ratchet-link*.vp`).
//! Off by default; see [`PhysicalKeyPolicy`] and
//! [`RelaySession::use_physical_keys`]. Every direction closes epoch 0 with
//! an opening COMMIT before it seals any data, under every policy. Under
//! `Required` that COMMIT must carry a physical key, so no data rides on the
//! handshake key alone, and the receiver accepts nothing else in epoch 0;
//! `Preferred` puts one in when a key is ready, and is weaker against a live
//! ML-KEM break (see its doc). The key goes through a PRF, so
//! a derived epoch key is computationally secure, whatever the source of the
//! physical key. The binary takes physical keys from a pad file, a bench
//! stand-in for a physical link (`crate::physical_pad`, `[relay.physical]`),
//! and hands them to every session through [`RelayServer::with_physical_keys`]
//! and [`RelayClient::with_physical_keys`].
//!
//! # Uniform, padded records (`relay-6`)
//!
//! An observer who cannot decrypt still sees each record's length and nonce.
//! In `relay-5` those showed whether a session used physical keys, which
//! steps did, which used fresh ML-KEM material, and every message's exact
//! length (a capture between two boards, 2026-11-03,
//! `docs/PHYSICAL-PAD.md`). Since `relay-6`, for the same record data
//! lengths (where `splice` cuts the application's bytes into records) and
//! the same interleaving of the two directions, the records of a direction
//! have the same count, lengths and nonces under every policy and whether a
//! physical key or an ML-KEM offer was in hand:
//!
//! - every direction opens with a COMMIT, under every policy;
//! - every COMMIT reserves both the ML-KEM ciphertext field and the physical
//!   key id field, zero-filled when unused, and a type byte inside the
//!   encryption says which are real;
//! - offers travel in fixed slots: every direction's first data record
//!   carries two offers (since `relay-7`; see [`RekeyLink`]), and after it
//!   the end that opens a COMMIT puts a slot in its next data record, holding
//!   an offer when one is owed and zeros otherwise;
//! - the data is padded to `Padme(max(len, PAD_FLOOR_BYTES))` bytes
//!   ([`padded_data_len`]).
//!
//! This closes the size channel for a given cut of the application's bytes
//! into records. Timing could still show what the sizes hide, and reach the
//! cut: [`splice`] seals one record per read of the plaintext socket, and
//! reads again only once that record is sent, so work at the sending side
//! lets more application bytes gather for the next read. The work that
//! depends on the policy and on what a step carries all sits at COMMIT
//! positions: drawing a physical key from a pad (a write and an `fsync`),
//! taking the peer's, and ML-KEM. So:
//!
//! - every COMMIT position takes a fixed window ([`CommitWindow`]) at both
//!   ends, under every policy: the sender sends a COMMIT no earlier than the
//!   window after it started on it, and reads nothing meanwhile; the
//!   receiver delivers a COMMIT's data, and anything after it, no earlier
//!   than the window after the COMMIT arrived;
//! - at most a few windows are open at once in all the sessions of a relay
//!   ([`DEFAULT_COMMIT_SLOTS`]), each keeping its place until it ends, so a
//!   burst of sessions waits for places the same way under every policy and
//!   the disk work of the burst, one write and `fsync` of a pad per window
//!   at most, does not pile up inside one window;
//! - every COMMIT costs the same ML-KEM work, on a throwaway key pair when
//!   the step has no ML-KEM material ([`RekeyLink`], "Constant ML-KEM
//!   work"), and every offer slot one key generation, filled or empty;
//! - the work at a COMMIT runs on tokio's blocking pool, so it holds up no
//!   other task's timers or network reads and writes;
//! - a pad keeps keys drawn ahead of need (`crate::physical_pad`), so a draw
//!   from that pool does no disk work; the first draw after a start, and any
//!   draw while the pool is empty, reads, erases and flushes its slot inside
//!   the window, as every take of the peer's key does.
//!
//! While the work fits inside the window, the timing at COMMIT positions,
//! the cuts after them and which record carries the next offer slot do not
//! depend on the policy, on a physical key's use, on a pad that ran out, or
//! on ML-KEM use. Work that runs past the window shows, rounded up to a
//! whole number of windows, and is counted and logged. The record count,
//! the timing of the application's own traffic, the windows themselves, the
//! wait for places in a burst (the same under every policy) and the fact
//! that the traffic is a PQTG relay stay visible (`docs/THREAT-MODEL.md`,
//! T14).

use anyhow::{anyhow, Context, Result};
use serde::{Deserialize, Serialize};
use socket2::{SockRef, TcpKeepalive};
use std::collections::{HashMap, VecDeque};
use std::net::{IpAddr, SocketAddr};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tracing::{debug, info, warn};

use crate::client4;
use crate::crypto::{
    compute_identity_fingerprint, encapsulate_to, encapsulate_to_of, format_fingerprint,
    random_bytes, DirectionKeys, EphemeralKemKey, PqKeyExchange, Role as HandshakeEnd,
    ThrowawayKem, FALCON_512_VK_LEN, ML_KEM_768_CT_LEN, ML_KEM_768_EK_LEN,
    SLH_DSA_SHAKE128F_VK_LEN,
};
use crate::handshake4::{self, ClientConfig, ClientHandshake, Purpose};
use crate::kdf;
use crate::keystore::{KeyStore, Role as KeyRole};
use crate::live::Live;
use crate::policy::{ClientKey, ClientRegistry};
use crate::provider::{self, AeadKey};
use crate::ratelimit::ClientLimiter;
use crate::relay_position::{Position, Refused};
use crate::replay::{ReplayGuard, Verdict};
use crate::signing::SignSite;
use crate::suite::{KemAlg, Suite};
use crate::wire4::{self, WIRE_4_0};
use zeroize::Zeroizing;

/// Relay wire version. Distinct from the gateway protocol's "2.0" so the two
/// can never be confused by a peer that speaks only one of them. `relay-2`
/// added the signed, time-stamped hello (client authentication, finding R1);
/// a `relay-1` peer is refused with a version mismatch rather than accepted
/// unauthenticated. `relay-3` added the KEM re-injection into the record-layer
/// ratchet (typed records); a `relay-2` peer would misparse records, so it is
/// refused at the version check too.
/// `relay-4`: hashes and the key schedule moved to the domain tree and keyed
/// PRF in `crate::kdf` (backlog B2/B3); a `relay-3` peer would derive
/// different keys and is refused at the version check.
/// `relay-5`: each ratchet step takes a second fresh input, a key from a
/// physical link, under a new domain (`relay/v5/ratchet`), and two COMMIT
/// record types carry its id; a `relay-4` peer would ratchet to different keys
/// and misparse those records, so it is refused at the version check.
/// `relay-6`: uniform, padded records (module docs), with no change to any
/// derivation. A `relay-5` peer is refused at the version check. The field
/// was under no signature then, so an on-path attacker could rewrite it, and
/// only the record types told the layouts apart.
/// `relay-7`: the version is signed. The hello digest the client signs
/// covers the client's version ([`relay_hello_digest`]), and the transcript
/// the server signs covers both versions, with every other field of both
/// hellos ([`relay_transcript`]). Each end still compares the peer's version
/// with its own first, reading it before it parses the rest of the hello, so
/// an honest peer of another version gets "relay version mismatch". A
/// version rewritten on the path to the receiver's own is refused at a
/// signature check: the server's check of the hello signature, before it
/// reaches its backend or encapsulates, or the client's check of the
/// transcript signature, before it decapsulates. So a `relay-6` peer is
/// refused at the version check, or, if its version was rewritten, at the
/// server's hello signature check. The record types moved too (`0x30` and
/// `0x40` up; see "Record layout"), sharing no value with `relay-6` (`0x10`
/// to `0x23`) or `relay-5` (`0x00` to `0x05`), so if two versions ever
/// finished a handshake each would still refuse the other's first record
/// before using any of it: as too short (a `relay-5` record under
/// `MIN_RECORD_LEN`), or as an unknown type. Keep them disjoint. Also in
/// `relay-7`: the first data record of every direction carries two offers,
/// the first and a spare, so that the epoch 1 to 2 change gets fresh ML-KEM
/// material in both outcomes of the opening race; the spare stays valid only
/// when the peer's opening COMMIT used the first offer ([`RekeyLink`], "Offer
/// slots"). No derivation changed for it.
pub const RELAY_VERSION: &str = "relay-7";

// Hash and PRF domains for the relay live in `crate::kdf` (`relay/v7/hello`
// and `relay/v7/transcript` since `relay-7`, `relay/v4/key/*`, and
// `relay/v5/ratchet` since `relay-5`), so relay signatures, keys and ratchet
// steps can never collide with each other or with the gateway's.

/// Freshness window for the signed hello timestamp, either direction. A
/// recorded hello is worthless once the window has passed; inside it the
/// replay guard refuses a second sight. Relay peers are infrastructure with
/// synchronised clocks, so two minutes is generous.
const HELLO_MAX_SKEW_SECS: u64 = 120;

/// The replay guard must remember a hello for the whole interval in which its
/// timestamp is acceptable. That is twice the skew plus one second, because
/// the timestamp is compared in whole seconds, plus a second for the time
/// between reading the clocks and reaching the guard: the gateway's rule,
/// `ReplayGuard::window_for_skew` (see replay.rs). Until 2026-11-12 this was
/// twice the skew, one second short.
const HELLO_REPLAY_WINDOW: Duration = ReplayGuard::window_for_skew(HELLO_MAX_SKEW_SECS);

/// Replay cache capacity. Only hellos that are signed, in the window and
/// within their client's allowance (`DEFAULT_CLIENT_HANDSHAKES_PER_MINUTE`)
/// are inserted, so one client holds at most five minutes' allowance of it:
/// 3,000 entries at the default. Beside those, the hello of a switch of
/// suite inside an open tunnel is inserted and not counted
/// (`src/tunnel_switch.rs`): one for each ask the gateway made of an open
/// tunnel and its device answered, which no client can add to.
const HELLO_REPLAY_CACHE_ENTRIES: usize = 65_536;

/// How many hellos of one client the relay server admits in any minute,
/// unless `relay.client_handshakes_per_minute` says otherwise. A client is a
/// fingerprint of the allow-list or, where the relay accepts any client
/// (and a new key costs nothing), a source address; under wire 4.0, a client
/// of the clients' file, over all its keys and under either target of a
/// tunnel. What is counted is a hello that opens a tunnel: the hello of a
/// switch of suite inside an open tunnel, which the gateway asks for, is
/// not.
///
/// Before, there was no such limit, and every signed hello went into the
/// replay guard, which refuses everyone once it is full: one allow-listed
/// client, or any stranger where any client is accepted, could keep every
/// new tunnel out with about 271 hellos a second.
///
/// 600 a minute is far above what an honest client needs: one address holds
/// at most `MAX_CONNECTIONS_PER_IP` (32) tunnels at a time, so it would have
/// to replace each of them every three seconds to get there. It is a bound
/// on abuse, not a tuned value.
pub const DEFAULT_CLIENT_HANDSHAKES_PER_MINUTE: u32 = 600;

/// Above this many names, the handshake limiter forgets the idle ones.
const HANDSHAKE_LIMITER_SWEEP_ABOVE: usize = 4_096;

/// Count one handshake of the client named `counted_as` at `now`, or say
/// the allowance per minute it is over. Takes the limiter's lock for a
/// moment and writes nothing else, so it can run under the replay guard's
/// lock: the relay asks it only from `ReplayGuard::check_and_insert_if`.
fn count_handshake(
    handshakes: &Mutex<ClientLimiter>,
    counted_as: &str,
    now: Instant,
) -> std::result::Result<(), usize> {
    let mut handshakes = handshakes.lock().unwrap_or_else(|p| p.into_inner());
    if handshakes.clients() > HANDSHAKE_LIMITER_SWEEP_ABOVE {
        handshakes.forget_idle(now);
    }
    if handshakes.allow(counted_as, now) {
        Ok(())
    } else {
        Err(handshakes.limit())
    }
}

/// The refusal of a hello over its client's allowance.
fn over_allowance(counted_as: &str, per_minute: usize) -> anyhow::Error {
    anyhow!(
        "relay client {counted_as} is over its limit of {per_minute} handshakes per minute \
         (relay.client_handshakes_per_minute)"
    )
}

/// Largest handshake message accepted. A hello is about 2.2 KB; this leaves
/// headroom without letting a peer force a large allocation before it has
/// authenticated.
const MAX_HELLO_BYTES: usize = 16 * 1024;

/// Largest relay record. Bounds the allocation a peer can force per frame.
pub const MAX_RECORD_BYTES: usize = 1024 * 1024;

/// Most data one record carries. `seal` refuses more, and `open` refuses a
/// record that declares more. With its control fields and padding the
/// largest record is well inside `MAX_RECORD_BYTES` (checked at compile time
/// below).
pub const MAX_DATA_BYTES: usize = 64 * 1024;

/// Plaintext chunk size read from a socket before encryption: exactly what
/// one record carries. `splice` seals one record per read, so a record holds
/// whatever that read returned, up to this; a long message that is all there
/// at once goes out as records of `MAX_DATA_BYTES` and a remainder.
const CHUNK_BYTES: usize = MAX_DATA_BYTES;

/// Records sealed under one epoch key before the ratchet advances.
///
/// At 64 KiB records this is a rekey roughly every 4 GiB in one direction,
/// which on a validator link is hours rather than seconds. The point is not
/// nonce exhaustion, which a 64-bit counter makes unreachable, but bounding how
/// much traffic a compromised epoch key exposes. The ratchet is one-way, so
/// epoch N's key does not yield the epochs before it, and since `relay-3` each
/// step also absorbs fresh ML-KEM material offered by the peer, so epoch N's
/// key does not yield the epochs after it either (post-compromise security,
/// backlog B11; `formal/RATCHET-RESULTS-2026-09-12.md`). Since `relay-5` a
/// physical key can enter the step too. Without an offer or a physical key in
/// hand the step is hash-only and the second guarantee lapses for that epoch.
const REKEY_EVERY_RECORDS: u64 = 65_536;

/// How long every COMMIT position takes when the configuration does not say
/// (`[relay] commit_window_ms`; see [`CommitWindow`]). Chosen from what the
/// work there has been seen to take: from the server hello to the opening
/// COMMIT, 3.7 to 9.4 ms on the bench boards under Required (`relay-5`,
/// 2026-11-03), and a median of 12.7 ms on a Mac with a pad, against about
/// 1 ms without one (`relay-6`). That is about ten times the slowest.
pub const DEFAULT_COMMIT_WINDOW: Duration = Duration::from_millis(100);

/// Longest COMMIT window the configuration accepts. Each connection's first
/// exchange waits about twice the window, so a typing slip such as 100000
/// for 100 would stall every connection for minutes.
pub const MAX_COMMIT_WINDOW: Duration = Duration::from_secs(10);

/// How many COMMIT positions, in all the sessions that share one
/// [`CommitWindow`], may have their window open at once, unless
/// [`CommitWindow::with_slots`] says otherwise. A relay server, and a relay
/// client, shares one window among all its sessions.
///
/// Sessions that share a pad also share its disk. Each window does at most
/// one write and `fsync` of the pad: the draw of this end's key when the
/// pad's pool is empty, or the take of the peer's key. The pad's disk lock
/// runs them one at a time, behind at most one draw of its refill thread. A
/// burst of sessions opening at once (a reconnect after the link dropped,
/// many local connections at once) queued one `fsync` per session; from about
/// twelve sessions at once, on a Mac under heavy load, the windows overran
/// under Required and Preferred and never under Off, which told an observer
/// of the burst the policy (review of 2026-11-04). With at most `N` windows
/// open, the work in one waits for at most `N` other writes and `fsync`s,
/// `N + 1` with its own. And since every window keeps its place until it
/// ends, not until its work is done, a burst waits for places the same way
/// under every policy, Off included.
///
/// Two places: the two directions of one session never wait for each other,
/// and a window holds at most three writes and `fsync`s, which at what was
/// measured on that Mac under heavy load (a median of about 5 ms, at most
/// 29 ms, each) fits inside the default window. The price is time: every
/// opening takes a window at each end in each direction, so a burst of `K`
/// sessions takes about `K` windows to open, where two would do without the
/// places.
pub const DEFAULT_COMMIT_SLOTS: usize = 2;

/// The fixed time every COMMIT position takes, at both ends of each
/// direction (`docs/THREAT-MODEL.md` T14; `docs/KEY-SCHEDULE.md` §6, "Timing
/// at COMMIT positions").
///
/// - Sending: the opening COMMIT goes out no earlier than the window's
///   length after [`splice_with`] starts, and a boundary COMMIT no earlier
///   than that after the read that supplied its data returned. Drawing the
///   physical key, encapsulating and sealing all happen inside.
/// - Receiving: once a COMMIT has been read in full, its data, and anything
///   after it, reach the application no earlier than the window's length
///   later. Taking the physical key, decapsulating and ratcheting happen
///   inside. A record this end refuses ends the session at the same point,
///   so the moment of the close does not show which check refused it.
/// - Places: at most [`Self::slots`] windows are open at once in all the
///   sessions sharing this window and its clones ([`DEFAULT_COMMIT_SLOTS`]).
///   A COMMIT position, or a record this end refuses, waits for a place
///   before its window starts, and gives the place back when its window
///   ends, however soon its work was done; places are given in the order
///   they were asked for. A window that found a place free at once starts at
///   the moment above; one that waited starts at the moment the window
///   before it in its place ended, so a burst's windows follow one another
///   window by window, whatever the host's load does to when tasks wake.
///   Under every policy, Off included.
///
/// So the times at which an end sends its records and delivers the peer's
/// data do not depend on the physical key policy, on whether a step used a
/// physical key, on whether the pad ran out, or on ML-KEM use, as long as
/// the work fits inside the window; and a burst of sessions waits for the
/// places the same way under every policy, so that the work of the burst
/// fits too. When the work does not fit (an overrun), the record goes out,
/// or the data in, at the end of the first whole number of windows after
/// the window started that the work fits in, so an overrun shows only how
/// many windows the work took, not how long. Overruns are counted, per
/// session ([`Spliced::overruns`]) and in total ([`Self::overruns`]), and
/// each is logged at WARN with the time the work took.
///
/// The price: about twice the window on each connection's first exchange
/// (the window at the sender of the opening COMMIT, then at its receiver),
/// the same pause, about one window at each end, at every epoch boundary of
/// a direction, and in a burst the wait for places. Clones share the places
/// and the total count. A window of zero holds nothing and takes no place,
/// which leaves the timing open: for tests.
#[derive(Clone, Debug)]
pub struct CommitWindow {
    length: Duration,
    overruns: Arc<AtomicU64>,
    /// The places, one per window that may be open at once.
    places: Arc<Places>,
    slots: usize,
}

/// The places of a [`CommitWindow`] and its clones: at most so many windows
/// open at once, and a window that finds none free waits for one, in the
/// order the windows asked. A place goes straight from the window that gives
/// it back to the oldest waiting one, with the moment it was given back, and
/// the waiting window starts at that moment, not when its task next runs: so
/// how long tasks take to wake, which depends on the load on the host, does
/// not build up from one window to the next over a burst.
struct Places {
    state: Mutex<PlacesState>,
}

struct PlacesState {
    free: usize,
    /// Windows waiting for a place, oldest first.
    waiting: std::collections::VecDeque<GivePlace>,
}

/// Where a window waiting for a place is told it has one, and the moment the
/// place was given back.
type GivePlace = tokio::sync::oneshot::Sender<(Place, tokio::time::Instant)>;

impl std::fmt::Debug for Places {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let state = self.lock();
        f.debug_struct("Places")
            .field("free", &state.free)
            .field("waiting", &state.waiting.len())
            .finish()
    }
}

impl Places {
    fn new(slots: usize) -> Self {
        Self {
            state: Mutex::new(PlacesState {
                free: slots,
                waiting: std::collections::VecDeque::new(),
            }),
        }
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, PlacesState> {
        self.state.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// Give a place back at `at`: to the oldest window still waiting, or to
    /// the free places when none is.
    fn give_back(places: &Arc<Places>, at: tokio::time::Instant) {
        loop {
            let next = {
                let mut state = places.lock();
                match state.waiting.pop_front() {
                    Some(next) => next,
                    None => {
                        state.free += 1;
                        return;
                    }
                }
            };
            // Outside the lock: a place that cannot be delivered is given
            // back again when it drops.
            match next.send((Place::new(places.clone()), at)) {
                Ok(()) => return,
                // That window stopped waiting: try the next one with the
                // same place, which must not give itself back as well.
                Err((mut place, _)) => place.places = None,
            }
        }
    }
}

/// A place held by an open window. It goes back when it is dropped (by
/// [`CommitWindow::hold`] when the window ends, or earlier if the window is
/// abandoned), however that happens, so no place is ever lost.
struct Place {
    /// None once given back, or for a place handed to nobody.
    places: Option<Arc<Places>>,
    /// When the window holding it ends, once [`CommitWindow::hold`] knows;
    /// a place dropped before that goes back at the moment it is dropped.
    ends: Option<tokio::time::Instant>,
}

impl Place {
    fn new(places: Arc<Places>) -> Self {
        Self {
            places: Some(places),
            ends: None,
        }
    }
}

impl Drop for Place {
    fn drop(&mut self) {
        if let Some(places) = self.places.take() {
            let at = self.ends.unwrap_or_else(tokio::time::Instant::now);
            Places::give_back(&places, at);
        }
    }
}

/// A COMMIT position's window, open: when it started, and its place, which
/// goes back when this is dropped, at the end of [`CommitWindow::hold`].
struct OpenWindow {
    start: tokio::time::Instant,
    place: Option<Place>,
}

impl CommitWindow {
    pub fn new(length: Duration) -> Self {
        Self {
            length,
            overruns: Arc::new(AtomicU64::new(0)),
            places: Arc::new(Places::new(DEFAULT_COMMIT_SLOTS)),
            slots: DEFAULT_COMMIT_SLOTS,
        }
    }

    /// At most `slots` windows open at once (at least one), in all the
    /// sessions sharing this window, instead of [`DEFAULT_COMMIT_SLOTS`].
    /// Gives this window new places of its own: set it before the window is
    /// cloned for the sessions that are to share them.
    #[allow(dead_code)]
    pub fn with_slots(mut self, slots: usize) -> Self {
        let slots = slots.max(1);
        self.places = Arc::new(Places::new(slots));
        self.slots = slots;
        self
    }

    pub fn length(&self) -> Duration {
        self.length
    }

    /// Most windows open at once in all the sessions sharing this window.
    pub fn slots(&self) -> usize {
        self.slots
    }

    /// Overruns in every session that used this window or a clone of it.
    /// Library API and tests; the binary logs each overrun instead, hence
    /// the bin-side allow.
    #[allow(dead_code)]
    pub fn overruns(&self) -> u64 {
        self.overruns.load(Ordering::Relaxed)
    }

    /// Open the window of a COMMIT position that came up at `at`: take a
    /// place, waiting for one if none is free. The window starts at `at`
    /// when a place was free at once, and otherwise at the moment the place
    /// was given back by the window that held it. A window of zero takes no
    /// place.
    async fn open(&self, at: tokio::time::Instant) -> OpenWindow {
        if self.length.is_zero() {
            return OpenWindow {
                start: at,
                place: None,
            };
        }
        let given = {
            let mut state = self.places.lock();
            // A place is free only when no window is waiting (a place given
            // back goes to the oldest waiting window first), so this never
            // goes ahead of a window that asked earlier.
            if state.free > 0 {
                state.free -= 1;
                return OpenWindow {
                    start: at,
                    place: Some(Place::new(self.places.clone())),
                };
            }
            let (tell, given) = tokio::sync::oneshot::channel();
            state.waiting.push_back(tell);
            given
        };
        match given.await {
            Ok((place, given_at)) => OpenWindow {
                start: given_at.max(at),
                place: Some(place),
            },
            // Every waiting window is handed a place or dropped by the one
            // giving it, and this one is still waiting, so this cannot
            // happen; were it to, the window would go without a place.
            Err(_) => OpenWindow {
                start: tokio::time::Instant::now(),
                place: None,
            },
        }
    }

    /// Hold an open window until it ends, then give its place back. It ends
    /// the window's length after it started; if the work since then already
    /// took longer, count and log an overrun, and end it at the first whole
    /// number of windows after the start that the work fits in, so that the
    /// time shows only how many windows the work took.
    async fn hold(&self, mut window: OpenWindow, session: &AtomicU64, what: &str) {
        if self.length.is_zero() {
            return;
        }
        let now = tokio::time::Instant::now();
        let took = now.saturating_duration_since(window.start);
        let end = if took <= self.length {
            window.start + self.length
        } else {
            let windows = took.as_nanos().div_ceil(self.length.as_nanos());
            let held = self
                .length
                .saturating_mul(u32::try_from(windows).unwrap_or(u32::MAX));
            let in_session = session.fetch_add(1, Ordering::Relaxed) + 1;
            let total = self.overruns.fetch_add(1, Ordering::Relaxed) + 1;
            warn!(
                "relay: COMMIT window overrun: {what} took {took:?}, longer than the {:?} window, \
                 so its timing can show the physical key policy, whether the step used a \
                 physical key, or ML-KEM use; held to {windows} windows ({in_session} in this \
                 session, {total} in total)",
                self.length
            );
            window.start.checked_add(held).unwrap_or(now)
        };
        // The next window to take this place starts when this one ends,
        // even if this task wakes late.
        if let Some(place) = window.place.as_mut() {
            place.ends = Some(end);
        }
        tokio::time::sleep_until(end).await;
        drop(window);
    }
}

impl Default for CommitWindow {
    fn default() -> Self {
        Self::new(DEFAULT_COMMIT_WINDOW)
    }
}

/// Run the work at a COMMIT position, which may block (a physical key
/// source's disk work) and does ML-KEM, on tokio's blocking pool, and wait
/// for it. The task that waits yields, so no worker of the runtime blocks:
/// the other direction's records and every COMMIT window, in this session
/// and in others, keep their times while this work runs. Work done in place
/// would hold up its worker's other tasks, timers and I/O for as long as it
/// takes, and so let the time of one end's take or draw show elsewhere.
/// `cipher` goes to the pool and comes back with the result; it is boxed, so
/// moving it copies no key. A panic in the work ends the direction.
async fn off_the_runtime<T: Send + 'static>(
    cipher: Box<DirectionalCipher>,
    work: impl FnOnce(&mut DirectionalCipher) -> T + Send + 'static,
) -> Result<(Box<DirectionalCipher>, T)> {
    tokio::task::spawn_blocking(move || {
        let mut cipher = cipher;
        let out = work(&mut cipher);
        (cipher, out)
    })
    .await
    .map_err(|e| anyhow!("relay: the work at a COMMIT did not finish: {e}"))
}

// ---------------------------------------------------------------------------
// Record layout (`relay-7`)
// ---------------------------------------------------------------------------
//
// The authenticated plaintext of every record ("body") is
//
//     type(1) ‖ control ‖ data length(4, big-endian) ‖ data ‖ zero padding
//
// where the control area has a fixed size for each type, and the data and
// its padding fill exactly `padded_data_len(data length)` bytes. Control
// material rides inside ordinary sequenced records, so there is nothing to
// race and no extra nonce slots are consumed. A data record is any record
// that is not a COMMIT; only data records carry offer slots.
//
// One bit of the type, `REC_SWITCH`, says that the data is a message of a
// switch of suite and not the application's (`src/tunnel_switch.rs`). It
// changes nothing else, so every rule below holds for such a record as for
// any other of its type. A COMMIT so marked may carry one flag more,
// `COMMIT_SWITCH_KEY`: the step it closes its epoch with takes the secret
// of the handshake of that switch.
//
// The type values share none with `relay-6` (`0x10` to `0x12`, `0x20` to
// `0x23`) or `relay-5` (`0x00` to `0x05`), so if a handshake between two
// versions ever completed, each end would refuse the other's records (as
// too short, or as an unknown type) instead of misreading them (see
// [`RELAY_VERSION`]).

/// Data, no control area.
const REC_DATA: u8 = 0x30;
/// Data, after an offer slot of `OFFER_SLOT_LEN` zero bytes: a slot was due
/// and no offer was owed (see [`RekeyLink`]).
const REC_DATA_EMPTY_SLOT: u8 = 0x31;
/// Data, after an offer slot holding an ML-KEM-768 encapsulation key: "when
/// you next ratchet the direction you send to me, encapsulate to this".
const REC_DATA_OFFER: u8 = 0x32;
/// The first data record of every direction, and only that one: data after
/// two offer slots, each holding an offer, the first offer and then the
/// spare (see [`RekeyLink`], "Offer slots").
const REC_DATA_TWO_OFFERS: u8 = 0x33;
/// The last record of its epoch, with data: both sides ratchet right after
/// it. The control area is always an ML-KEM-768 ciphertext field then a
/// physical key id field, whatever the COMMIT carries; the low bits of the
/// type say which of the two are real. An unused field is all zeros, and the
/// receiver refuses one that is not.
const REC_COMMIT: u8 = 0x40;
/// COMMIT flag: the ciphertext field holds an encapsulation against the
/// receiver's oldest valid offer, and the shared secret enters the step.
const COMMIT_KEM: u8 = 0x01;
/// COMMIT flag: the id field names a physical key, which enters the step.
const COMMIT_PHYSICAL: u8 = 0x02;
/// COMMIT flag, on a COMMIT whose data is a message of a switch of suite
/// (`REC_SWITCH`) and on no other: the step that follows this record takes
/// what this direction draws from the handshake of that switch
/// (`tunnel_switch::switch_keys`, [`ratchet_step_with_switch`]). It adds no
/// field: the secret is sent nowhere, both ends hold it. A COMMIT with the
/// flag may come before the usual end of its epoch.
const COMMIT_SWITCH_KEY: u8 = 0x04;
/// Flag on any type, data record or COMMIT: the record's data is a message
/// of a switch of suite (`src/tunnel_switch.rs`), for the tunnel's own end,
/// and not the application's. Nothing else about the record changes: its
/// control area, its slots, its padding, its place in the sequence and, for
/// a COMMIT, its window are those of a record of the application's data of
/// the same length. Only a tunnel opened to take such messages accepts it
/// ([`RelaySession::from_wire4_switching`]), and never with no data.
const REC_SWITCH: u8 = 0x08;

/// Size of an offer slot: one ML-KEM-768 encapsulation key.
const OFFER_SLOT_LEN: usize = ML_KEM_768_EK_LEN;

/// The sizes of the two fields of a record that hold key encapsulation
/// material: an offer slot, and a COMMIT's ciphertext field. Fixed for a
/// session, at both ends, by how the tunnel was opened.
///
/// # The key encapsulation of a tunnel that takes switches
///
/// Every session but one kind has [`Layout::NARROW`], the sizes of
/// ML-KEM-768, and makes every offer with ML-KEM-768: `relay-7`, and a
/// tunnel under wire 4.0 whose client does not answer asks to switch.
/// Nothing of those changed.
///
/// A tunnel opened to take switches of suite
/// ([`RelaySession::from_wire4_switching`]) renews its keys with the key
/// encapsulation of the suite it is on:
///
/// - Each direction has a key encapsulation: that of the suite the tunnel
///   opened under, then, from the step at which the direction takes the
///   secret of a switch (`COMMIT_SWITCH_KEY`), that of the suite moved to.
///   The two ends of a direction change at the same record.
/// - An offer is of the key encapsulation of the direction that carries
///   it, at the record that carries it. Both ends read that from the same
///   stream, so no record names it.
/// - A COMMIT with the KEM flag encapsulates to the oldest valid offer, as
///   before, with that offer's key encapsulation. The offer accounting
///   ([`RekeyLink`]) is unchanged: an offer made before a switch stays
///   valid and is used once, with the key encapsulation it was made with.
/// - The fields have [`Layout::WIDE`], the sizes of ML-KEM-1024, from the
///   first record and whatever the suite: a key or a ciphertext of
///   ML-KEM-768 sits at the start of its field and the rest is zeros, which
///   the receiver checks before anything else. So a record's size never
///   shows which key encapsulation it carries, and a switch changes no
///   size.
/// - The throwaway work ("Constant ML-KEM work") is of the key
///   encapsulation the real work in its place would have: a slot's key
///   generation is the direction's; a COMMIT sealed without an offer
///   encapsulates with that of the offers the peer makes now; a COMMIT
///   opened without the KEM flag decapsulates with that of this end's
///   oldest offer, or of the offers it makes now.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Layout {
    /// An offer slot.
    slot_len: usize,
    /// A COMMIT's ciphertext field.
    ct_len: usize,
}

impl Layout {
    /// The sizes of ML-KEM-768, exactly: `relay-7`'s.
    const NARROW: Layout = Layout {
        slot_len: OFFER_SLOT_LEN,
        ct_len: ML_KEM_768_CT_LEN,
    };
    /// The sizes of ML-KEM-1024, which hold ML-KEM-768 too.
    const WIDE: Layout = Layout {
        slot_len: KemAlg::MlKem1024.ek_len(),
        ct_len: KemAlg::MlKem1024.ct_len(),
    };

    /// A COMMIT's control area: the ciphertext field, then the id field.
    const fn commit_control_len(self) -> usize {
        self.ct_len + PHYSICAL_KEY_ID_LEN
    }
}

// The wide fields hold a key and a ciphertext of either key encapsulation.
const _: () = assert!(
    KemAlg::MlKem768.ek_len() <= Layout::WIDE.slot_len
        && KemAlg::MlKem1024.ek_len() <= Layout::WIDE.slot_len
        && KemAlg::MlKem768.ct_len() <= Layout::WIDE.ct_len
        && KemAlg::MlKem1024.ct_len() <= Layout::WIDE.ct_len
);
/// The data length field.
const DATA_LEN_FIELD: usize = 4;
/// The explicit nonce in front of every record, and the authentication tag
/// after it.
const NONCE_LEN: usize = 12;
const TAG_LEN: usize = 16;

/// Bytes a COMMIT reserves for one of its two fields: the field's full size,
/// used or not, so a COMMIT's size never shows what it carries. Sealing and
/// opening both size the fields here, so the two ends cannot disagree.
fn reserved(field_len: usize, _used: bool) -> usize {
    field_len
}

/// Smallest data area a record has, in bytes: every message of up to this
/// many bytes is padded to it, so short messages all look alike.
pub const PAD_FLOOR_BYTES: usize = 256;

/// How a record's data area is sized above [`PAD_FLOOR_BYTES`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PaddingScheme {
    /// Padmé, from Nikitin et al., "Reducing Metadata Leakage from Encrypted
    /// Files and Communication with PURBs" (Padded Uniform Random Blobs),
    /// PETS (Privacy Enhancing Technologies Symposium) 2019. A length `L`,
    /// with `E = floor(log2 L)` and `S = floor(log2 E) + 1`, is rounded up to
    /// a multiple of `2^(E - S)`: it keeps its leading one bit and the `S`
    /// bits after it, and the rest is rounded up. That costs at most about
    /// 11.1% in general and under 6.25% for the lengths here (256 and up),
    /// while an observer learns only `O(log log L)` bits about `L`.
    Padme,
}

/// The padding scheme every record uses.
pub const PADDING_SCHEME: PaddingScheme = PaddingScheme::Padme;

/// The size of a record's data area, data and zero padding together, for
/// `len` bytes of data: `Padme(max(len, PAD_FLOOR_BYTES))`.
pub const fn padded_data_len(len: usize) -> usize {
    let at_least = if len > PAD_FLOOR_BYTES {
        len
    } else {
        PAD_FLOOR_BYTES
    };
    match PADDING_SCHEME {
        PaddingScheme::Padme => padme(at_least),
    }
}

/// Padmé of `len`, for `len` of 2 or more (smaller lengths come back as
/// they are; the floor keeps them out of this module's use).
const fn padme(len: usize) -> usize {
    if len < 2 {
        return len;
    }
    let e = usize::BITS - 1 - len.leading_zeros(); // floor(log2 len)
    let s = u32::BITS - e.leading_zeros(); // floor(log2 e) + 1
    let mask = (1usize << (e - s)) - 1;
    (len + mask) & !mask
}

/// The largest control area: the first data record's two offer slots in
/// the wide layout, 3,136 bytes (2,368 in the narrow one; a COMMIT's two
/// fields, 1,584 and 1,104 bytes, are smaller).
const MAX_CONTROL_LEN: usize = if 2 * Layout::WIDE.slot_len > Layout::WIDE.commit_control_len() {
    2 * Layout::WIDE.slot_len
} else {
    Layout::WIDE.commit_control_len()
};

/// The shortest record on the wire: a DATA record with no data.
const MIN_RECORD_LEN: usize = NONCE_LEN + 1 + DATA_LEN_FIELD + padded_data_len(0) + TAG_LEN;

// The largest record `seal` can make fits the frame limit.
const _: () = assert!(
    NONCE_LEN + 1 + MAX_CONTROL_LEN + DATA_LEN_FIELD + padded_data_len(MAX_DATA_BYTES) + TAG_LEN
        <= MAX_RECORD_BYTES
);
// `splice` reads no more than one record carries.
const _: () = assert!(CHUNK_BYTES <= MAX_DATA_BYTES);

/// A body whose layout `open` has checked: every field where the type byte
/// puts it, the declared data length within bounds and matching the padded
/// area exactly, the padding all zeros, and every unused field all zeros.
enum Body<'a> {
    Data {
        /// The record's offer slots, and the peer's ML-KEM-768 encapsulation
        /// keys in them.
        slots: Slots<'a>,
        data: &'a [u8],
    },
    Commit {
        /// The ciphertext field, when the KEM flag is set: the ML-KEM
        /// ciphertext, and in the wide layout the zeros after one of
        /// ML-KEM-768.
        kem_ct: Option<&'a [u8]>,
        /// The physical key id, when the PHYSICAL flag is set.
        physical_id: Option<[u8; PHYSICAL_KEY_ID_LEN]>,
        /// The step after this record takes the secret of a switch of
        /// suite (`COMMIT_SWITCH_KEY`).
        takes_switch: bool,
        data: &'a [u8],
    },
}

/// What a data record's offer slots hold.
enum Slots<'a> {
    /// No slot (`REC_DATA`).
    None,
    /// One slot of zeros (`REC_DATA_EMPTY_SLOT`).
    Empty,
    /// One slot holding an offer (`REC_DATA_OFFER`).
    One(&'a [u8]),
    /// The first data record's two slots (`REC_DATA_TWO_OFFERS`): the first
    /// offer, then the spare.
    Two(&'a [u8], &'a [u8]),
}

fn all_zero(bytes: &[u8]) -> bool {
    bytes.iter().all(|&b| b == 0)
}

impl<'a> Body<'a> {
    /// [`Self::parse_marked`] as a tunnel that takes no message of a
    /// switch reads a body: one marked as such a message is refused.
    #[cfg(test)]
    fn parse(body: &'a [u8]) -> Result<Self> {
        match Self::parse_marked(body, Layout::NARROW)? {
            (body, false) => Ok(body),
            (_, true) => Err(anyhow!(
                "relay record is marked as a message of a switch of suite"
            )),
        }
    }

    /// Check a decrypted body against the layout and take it apart, and say
    /// whether its data is a message of a switch of suite (`REC_SWITCH`).
    /// Nothing here touches the session, so a refusal leaves it as it was.
    /// `layout` gives the sizes of the session's offer slots and ciphertext
    /// field; a slot and a ciphertext field come back whole.
    fn parse_marked(body: &'a [u8], layout: Layout) -> Result<(Self, bool)> {
        let (&marked_kind, rest) = body
            .split_first()
            .ok_or_else(|| anyhow!("relay record has no type byte"))?;
        let switch = (marked_kind & REC_SWITCH) != 0;
        let kind = marked_kind & !REC_SWITCH;
        // The control area by type: (bytes, the COMMIT's flags and field
        // sizes when it is one).
        let (control_len, commit) = match kind {
            REC_DATA => (0, None),
            REC_DATA_EMPTY_SLOT | REC_DATA_OFFER => (layout.slot_len, None),
            REC_DATA_TWO_OFFERS => (2 * layout.slot_len, None),
            k if (k & !(COMMIT_KEM | COMMIT_PHYSICAL | COMMIT_SWITCH_KEY)) == REC_COMMIT => {
                let (kem, physical) = ((k & COMMIT_KEM) != 0, (k & COMMIT_PHYSICAL) != 0);
                let takes_switch = (k & COMMIT_SWITCH_KEY) != 0;
                // The secret of a switch is taken only at the record that
                // carries a message of that switch.
                if takes_switch && !switch {
                    return Err(anyhow!(
                        "relay COMMIT of type {marked_kind:#04x} takes the secret of a switch of \
                         suite and carries no message of one"
                    ));
                }
                let ct_len = reserved(layout.ct_len, kem);
                let id_len = reserved(PHYSICAL_KEY_ID_LEN, physical);
                (ct_len + id_len, Some((kem, physical, takes_switch, ct_len)))
            }
            _ => return Err(anyhow!("relay record has unknown type {marked_kind:#04x}")),
        };
        if rest.len() < control_len + DATA_LEN_FIELD {
            return Err(anyhow!(
                "relay record of type {marked_kind:#04x} is truncated: {} bytes after the type, \
                 at least {} expected",
                rest.len(),
                control_len + DATA_LEN_FIELD
            ));
        }
        let (control, rest) = rest.split_at(control_len);
        let (len_field, area) = rest.split_at(DATA_LEN_FIELD);
        let len =
            u32::from_be_bytes(len_field.try_into().expect("split at the field length")) as usize;
        if len > MAX_DATA_BYTES {
            return Err(anyhow!(
                "relay record declares {len} bytes of data, over the {MAX_DATA_BYTES} byte limit"
            ));
        }
        let want = padded_data_len(len);
        if area.len() != want {
            return Err(anyhow!(
                "relay record declares {len} bytes of data in a {} byte data area; the padding \
                 scheme gives {want}",
                area.len()
            ));
        }
        let (data, padding) = area.split_at(len);
        if !all_zero(padding) {
            return Err(anyhow!("relay record padding is not all zeros"));
        }
        let parsed = match commit {
            None if kind == REC_DATA_EMPTY_SLOT => {
                if !all_zero(control) {
                    return Err(anyhow!("relay record's empty offer slot is not all zeros"));
                }
                Ok(Body::Data {
                    slots: Slots::Empty,
                    data,
                })
            }
            None if kind == REC_DATA_OFFER => Ok(Body::Data {
                slots: Slots::One(control),
                data,
            }),
            None if kind == REC_DATA_TWO_OFFERS => {
                let (first, spare) = control.split_at(layout.slot_len);
                Ok(Body::Data {
                    slots: Slots::Two(first, spare),
                    data,
                })
            }
            None => Ok(Body::Data {
                slots: Slots::None,
                data,
            }),
            Some((kem, physical, takes_switch, ct_len)) => {
                let (ct, id) = control.split_at(ct_len);
                if !kem && !all_zero(ct) {
                    return Err(anyhow!(
                        "relay COMMIT's unused ML-KEM ciphertext field is not all zeros"
                    ));
                }
                if !physical && !all_zero(id) {
                    return Err(anyhow!(
                        "relay COMMIT's unused physical key id field is not all zeros"
                    ));
                }
                Ok(Body::Commit {
                    kem_ct: kem.then_some(ct),
                    physical_id: physical.then(|| id.try_into().expect("a reserved id field")),
                    takes_switch,
                    data,
                })
            }
        };
        parsed.map(|body| (body, switch))
    }
}

/// TCP keepalive, so a peer that dies without sending a FIN is noticed.
///
/// Without this a spliced connection whose far end vanished (a machine losing
/// power, a NAT dropping the mapping, a cable pulled) leaves one direction
/// blocked on a read that will never return and never error. The socket, the
/// task and the entry in the live-connection count all leak, and libp2p is
/// never told the peer is gone, so it does not redial.
///
/// Idle 30 s, then a probe every 10 s, giving up after 3. A dead peer is
/// detected in about a minute, which is well inside a validator's tolerance and
/// far cheaper than the alternative of an application-level ping.
const KEEPALIVE_IDLE: Duration = Duration::from_secs(30);
const KEEPALIVE_INTERVAL: Duration = Duration::from_secs(10);
const KEEPALIVE_RETRIES: u32 = 3;

/// How long data the relay has sent may stay unacknowledged before the
/// kernel gives the connection up: the limit for a link that dies while data
/// is in flight (Linux `TCP_USER_TIMEOUT`).
///
/// Keepalive probes only a connection on which nothing is outstanding. A link
/// that dies in mid-transfer is not idle: the kernel retransmits, with
/// growing gaps, for about a quarter of an hour by default before it reports
/// an error, and until then both relay ends hold the session. On 2026-11-10
/// a cable was pulled between two boards in mid-transfer, for 77 s, and
/// neither end noticed. This limit gives outstanding data the same minute
/// that keepalive gives an idle peer. With it set, Linux judges keepalive by
/// it as well, so an idle dead peer is still given up after about a minute.
///
/// The price: a link that goes away for longer than this and comes back finds
/// its sessions ended, and the applications reconnect, where before the old
/// session could have resumed. Linux only. On other systems the relay has
/// keepalive alone, which covers the idle case.
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
const DEAD_LINK_TIMEOUT: Duration = Duration::from_secs(
    KEEPALIVE_IDLE.as_secs() + KEEPALIVE_INTERVAL.as_secs() * KEEPALIVE_RETRIES as u64,
);

/// Reap a connection on which nothing has moved in either direction.
///
/// Keepalive catches a dead peer. This catches a live peer that has stopped
/// speaking, which keepalive cannot see because the socket is healthy. Ten
/// minutes is deliberately far longer than libp2p's own ping interval, so a
/// working validator link never trips it.
const IDLE_TIMEOUT: Duration = Duration::from_secs(600);

/// Longest a connection may take to complete its post-quantum handshake before
/// the relay drops it. Without this bound, a client can connect and simply never
/// send its hello: the accept task blocks on the read forever, the slot is held,
/// and enough such connections fill `max_connections` and deny service to real
/// clients. That is a trivial slowloris (verified 2026-09-10: 300 connect-and-
/// hang sockets took every slot and a legitimate client got no response). The
/// handshake is ~8 ms of real work, so 10 s is orders of magnitude of slack for
/// an honest peer and a hard cap for a hung one. On a relay server it also
/// covers reaching the backend, which the server does after admitting the
/// client and before answering it (`handle_inbound`).
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(10);

/// Most concurrent connections allowed from a single source IP. The global
/// `max_connections` cap bounds total memory, but on its own it does not stop a
/// single host from taking every slot: with the handshake timeout in place an
/// attacker can no longer HOLD slots with hung handshakes, but a sustained
/// attacker that recycles connections fast enough can still churn through the
/// global cap and crowd out real clients (the documented residual from the
/// 2026-09-10 load test). Capping per source IP well below the global limit
/// closes that: one host can occupy at most this many slots, so it can never
/// deny service to the rest, however fast it recycles.
///
/// 32 is generous for an honest client (even a connection-pooling one) and a
/// small fraction of a 256-slot relay. Note: deployments where many legitimate
/// users share one public IP (large NAT) may need this raised; it is a
/// conservative default for validator/RPC front-ends where sources are few.
const MAX_CONNECTIONS_PER_IP: u32 = 32;

/// Decrements the live counter and the per-source counter when a connection
/// ends, no matter how it ends (normal close, error, or panic in the task).
/// Doing this in Drop rather than by hand is what makes the accounting exact:
/// an early return or panic can never leak a slot or a per-IP count.
struct ConnGuard {
    live: Arc<AtomicU64>,
    per_ip: Arc<Mutex<HashMap<IpAddr, u32>>>,
    ip: IpAddr,
}

impl Drop for ConnGuard {
    fn drop(&mut self) {
        self.live.fetch_sub(1, Ordering::Relaxed);
        if let Ok(mut map) = self.per_ip.lock() {
            if let Some(n) = map.get_mut(&self.ip) {
                *n -= 1;
                if *n == 0 {
                    map.remove(&self.ip);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Handshake messages
// ---------------------------------------------------------------------------

#[derive(Serialize, Deserialize)]
struct RelayHello {
    version: String,
    client_random: [u8; 32],
    /// ML-KEM-768 encapsulation key.
    kem_ek: Vec<u8>,
    /// Falcon-512 verification key, the client's identity.
    falcon_vk: Vec<u8>,
    /// SLH-DSA-Shake128f verification key, hash-based identity.
    slh_dsa_vk: Vec<u8>,
    /// Client clock, seconds since the Unix epoch, under the signature. The
    /// server refuses a hello more than `HELLO_MAX_SKEW_SECS` from its own.
    timestamp: u64,
    /// Falcon-512 signature by the client's identity key (the one `falcon_vk`
    /// names) over `relay_hello_digest` of every field above, the version
    /// included since `relay-7`. Proves the sender holds the allow-listed key
    /// and binds THIS `kem_ek` to it, so an on-path attacker cannot present
    /// an allow-listed client's public keys with its own KEM key (Verifpal
    /// finding R1, backlog B10; `formal/pqtg-relay-handshake-clientauth.vp`).
    /// A version rewritten on the path makes it fail too.
    hello_sig: Vec<u8>,
}

/// Seconds since the Unix epoch. A clock before 1970 reads as 0, which fails
/// the freshness check rather than passing it.
fn unix_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

/// What `RelayHello::hello_sig` signs: every hello field except the
/// signature, in wire order, so the version first (since `relay-7`), each
/// part length-prefixed, under the `relay/v7/hello` label
/// (`docs/KEY-SCHEDULE.md` §6).
pub fn relay_hello_digest(
    version: &str,
    client_random: &[u8; 32],
    timestamp: u64,
    kem_ek: &[u8],
    falcon_vk: &[u8],
    slh_dsa_vk: &[u8],
) -> [u8; 32] {
    kdf::hash(
        &kdf::RELAY_HELLO,
        &[
            version.as_bytes(),
            client_random,
            &timestamp.to_be_bytes(),
            kem_ek,
            falcon_vk,
            slh_dsa_vk,
        ],
    )
}

impl RelayHello {
    /// The digest the client signs, of this hello's own fields; the one
    /// place both ends compute it.
    fn digest(&self) -> [u8; 32] {
        relay_hello_digest(
            &self.version,
            &self.client_random,
            self.timestamp,
            &self.kem_ek,
            &self.falcon_vk,
            &self.slh_dsa_vk,
        )
    }

    /// Client side: sign with the identity whose keys the hello carries.
    fn sign(&mut self, identity: &PqKeyExchange) -> Result<()> {
        if identity.falcon_pk_bytes() != self.falcon_vk.as_slice() {
            return Err(anyhow!(
                "relay hello falcon_vk does not match the signing identity"
            ));
        }
        self.hello_sig = identity.sign_falcon(SignSite::RelayClientHello, &self.digest())?;
        Ok(())
    }

    /// Server side: does `hello_sig` verify under the hello's own `falcon_vk`?
    /// Meaningful only after the allow-list has accepted that key.
    fn verify_sig(&self) -> Result<bool> {
        if self.hello_sig.is_empty() {
            return Ok(false);
        }
        PqKeyExchange::verify_falcon(&self.digest(), &self.hello_sig, &self.falcon_vk)
    }
}

#[derive(Serialize, Deserialize)]
struct RelayServerHello {
    version: String,
    server_random: [u8; 32],
    falcon_vk: Vec<u8>,
    slh_dsa_vk: Vec<u8>,
    /// ML-KEM-768 ciphertext, encapsulated against the client's key.
    kem_ciphertext: Vec<u8>,
    /// Falcon-512 signature over the transcript hash, which covers every
    /// field of both hellos but this one (`relay_transcript_of`).
    transcript_sig: Vec<u8>,
}

/// What `RelayServerHello::transcript_sig` signs: the client's signed hello
/// (the parts of [`relay_hello_digest`], then the client's signature), then
/// the server hello's fields in wire order, all but the server's own
/// signature, under the `relay/v7/transcript` label (`docs/KEY-SCHEDULE.md`
/// §6). Every part is length-prefixed, so two different handshakes cannot
/// give the same transcript. Both ends call it through one function of the
/// two hellos, so that the order of the twelve parts is written in one place
/// and pinned there by the vectors.
#[allow(clippy::too_many_arguments)]
pub fn relay_transcript(
    client_version: &str,
    client_random: &[u8; 32],
    timestamp: u64,
    kem_ek: &[u8],
    client_falcon_vk: &[u8],
    client_slh_dsa_vk: &[u8],
    hello_sig: &[u8],
    server_version: &str,
    server_random: &[u8; 32],
    server_falcon_vk: &[u8],
    server_slh_dsa_vk: &[u8],
    kem_ct: &[u8],
) -> [u8; 32] {
    kdf::hash(
        &kdf::RELAY_TRANSCRIPT,
        &[
            client_version.as_bytes(),
            client_random,
            &timestamp.to_be_bytes(),
            kem_ek,
            client_falcon_vk,
            client_slh_dsa_vk,
            hello_sig,
            server_version.as_bytes(),
            server_random,
            server_falcon_vk,
            server_slh_dsa_vk,
            kem_ct,
        ],
    )
}

/// The transcript of two hellos, as both ends compute it: the client from
/// the hello it sent and the server hello it read, the server from the
/// hello it admitted and the server hello it is about to sign. It does not
/// read `server.transcript_sig`. One function at both ends, so a slip in
/// the order of the parts cannot be made the same way at both ends without
/// the known-answer test through the structs failing
/// (`kat_relay_v7_through_the_hello_structs`).
fn relay_transcript_of(hello: &RelayHello, server: &RelayServerHello) -> [u8; 32] {
    relay_transcript(
        &hello.version,
        &hello.client_random,
        hello.timestamp,
        &hello.kem_ek,
        &hello.falcon_vk,
        &hello.slh_dsa_vk,
        &hello.hello_sig,
        &server.version,
        &server.server_random,
        &server.falcon_vk,
        &server.slh_dsa_vk,
        &server.kem_ciphertext,
    )
}

/// The first field of every relay hello, client or server, of every
/// version: what each end reads before anything else in the peer's hello.
#[derive(Deserialize)]
struct HelloVersion {
    version: String,
}

/// The peer's version, read on its own before the rest of its hello. Read
/// with the lenient `bincode::deserialize`, which reads the one field it is
/// asked for and leaves the bytes after it, so a hello of any layout that
/// starts with a version string gets "relay version mismatch" rather than a
/// parse error.
fn peer_version(raw: &[u8], what: &str) -> Result<String> {
    let first: HelloVersion =
        bincode::deserialize(raw).map_err(|e| anyhow!("{what} has no version string: {e}"))?;
    Ok(first.version)
}

/// Refuse a peer of another version, before anything else in its hello is
/// looked at. The same text at both ends.
fn check_version(offered: &str) -> Result<()> {
    if offered != RELAY_VERSION {
        return Err(anyhow!(
            "relay version mismatch: peer offered {offered}, expected {RELAY_VERSION}"
        ));
    }
    Ok(())
}

/// Parse a whole hello, once its version has passed [`check_version`]:
/// strictly, so a hello with any byte after its last field is refused
/// (since `relay-7`). Fixed-size integers, the encoding `bincode::serialize`
/// writes, so an honest hello parses as before. With trailing bytes refused,
/// each hello has one byte form, and the transcript covers all of it but the
/// server's signature.
fn parse_hello<T: serde::de::DeserializeOwned>(raw: &[u8], what: &str) -> Result<T> {
    use bincode::Options;
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .deserialize(raw)
        .map_err(|e| {
            anyhow!("{what} does not parse, or has bytes after its last field; refusing: {e}")
        })
}

/// Derive one directional key: a PRF keyed by the shared secret, under the
/// direction's domain, over the transcript (backlog B3).
pub fn derive_directional_key(
    secret: &[u8; 32],
    transcript: &[u8; 32],
    dir: &kdf::Domain,
) -> [u8; 32] {
    kdf::prf(secret, dir, &[transcript])
}

/// One ratchet step: a PRF keyed by the current epoch key, under the ratchet
/// domain, over the next epoch number, the fresh ML-KEM material and the
/// physical key. Either input is empty when absent; both are empty on a
/// hash-only step. Every part is length-prefixed, so a secret in one slot can
/// never stand in for the other. Public so the published vectors can pin it.
pub fn ratchet_step(key: &[u8; 32], next_epoch: u32, fresh: &[u8], physical: &[u8]) -> [u8; 32] {
    kdf::prf(
        key,
        &kdf::RELAY_RATCHET,
        &[&next_epoch.to_be_bytes(), fresh, physical],
    )
}

/// The ratchet step that also takes what its direction draws from the
/// handshake of a switch of suite (`tunnel_switch::switch_keys`): the same
/// PRF, keyed by the current epoch key, under a domain of its own, over the
/// next epoch number, the fresh ML-KEM material, the physical key and that
/// secret. The first two are empty when absent, as in [`ratchet_step`]; the
/// secret is always there. Public so the published vectors can pin it.
pub fn ratchet_step_with_switch(
    key: &[u8; 32],
    next_epoch: u32,
    fresh: &[u8],
    physical: &[u8],
    switch: &[u8; 32],
) -> [u8; 32] {
    kdf::prf(
        key,
        &kdf::RELAY_V9_SWITCH_RATCHET,
        &[&next_epoch.to_be_bytes(), fresh, physical, switch],
    )
}

// ---------------------------------------------------------------------------
// Physical keys
// ---------------------------------------------------------------------------

/// Length of a physical key id on the wire. The id names a key; it is not
/// part of it.
pub const PHYSICAL_KEY_ID_LEN: usize = 16;

/// 32 bytes from a physical link, with the id the sender puts on the wire so
/// the receiver can find the same bytes at its end. Wiped on drop.
pub struct PhysicalKey {
    pub id: [u8; PHYSICAL_KEY_ID_LEN],
    pub key: Zeroizing<[u8; 32]>,
}

/// Where the ratchet gets physical keys: this end of a link to one peer, whose
/// two ends hold the same keys under the same ids.
///
/// An implementation must keep this contract:
/// - **Two streams, one per link end.** `next_key` draws from this end's
///   sending stream; `take_key` looks the id up in the peer's sending stream,
///   the one the peer's `next_key` draws from. The two ends' sending streams
///   never share a key. The streams follow the ends of the link, not the
///   relay roles: two nodes often hold two sessions at once, one in each role
///   (one relay client per ordered pair), and both draw on the same link.
/// - **One source per link, shared.** Every session with that peer, in either
///   role, uses the same source. `next_key` may be called from several
///   sessions at the same time and must still hand each key out only once.
/// - **Single use.** `take_key` returns a given id at most once.
/// - **Non-blocking.** Both methods run inside `seal` and `open`, at a
///   COMMIT: `next_key` on the sending side, between two reads of the
///   application's bytes, and `take_key` on the receiving side, outside the
///   lock the two directions share. [`splice_with`] runs that work on tokio's
///   blocking pool, so a slow call holds up none of the runtime's worker
///   threads; a caller of `seal` and `open` of its own runs it wherever it
///   calls them. Return `None` when no key is ready rather than wait. Both
///   run inside the COMMIT window
///   ([`CommitWindow`]), which hides how long they take as long as the work
///   at that COMMIT fits in it; past it, the time shows (an overrun, counted
///   and logged). So a source should be fast, and the window long enough for
///   its slowest call, times one more than the windows that may be open at
///   once ([`DEFAULT_COMMIT_SLOTS`]) if the source runs its calls one at a
///   time. A source that hands keys out of memory costs little.
///   The pad (`crate::physical_pad`) erases each key on disk, a write and an
///   `fsync`, one at a time: `take_key` does that before it returns, and
///   `next_key` takes from a pool the pad keeps filled ahead of need, each
///   key erased before it enters, so it does no disk work unless the pool is
///   empty, as it is at the first draw after a start. A source
///   fed over the network (an ETSI GS QKD 014 key manager, say) has to keep a
///   local pool filled ahead of need; note that an ETSI 014 slave can fetch a
///   key only after it learns the id, so the receiving end's pool must be
///   filled by ids it learned earlier, not by the COMMIT itself.
pub trait PhysicalKeySource: Send + Sync {
    /// Sender: the next unused key of this end's sending stream, or `None`
    /// when none is ready.
    fn next_key(&self) -> Option<PhysicalKey>;
    /// Receiver: the key the peer named, from the peer's sending stream,
    /// removed so it cannot be used again, or `None` when this end does not
    /// hold it.
    fn take_key(&self, id: &[u8; PHYSICAL_KEY_ID_LEN]) -> Option<Zeroizing<[u8; 32]>>;
}

/// What a session does with physical keys. Nothing on the wire negotiates
/// it, so both ends must be configured alike. On a mismatch the session ends
/// at the first record one end refuses: an Off end refuses any COMMIT naming a
/// physical key, so Preferred against Off fails as soon as the Preferred end
/// has a key ready.
///
/// When receiving, in every policy, a COMMIT naming a key this end does not
/// hold is refused and the session ends. Preferred's fallback is the
/// sender's only.
///
/// Each end's policy governs only what that end accepts. A direction keeps
/// its integrity against a live ML-KEM break only if its receiver is
/// Required, so the session needs Required at both ends. A Required end
/// paired with a Preferred end that always has keys ready is never detected:
/// nothing either end sends is refused, but the direction toward the
/// Preferred end is only as strong as Preferred.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PhysicalKeyPolicy {
    /// No physical keys. Each direction still opens with a COMMIT, without
    /// one, so an Off session looks on the wire like any other; that step
    /// takes no fresh input unless the peer's offer arrived first, so the
    /// data after it rests on the handshake key, as epoch 0 data did before
    /// `relay-6`. A COMMIT naming a physical key is refused.
    #[default]
    Off,
    /// Use a physical key whenever one is ready: in the opening COMMIT, which
    /// closes epoch 0 before any data, and at every later boundary. With none
    /// ready at the start, the opening COMMIT goes without one and the data
    /// after it rests on ML-KEM alone; with none at a later boundary, the
    /// step goes without one. Both are logged at WARN.
    /// The receiver also accepts COMMITs without a physical key.
    /// So when a key was ready at the start, Preferred protects recorded data
    /// against a later ML-KEM break, but not the session's integrity against a
    /// break during it: whoever
    /// holds the handshake key then can forge a COMMIT without a physical key
    /// and inject records the receiver takes for the peer's. Data the honest
    /// sender sealed after its own physical COMMIT stays unreadable.
    Preferred,
    /// Never seal or accept data under an epoch key that did not absorb a
    /// physical key. The sender fails closed when no key is ready. The
    /// receiver refuses any COMMIT without a physical key (a downgrade), and in
    /// epoch 0 accepts nothing but the opening COMMIT with a physical key and
    /// a data length of 0.
    Required,
}

// ---------------------------------------------------------------------------
// Framed record I/O
// ---------------------------------------------------------------------------

/// Disable Nagle's algorithm on a relay socket.
///
/// Each record is written as a length prefix followed by a payload. With Nagle
/// enabled, the second write waits for an ACK that the peer's delayed-ACK timer
/// is holding, which stalls small records by tens of milliseconds. Measured on a
/// 16 ms link: p50 round trip fell from 137 ms to the numbers in
/// `docs/BENCHMARKS-2026-09-08.md` once this was set.
///
/// A relay carrying consensus votes moves many small records, so this matters
/// more here than raw throughput does.
/// Keepalive is applied here too, for the reason given at [`KEEPALIVE_IDLE`],
/// and on Linux the limit for a link that dies with data in flight
/// ([`DEAD_LINK_TIMEOUT`]). All three settings are best effort: a socket that
/// refuses them still works, it is just slower or slower to notice a death,
/// so a failure is logged and not propagated.
fn configure_socket(stream: &TcpStream, who: &str) {
    if let Err(e) = stream.set_nodelay(true) {
        warn!("relay: could not disable Nagle on the {who} socket: {e}");
    }

    let keepalive = TcpKeepalive::new()
        .with_time(KEEPALIVE_IDLE)
        .with_interval(KEEPALIVE_INTERVAL)
        .with_retries(KEEPALIVE_RETRIES);
    if let Err(e) = SockRef::from(stream).set_tcp_keepalive(&keepalive) {
        warn!("relay: could not enable TCP keepalive on the {who} socket: {e}");
    }

    #[cfg(target_os = "linux")]
    if let Err(e) = SockRef::from(stream).set_tcp_user_timeout(Some(DEAD_LINK_TIMEOUT)) {
        warn!("relay: could not set the dead-link limit on the {who} socket: {e}");
    }
}

async fn write_len_prefixed<W>(w: &mut W, payload: &[u8]) -> Result<()>
where
    W: AsyncWriteExt + Unpin,
{
    w.write_all(&(payload.len() as u32).to_be_bytes()).await?;
    w.write_all(payload).await?;
    w.flush().await?;
    Ok(())
}

async fn read_len_prefixed<R>(r: &mut R, max: usize) -> Result<Vec<u8>>
where
    R: AsyncReadExt + Unpin,
{
    let mut len_buf = [0u8; 4];
    r.read_exact(&mut len_buf).await?;
    let len = u32::from_be_bytes(len_buf) as usize;
    if len > max {
        return Err(anyhow!("frame of {len} bytes exceeds the {max} byte limit"));
    }
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf).await?;
    Ok(buf)
}

// ---------------------------------------------------------------------------
// Directional cipher
// ---------------------------------------------------------------------------

/// What one endpoint's two directions share so the ratchet can take fresh
/// key material (backlog B11): the peer's valid offers this end holds and has
/// not used (used by `send` at its next epoch boundaries), the keys behind
/// this end's own valid offers that the peer has not used (used by `recv`
/// when the peer commits), whether `send` owes the peer a new offer, and
/// which offer slots its next data records carry. Locked briefly a few times
/// per record (to read the policy, to settle a data record's slots, and at
/// epoch boundaries), never per data byte.
///
/// # Offer slots (`relay-7`)
///
/// Offers travel opposite to the COMMIT that uses them. In `relay-5` an
/// offer went out only after a COMMIT that had used the last one, so the
/// sizes showed which COMMITs used ML-KEM; since `relay-6` the slot, not the
/// offer, follows the schedule. A data record is any record that is not a
/// COMMIT, and only data records carry slots.
///
/// - The first data record of each direction carries two slots, both
///   holding an offer: the first offer, then the spare
///   (`REC_DATA_TWO_OFFERS`). If the record due to carry them is a COMMIT,
///   they wait for the record after it. A COMMIT of the peer's opened before
///   that record shares its two slots.
/// - After that, slots come as in `relay-6`. The end that opens a COMMIT of
///   the peer's, other than the peer's opening COMMIT, puts one slot in its
///   next data record. COMMITs opened before that record share the slot. A
///   slot due when the next record is a COMMIT waits for the record after
///   it.
/// - The spare stays valid only if the peer's opening COMMIT used the first
///   offer: the outcome of the opening race that left the epoch 1 to 2 change
///   of `relay-6` without fresh ML-KEM material. Both ends know this from the
///   same fact. The offering end learns it when it opens the peer's opening
///   COMMIT: without the KEM flag, it drops the spare and wipes the key
///   behind it, at once, or as soon as it makes that key if it has not sealed
///   its first data record yet. The committing end knows it from its own
///   order of events: if it opens the peer's first data record after sealing
///   its own opening COMMIT, it keeps only the first offer, since its opening
///   COMMIT could only have used an offer from that record.
/// - A slot after the first data record holds an offer when one is owed, and
///   zeros otherwise. An end owes an offer once a COMMIT with the KEM flag
///   has used the last of its valid offers.
/// - A COMMIT with the KEM flag uses the oldest valid offer its sender holds,
///   and its receiver decapsulates under the key behind the oldest of its own
///   valid offers: the k-th COMMIT with the KEM flag that an end receives in
///   a direction belongs to the k-th valid offer it sent. Each direction is
///   one TCP stream, and the receiver accepts only the next nonce, so both
///   ends see the same order of offers and of COMMITs; no record names its
///   offer.
/// - An end settles what a COMMIT of the peer's makes due as soon as the
///   COMMIT has passed its checks, before it takes a physical key or
///   decapsulates ([`DirectionalCipher::open`]), so the time those take never
///   moves the slot.
///
/// So at most two valid offers are outstanding in a direction, and the
/// offering end holds two keys only from its first data record until it
/// opens the peer's opening COMMIT, in both outcomes of the race: without the
/// KEM flag, that COMMIT makes the spare void and its key is wiped; with it,
/// that COMMIT used the first offer, and the spare, the one key left, waits
/// for the peer's epoch 1 to 2 COMMIT. (The committing end likewise holds two
/// offers of the peer's only from opening the peer's first data record until
/// it seals its own opening COMMIT.) A receiver
/// refuses a record that breaks this schedule before using any of it: two
/// offers anywhere but in the first data record of a direction, a first data
/// record without two offers, an offer that would make this end hold more
/// than two of the peer's, and a COMMIT with the KEM flag when this end has
/// no valid offer outstanding.
///
/// An end's two directions run on different tasks, so two pairs of steps
/// each sit in one critical section of this lock. Sealing the opening
/// COMMIT takes the oldest offer held and marks the opening COMMIT sealed
/// together, and opening the peer's first data record reads that mark and
/// keeps the offers together. Sealing the first data record reads whether
/// the peer's opening COMMIT carried the KEM flag and keeps the keys
/// together, and opening the peer's opening COMMIT records that flag and
/// drops the spare's key together. Otherwise the two ends could disagree
/// about the spare, or a spare kept just after its drop was decided would
/// stay held for good, so that no offer would ever be owed again in that
/// direction.
///
/// # Stopping
///
/// Once a direction has changed the offer accounting for a record (taken a
/// slot, an offer or a key, or made one), an error on that record ends the
/// direction for good, and every later `seal` or `open` on it fails at once
/// ([`DirectionalCipher::seal`], [`DirectionalCipher::open`]): a caller that
/// retried would otherwise use the next offer or key for a record made for
/// the one before, and the two ends would part. A receiving direction that
/// stops, or is dropped, wipes the keys behind this end's offers, and this
/// end owes nothing more. From then on every key made for a slot is wiped at
/// once, so no slot sealed after the stop carries an offer this end can use:
/// the first data record, if still to come, carries two real offers whose
/// keys are gone; a later slot goes out as zeros, except one whose seal had
/// already found an offer owed just before the stop, which carries a real
/// offer whose key is wiped at once. The record sizes and the ML-KEM work
/// stay as they were.
///
/// # Constant ML-KEM work
///
/// The link also holds the session's throwaway ML-KEM key pair and one
/// ciphertext to it ([`ThrowawayKem`]), made once per session, so that both
/// directions spend the same ML-KEM work whatever a step carries: every slot
/// costs one key generation, filled or empty, so the first data record costs
/// two, the spare's included even when it is void at once; every COMMIT
/// sealed costs one encapsulation, to the peer's offer or else to the
/// throwaway key; and every COMMIT opened costs one decapsulation, the real
/// one or else the throwaway ciphertext under the throwaway key. What the
/// throwaway work produces is wiped and goes nowhere: not into a key, not
/// into the offers either end holds or the offer accounting, and not onto
/// the wire, where unused fields stay all zeros.
pub struct RekeyLink {
    /// The peer's valid offers this end holds and has not used, oldest
    /// first: at most two. Each with its key encapsulation.
    peer_offers: VecDeque<(KemAlg, Vec<u8>)>,
    /// The keys behind this end's valid offers that the peer has not used,
    /// oldest first: at most two.
    my_offers: VecDeque<EphemeralKemKey>,
    /// This end owes the peer a new offer in its next slot: false at the
    /// start (the first data record's two offers are not owed, they are
    /// always sent), true once a COMMIT with the KEM flag has used the last
    /// of this end's valid offers.
    offer_owed: bool,
    /// A slot is due in the next data record after the first: false at the
    /// start, set by every COMMIT this end opens after the peer's opening one.
    slot_due: bool,
    /// The first data record, with its two offers, is still to come.
    first_record: bool,
    /// This end has sealed its opening COMMIT.
    opening_sealed: bool,
    /// Once this end has opened the peer's opening COMMIT: whether it carried
    /// the KEM flag, that is, whether it used this end's first offer.
    peer_opening_kem: Option<bool>,
    /// This end's receiving direction has stopped or been dropped: the keys
    /// behind its offers are wiped, and no more are kept.
    receiving_stopped: bool,
    /// Where this endpoint's physical keys come from, and what it insists on
    /// (`RelaySession::use_physical_keys`). Shared by both directions; each
    /// direction asks the source for its own stream. None and Off until set.
    physical: Option<Arc<dyn PhysicalKeySource>>,
    physical_policy: PhysicalKeyPolicy,
    /// The session's throwaway ML-KEM key pair and ciphertext (see "Constant
    /// ML-KEM work" above). Each direction keeps a handle, so neither needs
    /// this lock to use it.
    throwaway: Throwaways,
    /// The sizes of the session's offer slots and ciphertext field.
    layout: Layout,
    /// The key encapsulation of the offers this end makes now, and of those
    /// the peer makes now: each is its direction's ([`Layout`]), written by
    /// that direction alone, when it takes the secret of a switch of suite.
    /// The opposite direction reads it for its throwaway work.
    sending_kem: KemAlg,
    receiving_kem: KemAlg,
}

/// A session's throwaway key pairs: one of ML-KEM-768 always, and one of
/// ML-KEM-1024 in a session that can use that size ([`Layout::WIDE`]).
#[derive(Clone)]
struct Throwaways {
    k768: Arc<ThrowawayKem>,
    k1024: Option<Arc<ThrowawayKem>>,
}

impl Throwaways {
    /// The throwaway key pair of `kem`. A session holds one of every key
    /// encapsulation it can use, so the refusal is never met.
    fn of(&self, kem: KemAlg) -> Result<&ThrowawayKem> {
        match kem {
            KemAlg::MlKem768 => Ok(&self.k768),
            KemAlg::MlKem1024 => self.k1024.as_deref().ok_or_else(|| {
                anyhow!("relay: this session holds no throwaway key of ML-KEM-1024")
            }),
        }
    }
}

/// Most valid offers of one end that are ever outstanding in a direction
/// (see [`RekeyLink`], "Offer slots").
const MAX_VALID_OFFERS: usize = 2;

impl RekeyLink {
    /// A fresh link, shared by the two directions of one endpoint. Its first
    /// data record, on its sending direction, carries two offers; nothing is
    /// owed and no slot is due before that. Makes the session's throwaway
    /// ML-KEM key pair and ciphertext, which fails only if the random source
    /// does.
    pub fn new() -> Result<Arc<Mutex<Self>>> {
        Self::new_with(Layout::NARROW, KemAlg::MlKem768)
    }

    /// [`Self::new`] for a tunnel that takes switches of suite and opened
    /// under a suite whose key encapsulation is `kem`: the wide layout,
    /// both directions on `kem`, and a throwaway key pair of each size
    /// ([`Layout`]).
    fn new_switching(kem: KemAlg) -> Result<Arc<Mutex<Self>>> {
        Self::new_with(Layout::WIDE, kem)
    }

    fn new_with(layout: Layout, kem: KemAlg) -> Result<Arc<Mutex<Self>>> {
        let k1024 = if layout == Layout::WIDE {
            Some(Arc::new(
                ThrowawayKem::new_of(KemAlg::MlKem1024)
                    .context("relay: the session's throwaway ML-KEM-1024 key")?,
            ))
        } else {
            None
        };
        Ok(Arc::new(Mutex::new(Self {
            peer_offers: VecDeque::with_capacity(MAX_VALID_OFFERS),
            my_offers: VecDeque::with_capacity(MAX_VALID_OFFERS),
            offer_owed: false,
            slot_due: false,
            first_record: true,
            opening_sealed: false,
            peer_opening_kem: None,
            receiving_stopped: false,
            physical: None,
            physical_policy: PhysicalKeyPolicy::Off,
            throwaway: Throwaways {
                k768: Arc::new(
                    ThrowawayKem::new().context("relay: the session's throwaway ML-KEM key")?,
                ),
                k1024,
            },
            layout,
            sending_kem: kem,
            receiving_kem: kem,
        })))
    }

    /// This end's receiving direction has stopped or been dropped: wipe the
    /// keys behind this end's offers (each `EphemeralKemKey` wipes its
    /// decapsulation key when it drops), owe nothing more, and keep no key
    /// made for a slot from now on.
    fn stop_receiving(&mut self) {
        self.receiving_stopped = true;
        self.offer_owed = false;
        self.my_offers.clear();
    }
}

/// One direction of a relay session: its own AES-256-GCM key and its own nonce
/// counter, owned outright by whichever task uses it.
///
/// # Rekey without a round trip
///
/// qssh's in-band rekey injects a negotiation into the same stream the
/// forwarder is reading. Its own source says so: "in-band rekey races the
/// forwarding reader and desyncs" (`client.rs:120`). That race is why 508 of
/// 508 production rekeys failed, and why their fallback was to drop the
/// connection and reconnect instead.
///
/// This ratchets instead. Every `REKEY_EVERY_RECORDS` records the sender marks
/// the last record of the epoch as a COMMIT and both ends derive the next epoch
/// key right after it, deterministically. There is no negotiation and no
/// acknowledgement: the marker is a type byte inside an ordinary, sequenced,
/// authenticated record, so there is nothing to race and nothing that can
/// desynchronise. Since `relay-3` the commit also carries an ML-KEM
/// encapsulation against a key the peer offered earlier in the stream, and
/// the shared secret enters the next epoch key: a key recovered in epoch N
/// then yields neither the epochs before N (one-way hash) nor the epochs after
/// it (fresh material). Since `relay-5` a COMMIT can also name a physical key
/// (see [`PhysicalKeySource`]), which enters the step the same way. If neither
/// an offer nor a physical key is in hand at the boundary the step is
/// hash-only, logged at WARN, and only the backward guarantee holds for that
/// epoch. Nonces carry the epoch in their top four bytes, so a counter that
/// restarts each epoch can never repeat a nonce under the same key.
///
/// Since `relay-6` every direction starts with the opening COMMIT
/// ([`Self::seal_opening_commit`]), so epoch 0 holds exactly that one record,
/// and every record is padded ([`padded_data_len`]). Since `relay-7` the
/// first data record of every direction carries two offers ([`RekeyLink`]),
/// and a direction stops for good after an error that came once it had
/// changed the offer accounting ([`RekeyLink`], "Stopping").
pub struct DirectionalCipher {
    /// Whether this cipher seals what its end sends or opens what it
    /// receives, set by the session constructor. A receiving cipher that is
    /// dropped wipes the keys behind its end's offers ([`RekeyLink`],
    /// "Stopping").
    role: Role,
    /// Receiving: this direction has opened the peer's first data record,
    /// the one with two offers.
    opened_first_data: bool,
    /// An error came after this direction had changed the offer accounting
    /// for a record, so every later `seal` or `open` fails at once.
    stopped: bool,
    /// The tunnel's binding, when it was opened to take the messages of a
    /// switch of suite ([`RelaySession::from_wire4_switching`]); without
    /// one this direction seals no such message and refuses any it is sent.
    /// Both directions of an end hold the same. Wiped on drop.
    switch_binding: Option<[u8; 32]>,
    /// On such a tunnel: where this end leaves what each direction takes
    /// from the handshake of a switch (`tunnel_switch::KeySlot`). Both
    /// directions of an end share it.
    switch_keys: Option<crate::tunnel_switch::KeySlot>,
    /// Steps of this direction that took the secret of a switch of suite,
    /// and whether the last step did. Telemetry and tests.
    switch_ratchets: u32,
    last_ratchet_switch: bool,
    /// Tests only: make the next encapsulation fail, as a failing random
    /// source would, after the COMMIT has taken its offer.
    #[cfg(test)]
    fail_next_encapsulation: bool,
    /// Tests only: hold the sealing side at a point of `seal_record`.
    #[cfg(test)]
    pause: Option<Pause>,
    /// Tests only: the serial number of every offer key this direction
    /// made, in order (`crate::crypto::kem_keys`).
    #[cfg(test)]
    made_keys: Vec<u64>,
    /// The record cipher under the current epoch key. The provider holds it
    /// (`src/provider.rs`).
    cipher: AeadKey,
    /// Current epoch key, retained to derive the next one; zeroized on ratchet.
    key: [u8; 32],
    /// Where this direction stands: its ratchet generation (the epoch) and
    /// the records sealed or opened in it, which together are the nonce.
    /// Its two numbers move only through `src/relay_position.rs`, which
    /// Verus checks: a record is sealed or opened only at the position's
    /// own nonce, and the position only moves forward.
    position: Position,
    /// Sender policy: records per epoch. The receiver follows the COMMIT
    /// markers instead, so only the sender's value matters on the wire.
    records_per_epoch: u64,
    /// Shared with the opposite direction of the same endpoint.
    link: Arc<Mutex<RekeyLink>>,
    /// Telemetry: how the epochs so far were entered. A step with both inputs
    /// counts in `kem_ratchets` and in `physical_ratchets`; `hash_only` counts
    /// steps with neither.
    kem_ratchets: u32,
    physical_ratchets: u32,
    hash_only_ratchets: u32,
    last_ratchet_kem: bool,
    last_ratchet_physical: bool,
    /// Telemetry: offer slots sealed, holding an offer and empty.
    offers_sent: u32,
    empty_slots_sent: u32,
    /// The session's throwaway ML-KEM key pair and ciphertext, shared with
    /// the link ([`RekeyLink`], "Constant ML-KEM work").
    throwaway: Throwaways,
    /// The sizes of the session's offer slots and ciphertext field.
    layout: Layout,
    /// The key encapsulation of the offers this direction carries
    /// ([`Layout`]): ML-KEM-768 in every session but a tunnel that takes
    /// switches of suite, where it is the suite's.
    kem: KemAlg,
    /// Telemetry and tests: ML-KEM operations run by this direction, real
    /// and throwaway alike.
    kem_keygens: u32,
    kem_encapsulations: u32,
    kem_decapsulations: u32,
    /// Those of them that were ML-KEM-1024.
    kem_1024: (u32, u32, u32),
    /// The key encapsulation whose shared secret the last step absorbed,
    /// if it absorbed one.
    last_ratchet_kem_alg: Option<KemAlg>,
}

/// Which way a [`DirectionalCipher`] carries records.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Role {
    /// It seals what its end sends.
    Sending,
    /// It opens what its end receives.
    Receiving,
}

/// Tests only: a point in `seal_record` where a test holds the sealing side
/// while the other direction of the same end acts, to test the two
/// decisions [`RekeyLink`] makes in one critical section each. The holds of
/// `lock_steps` reach every lock step of either side.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PausePoint {
    /// The first data record: after its two key generations, before the
    /// critical section that keeps their keys.
    FirstRecordKeep,
    /// The opening COMMIT: before the critical section that takes the
    /// oldest offer held.
    OpeningTake,
}

/// Tests only: where to hold the sealing side, how it says it got there,
/// and how it learns to go on.
#[cfg(test)]
struct Pause {
    at: PausePoint,
    reached: std::sync::mpsc::Sender<()>,
    resume: std::sync::mpsc::Receiver<()>,
}

/// Tests only: a hold on one thread, taken just before a given acquisition
/// of the link lock. Every seal and every open takes the link lock only
/// through [`DirectionalCipher::lock_link`], which calls [`before_lock`]
/// first. A test sets a hold on the thread that seals or opens, so that the
/// other direction of the same end can act between any two critical
/// sections of that one seal or open, or after its last. Only the thread
/// that set the hold is held, so the tests running beside it in the same
/// process are not.
///
/// [`before_lock`]: lock_steps::before_lock
#[cfg(test)]
mod lock_steps {
    use std::cell::RefCell;
    use std::sync::mpsc::{Receiver, Sender};

    /// Hold before the `at`-th acquisition from the moment the hold was
    /// set (from 1); `seen` counts the acquisitions so far.
    struct Hold {
        at: usize,
        seen: usize,
        reached: Sender<()>,
        resume: Receiver<()>,
    }

    thread_local! {
        static HOLD: RefCell<Option<Hold>> = const { RefCell::new(None) };
    }

    /// Hold this thread just before its `at`-th acquisition of the link
    /// lock from now on: say so on `reached`, then wait on `resume`.
    pub(super) fn hold_at(at: usize, reached: Sender<()>, resume: Receiver<()>) {
        HOLD.with(|h| {
            *h.borrow_mut() = Some(Hold {
                at,
                seen: 0,
                reached,
                resume,
            })
        });
    }

    /// Take the hold off this thread: whether the thread was held.
    pub(super) fn release() -> bool {
        HOLD.with(|h| h.borrow_mut().take()).is_none()
    }

    /// Called just before every acquisition of the link lock, while no
    /// guard of it is held.
    pub(super) fn before_lock() {
        let due = HOLD.with(|h| {
            let mut h = h.borrow_mut();
            let hold = h.as_mut()?;
            hold.seen += 1;
            if hold.seen == hold.at {
                h.take()
            } else {
                None
            }
        });
        if let Some(hold) = due {
            let _ = hold.reached.send(());
            let _ = hold.resume.recv();
        }
    }
}

/// The relay's words for a step its position refused
/// (`src/relay_position.rs`).
fn position_refusal(refused: Refused) -> anyhow::Error {
    match refused {
        Refused::Sealing => anyhow!("relay record encryption failed"),
        Refused::OutOfSequence => {
            anyhow!("relay record out of sequence: replay or reordering rejected")
        }
        Refused::NotAuthentic => anyhow!("relay record authentication failed"),
        Refused::EpochExhausted => {
            anyhow!("ratchet epoch exhausted; the session must be re-established")
        }
        Refused::CounterExhausted => {
            anyhow!("relay record counter exhausted; the session must be re-established")
        }
    }
}

impl DirectionalCipher {
    fn new(key: &[u8; 32], link: Arc<Mutex<RekeyLink>>, role: Role) -> Self {
        let cipher = provider::current().aead_key(key);
        let (throwaway, layout, kem) = {
            let link = link.lock().unwrap_or_else(|p| p.into_inner());
            let kem = match role {
                Role::Sending => link.sending_kem,
                Role::Receiving => link.receiving_kem,
            };
            (link.throwaway.clone(), link.layout, kem)
        };
        Self {
            role,
            opened_first_data: false,
            stopped: false,
            switch_binding: None,
            switch_keys: None,
            switch_ratchets: 0,
            last_ratchet_switch: false,
            #[cfg(test)]
            fail_next_encapsulation: false,
            #[cfg(test)]
            pause: None,
            #[cfg(test)]
            made_keys: Vec::new(),
            cipher,
            key: *key,
            position: Position::start(),
            records_per_epoch: REKEY_EVERY_RECORDS,
            link,
            kem_ratchets: 0,
            physical_ratchets: 0,
            hash_only_ratchets: 0,
            last_ratchet_kem: false,
            last_ratchet_physical: false,
            offers_sent: 0,
            empty_slots_sent: 0,
            throwaway,
            layout,
            kem,
            kem_keygens: 0,
            kem_encapsulations: 0,
            kem_decapsulations: 0,
            kem_1024: (0, 0, 0),
            last_ratchet_kem_alg: None,
        }
    }

    /// The key encapsulation of the offers this direction carries now.
    #[allow(dead_code)]
    pub fn key_encapsulation(&self) -> KemAlg {
        self.kem
    }

    /// The key encapsulation whose shared secret the most recent step
    /// absorbed, if it absorbed one. Telemetry and tests.
    #[allow(dead_code)]
    pub fn last_ratchet_key_encapsulation(&self) -> Option<KemAlg> {
        self.last_ratchet_kem_alg
    }

    /// Those of [`Self::ml_kem_operations`] that were ML-KEM-1024.
    #[allow(dead_code)]
    pub fn ml_kem_1024_operations(&self) -> (u32, u32, u32) {
        self.kem_1024
    }

    /// ML-KEM operations this direction has run, real and throwaway alike:
    /// (key generations, encapsulations, decapsulations). One key generation
    /// per offer slot, filled or empty, so two for the first data record;
    /// one encapsulation per COMMIT sealed; one decapsulation per COMMIT
    /// opened. Telemetry and tests.
    #[allow(dead_code)]
    pub fn ml_kem_operations(&self) -> (u32, u32, u32) {
        (
            self.kem_keygens,
            self.kem_encapsulations,
            self.kem_decapsulations,
        )
    }

    /// One ML-KEM key generation, for an offer slot, filled or empty, of
    /// this direction's key encapsulation.
    fn kem_keygen(&mut self) -> Result<EphemeralKemKey> {
        self.kem_keygens += 1;
        if self.kem == KemAlg::MlKem1024 {
            self.kem_1024.0 += 1;
        }
        let key =
            EphemeralKemKey::new_of(self.kem).context("relay: ML-KEM keygen for an offer slot")?;
        #[cfg(test)]
        self.made_keys.push(key.serial());
        Ok(key)
    }

    /// One ML-KEM encapsulation, for a COMMIT: to `ek`, the peer's offer or
    /// the throwaway key, a key of `kem`.
    fn kem_encapsulate(&mut self, kem: KemAlg, ek: &[u8]) -> Result<(Vec<u8>, [u8; 32])> {
        self.kem_encapsulations += 1;
        if kem == KemAlg::MlKem1024 {
            self.kem_1024.1 += 1;
        }
        #[cfg(test)]
        if std::mem::take(&mut self.fail_next_encapsulation) {
            return Err(anyhow!("relay: ML-KEM encapsulation failed (test hook)"));
        }
        encapsulate_to_of(kem, ek)
    }

    /// Refuse at once on a direction that has stopped ([`RekeyLink`],
    /// "Stopping").
    fn refuse_if_stopped(&self) -> Result<()> {
        if self.stopped {
            return Err(anyhow!(
                "relay: this direction stopped after an earlier error"
            ));
        }
        Ok(())
    }

    /// Tests only: if the test asked to hold this side at `at`, say so and
    /// wait until it says to go on (once).
    #[cfg(test)]
    fn pause_point(&mut self, at: PausePoint) {
        if self.pause.as_ref().is_some_and(|p| p.at == at) {
            let pause = self.pause.take().expect("checked above");
            let _ = pause.reached.send(());
            let _ = pause.resume.recv();
        }
    }

    /// One ML-KEM decapsulation, for a COMMIT: the real one under the key
    /// behind our offer when `real` holds it and its ciphertext, otherwise
    /// the throwaway ciphertext under the throwaway key, wiped at once. A
    /// zero-filled ciphertext field never comes here. The throwaway work is
    /// of `in_place_of`, the key encapsulation the real work would have had.
    fn kem_decapsulate(
        &mut self,
        real: Option<(EphemeralKemKey, &[u8])>,
        in_place_of: KemAlg,
    ) -> Result<Option<[u8; 32]>> {
        self.kem_decapsulations += 1;
        let kem = real.as_ref().map_or(in_place_of, |(dk, _)| dk.kem());
        if kem == KemAlg::MlKem1024 {
            self.kem_1024.2 += 1;
        }
        match real {
            Some((dk, ct)) => dk.decapsulate(ct).map(Some),
            None => self
                .throwaway
                .of(kem)?
                .decapsulate_and_discard()
                .map(|()| None),
        }
    }

    /// Current ratchet generation. Exposed for tests and telemetry.
    pub fn epoch(&self) -> u32 {
        self.position.epoch()
    }

    /// Tests only: records sealed or opened in this epoch.
    #[cfg(test)]
    fn nonce_counter(&self) -> u64 {
        self.position.counter()
    }

    /// Tests only: put this direction at a position chosen by hand, to forge
    /// a record or to stand in an epoch without going through its COMMITs.
    #[cfg(test)]
    fn set_position(&mut self, epoch: u32, counter: u64) {
        self.position = Position::at(epoch, counter);
    }

    /// Whether the next record this direction seals is a COMMIT: the
    /// opening COMMIT, or the last record of an epoch.
    fn next_seal_commits(&self) -> bool {
        self.epoch() == 0 || self.position.counter() + 1 >= self.records_per_epoch
    }

    /// Epochs entered with fresh ML-KEM material, and with no fresh input at
    /// all. Telemetry and tests; the binary logs the last step instead, hence
    /// the bin-side allow.
    #[allow(dead_code)]
    pub fn ratchet_counts(&self) -> (u32, u32) {
        (self.kem_ratchets, self.hash_only_ratchets)
    }

    /// Epochs entered with the secret of a switch of suite. Telemetry and
    /// tests.
    #[allow(dead_code)]
    pub fn switch_ratchets(&self) -> u32 {
        self.switch_ratchets
    }

    /// Epochs entered with a physical key. Telemetry and tests.
    #[allow(dead_code)]
    pub fn physical_ratchets(&self) -> u32 {
        self.physical_ratchets
    }

    /// Whether the most recent ratchet absorbed fresh material of either kind.
    #[allow(dead_code)]
    pub fn last_ratchet_fresh(&self) -> bool {
        self.last_ratchet_kem || self.last_ratchet_physical
    }

    /// What the most recent ratchet absorbed: (ML-KEM material, physical key).
    pub fn last_ratchet_inputs(&self) -> (bool, bool) {
        (self.last_ratchet_kem, self.last_ratchet_physical)
    }

    /// Offer slots this direction has sealed: (holding an offer, empty). Both
    /// look the same on the wire. The first data record counts two offers,
    /// the spare included, even when its key was wiped at once. Telemetry and
    /// tests.
    #[allow(dead_code)]
    pub fn offer_slots_sent(&self) -> (u32, u32) {
        (self.offers_sent, self.empty_slots_sent)
    }

    fn physical_policy(&self) -> PhysicalKeyPolicy {
        self.lock_link().physical_policy
    }

    /// Sender side, at a boundary: the physical key this COMMIT will carry,
    /// as the policy decides. Runs before anything else about the COMMIT is
    /// decided, so a fail-closed refusal leaves the session untouched (the
    /// peer's offer included). The source is called outside the link lock.
    fn physical_key_for_commit(&self, opening: bool) -> Result<Option<PhysicalKey>> {
        let (source, policy) = {
            let link = self.lock_link();
            (link.physical.clone(), link.physical_policy)
        };
        if policy == PhysicalKeyPolicy::Off {
            return Ok(None);
        }
        match (source.and_then(|s| s.next_key()), policy) {
            (Some(key), _) => Ok(Some(key)),
            (None, PhysicalKeyPolicy::Required) => Err(anyhow!(
                "relay: no physical key ready for epoch {} and the policy requires one; \
                 closing rather than ratcheting without it",
                self.epoch().saturating_add(1)
            )),
            (None, _) if opening => {
                warn!(
                    "relay: no physical key ready at the start; under the Preferred policy the \
                     opening COMMIT goes without one, and the data after it rests on ML-KEM alone"
                );
                Ok(None)
            }
            (None, _) => {
                warn!(
                    "relay: no physical key ready for epoch {}; ratcheting without one",
                    self.epoch().saturating_add(1)
                );
                Ok(None)
            }
        }
    }

    /// Receiver side, before anything else about a record is acted on: what
    /// the policy refuses. Epoch 0 holds the opening COMMIT and nothing else,
    /// under every policy, and that COMMIT carries no data (a data length of
    /// 0); under Required it must also carry a physical key, since epoch 0
    /// rests on the handshake key alone. Later, Required refuses any COMMIT
    /// without a physical key. Checked before any key or offer is taken, so a
    /// refused record costs nothing.
    fn refused_by_policy(&self, body: &Body<'_>, policy: PhysicalKeyPolicy) -> Result<()> {
        let required = policy == PhysicalKeyPolicy::Required;
        match body {
            Body::Data { .. } if self.epoch() == 0 => Err(anyhow!(
                "relay: a data record in epoch 0 refused: every direction opens with a COMMIT"
            )),
            Body::Commit { data, .. } if self.epoch() == 0 && !data.is_empty() => Err(anyhow!(
                "relay: an opening COMMIT carrying data refused: epoch 0 carries no data"
            )),
            Body::Commit {
                physical_id: None, ..
            } if required && self.epoch() == 0 => Err(anyhow!(
                "relay: an opening COMMIT without a physical key refused: the policy is \
                 Required, so epoch 0 must close with one"
            )),
            Body::Commit {
                physical_id: None, ..
            } if required => Err(anyhow!(
                "relay COMMIT without a physical key refused: the policy is Required \
                 (downgrade)"
            )),
            _ => Ok(()),
        }
    }

    /// Sender side, for a data record after the first: the offer slot it
    /// carries, if one is due. `Some(true)` when the slot holds an offer
    /// (one is owed), `Some(false)` when it holds zeros. Taking it clears
    /// both, under one lock, so the opposite direction never sees half the
    /// change.
    fn take_due_slot(&self) -> Option<bool> {
        let mut link = self.lock_link();
        if !std::mem::take(&mut link.slot_due) {
            return None;
        }
        Some(std::mem::take(&mut link.offer_owed))
    }

    /// Sender side: an offer slot holding `key`'s encapsulation key, and
    /// zeros after it where the slot is wider than the key ([`Layout`]).
    fn push_offer(&self, body: &mut Vec<u8>, key: &EphemeralKemKey) {
        let end = body.len() + self.layout.slot_len;
        body.extend_from_slice(&key.ek_bytes);
        body.resize(end, 0);
    }

    /// Sender side: keep the key behind an offer this record carries, as the
    /// newest of this end's valid offers, unless the receiving direction has
    /// stopped, in which case it is dropped, and so wiped, at once.
    fn keep_offer_key(&self, key: EphemeralKemKey) {
        let mut link = self.lock_link();
        if !link.receiving_stopped {
            link.my_offers.push_back(key);
        }
    }

    /// Sender side, the first data record: its two offer slots, the first
    /// offer then the spare, each from a key generation of its own, made
    /// first and outside the lock, under every policy and whatever the
    /// opening race did, so the spare's key is made even when it is void at
    /// once. Then, in one critical section, this end reads whether it has
    /// opened the peer's opening COMMIT and whether that carried the KEM
    /// flag, and keeps the keys: the first offer's always, and the spare's
    /// unless that COMMIT is known not to have used the first offer, in which
    /// case the spare is void and its key is wiped at once. Neither is kept
    /// once the receiving direction has stopped. Both offers go on the wire
    /// either way.
    fn seal_first_slots(&mut self, body: &mut Vec<u8>) -> Result<()> {
        let first = self.kem_keygen()?;
        let spare = self.kem_keygen()?;
        body.push(REC_DATA_TWO_OFFERS);
        for key in [&first, &spare] {
            self.push_offer(body, key);
        }
        #[cfg(test)]
        self.pause_point(PausePoint::FirstRecordKeep);
        // Keys not kept: dropped, and so wiped, once the lock is released.
        let mut wiped = Vec::new();
        {
            let mut link = self.lock_link();
            link.first_record = false;
            // A COMMIT of the peer's opened before this record shares its
            // two slots.
            link.slot_due = false;
            if link.receiving_stopped {
                wiped.extend([first, spare]);
            } else {
                link.my_offers.push_back(first);
                if link.peer_opening_kem == Some(false) {
                    wiped.push(spare);
                } else {
                    link.my_offers.push_back(spare);
                }
            }
        }
        drop(wiped);
        self.offers_sent += 2;
        Ok(())
    }

    /// Receiver side, under the link lock: the source a COMMIT naming a
    /// physical key will take it from. Refused when the policy is Off or
    /// there is no source, which costs nothing.
    fn physical_source(link: &RekeyLink) -> Result<Arc<dyn PhysicalKeySource>> {
        match (&link.physical, link.physical_policy) {
            (Some(s), PhysicalKeyPolicy::Preferred | PhysicalKeyPolicy::Required) => Ok(s.clone()),
            _ => Err(anyhow!(
                "relay COMMIT names a physical key but this end does not use physical keys; \
                 refusing"
            )),
        }
    }

    /// Receiver side, outside the link lock: the physical key a COMMIT names,
    /// taken from the source (single use). Refused when this end does not
    /// hold the id.
    fn take_physical_key(
        source: &dyn PhysicalKeySource,
        id: &[u8; PHYSICAL_KEY_ID_LEN],
    ) -> Result<Zeroizing<[u8; 32]>> {
        source.take_key(id).ok_or_else(|| {
            let id_hex: String = id.iter().map(|b| format!("{b:02x}")).collect();
            anyhow!(
                "relay COMMIT names physical key {id_hex}, which this end does not hold \
                 (unknown or already used); refusing"
            )
        })
    }

    fn lock_link(&self) -> std::sync::MutexGuard<'_, RekeyLink> {
        #[cfg(test)]
        lock_steps::before_lock();
        self.link.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// Advance to the next epoch, absorbing `fresh` (an ML-KEM shared secret,
    /// or nothing) and `physical` (a physical key, or nothing). Called
    /// identically on both sides right after the COMMIT record, so the two
    /// stay in step. The previous key is zeroized.
    ///
    /// `fresh` comes with the key encapsulation it is of, and `switch`, the
    /// secret of a switch of suite, with that of the suite moved to: from
    /// this step on the offers of this direction are made with it
    /// ([`Layout`]).
    fn ratchet(
        &mut self,
        fresh: Option<(&[u8], KemAlg)>,
        physical: &[u8],
        switch: Option<(&[u8; 32], KemAlg)>,
    ) -> Result<()> {
        use zeroize::Zeroize;

        let (fresh, fresh_kem) = match fresh {
            Some((ss, kem)) => (ss, Some(kem)),
            None => (&[][..], None),
        };
        let (switch, moved_to) = match switch {
            Some((secret, kem)) => (Some(secret), Some(kem)),
            None => (None, None),
        };

        // The position moves first: the epoch is one more and the counter
        // back at zero, or, at the last epoch, the step is refused and
        // nothing has moved. Nothing below can fail, so the key and the
        // position change together.
        let next_epoch = self.position.enter_next_epoch().map_err(position_refusal)?;

        // PRF keyed by the current epoch key, over the epoch number, the
        // fresh material and the physical key (either empty when absent).
        // With the secret of a switch of suite, the step that takes it
        // too, under its own domain.
        let mut next = match switch {
            None => ratchet_step(&self.key, next_epoch, fresh, physical),
            Some(switch) => {
                ratchet_step_with_switch(&self.key, next_epoch, fresh, physical, switch)
            }
        };

        self.cipher = provider::current().aead_key(&next);
        self.key.zeroize();
        self.key = next;
        next.zeroize();
        let (kem, phys) = (!fresh.is_empty(), !physical.is_empty());
        self.last_ratchet_kem = kem;
        self.last_ratchet_kem_alg = fresh_kem;
        self.last_ratchet_physical = phys;
        self.last_ratchet_switch = switch.is_some();
        if let Some(moved_to) = moved_to {
            self.switch_ratchets += 1;
            info!(
                "relay: this direction's key took the secret of a switch of suite at epoch \
                 {next_epoch}"
            );
            // The direction's key encapsulation is now that of the suite
            // moved to. The opposite direction reads it for its throwaway
            // work, so it is written under the lock they share.
            if moved_to != self.kem {
                info!(
                    "relay: from epoch {next_epoch} the offers of this direction are {}, not {}",
                    moved_to.name(),
                    self.kem.name()
                );
            }
            self.kem = moved_to;
            let role = self.role;
            let mut link = self.lock_link();
            match role {
                Role::Sending => link.sending_kem = moved_to,
                Role::Receiving => link.receiving_kem = moved_to,
            }
        }
        if kem {
            self.kem_ratchets += 1;
        }
        if phys {
            self.physical_ratchets += 1;
        }
        match (kem, phys) {
            // The secret of a switch is fresh input: said just above.
            (false, false) if switch.is_some() => {}
            // The opening COMMIT without a physical key: under Off, the
            // normal case, so not a warning. It adds nothing and loses
            // nothing, since epoch 0 rested on the handshake key too.
            // Preferred with no key ready has warned already.
            (false, false) if next_epoch == 1 => {
                self.hash_only_ratchets += 1;
                debug!("relay: closed epoch 0 with no fresh input (an opening COMMIT without a physical key)");
            }
            (false, false) => {
                self.hash_only_ratchets += 1;
                warn!(
                    "relay: ratcheted to epoch {next_epoch} WITHOUT fresh key material (the \
                     peer offered none); this epoch has backward secrecy only"
                );
            }
            (true, false) => {
                debug!(
                    "relay: ratcheted to epoch {next_epoch} with fresh {} material",
                    fresh_kem.map_or("ML-KEM", KemAlg::name)
                )
            }
            (false, true) => debug!("relay: ratcheted to epoch {next_epoch} with a physical key"),
            (true, true) => debug!(
                "relay: ratcheted to epoch {next_epoch} with fresh ML-KEM material and a \
                 physical key"
            ),
        }
        Ok(())
    }

    /// Seal one record of data. Wire form: `nonce(12) || AEAD(body)`, the body
    /// as laid out under "Record layout" above.
    ///
    /// Control material is decided here: the first data record's two offers,
    /// or an offer slot if one is due (see [`RekeyLink`]), or, on the last
    /// record of the epoch, a COMMIT (with an encapsulation against the
    /// oldest valid offer of the peer's when this end holds one, and the id
    /// of a physical key when the policy and the source provide one). Never
    /// both in one record: slots due at a boundary wait for the next record.
    /// The ML-KEM work is the same whatever the record carries: one key
    /// generation per slot, filled or empty, and one encapsulation per
    /// COMMIT, to the session's throwaway key when there is no offer
    /// ([`RekeyLink`], "Constant ML-KEM work").
    ///
    /// Refuses at once on a direction that has stopped. Refuses data longer
    /// than [`MAX_DATA_BYTES`] before anything else, and anything at all in
    /// epoch 0, which holds only the opening COMMIT
    /// ([`Self::seal_opening_commit`]). Under `PhysicalKeyPolicy::Required`,
    /// fails closed at a boundary with no physical key ready. Those refusals
    /// leave the session as it was. An error after that (a failed key
    /// generation or encapsulation, from the random source) comes once the
    /// record's slot, offer or key is taken or made, so it stops the
    /// direction for good ([`RekeyLink`], "Stopping").
    pub fn seal(&mut self, plaintext: &[u8]) -> Result<Vec<u8>> {
        self.seal_marked(plaintext, Carries::Data)
    }

    /// Seal one record whose data is a message of a switch of suite
    /// (`src/tunnel_switch.rs`) and not the application's: [`Self::seal`]
    /// in every respect, with the record's type marked (`REC_SWITCH`).
    /// Refused before anything else, leaving the session as it was: a
    /// tunnel that was not opened to take such messages, and an empty
    /// message.
    pub fn seal_switch(&mut self, message: &[u8]) -> Result<Vec<u8>> {
        if self.switch_binding.is_none() {
            return Err(anyhow!(
                "relay: this tunnel was not opened to take the messages of a switch of suite"
            ));
        }
        if message.is_empty() {
            return Err(anyhow!(
                "relay: a message of a switch of suite is not empty"
            ));
        }
        self.seal_marked(message, Carries::Switch)
    }

    /// Seal the record after which this direction takes the secret of a
    /// switch of suite: `message`, a message of that switch, is its data,
    /// the record is a COMMIT whatever the place in the epoch, with the
    /// flag that says so (`COMMIT_SWITCH_KEY`), and the step that follows
    /// takes what this end holds for the direction it sends in
    /// (`tunnel_switch::KeySlot`), which is then held no more. In every
    /// other respect a COMMIT as [`Self::seal`] makes at the end of an
    /// epoch: the same fields, the same ML-KEM work, a physical key as the
    /// policy decides.
    ///
    /// Refused before anything else, leaving the session as it was: what
    /// [`Self::seal_switch`] refuses, and an end that holds nothing for
    /// this direction, since no handshake of a switch finished there or
    /// its secret was taken already.
    pub fn seal_switch_commit(&mut self, message: &[u8]) -> Result<Vec<u8>> {
        self.refuse_if_stopped()?;
        let Some(keys) = self
            .switch_keys
            .clone()
            .filter(|_| self.switch_binding.is_some())
        else {
            return Err(anyhow!(
                "relay: this tunnel was not opened to take the messages of a switch of suite"
            ));
        };
        if message.is_empty() {
            return Err(anyhow!(
                "relay: a message of a switch of suite is not empty"
            ));
        }
        if message.len() > MAX_DATA_BYTES {
            return Err(anyhow!(
                "relay: {} bytes of data in one record, over the {MAX_DATA_BYTES} byte limit",
                message.len()
            ));
        }
        if self.epoch() == 0 {
            return Err(anyhow!(
                "relay: epoch 0 holds only the opening COMMIT; seal it first"
            ));
        }
        if !keys.holds_sending() {
            return Err(anyhow!(
                "relay: no secret of a switch of suite waits for the direction this end sends \
                 in: no handshake of a switch finished here, or its secret was taken"
            ));
        }
        // As at the end of an epoch: the policy's refusal comes before
        // anything of the COMMIT is decided.
        let physical = self.physical_key_for_commit(false)?;
        // Only this direction takes it, and what is held is replaced, never
        // taken back: it is still there.
        let Some((secret, kem)) = keys.take_sending_part() else {
            return Err(anyhow!(
                "relay: the secret of a switch of suite was taken from under this direction"
            ));
        };
        self.seal_record(message, true, physical, Carries::SwitchWithKey(secret, kem))
    }

    /// [`Self::seal`], for the application's data or for a message of a
    /// switch of suite.
    fn seal_marked(&mut self, plaintext: &[u8], carries: Carries) -> Result<Vec<u8>> {
        self.refuse_if_stopped()?;
        if plaintext.len() > MAX_DATA_BYTES {
            return Err(anyhow!(
                "relay: {} bytes of data in one record, over the {MAX_DATA_BYTES} byte limit",
                plaintext.len()
            ));
        }
        if self.epoch() == 0 {
            return Err(anyhow!(
                "relay: epoch 0 holds only the opening COMMIT; seal it first"
            ));
        }
        let last_of_epoch = self.position.counter() + 1 >= self.records_per_epoch;
        let physical = if last_of_epoch {
            self.physical_key_for_commit(false)?
        } else {
            None
        };
        self.seal_record(plaintext, last_of_epoch, physical, carries)
    }

    /// Close epoch 0 before any data is sealed under it: the first record of
    /// every direction, under every policy, and `splice` seals it before it
    /// reads anything.
    ///
    /// Epoch 0's key comes from the handshake alone. Under a physical key
    /// policy this COMMIT names a physical key when one is ready, so the data
    /// after it rests on more than ML-KEM. Under Off, or Preferred with no key
    /// ready, it goes without one (with ML-KEM material only if the peer's
    /// offer arrived first), which adds no secrecy: it is there so that every
    /// session looks the same on the wire. It carries no data, and is as large
    /// as any COMMIT. Fails under Required with no key ready, and if any
    /// record was already sealed, or the direction stopped.
    pub fn seal_opening_commit(&mut self) -> Result<Vec<u8>> {
        self.refuse_if_stopped()?;
        if self.epoch() != 0 || self.position.counter() != 0 {
            return Err(anyhow!(
                "relay: the opening COMMIT must be the first record of its direction"
            ));
        }
        let physical = self.physical_key_for_commit(true)?;
        self.seal_record(&[], true, physical, Carries::Data)
    }

    /// The body of `seal`: `commit` marks the record as the last of its
    /// epoch, `physical` is the key that COMMIT carries, if any. `plaintext`
    /// is at most `MAX_DATA_BYTES` (checked by the callers). Every error from
    /// here on stops the direction ([`RekeyLink`], "Stopping"): by then the
    /// record's slot, offer or key is taken or made, or, for the first data
    /// record's first key generation, only the random source can have
    /// failed.
    fn seal_record(
        &mut self,
        plaintext: &[u8],
        commit: bool,
        physical: Option<PhysicalKey>,
        carries: Carries,
    ) -> Result<Vec<u8>> {
        let sealed = self.seal_record_steps(plaintext, commit, physical, carries);
        if sealed.is_err() {
            self.stopped = true;
        }
        sealed
    }

    /// The steps of [`Self::seal_record`].
    fn seal_record_steps(
        &mut self,
        plaintext: &[u8],
        commit: bool,
        physical: Option<PhysicalKey>,
        carries: Carries,
    ) -> Result<Vec<u8>> {
        use zeroize::Zeroize;

        // The secret of a switch is taken at a COMMIT and nowhere else
        // (`seal_switch_commit`, its only caller with one, passes `commit`).
        let (switch, switch_secret) = match carries {
            Carries::Data => (false, None),
            Carries::Switch => (true, None),
            Carries::SwitchWithKey(secret, kem) if commit => (true, Some((secret, kem))),
            Carries::SwitchWithKey(..) => {
                return Err(anyhow!(
                    "relay: the secret of a switch of suite is taken at a COMMIT only"
                ))
            }
        };
        let area = padded_data_len(plaintext.len());
        let mut body = Vec::with_capacity(1 + MAX_CONTROL_LEN + DATA_LEN_FIELD + area);
        // Fresh material to absorb after this record is on the wire, and
        // the key encapsulation it is of.
        let mut fresh: Option<([u8; 32], KemAlg)> = None;

        if commit {
            let opening = self.epoch() == 0;
            #[cfg(test)]
            if opening {
                self.pause_point(PausePoint::OpeningTake);
            }
            // The oldest valid offer of the peer's this end holds, if any,
            // and, for the opening COMMIT, the mark that it is sealed, in one
            // critical section: opening the peer's first data record keeps
            // its spare only while that mark is unset ([`RekeyLink`]).
            // Read with it: the key encapsulation of the offers the peer
            // makes now, for the throwaway work when there is no offer.
            let (peer_offer, peers_now) = {
                let mut link = self.lock_link();
                if opening {
                    link.opening_sealed = true;
                }
                (link.peer_offers.pop_front(), link.receiving_kem)
            };
            // Exactly one encapsulation per COMMIT: to the peer's offer when
            // there is one, otherwise to the session's throwaway key, through
            // the same code. The throwaway output is wiped and goes nowhere:
            // the ciphertext field below stays zeros, and the step absorbs
            // no fresh input.
            let throwaway = self.throwaway.clone();
            let (kem, target) = match &peer_offer {
                Some((kem, ek)) => (*kem, &ek[..]),
                None => (peers_now, throwaway.of(peers_now)?.encapsulation_key()),
            };
            let (ct, mut ss) = self.kem_encapsulate(kem, target)?;
            let kem_ct = if peer_offer.is_some() {
                fresh = Some((ss, kem));
                // `fresh` holds its own copy; wipe this one, as the other
                // branch does.
                ss.zeroize();
                Some(ct)
            } else {
                ss.zeroize();
                None
            };
            let mut kind = REC_COMMIT;
            if kem_ct.is_some() {
                kind |= COMMIT_KEM;
            }
            if physical.is_some() {
                kind |= COMMIT_PHYSICAL;
            }
            if switch_secret.is_some() {
                kind |= COMMIT_SWITCH_KEY;
            }
            body.push(kind);
            // Both fields, always, each of its full size: the value when
            // used, then zeros where the field is wider than the value
            // ([`Layout`]); zeros alone otherwise.
            for (value, field_len) in [
                (kem_ct.as_deref(), self.layout.ct_len),
                (physical.as_ref().map(|k| &k.id[..]), PHYSICAL_KEY_ID_LEN),
            ] {
                let end = body.len() + reserved(field_len, value.is_some());
                if let Some(v) = value {
                    body.extend_from_slice(v);
                }
                body.resize(end, 0);
            }
        } else if self.lock_link().first_record {
            // Only this direction clears `first_record`, so it cannot change
            // between this read and `seal_first_slots`.
            self.seal_first_slots(&mut body)?;
        } else {
            match self.take_due_slot() {
                None => body.push(REC_DATA),
                // Exactly one key generation per slot, filled or empty, so the
                // two cost the same.
                Some(owed) => {
                    let kem = self.kem_keygen()?;
                    if owed {
                        body.push(REC_DATA_OFFER);
                        self.push_offer(&mut body, &kem);
                        self.keep_offer_key(kem);
                        self.offers_sent += 1;
                    } else {
                        // Never offered: dropped here, its decapsulation key
                        // wiped, and the slot goes out as zeros.
                        drop(kem);
                        body.push(REC_DATA_EMPTY_SLOT);
                        body.resize(body.len() + self.layout.slot_len, 0);
                        self.empty_slots_sent += 1;
                    }
                }
            }
        }
        // Every branch above put the type first. The mark of a message of
        // a switch changes nothing else about the record.
        if switch {
            body[0] |= REC_SWITCH;
        }
        body.extend_from_slice(&(plaintext.len() as u32).to_be_bytes());
        body.extend_from_slice(plaintext);
        body.resize(body.len() + (area - plaintext.len()), 0);

        // Sealed at this direction's position, under its nonce; the
        // position then stands one record further
        // (`src/relay_position.rs`).
        let (nonce_bytes, ct) = self
            .position
            .seal_next(&self.cipher, body.as_slice())
            .map_err(position_refusal)?;

        if commit {
            let phys: &[u8] = physical.as_ref().map(|k| &k.key[..]).unwrap_or(&[]);
            let switch_secret = switch_secret
                .as_ref()
                .map(|(secret, kem)| (&**secret, *kem));
            match fresh.as_mut() {
                Some((ss, kem)) => {
                    self.ratchet(Some((&ss[..], *kem)), phys, switch_secret)?;
                    ss.zeroize();
                }
                None => self.ratchet(None, phys, switch_secret)?,
            }
        }

        let mut out = Vec::with_capacity(NONCE_LEN + ct.len());
        out.extend_from_slice(&nonce_bytes);
        out.extend_from_slice(&ct);
        Ok(out)
    }

    /// Open one record and return its data. Refuses at once on a direction
    /// that has stopped. Rejects a nonce that is not the one expected next,
    /// so a reordered or replayed record fails rather than being silently
    /// accepted. Then, before anything is acted on, checks the body's layout
    /// ([`Body::parse`]), what the policy refuses, and the slot schedule: a
    /// record with two offers anywhere but as the first data record of the
    /// direction (R1), a first data record without two offers (R2), offers
    /// that would make this end hold more than two valid offers of the
    /// peer's (R3), and a COMMIT with the KEM flag when this end has no valid
    /// offer outstanding (R4). A record refused there, and a COMMIT that
    /// names a physical key while this end uses none, leave the session
    /// exactly where it was and cost no key or offer.
    ///
    /// Control material is consumed here: offers are kept for this
    /// endpoint's opposite direction, and a COMMIT ratchets this direction.
    /// The peer's first data record gives two offers, the first and the
    /// spare, and the spare is kept only if this end has not sealed its own
    /// opening COMMIT yet ([`RekeyLink`], "Offer slots"). A COMMIT with the
    /// KEM flag is decapsulated under the key behind the oldest of our valid
    /// offers, which it uses up; once none is left, a new offer is owed. One
    /// without it leaves our outstanding offers in place, since the peer will
    /// still use them, except that the peer's opening COMMIT without it makes
    /// our spare void, and its key is wiped. Every COMMIT after the peer's
    /// opening one makes an offer slot due in our next data record. Only a
    /// field its flag marks as real reaches decapsulation or the physical key
    /// source. A COMMIT without the KEM flag decapsulates the session's
    /// throwaway ciphertext instead, so every COMMIT opened costs one
    /// decapsulation ([`RekeyLink`], "Constant ML-KEM work").
    ///
    /// What a COMMIT makes due is settled first, in one short critical
    /// section, before the physical key is taken (with a pad, a write and an
    /// `fsync`) or the ciphertext decapsulated, and both of those run outside
    /// the lock. So how long they take cannot move the slot, and the sending
    /// side does not wait on them, except where a pad's disk lock makes a
    /// draw at a boundary, with the pad's pool of keys drawn ahead empty,
    /// wait for the take. The price: a COMMIT naming a key the source does
    /// not hold (or, in theory, one whose decapsulation or ratchet fails) is
    /// refused after that point, with the epoch, the counter and the key
    /// source as they were, but with its slot already due and the key behind
    /// our offer taken. Such a late refusal stops the direction for good, and
    /// wipes the keys behind this end's offers ([`RekeyLink`], "Stopping"):
    /// opening the same record again, once the source holds its key, would
    /// otherwise take the next key and decapsulate a ciphertext made for the
    /// one before. `splice` stops reading at the first refusal either way.
    ///
    /// `splice` runs the same two steps, [`Self::check_record`] and
    /// [`Self::finish_open`], separately, so that a COMMIT's slow work runs
    /// off the runtime's workers; hence the bin-side allow on this one.
    ///
    /// This is for the application's data alone: a record that carries a
    /// message of a switch of suite is refused here, before any change
    /// ([`Self::open_any`] takes both).
    #[allow(dead_code)]
    pub fn open(&mut self, record: &[u8]) -> Result<Vec<u8>> {
        let checked = self.check_record(record, false)?;
        self.finish_open(checked)
    }

    /// [`Self::open`] for a tunnel that takes the messages of a switch of
    /// suite: the record's data, and whose it is. A record marked as such a
    /// message is refused, before any change, on a tunnel that was not
    /// opened to take them, and when it carries no data.
    #[allow(dead_code)]
    pub fn open_any(&mut self, record: &[u8]) -> Result<OpenedRecord> {
        let checked = self.check_record(record, true)?;
        let (switch, with_key) = (checked.switch, checked.takes_switch_key());
        let data = self.finish_open(checked)?;
        Ok(match (switch, with_key) {
            (true, true) => OpenedRecord::SwitchWithKey(data),
            (true, false) => OpenedRecord::Switch(data),
            (false, _) => OpenedRecord::Data(data),
        })
    }

    /// Whether this tunnel was opened to take the messages of a switch of
    /// suite.
    #[allow(dead_code)]
    pub fn takes_switch(&self) -> bool {
        self.switch_binding.is_some()
    }

    /// The first part of [`Self::open`], which never waits on a key source
    /// or does ML-KEM work: check the nonce, authenticate, check the layout,
    /// the policy and the slot schedule, keep the offers, and for a COMMIT
    /// settle what it makes due. Every refusal comes before any change. The
    /// changes to the shared link happen in one critical section, and the
    /// refusals that read the link (R3, R4, and a physical key while this end
    /// uses none) sit at its start, before its first change.
    /// Nothing advances here.
    ///
    /// `switch_too`: the caller takes the messages of a switch of suite.
    /// Without it, or on a tunnel that was not opened to take them, a
    /// record marked as one is refused like any other the layout or the
    /// policy refuses.
    fn check_record(&mut self, record: &[u8], switch_too: bool) -> Result<Checked> {
        self.refuse_if_stopped()?;
        if record.len() < MIN_RECORD_LEN {
            return Err(anyhow!(
                "relay record too short: {} bytes, at least {MIN_RECORD_LEN} expected",
                record.len()
            ));
        }
        // The length was checked just above, so the record has its nonce.
        let Some((nonce, ct)) = record.split_first_chunk::<NONCE_LEN>() else {
            return Err(anyhow!("relay record too short: no nonce"));
        };

        // Opened only under the nonce of this direction's position: any
        // other nonce is refused as out of sequence before the cipher is
        // asked (`src/relay_position.rs`).
        let body = self
            .position
            .open_expected(&self.cipher, nonce, ct)
            .map_err(position_refusal)?;
        let (body, switch) = Body::parse_marked(&body, self.layout)?;
        let policy = self.physical_policy();
        self.refused_by_policy(&body, policy)?;
        if switch {
            if !switch_too || self.switch_binding.is_none() {
                return Err(anyhow!(
                    "relay record carrying a message of a switch of suite refused: this tunnel \
                     was not opened to take them"
                ));
            }
            let (Body::Data { data, .. } | Body::Commit { data, .. }) = &body;
            if data.is_empty() {
                return Err(anyhow!(
                    "relay record marked as a message of a switch of suite, with no data, refused"
                ));
            }
        }

        // Decide what to do BEFORE advancing. A COMMIT's work is the ML-KEM
        // decapsulation and the physical key to absorb, each when present.
        match body {
            Body::Data { slots, data } => {
                let two = matches!(slots, Slots::Two(..));
                if two && self.opened_first_data {
                    return Err(anyhow!(
                        "relay record with two offers refused: only the first data record of a \
                         direction carries two (R1)"
                    ));
                }
                if !two && !self.opened_first_data {
                    return Err(anyhow!(
                        "relay first data record without two offers refused: the first data \
                         record of a direction carries two (R2)"
                    ));
                }
                // An offer is of this direction's key encapsulation: its
                // key sits at the start of the slot, and what the slot has
                // after it is zeros ([`Layout`]).
                let kem = self.kem;
                let offered = |slot: &'_ [u8]| -> Result<Vec<u8>> {
                    let (ek, rest) = slot.split_at(kem.ek_len().min(slot.len()));
                    if ek.len() != kem.ek_len() || !all_zero(rest) {
                        return Err(anyhow!(
                            "relay record's offer slot refused: it does not hold one {} key \
                             and zeros after it",
                            kem.name()
                        ));
                    }
                    Ok(ek.to_vec())
                };
                let slots = match slots {
                    Slots::None | Slots::Empty => (None, None),
                    Slots::One(slot) => (Some(offered(slot)?), None),
                    Slots::Two(first, spare) => (Some(offered(first)?), Some(offered(spare)?)),
                };
                {
                    // Reading whether this end has sealed its opening COMMIT
                    // and keeping the peer's offers: one critical section
                    // ([`RekeyLink`]).
                    let mut link = self.lock_link();
                    // The spare is valid only if this end's opening COMMIT
                    // could still use the first offer.
                    let (first, second) = match slots {
                        (first, Some(spare)) => (first, (!link.opening_sealed).then_some(spare)),
                        (first, None) => (first, None),
                    };
                    let incoming = usize::from(first.is_some()) + usize::from(second.is_some());
                    if link.peer_offers.len() + incoming > MAX_VALID_OFFERS {
                        return Err(anyhow!(
                            "relay record refused: its offer would make this end hold more than \
                             {MAX_VALID_OFFERS} valid offers of the peer's (R3)"
                        ));
                    }
                    for ek in [first, second].into_iter().flatten() {
                        link.peer_offers.push_back((kem, ek));
                    }
                }
                self.opened_first_data = true;
                Ok(Checked {
                    data: data.to_vec(),
                    commit: None,
                    switch,
                })
            }
            Body::Commit {
                kem_ct,
                physical_id,
                takes_switch,
                data,
            } => {
                let opening = self.epoch() == 0;
                // A COMMIT that takes the secret of a switch of suite is
                // one this end can follow only if a handshake of a switch
                // finished here and left this direction its part. The
                // layout made sure it carries a message of a switch, and
                // the check above that this tunnel takes them.
                let switch_keys = match (&self.switch_keys, takes_switch) {
                    (_, false) => None,
                    (Some(keys), true) if keys.holds_receiving() => Some(keys.clone()),
                    (_, true) => {
                        return Err(anyhow!(
                            "relay COMMIT that takes the secret of a switch of suite refused: \
                             this end holds none for the direction it receives in (no handshake \
                             of a switch finished here, or its secret was taken)"
                        ))
                    }
                };
                // One short critical section settles everything this COMMIT
                // decides at our end, before any work whose length depends on
                // what it carries. The refusals that cost nothing come first
                // (an encapsulation to no valid offer of ours, a physical key
                // while this end uses none), so they change nothing.
                let mut link = self.lock_link();
                if kem_ct.is_some() && link.my_offers.is_empty() {
                    return Err(anyhow!(
                        "relay COMMIT carries an encapsulation but this endpoint has no valid \
                         offer outstanding (it offered no key, or each was used); refusing \
                         rather than guessing (R4)"
                    ));
                }
                // The ciphertext is of the key encapsulation of the offer
                // it was made to, the oldest of ours: it sits at the start
                // of its field, and what the field has after it is zeros
                // ([`Layout`]). Without the KEM flag, the throwaway work is
                // of the key encapsulation the real work would have had.
                let in_place_of = link
                    .my_offers
                    .front()
                    .map_or(link.sending_kem, EphemeralKemKey::kem);
                let kem_ct = match kem_ct {
                    Some(field) => {
                        let (ct, rest) = field.split_at(in_place_of.ct_len().min(field.len()));
                        if ct.len() != in_place_of.ct_len() || !all_zero(rest) {
                            return Err(anyhow!(
                                "relay COMMIT's ciphertext field refused: it does not hold one \
                                 {} ciphertext and zeros after it",
                                in_place_of.name()
                            ));
                        }
                        Some(ct)
                    }
                    None => None,
                };
                let physical = match physical_id {
                    Some(id) => Some((id, Self::physical_source(&link)?)),
                    None => None,
                };
                // From here on nothing is refused. The key behind the oldest
                // valid offer is taken here, so an offer our sending side
                // seals from now on cannot replace the key this COMMIT was
                // made to.
                let kem = match kem_ct {
                    Some(ct) => link.my_offers.pop_front().map(|dk| (ct.to_vec(), dk)),
                    None => None,
                };
                // Only this direction takes its part, and what is held is
                // replaced, never taken back: it is still there.
                let switch_secret = switch_keys.and_then(|keys| keys.take_receiving_part());
                if takes_switch && switch_secret.is_none() {
                    return Err(anyhow!(
                        "relay: the secret of a switch of suite was taken from under this \
                         direction"
                    ));
                }
                // The peer's opening COMMIT says, by its KEM flag, whether it
                // used our first offer. Recorded together with reading
                // whether our first data record is sealed ([`RekeyLink`]):
                // without the flag, the spare is void, and its key, the
                // newest held, is wiped now if it exists; if it does not
                // exist yet, it is wiped as soon as it is made. Before this
                // COMMIT, the first this end opens in this direction, no key
                // was taken, so the queue holds the first offer and the
                // spare.
                let void_spare = if opening {
                    link.peer_opening_kem = Some(kem_ct.is_some());
                    if kem_ct.is_none() && !link.first_record {
                        link.my_offers.pop_back()
                    } else {
                        None
                    }
                } else {
                    None
                };
                // The peer used our last valid offer: owe it a new one. A
                // COMMIT without ML-KEM material leaves an outstanding offer
                // valid, since the peer will still receive it and use it at
                // its next boundary. Replacing it here would drop the key a
                // crossing COMMIT was made to, a race relay-3 and relay-4
                // had after a hash-only COMMIT and that the opening COMMIT
                // would make routine.
                if kem.is_some() && link.my_offers.is_empty() {
                    link.offer_owed = true;
                }
                // Every COMMIT but the opening one owes the peer a slot,
                // whether or not an offer is owed; the opening one's are
                // the first data record's two.
                if !opening {
                    link.slot_due = true;
                }
                drop(link);
                drop(void_spare);
                Ok(Checked {
                    data: data.to_vec(),
                    commit: Some(CommitWork {
                        kem,
                        in_place_of,
                        physical,
                        switch_secret,
                    }),
                    switch,
                })
            }
        }
    }

    /// The rest of [`Self::open`]: for a COMMIT, the slow work (taking the
    /// physical key, a write and an `fsync` with a pad, and decapsulating)
    /// and the ratchet; for any record, advancing the counter. `splice` runs
    /// this for a COMMIT off the runtime's workers ([`off_the_runtime`]).
    /// Every error here comes after [`Self::check_record`] took a key or
    /// settled a slot, so it stops the direction for good and wipes the keys
    /// behind this end's offers ([`RekeyLink`], "Stopping").
    fn finish_open(&mut self, checked: Checked) -> Result<Vec<u8>> {
        let opened = self.finish_open_steps(checked);
        if opened.is_err() {
            self.stopped = true;
            self.lock_link().stop_receiving();
        }
        opened
    }

    /// The steps of [`Self::finish_open`].
    fn finish_open_steps(&mut self, checked: Checked) -> Result<Vec<u8>> {
        use zeroize::Zeroize;

        let Checked { data, commit, .. } = checked;
        // The slow work, outside the lock: how long it takes cannot move the
        // slot settled above, and the sending side waits on it only where a
        // pad's disk lock makes a draw, with the pad's pool empty, wait for
        // this take (`docs/THREAT-MODEL.md`, T14). Either way it falls inside
        // the COMMIT window. A refusal from here on comes after that slot and
        // offer were settled; the epoch, the counter and the key source stay
        // as they were, and the direction stops.
        let action = match commit {
            None => None,
            Some(CommitWork {
                kem,
                in_place_of,
                physical,
                switch_secret,
            }) => {
                let key = match physical {
                    Some((id, source)) => Some(Self::take_physical_key(&*source, &id)?),
                    None => None,
                };
                // Exactly one decapsulation per COMMIT: the real one when the
                // KEM flag is set (the check above refused a ciphertext with no
                // key of ours behind it), otherwise the session's throwaway
                // ciphertext under the throwaway key, whose output is wiped.
                // The zero-filled field itself is never decapsulated.
                let ss = match kem {
                    Some((ct, dk)) => {
                        let of = dk.kem();
                        self.kem_decapsulate(Some((dk, &ct[..])), in_place_of)?
                            .map(|ss| (ss, of))
                    }
                    None => self
                        .kem_decapsulate(None, in_place_of)?
                        .map(|ss| (ss, in_place_of)),
                };
                Some((ss, key, switch_secret))
            }
        };

        // Advance only on success, so a rejected record does not desynchronise
        // the session or push the ratchet forward.
        self.position.record_opened().map_err(position_refusal)?;
        if let Some((fresh, physical, switch_secret)) = action {
            let phys: &[u8] = physical.as_ref().map(|k| &k[..]).unwrap_or(&[]);
            let switch_secret = switch_secret
                .as_ref()
                .map(|(secret, kem)| (&**secret, *kem));
            match fresh {
                Some((mut ss, kem)) => {
                    self.ratchet(Some((&ss[..], kem)), phys, switch_secret)?;
                    ss.zeroize();
                }
                None => self.ratchet(None, phys, switch_secret)?,
            }
        }
        Ok(data)
    }
}

/// What the data of a record to seal is.
enum Carries {
    /// The application's data.
    Data,
    /// A message of a switch of suite (`REC_SWITCH`).
    Switch,
    /// A message of a switch of suite, in the COMMIT after which the
    /// direction takes this secret of that switch (`COMMIT_SWITCH_KEY`),
    /// and with it the key encapsulation of the suite moved to.
    SwitchWithKey(zeroize::Zeroizing<[u8; 32]>, KemAlg),
}

/// A record [`DirectionalCipher::check_record`] has authenticated and
/// checked, with its data, and, for a COMMIT, the work still to do.
struct Checked {
    data: Vec<u8>,
    commit: Option<CommitWork>,
    /// The data is a message of a switch of suite, not the application's.
    switch: bool,
}

impl Checked {
    /// The record is the one after which this direction takes the secret
    /// of a switch of suite.
    fn takes_switch_key(&self) -> bool {
        self.commit
            .as_ref()
            .is_some_and(|commit| commit.switch_secret.is_some())
    }
}

/// What [`DirectionalCipher::open_any`] opened.
#[derive(Debug, PartialEq, Eq)]
pub enum OpenedRecord {
    /// The application's data.
    Data(Vec<u8>),
    /// A message of a switch of suite (`src/tunnel_switch.rs`).
    Switch(Vec<u8>),
    /// A message of a switch of suite, in the record after which this
    /// direction took the secret of that switch: the key has changed.
    SwitchWithKey(Vec<u8>),
}

/// What opening a COMMIT still has to do once its slot is settled.
struct CommitWork {
    /// The ciphertext and the key behind the offer it was made to, when the
    /// KEM flag is set.
    kem: Option<(Vec<u8>, EphemeralKemKey)>,
    /// Without the KEM flag: the key encapsulation the throwaway
    /// decapsulation is of.
    in_place_of: KemAlg,
    /// The physical key id the COMMIT names, and the source to take it
    /// from, when the PHYSICAL flag is set.
    physical: Option<([u8; PHYSICAL_KEY_ID_LEN], Arc<dyn PhysicalKeySource>)>,
    /// What this direction takes from the handshake of a switch of suite,
    /// when the COMMIT says its step takes it.
    switch_secret: Option<crate::tunnel_switch::Part>,
}

impl Checked {
    fn is_commit(&self) -> bool {
        self.commit.is_some()
    }
}

impl Drop for DirectionalCipher {
    /// Wipe this copy of the current epoch key. The AES round keys inside
    /// `cipher` still hold it, and are not wiped: the `aes` crate is built
    /// without its `zeroize` feature. A receiving cipher also wipes the keys
    /// behind its end's offers, which nothing can use once it is gone, and
    /// tells the sending side to keep no more ([`RekeyLink`], "Stopping"):
    /// `splice` drops it when its receiving task ends, and the sending task
    /// may run on for up to the idle timeout.
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.key.zeroize();
        if let Some(binding) = self.switch_binding.as_mut() {
            binding.zeroize();
        }
        if self.role == Role::Receiving {
            self.lock_link().stop_receiving();
        }
    }
}

/// How the last ratchet of `c` was fed, for the RATCHET log lines. The
/// strings for the `relay-3` cases are kept as they were, for the soak logs.
fn ratchet_log_label(c: &DirectionalCipher, sending: bool) -> &'static str {
    if c.last_ratchet_switch {
        return match c.last_ratchet_inputs() {
            (true, true) => {
                "with the secret of a switch of suite, fresh ML-KEM material and a physical key"
            }
            (true, false) => "with the secret of a switch of suite and fresh ML-KEM material",
            (false, true) => "with the secret of a switch of suite and a physical key",
            (false, false) => "with the secret of a switch of suite",
        };
    }
    match (c.last_ratchet_inputs(), sending) {
        ((true, true), _) => "with fresh ML-KEM material and a physical key",
        ((false, true), _) => "with a physical key",
        // The opening COMMIT without a physical key: routine under Off.
        ((false, false), _) if c.epoch() == 1 => "with no fresh input (no physical key)",
        ((true, false), true) => "with fresh ML-KEM material, no round trip",
        ((true, false), false) => "with fresh ML-KEM material, in step with the peer",
        ((false, false), true) => "HASH-ONLY (peer offered no key)",
        ((false, false), false) => "HASH-ONLY (we had offered no key)",
    }
}

/// A completed relay handshake: one cipher per direction.
pub struct RelaySession {
    /// Seals what this end sends.
    pub send: DirectionalCipher,
    /// Opens what this end receives.
    pub recv: DirectionalCipher,
    /// The peer's Falcon verification key; empty for a tunnel opened under
    /// wire 4.0, whose peer may sign with another algorithm and is known by
    /// its name in the clients' file. Exposed for logging and for the
    /// server-side client allow-list that does not exist yet (finding R1,
    /// backlog B10); until then nothing in the binary reads it, hence the
    /// bin-side allow (the library API keeps it).
    #[allow(dead_code)]
    pub peer_falcon_vk: Vec<u8>,
}

// Debug without the ciphers: lets a `Result<RelaySession>` be unwrapped in
// tests and logged, and never prints key material.
impl std::fmt::Debug for RelaySession {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RelaySession")
            .field("peer_falcon_vk_len", &self.peer_falcon_vk.len())
            .finish_non_exhaustive()
    }
}

/// The two first record keys of a tunnel opened under wire 4.0, from the
/// handshake's two keys and its transcript:
///
/// ```text
/// k_c2s = prf(K_c2s, D[relay/v8/key/c2s], transcript)
/// k_s2c = prf(K_s2c, D[relay/v8/key/s2c], transcript)
/// ```
///
/// where `K_c2s` and `K_s2c` are what key derivation `0x0401` of wire 4.0
/// gives (`wire4::key_schedule`). The handshake's keys seal nothing
/// themselves in a tunnel: a session of key delivery seals with them
/// (`src/session4.rs`), and a tunnel seals with these. Public so that the
/// published vectors can pin it.
pub fn wire4_tunnel_keys(keys: &DirectionKeys, transcript: &[u8; 32]) -> DirectionKeys {
    DirectionKeys {
        c2s: derive_directional_key(&keys.c2s, transcript, &kdf::RELAY_V8_KEY_C2S),
        s2c: derive_directional_key(&keys.s2c, transcript, &kdf::RELAY_V8_KEY_S2C),
    }
}

impl RelaySession {
    /// The session of a tunnel opened under wire 4.0
    /// (`src/handshake4.rs`), at the end `end`: the record layer of this
    /// module, unchanged, started from [`wire4_tunnel_keys`]. The client
    /// sends on c2s and receives on s2c, and the server the reverse.
    pub fn from_wire4(
        keys: &DirectionKeys,
        transcript: &[u8; 32],
        end: HandshakeEnd,
    ) -> Result<RelaySession> {
        Self::from_wire4_with(keys, transcript, end, None)
    }

    /// [`Self::from_wire4`]; `switching`: the tunnel takes switches of
    /// suite, and opened under a suite with this key encapsulation.
    fn from_wire4_with(
        keys: &DirectionKeys,
        transcript: &[u8; 32],
        end: HandshakeEnd,
        switching: Option<KemAlg>,
    ) -> Result<RelaySession> {
        let first = wire4_tunnel_keys(keys, transcript);
        let (send, recv) = match end {
            HandshakeEnd::Client => (&first.c2s, &first.s2c),
            HandshakeEnd::Server => (&first.s2c, &first.c2s),
        };
        let link = match switching {
            None => RekeyLink::new()?,
            Some(kem) => RekeyLink::new_switching(kem)?,
        };
        Ok(RelaySession {
            send: DirectionalCipher::new(send, link.clone(), Role::Sending),
            recv: DirectionalCipher::new(recv, link, Role::Receiving),
            peer_falcon_vk: Vec::new(),
        })
    }

    /// [`Self::from_wire4`] for a tunnel whose client said, in the hello
    /// that opened it, that it answers an ask to move to another suite
    /// (`handshake4::Purpose::SwitchingTunnel`): the same session, which
    /// also seals and takes the messages of such a switch, and knows the
    /// tunnel's binding (`tunnel_switch::binding`).
    ///
    /// `suite` is the suite of the handshake that opened the tunnel: this
    /// session makes the offers of its key changes with that suite's key
    /// encapsulation, and after a switch with that of the suite moved to,
    /// in fields sized for the larger of the two ([`Layout`]).
    pub fn from_wire4_switching(
        keys: &DirectionKeys,
        transcript: &[u8; 32],
        end: HandshakeEnd,
        suite: Suite,
    ) -> Result<RelaySession> {
        let mut session = Self::from_wire4_with(keys, transcript, end, Some(suite.kem()))?;
        let binding = crate::tunnel_switch::binding(keys, transcript);
        session.send.switch_binding = Some(binding);
        session.recv.switch_binding = Some(binding);
        let keys = crate::tunnel_switch::KeySlot::new();
        session.send.switch_keys = Some(keys.clone());
        session.recv.switch_keys = Some(keys);
        Ok(session)
    }

    /// Where this end leaves what the tunnel's two directions take from
    /// the handshake of a switch of suite, if the tunnel was opened to take
    /// the messages of one.
    pub fn switch_keys(&self) -> Option<crate::tunnel_switch::KeySlot> {
        self.recv.switch_keys.clone()
    }

    /// The tunnel's binding, if it was opened to take the messages of a
    /// switch of suite.
    pub fn switch_binding(&self) -> Option<[u8; 32]> {
        self.recv.switch_binding
    }

    /// Feed this session's ratchet from a physical link (see
    /// [`PhysicalKeySource`] for the contract and [`PhysicalKeyPolicy`] for
    /// what each policy refuses). Call after the handshake and before the
    /// first record, with the source of the link to the peer this session
    /// authenticated (`peer_falcon_vk`): the same source for every session
    /// with that peer, in either role. Both directions of this end share it.
    /// Both ends must use the same policy.
    pub fn use_physical_keys(
        &self,
        source: Arc<dyn PhysicalKeySource>,
        policy: PhysicalKeyPolicy,
    ) -> Result<()> {
        for c in [&self.send, &self.recv] {
            if c.epoch() != 0 || c.position.counter() != 0 {
                return Err(anyhow!(
                    "relay: physical keys must be set before the first record"
                ));
            }
        }
        let mut link = self.send.lock_link();
        link.physical = Some(source);
        link.physical_policy = policy;
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Server identity pinning
// ---------------------------------------------------------------------------

/// The fingerprint a relay client expects the relay server to present:
/// `SHA3-256("pqtg-identity-fingerprint-v1" ‖ len ‖ falcon_vk ‖ len ‖ slh_dsa_vk)`,
/// exactly `crypto::compute_identity_fingerprint`, so one pin covers an
/// appliance on both its gateway and relay paths.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ServerPin([u8; 32]);

impl ServerPin {
    /// Parse the operator-facing form printed by `--print-fingerprint`:
    /// `SHA3-256:<base64>`, padding optional.
    pub fn parse(s: &str) -> Result<Self> {
        use base64::engine::general_purpose::STANDARD_NO_PAD;
        use base64::Engine as _;
        let s = s.trim();
        let b64 = s
            .strip_prefix("SHA3-256:")
            .ok_or_else(|| anyhow!("pin must look like SHA3-256:<base64>, got {s:?}"))?
            .trim_end_matches('=');
        let bytes = STANDARD_NO_PAD
            .decode(b64)
            .map_err(|e| anyhow!("pin is not valid base64: {e}"))?;
        if bytes.len() != 32 {
            return Err(anyhow!("pin decodes to {} bytes, expected 32", bytes.len()));
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&bytes);
        Ok(Self(out))
    }

    /// The pin of an identity whose key is in hand (tooling, tests).
    pub fn of(identity: &PqKeyExchange) -> Self {
        Self(identity.identity_fingerprint())
    }

    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl std::fmt::Display for ServerPin {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&format_fingerprint(&self.0))
    }
}

/// What a relay client does with the identity the server presents.
#[derive(Clone, Copy, Debug)]
pub enum PinPolicy {
    /// Refuse any server whose fingerprint is not this one. The only mode in
    /// which the handshake authenticates the server.
    Require(ServerPin),
    /// Accept whatever key the server sends, and say so at WARN on every
    /// handshake. For a bench on a link you already trust. Never for a
    /// validator.
    Unpinned,
}

/// What a relay server does with the identity a client presents: the mirror
/// image of `PinPolicy`. The allow-list entries are the same fingerprint type
/// as the pin (`compute_identity_fingerprint` of the client's two keys, the
/// value `--print-fingerprint` prints on the client).
#[derive(Clone, Debug)]
pub enum ClientPolicy {
    /// Accept only clients whose fingerprint is in this list, and only with a
    /// hello they signed. The only mode in which the backend is not exposed
    /// to anyone who can reach the relay port (finding R1).
    Authorized(Vec<ServerPin>),
    /// Accept any client that signs its hello, and say so at WARN on every
    /// handshake. For a backend that authenticates its peers itself, or a
    /// bench. Never in front of a service that trusts the relay to gate it.
    AnyClient,
}

// ---------------------------------------------------------------------------
// Handshake
// ---------------------------------------------------------------------------

/// Client side of the relay handshake. PQTG previously had no client half at
/// all; libp2p needs every node to dial out as well as accept.
///
/// The server hello is checked in this order, all before anything is
/// derived from it: the version, read on its own first; the whole hello,
/// parsed strictly; the field lengths; the pin; and the transcript
/// signature, which covers both versions and every field of both hellos
/// but itself. Only then does the client decapsulate.
pub async fn client_handshake(
    stream: &mut TcpStream,
    identity: &PqKeyExchange,
    policy: PinPolicy,
) -> Result<RelaySession> {
    let kem = EphemeralKemKey::new().context("relay client: ML-KEM keygen")?;

    let mut hello = RelayHello {
        version: RELAY_VERSION.to_string(),
        client_random: random_bytes::<32>(),
        kem_ek: kem.ek_bytes.clone(),
        falcon_vk: identity.falcon_pk_bytes().to_vec(),
        slh_dsa_vk: identity.slh_dsa_pk_bytes().to_vec(),
        timestamp: unix_now(),
        hello_sig: Vec::new(),
    };
    hello.sign(identity)?;
    write_len_prefixed(stream, &bincode::serialize(&hello)?).await?;

    let raw = read_len_prefixed(stream, MAX_HELLO_BYTES).await?;
    check_version(&peer_version(&raw, "relay server hello")?)?;
    let server_hello: RelayServerHello = parse_hello(&raw, "relay server hello")?;

    if server_hello.falcon_vk.len() != FALCON_512_VK_LEN {
        return Err(anyhow!("relay server Falcon vk has the wrong length"));
    }
    if server_hello.slh_dsa_vk.len() != SLH_DSA_SHAKE128F_VK_LEN {
        return Err(anyhow!("relay server SLH-DSA vk has the wrong length"));
    }
    if server_hello.kem_ciphertext.len() != ML_KEM_768_CT_LEN {
        return Err(anyhow!("relay server KEM ciphertext has the wrong length"));
    }

    // Pin check BEFORE the signature check. The signature below is verified
    // under the key the server just sent; only the pin says that key is the
    // right one. Public values, so a plain comparison is fine.
    let presented = compute_identity_fingerprint(&server_hello.falcon_vk, &server_hello.slh_dsa_vk);
    match policy {
        PinPolicy::Require(pin) => {
            if &presented != pin.as_bytes() {
                return Err(anyhow!(
                    "relay server identity mismatch: pinned {pin}, peer presented {}; \
                     refusing the session (possible on-path impersonation)",
                    format_fingerprint(&presented)
                ));
            }
        }
        PinPolicy::Unpinned => {
            warn!(
                "relay client is UNPINNED: accepting server identity {} without verifying it",
                format_fingerprint(&presented)
            );
        }
    }

    // The transcript of the hello this end sent and the one it read, both
    // versions included. Authenticate the server before deriving anything
    // from the exchange: nothing is decapsulated before this check.
    let transcript = relay_transcript_of(&hello, &server_hello);
    let ok = PqKeyExchange::verify_falcon(
        &transcript,
        &server_hello.transcript_sig,
        &server_hello.falcon_vk,
    )?;
    if !ok {
        return Err(anyhow!(
            "relay server transcript signature did not verify (it covers both versions); \
             refusing the session"
        ));
    }

    let secret = kem.decapsulate(&server_hello.kem_ciphertext)?;

    // The client sends on c2s and receives on s2c.
    let link = RekeyLink::new()?;
    Ok(RelaySession {
        send: DirectionalCipher::new(
            &derive_directional_key(&secret, &transcript, &kdf::RELAY_KEY_C2S),
            link.clone(),
            Role::Sending,
        ),
        recv: DirectionalCipher::new(
            &derive_directional_key(&secret, &transcript, &kdf::RELAY_KEY_S2C),
            link,
            Role::Receiving,
        ),
        peer_falcon_vk: server_hello.falcon_vk,
    })
}

/// Server side of the relay handshake. Admission runs in this order, all of it
/// before anything is spent on the peer: the wire version, read on its own
/// first; the whole hello, parsed strictly (no bytes after its last field);
/// the field lengths; the client allow-list (finding R1); the hello
/// signature (proof of possession, which binds this `kem_ek` and, since
/// `relay-7`, the version to the presented identity); freshness of the
/// signed timestamp; and first sight in the replay guard. Only then does the
/// server encapsulate.
///
/// The library entry point, and what the tests drive. The binary's relay
/// server runs the same two halves with its backend dial between them
/// (`handle_inbound`), so it never calls this, hence the bin-side allow.
///
/// This form puts no limit on how many hellos one client is admitted with:
/// the relay server itself counts them, as [`server_handshake_limited`]
/// does.
#[allow(dead_code)]
pub async fn server_handshake(
    stream: &mut TcpStream,
    identity: &PqKeyExchange,
    clients: &ClientPolicy,
    guard: &Mutex<ReplayGuard>,
) -> Result<RelaySession> {
    let hello = admit_client(stream, clients, guard, None).await?;
    answer_client(stream, identity, hello).await
}

/// [`server_handshake`], with the client's allowance of handshakes: a hello
/// that passed every check is counted in `handshakes` and remembered in the
/// replay guard as one step, and one that is over the allowance is refused
/// and not remembered. So the allowance bounds a client's share of the
/// guard too. `source` is the address the connection came from; it is what
/// is counted where any client is accepted. The library's and the tests';
/// the binary's server runs the halves itself, hence the bin-side allow.
#[allow(dead_code)]
pub async fn server_handshake_limited(
    stream: &mut TcpStream,
    identity: &PqKeyExchange,
    clients: &ClientPolicy,
    guard: &Mutex<ReplayGuard>,
    handshakes: &Mutex<ClientLimiter>,
    source: IpAddr,
) -> Result<RelaySession> {
    let hello = admit_client(stream, clients, guard, Some((handshakes, source))).await?;
    answer_client(stream, identity, hello).await
}

/// First half of [`server_handshake`]: read the client's hello and run every
/// admission check on it, with the count of the client's handshakes when
/// `limit` is given. Nothing is written to the client, and nothing is spent
/// on it beyond the checks.
async fn admit_client(
    stream: &mut TcpStream,
    clients: &ClientPolicy,
    guard: &Mutex<ReplayGuard>,
    limit: Option<(&Mutex<ClientLimiter>, IpAddr)>,
) -> Result<RelayHello> {
    let raw = read_len_prefixed(stream, MAX_HELLO_BYTES).await?;
    check_version(&peer_version(&raw, "relay hello")?)?;
    let hello: RelayHello = parse_hello(&raw, "relay hello")?;

    if hello.kem_ek.len() != ML_KEM_768_EK_LEN {
        return Err(anyhow!("relay client KEM key has the wrong length"));
    }
    if hello.falcon_vk.len() != FALCON_512_VK_LEN {
        return Err(anyhow!("relay client Falcon vk has the wrong length"));
    }
    if hello.slh_dsa_vk.len() != SLH_DSA_SHAKE128F_VK_LEN {
        return Err(anyhow!("relay client SLH-DSA vk has the wrong length"));
    }

    // Allow-list first: a stranger costs one fingerprint hash, nothing more.
    let presented = compute_identity_fingerprint(&hello.falcon_vk, &hello.slh_dsa_vk);
    match clients {
        ClientPolicy::Authorized(list) => {
            if !list.iter().any(|p| p.as_bytes() == &presented) {
                return Err(anyhow!(
                    "relay client {} is not in the allow-list; refusing before encapsulation",
                    format_fingerprint(&presented)
                ));
            }
        }
        ClientPolicy::AnyClient => warn!(
            "relay server is OPEN to any client: accepting {} with no allow-list",
            format_fingerprint(&presented)
        ),
    }
    // Then proof of possession: the allow-list only proves the hello NAMES an
    // allowed key; the signature proves the sender HOLDS it and chose this
    // kem_ek and this version.
    if !hello.verify_sig()? {
        return Err(anyhow!(
            "relay hello signature does not verify under the presented falcon_vk (it covers \
             the version)"
        ));
    }
    // Then freshness and first sight, so a recording is worthless.
    let skew = hello.timestamp.abs_diff(unix_now());
    if skew > HELLO_MAX_SKEW_SECS {
        return Err(anyhow!(
            "relay hello timestamp is {skew} s from server time (max {HELLO_MAX_SKEW_SECS} s): \
             stale, future-dated, or a replay"
        ));
    }
    {
        // Who the handshake is counted for: the key, where keys are listed;
        // the source address, where anyone may bring a key of their own.
        let counted_as = match clients {
            ClientPolicy::Authorized(_) => format_fingerprint(&presented),
            ClientPolicy::AnyClient => match limit {
                Some((_, source)) => crate::proxy::source_of(source).to_string(),
                None => String::new(),
            },
        };
        let now = Instant::now();
        let mut guard = guard.lock().unwrap_or_else(|p| p.into_inner());
        // Counted only when the hello is neither a replay nor refused for
        // lack of room, and remembered only when it is counted
        // (`ReplayGuard::check_and_insert_if`, outside the Verus proof).
        let verdict = guard.check_and_insert_if(hello.client_random, now, || match limit {
            Some((handshakes, _)) => count_handshake(handshakes, &counted_as, now),
            None => Ok(()),
        });
        match verdict {
            Ok(Verdict::Fresh) => {}
            Ok(Verdict::Replay) => {
                return Err(anyhow!(
                "replayed relay hello: this client_random was already admitted inside the window"
            ))
            }
            Ok(Verdict::Full) => {
                return Err(anyhow!(
                    "relay hello replay cache full at {} entries; refusing rather than reopening \
                     the replay window",
                    guard.len()
                ))
            }
            Err(per_minute) => return Err(over_allowance(&counted_as, per_minute)),
        }
    }
    Ok(hello)
}

/// Second half of [`server_handshake`]: encapsulate to the admitted hello's
/// key, sign the transcript, send the server hello, and derive the session.
async fn answer_client(
    stream: &mut TcpStream,
    identity: &PqKeyExchange,
    hello: RelayHello,
) -> Result<RelaySession> {
    let (kem_ct, secret) = encapsulate_to(&hello.kem_ek)?;

    let mut server_hello = RelayServerHello {
        version: RELAY_VERSION.to_string(),
        server_random: random_bytes::<32>(),
        falcon_vk: identity.falcon_pk_bytes().to_vec(),
        slh_dsa_vk: identity.slh_dsa_pk_bytes().to_vec(),
        kem_ciphertext: kem_ct,
        transcript_sig: Vec::new(),
    };
    // The transcript of the hello it admitted, with the client's version as
    // received, and of the hello it sends, then the signature in its field.
    let transcript = relay_transcript_of(&hello, &server_hello);
    server_hello.transcript_sig =
        identity.sign_falcon(SignSite::RelayServerTranscript, &transcript)?;
    write_len_prefixed(stream, &bincode::serialize(&server_hello)?).await?;

    // The server sends on s2c and receives on c2s: the mirror of the client.
    let link = RekeyLink::new()?;
    Ok(RelaySession {
        send: DirectionalCipher::new(
            &derive_directional_key(&secret, &transcript, &kdf::RELAY_KEY_S2C),
            link.clone(),
            Role::Sending,
        ),
        recv: DirectionalCipher::new(
            &derive_directional_key(&secret, &transcript, &kdf::RELAY_KEY_C2S),
            link,
            Role::Receiving,
        ),
        peer_falcon_vk: hello.falcon_vk,
    })
}

// ---------------------------------------------------------------------------
// Full-duplex splice
// ---------------------------------------------------------------------------

/// Carry bytes both ways between a plaintext socket and an encrypted peer
/// socket until either side closes, holding every COMMIT position to the
/// default window ([`DEFAULT_COMMIT_WINDOW`]); see [`splice_with`]. Each call
/// has places of its own ([`CommitWindow`]): sessions that share a key
/// source should call [`splice_with`] with clones of one window instead.
/// Library API; the binary's relays call [`splice_with`] with their
/// configured window, hence the bin-side allow.
#[allow(dead_code)]
pub async fn splice(
    plain: TcpStream,
    encrypted: TcpStream,
    session: RelaySession,
) -> Result<(u64, u64)> {
    let spliced = splice_with(
        plain,
        encrypted,
        session,
        &CommitWindow::default(),
        IDLE_TIMEOUT,
    )
    .await?;
    Ok((spliced.sent, spliced.received))
}

/// [`splice`] with the idle timeout given explicitly.
///
/// Exists so the reaper can be tested in milliseconds rather than ten minutes.
/// Prefer [`splice`] everywhere else, so every connection in the fleet shares
/// one policy.
#[allow(dead_code)]
pub async fn splice_with_idle_timeout(
    plain: TcpStream,
    encrypted: TcpStream,
    session: RelaySession,
    idle: Duration,
) -> Result<(u64, u64)> {
    let spliced = splice_with(plain, encrypted, session, &CommitWindow::default(), idle).await?;
    Ok((spliced.sent, spliced.received))
}

/// What one spliced session carried, each way, and how often its COMMIT
/// windows overran.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spliced {
    /// Bytes read from the plaintext socket and sent sealed.
    pub sent: u64,
    /// Bytes opened and written to the plaintext socket.
    pub received: u64,
    /// COMMIT positions in this session whose work took longer than the
    /// window ([`CommitWindow`]).
    pub overruns: u64,
}

/// Carry bytes both ways between a plaintext socket and an encrypted peer
/// socket until either side closes, holding every COMMIT position to
/// `window`.
///
/// Runs two tasks, one per direction, each owning its directional cipher.
/// They share only the endpoint's [`RekeyLink`], which each locks briefly
/// for each record; neither holds it while it waits on the network, the
/// application, a physical key source or a window. A direction that ends
/// shuts its side down (the receiving task the plaintext socket's write half,
/// the sending task the encrypted socket's), and the other task runs on until
/// its own read ends: when the application or the peer closes, or after the
/// idle timeout.
///
/// The windows ([`CommitWindow`]): the sending task takes a place, seals the
/// opening COMMIT at once and sends it no earlier than the window's length
/// after this function starts (or after it got its place, if it had to wait
/// for one); at a boundary it takes a place and sends the COMMIT no earlier
/// than that after the read that supplied the COMMIT's data returned (or
/// after the place). It reads nothing meanwhile, so the application's bytes
/// gather for the next read the same way under every policy. The receiving
/// task notes when each record has been read in full; for a COMMIT, or a
/// record it refuses, it takes a place, and it writes the COMMIT's data, and
/// opens nothing more, until the window's length after that (or after the
/// place). A seal that fails or a record refused ends that direction at the
/// same point. Sessions that share a pad, or any key source, should share
/// one window (clones of it), so that they share its places: a relay server
/// or client does.
pub async fn splice_with(
    plain: TcpStream,
    encrypted: TcpStream,
    session: RelaySession,
    window: &CommitWindow,
    idle: Duration,
) -> Result<Spliced> {
    splice_inner(plain, encrypted, session, window, idle, None).await
}

/// How long an end of a switch of suite waits for the peer's next message
/// before it gives the switch up, unless [`SwitchLink::with_patience`] says
/// otherwise. A hello or an answer under a hash suite takes one signature,
/// which on a small board can take seconds.
pub const SWITCH_PATIENCE: Duration = Duration::from_secs(60);

/// What an end of a tunnel calls with each thing that happens in a switch
/// of suite: what happened, and the serial of the order of the root whose
/// ask it is of, when an order's it is.
type SwitchSaid = Box<dyn Fn(&crate::tunnel_switch::Report, Option<u64>) + Send + Sync>;

/// What [`splice_switching`] drives the switches of suite of one tunnel
/// with: this end's part of them, where the asks to move come from (the
/// gateway's end alone), and who is told what happened.
pub struct SwitchLink {
    end: crate::tunnel_switch::End,
    asks: Option<tokio::sync::broadcast::Receiver<Suite>>,
    said: SwitchSaid,
    patience: Duration,
}

impl SwitchLink {
    /// The gateway's end: each suite that arrives on `asks` is asked of the
    /// device. `said` is called with each thing that happens.
    pub fn gateway(
        end: crate::tunnel_switch::GatewaySwitch,
        asks: tokio::sync::broadcast::Receiver<Suite>,
        said: impl Fn(&crate::tunnel_switch::Report, Option<u64>) + Send + Sync + 'static,
    ) -> Self {
        SwitchLink {
            end: crate::tunnel_switch::End::Gateway(end),
            asks: Some(asks),
            said: Box::new(said),
            patience: SWITCH_PATIENCE,
        }
    }

    /// The device's end, which answers the gateway's asks.
    pub fn device(
        end: crate::tunnel_switch::DeviceSwitch,
        said: impl Fn(&crate::tunnel_switch::Report, Option<u64>) + Send + Sync + 'static,
    ) -> Self {
        SwitchLink {
            end: crate::tunnel_switch::End::Device(end),
            asks: None,
            said: Box::new(said),
            patience: SWITCH_PATIENCE,
        }
    }

    /// Wait `patience` for the peer's next message, not [`SWITCH_PATIENCE`].
    pub fn with_patience(mut self, patience: Duration) -> Self {
        self.patience = patience;
        self
    }
}

/// [`splice_with`] for a tunnel that takes the messages of a switch of
/// suite ([`RelaySession::from_wire4_switching`], `src/tunnel_switch.rs`).
///
/// A third task holds this end's part of the switches. The receiving task
/// hands it each message of a switch it opens, in place of writing it to
/// the application, and goes on with the next record at once: the checks
/// and the signature a message costs, which run off the runtime's workers,
/// hold up no record of either direction. What that task has to send goes
/// to the sending task, which seals it as the data of one record, marked,
/// between two records of the application's data: at a COMMIT position it
/// takes the window as any data does.
///
/// So the records of the application keep their sizes, their order and
/// their windows. The records of a switch are added to them: an observer
/// sees their count, sizes and times.
///
/// A message that arrives while four wait to be judged is dropped, with a
/// line in the log: the switch then fails by this end's patience, and the
/// tunnel carries on.
// The library's: the binary's server and client hand their tunnels a link
// themselves (`handle_inbound`, `handle_outbound`).
#[allow(dead_code)]
pub async fn splice_switching(
    plain: TcpStream,
    encrypted: TcpStream,
    session: RelaySession,
    window: &CommitWindow,
    idle: Duration,
    link: SwitchLink,
) -> Result<Spliced> {
    if session.switch_binding().is_none() {
        return Err(anyhow!(
            "relay: this tunnel was not opened to take the messages of a switch of suite"
        ));
    }
    splice_inner(plain, encrypted, session, window, idle, Some(link)).await
}

/// Messages of a switch that may wait between two tasks of one tunnel.
const SWITCH_QUEUE: usize = 4;

/// The next suite to ask for, or nothing more when whoever asks is gone.
/// Waits for ever where this end takes no asks.
async fn next_ask(asks: &mut Option<tokio::sync::broadcast::Receiver<Suite>>) -> Option<Suite> {
    use tokio::sync::broadcast::error::RecvError;
    let Some(rx) = asks.as_mut() else {
        return std::future::pending().await;
    };
    loop {
        match rx.recv().await {
            Ok(suite) => return Some(suite),
            // Asks were missed: the next one is the one that counts.
            Err(RecvError::Lagged(_)) => continue,
            Err(RecvError::Closed) => return None,
        }
    }
}

/// A message of a switch between the tasks of a tunnel: its bytes, and
/// whether its record is the one after which its direction takes the
/// secret of the switch. To the sending task, what the end asked
/// (`tunnel_switch::Step::with_key`); from the receiving task, what the
/// record did.
type SwitchMessage = (Vec<u8>, bool);

/// The next message of a switch to send, or nothing more when the task that
/// makes them is gone. Waits for ever on a tunnel that has no such task.
async fn next_switch_message(
    queue: &mut Option<tokio::sync::mpsc::Receiver<SwitchMessage>>,
) -> Option<SwitchMessage> {
    match queue.as_mut() {
        Some(rx) => rx.recv().await,
        None => std::future::pending().await,
    }
}

/// The next change of a value in force, or for ever when nothing can
/// change it any more.
async fn next_change<T>(later: &mut Option<tokio::sync::watch::Receiver<T>>) {
    let Some(receiver) = later.as_mut() else {
        return std::future::pending().await;
    };
    if receiver.changed().await.is_err() {
        // Whoever put values in force is gone.
        *later = None;
        return;
    }
    receiver.borrow_and_update();
}

/// What the task of a tunnel's switches last did for the order of the root
/// in force.
struct ActedOn {
    /// The order's serial.
    order: u64,
    /// The suite it asked the device for; none where the client's line had
    /// no suite to move to, which it said.
    suite: Option<Suite>,
    /// The switch it asked for did not take place.
    failed: bool,
    /// And a clients' file was put in force since: ask once more.
    again: bool,
}

impl ActedOn {
    fn new(order: u64, suite: Option<Suite>) -> Self {
        ActedOn {
            order,
            suite,
            failed: false,
            again: false,
        }
    }

    /// Nothing more is to be asked for `order` and `suite`: it was asked,
    /// and is not to be asked again.
    fn covers(&self, order: u64, suite: Option<Suite>) -> bool {
        self.order == order && self.suite == suite && !self.again
    }
}

/// The task that holds one end's part of the switches of a tunnel: it
/// takes the asks and the peer's messages, one at a time, hands what is to
/// be sent to the sending task, and says what happened. It ends when the
/// receiving direction or the sending one does.
///
/// At the gateway's end it also follows the order of the root in force
/// (`tunnel_switch::GatewaySwitch::by_order`): when the order asks the
/// tunnel to move, it asks the device, once. If that switch does not take
/// place it asks once more after each clients' file put in force, since
/// the file may then list what was missing; a clients' file put in force
/// while the ask is under way changes nothing, the hello being judged
/// against the file in force when it comes. A switch so asked that does
/// not take place
/// is said with the order's serial, which is what makes it an alarm in the
/// audit log (`handle_inbound`); the tunnel then runs on, on the suite it
/// was on, until the order's second moment closes it (`let_in_no_longer`).
/// So does a tunnel whose client's line has no suite to move to, which is
/// said once and asked nothing.
async fn drive_switch(
    link: SwitchLink,
    mut incoming: tokio::sync::mpsc::Receiver<SwitchMessage>,
    outgoing: tokio::sync::mpsc::Sender<SwitchMessage>,
) {
    use crate::tunnel_switch::{ByOrder, Report};

    let SwitchLink {
        mut end,
        mut asks,
        said,
        patience,
    } = link;
    let (mut later_orders, mut later_clients) = match end.changes() {
        Some((orders, clients)) => (Some(orders), Some(clients)),
        None => (None, None),
    };
    // What the order in force was last acted on for.
    let mut acted: Option<ActedOn> = None;
    // The serial of the order whose ask is under way, if an order's is.
    let mut order_of_ask: Option<u64> = None;
    let mut give_up_at = tokio::time::Instant::now();
    loop {
        let awaited = end.awaited();
        let by_order = end.by_order(unix_now());
        // Whose ask the reports of this step are of: the one under way
        // until a new ask replaces it, the new one from its `Asked` on.
        let before = order_of_ask;
        // A tunnel with nowhere to move is said, once for an order, and the
        // task then waits like any other: nothing here loops without
        // waiting, whatever this task holds of what it has said.
        if let ByOrder::Nowhere { order, closes_at } = by_order {
            if !acted
                .as_ref()
                .is_some_and(|acted| acted.order == order && acted.suite.is_none())
            {
                acted = Some(ActedOn::new(order, None));
                let report = Report::Failed {
                    suite: None,
                    why: format!(
                        "order {order} of the root retires the suite of this tunnel, and its \
                         client's line has no suite this gateway can move it to: nothing is \
                         asked, and the tunnel is closed at the order's second moment \
                         ({closes_at}, in seconds since 1970, UTC)"
                    ),
                };
                warn!("relay: switch of suite: {report}");
                said(&report, Some(order));
            }
        }
        let step = match by_order {
            ByOrder::Move { suite, order }
                if !acted
                    .as_ref()
                    .is_some_and(|acted| acted.covers(order, Some(suite))) =>
            {
                acted = Some(ActedOn::new(order, Some(suite)));
                order_of_ask = Some(order);
                info!(
                    "relay: order {order} of the root retires the suite of this tunnel: asking \
                     its device to move to {}",
                    suite.name()
                );
                end.ask(suite)
            }
            _ => {
                // The order asks from a moment that has not come: wake
                // then. The clock is read again at the top of the loop.
                let wake = match by_order {
                    ByOrder::NotBefore { at, .. } => {
                        Some(Duration::from_secs(at.saturating_sub(unix_now()).max(1)))
                    }
                    _ => None,
                };
                tokio::select! {
                    ask = next_ask(&mut asks) => match ask {
                        Some(suite) => {
                            order_of_ask = None;
                            end.ask(suite)
                        }
                        None => {
                            asks = None;
                            continue;
                        }
                    },
                    message = incoming.recv() => {
                        let Some((message, with_key)) = message else {
                            return;
                        };
                        let now = unix_now();
                        // The checks and the signature run off the runtime's
                        // workers: a hash suite's signature can take seconds.
                        let judged = tokio::task::spawn_blocking(move || {
                            let mut end = end;
                            let step = end.on_message(&message, with_key, now);
                            (end, step)
                        })
                        .await;
                        match judged {
                            Ok((back, step)) => {
                                end = back;
                                step
                            }
                            Err(e) => {
                                warn!(
                                    "relay: the work on a message of a switch of suite did not \
                                     finish: {e}"
                                );
                                return;
                            }
                        }
                    },
                    _ = tokio::time::sleep_until(give_up_at), if awaited.is_some() => {
                        end.give_up(patience)
                    }
                    _ = next_change(&mut later_orders) => continue,
                    _ = next_change(&mut later_clients) => {
                        // A switch the order asked for that did not take
                        // place is asked once more: the file may now list
                        // what was missing.
                        if let Some(acted) = acted.as_mut() {
                            acted.again = acted.failed;
                        }
                        continue;
                    }
                    _ = wait_for(wake), if wake.is_some() => continue,
                }
            }
        };
        // The patience is for one message of one ask: it starts anew when
        // what is awaited changes, and at nothing else.
        if end.awaited().is_some() && end.awaited() != awaited {
            give_up_at = tokio::time::Instant::now() + patience;
        }
        for report in &step.reports {
            // A new ask says first what became of the one it replaced.
            let order = match report {
                Report::Asked(_) => order_of_ask,
                _ if order_of_ask != before => before,
                _ => order_of_ask,
            };
            match report {
                Report::Failed { .. } => {
                    warn!("relay: switch of suite: {report}");
                    if let Some(acted) = acted.as_mut().filter(|acted| Some(acted.order) == order) {
                        acted.failed = true;
                    }
                }
                _ => info!("relay: switch of suite: {report}"),
            }
            said(report, order);
        }
        // Nothing awaited: the ask an order made has run to its end.
        if end.awaited().is_none() {
            order_of_ask = None;
        }
        if let Some(message) = step.send {
            if outgoing.send((message, step.with_key)).await.is_err() {
                return;
            }
        }
    }
}

async fn splice_inner(
    plain: TcpStream,
    encrypted: TcpStream,
    session: RelaySession,
    window: &CommitWindow,
    idle: Duration,
    link: Option<SwitchLink>,
) -> Result<Spliced> {
    // The opening COMMIT's window starts here, before any key is drawn.
    let start = tokio::time::Instant::now();
    let overruns = Arc::new(AtomicU64::new(0));
    let (mut plain_r, mut plain_w) = plain.into_split();
    let (mut enc_r, mut enc_w) = encrypted.into_split();
    let RelaySession { send, recv, .. } = session;
    // The switches of suite, on a tunnel that takes them: what the
    // receiving task hands this end's part of them, what that part hands
    // the sending task, and the task that holds it.
    let (mut switch_out, switch_in, switch_task) = match link {
        Some(link) => {
            let (in_tx, in_rx) = tokio::sync::mpsc::channel(SWITCH_QUEUE);
            let (out_tx, out_rx) = tokio::sync::mpsc::channel(SWITCH_QUEUE);
            let task = tokio::spawn(drive_switch(link, in_rx, out_tx));
            (Some(out_rx), Some(in_tx), Some(task))
        }
        None => (None, None, None),
    };
    let _stop_switch = switch_task.map(|task| StopWhenDropped(task.abort_handle()));
    // Boxed, so handing them to the blocking pool at a COMMIT moves a
    // pointer, not the key (`off_the_runtime`).
    let (mut send, mut recv) = (Box::new(send), Box::new(recv));

    // plaintext in, sealed out
    let (out_window, out_overruns) = (window.clone(), overruns.clone());
    let outbound = tokio::spawn(async move {
        // Close epoch 0 with the opening COMMIT before reading anything,
        // under every policy: with a physical key when the policy asks for
        // one, so no data rests on the handshake key alone, and in any case
        // so that every session looks the same on the wire. Sealed once its
        // window has a place, off the runtime's workers, and sent when the
        // window ends.
        let window = out_window.open(start).await;
        let opening = match off_the_runtime(send, |s| s.seal_opening_commit()).await {
            Ok((s, opening)) => {
                send = s;
                opening
            }
            Err(e) => {
                warn!("{e}");
                let _ = enc_w.shutdown().await;
                return 0;
            }
        };
        out_window
            .hold(window, &out_overruns, "sealing the opening COMMIT")
            .await;
        match opening {
            Ok(record) => {
                info!(
                    "relay: RATCHET send epoch 0 -> 1 before any data, {}",
                    ratchet_log_label(&send, true)
                );
                if write_len_prefixed(&mut enc_w, &record).await.is_err() {
                    let _ = enc_w.shutdown().await;
                    return 0;
                }
            }
            Err(e) => {
                warn!("relay: {e}");
                let _ = enc_w.shutdown().await;
                return 0;
            }
        }
        let mut buf = vec![0u8; CHUNK_BYTES];
        let mut total = 0u64;
        let mut records = 0u64;
        // The plaintext side is idle once a read of it has waited `idle`.
        // A message of a switch sent meanwhile does not start that wait
        // again.
        let mut idle_at = tokio::time::Instant::now() + idle;
        loop {
            // The next record's data: the application's bytes, or a message
            // of a switch of suite that this end has to send.
            // A message that waits goes first, so that the application's
            // traffic cannot hold a switch back.
            let (n, message, with_key) = tokio::select! {
                biased;
                message = next_switch_message(&mut switch_out) => match message {
                    Some((message, with_key)) => (0, Some(message), with_key),
                    None => {
                        switch_out = None;
                        continue;
                    }
                },
                read = plain_r.read(&mut buf) => match read {
                    Ok(0) => break,
                    Ok(n) => (n, None, false),
                    Err(e) => {
                        debug!("relay: plaintext read ended: {e}");
                        break;
                    }
                },
                _ = tokio::time::sleep_until(idle_at) => {
                    debug!("relay: plaintext side idle for {idle:?}, reaping");
                    break;
                }
            };
            let switch = message.is_some();
            let data: &[u8] = message.as_deref().unwrap_or(&buf[..n]);
            // A boundary COMMIT's window starts when the read that supplies
            // its data returned, or when it got its place.
            let read_at = tokio::time::Instant::now();
            let epoch_before = send.epoch();
            // The record after which this direction takes the secret of a
            // switch is a COMMIT wherever it falls in the epoch: it takes a
            // window as any COMMIT does.
            let (window, sealed) = if with_key || send.next_seal_commits() {
                let window = out_window.open(read_at).await;
                let data = data.to_vec();
                let work = move |s: &mut DirectionalCipher| {
                    if with_key {
                        s.seal_switch_commit(&data)
                    } else if switch {
                        s.seal_switch(&data)
                    } else {
                        s.seal(&data)
                    }
                };
                match off_the_runtime(send, work).await {
                    Ok((s, sealed)) => {
                        send = s;
                        (Some(window), sealed)
                    }
                    Err(e) => {
                        warn!("{e}");
                        break;
                    }
                }
            } else if switch {
                (None, send.seal_switch(data))
            } else {
                (None, send.seal(data))
            };
            let commit = send.epoch() != epoch_before;
            // A data record whose seal failed (only the random source can
            // make one fail) ends the direction at a window's end too.
            let window = match window {
                None if sealed.is_err() => Some(out_window.open(read_at).await),
                window => window,
            };
            if let Some(window) = window {
                out_window
                    .hold(window, &out_overruns, "sealing a COMMIT")
                    .await;
            }
            let record = match sealed {
                Ok(r) => r,
                Err(e) => {
                    warn!("relay: seal failed: {e}");
                    break;
                }
            };
            records += 1;
            // The rekey is silent by design, so say so out loud. This is the
            // path qssh failed at 508 times out of 508, and a soak that cannot
            // show it happening has not tested it.
            if commit {
                info!(
                    "relay: RATCHET send epoch {} -> {} after {records} records, {}",
                    epoch_before,
                    send.epoch(),
                    ratchet_log_label(&send, true)
                );
            }
            if write_len_prefixed(&mut enc_w, &record).await.is_err() {
                break;
            }
            total += n as u64;
            if !switch {
                idle_at = tokio::time::Instant::now() + idle;
            }
        }
        let _ = enc_w.shutdown().await;
        total
    });

    // sealed in, plaintext out
    let (in_window, in_overruns) = (window.clone(), overruns.clone());
    let inbound = tokio::spawn(async move {
        let mut total = 0u64;
        let mut records = 0u64;
        loop {
            let record =
                match tokio::time::timeout(idle, read_len_prefixed(&mut enc_r, MAX_RECORD_BYTES))
                    .await
                {
                    Err(_) => {
                        debug!("relay: encrypted side idle for {idle:?}, reaping");
                        break;
                    }
                    Ok(Ok(r)) => r,
                    Ok(Err(_)) => break,
                };
            // Read in full: a COMMIT's window starts here, or when it got its
            // place. The type is inside the encryption, so every record's
            // arrival is noted.
            let arrived = tokio::time::Instant::now();
            let epoch_before = recv.epoch();
            // A message of a switch of suite is taken only where a task
            // holds this end's part of the switches.
            let checked = recv.check_record(&record, switch_in.is_some());
            let switch = matches!(&checked, Ok(checked) if checked.switch);
            let with_key = matches!(&checked, Ok(checked) if checked.takes_switch_key());
            // A COMMIT, and a record this end refuses, take a window, and a
            // place for it first. The slot a COMMIT makes due is already
            // settled (`check_record`), so the wait cannot move it.
            let window = match &checked {
                Ok(checked) if !checked.is_commit() => None,
                _ => Some(in_window.open(arrived).await),
            };
            // A COMMIT's slow work (the physical key, ML-KEM) runs off the
            // runtime's workers.
            let opened = match checked {
                Ok(checked) if checked.is_commit() => {
                    match off_the_runtime(recv, move |r| r.finish_open(checked)).await {
                        Ok((r, opened)) => {
                            recv = r;
                            opened
                        }
                        Err(e) => {
                            warn!("{e}");
                            break;
                        }
                    }
                }
                Ok(checked) => recv.finish_open(checked),
                Err(e) => Err(e),
            };
            let commit = recv.epoch() != epoch_before;
            // Opening a data record cannot fail today; if it ever did, it
            // would end the direction at a window's end too.
            let window = match window {
                None if opened.is_err() => Some(in_window.open(arrived).await),
                window => window,
            };
            if let Some(window) = window {
                let what = if commit {
                    "opening a COMMIT"
                } else {
                    "refusing a record"
                };
                in_window.hold(window, &in_overruns, what).await;
            }
            let plaintext = match opened {
                Ok(p) => p,
                Err(e) => {
                    // A failure here is authentication failing, not a hiccup.
                    warn!("relay: rejecting record: {e}");
                    break;
                }
            };
            records += 1;
            if commit {
                info!(
                    "relay: RATCHET recv epoch {} -> {} after {records} records, {}",
                    epoch_before,
                    recv.epoch(),
                    ratchet_log_label(&recv, false)
                );
            }
            if switch {
                // Not the application's: for this end's part of the
                // switches, which judges it in a task of its own.
                let handed = switch_in
                    .as_ref()
                    .is_some_and(|queue| queue.try_send((plaintext, with_key)).is_ok());
                if !handed {
                    warn!(
                        "relay: a message of a switch of suite was dropped: {SWITCH_QUEUE} wait \
                         to be judged, or nothing judges them any more"
                    );
                }
                continue;
            }
            if !plaintext.is_empty() && plain_w.write_all(&plaintext).await.is_err() {
                break;
            }
            total += plaintext.len() as u64;
        }
        let _ = plain_w.shutdown().await;
        total
    });

    // The two directions run in tasks of their own, which hold the sockets.
    // If this future is dropped before they end (a tunnel the gateway
    // closes at a reload of the clients' file, `handle_inbound`), they stop
    // with it and both sockets close; left alone they would carry the
    // tunnel on. A caller that awaits the splice to its end sees no
    // difference: stopping a task that has ended does nothing.
    let _stop_outbound = StopWhenDropped(outbound.abort_handle());
    let _stop_inbound = StopWhenDropped(inbound.abort_handle());

    let sent = outbound.await.unwrap_or(0);
    let received = inbound.await.unwrap_or(0);
    Ok(Spliced {
        sent,
        received,
        overruns: overruns.load(Ordering::Relaxed),
    })
}

/// Stops a task when it is dropped (`splice_with`).
struct StopWhenDropped(tokio::task::AbortHandle);

impl Drop for StopWhenDropped {
    fn drop(&mut self) {
        self.0.abort();
    }
}

// ---------------------------------------------------------------------------
// Server and client entry points
// ---------------------------------------------------------------------------

/// A physical key source and the policy to use it with, as a relay server or
/// client hands them to each session it opens.
#[derive(Clone)]
struct PhysicalKeys {
    source: Arc<dyn PhysicalKeySource>,
    policy: PhysicalKeyPolicy,
}

impl PhysicalKeys {
    /// Attach to a session that has just finished its handshake. This must
    /// come before `splice`, whose sending task seals the opening COMMIT as
    /// the first record of its direction (`seal_opening_commit`), and
    /// `use_physical_keys` refuses once any record exists. It draws no key:
    /// the first draw is that opening COMMIT, inside `splice`. Nothing that
    /// can fail runs between this and `splice` at either end: the relay
    /// server reaches its backend before it answers the client
    /// (`handle_inbound`), so a backend that cannot be reached costs no key
    /// at either end.
    fn attach(&self, session: &RelaySession) -> Result<()> {
        session.use_physical_keys(self.source.clone(), self.policy)
    }
}

/// What one end of a tunnel said of a switch of suite
/// ([`RelayServer::switch_reports`], [`RelayClient::switch_reports`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwitchReport {
    /// The tunnel: at a server the client's name in the clients' file, at a
    /// client the server's address.
    pub tunnel: String,
    pub report: crate::tunnel_switch::Report,
    /// The serial of the order of the root that made the gateway ask for
    /// the switch this is said of, when an order did; none for a switch a
    /// caller of the library asked for, and at a client.
    pub order: Option<u64>,
}

/// What the tunnels of one relay server or client share for the switches
/// of suite: where the asks to move come from (a server's tunnels alone
/// listen), where each end says what happened, and how long an end waits
/// for its peer.
#[derive(Clone)]
struct SwitchHub {
    asks: tokio::sync::broadcast::Sender<Suite>,
    reports: tokio::sync::broadcast::Sender<SwitchReport>,
    patience: Duration,
}

impl Default for SwitchHub {
    fn default() -> Self {
        SwitchHub {
            asks: tokio::sync::broadcast::channel(16).0,
            reports: tokio::sync::broadcast::channel(256).0,
            patience: SWITCH_PATIENCE,
        }
    }
}

impl SwitchHub {
    /// What a tunnel's end calls with each thing that happens: it goes to
    /// whoever listens ([`RelayServer::switch_reports`]), if anyone does.
    fn said_by(
        &self,
        tunnel: String,
    ) -> impl Fn(&crate::tunnel_switch::Report, Option<u64>) + Send + Sync + 'static {
        let reports = self.reports.clone();
        move |report, order| {
            let _ = reports.send(SwitchReport {
                tunnel: tunnel.clone(),
                report: report.clone(),
                order,
            });
        }
    }
}

/// Relay server: accept encrypted connections, dial a plaintext backend.
///
/// One socket, one task, one key schedule per connection. Nothing is shared
/// between connections, which is what lets this scale past the point where the
/// old tunnel design failed. The one exception is a physical key source, when
/// set: it is the link to the one peer, and every session draws on it.
pub struct RelayServer {
    /// The handshake this server answers, and who it lets in under it.
    how: Arc<ServerHandshake>,
    backend: SocketAddr,
    max_connections: usize,
    live: Arc<AtomicU64>,
    per_ip: Arc<Mutex<HashMap<IpAddr, u32>>>,
    /// Admitted hello identifiers inside the freshness window (replay guard).
    guard: Arc<Mutex<ReplayGuard>>,
    /// Each client's handshakes of the last minute.
    handshakes: Arc<Mutex<ClientLimiter>>,
    /// Physical keys and the COMMIT window, for every session.
    setup: SessionSetup,
    /// The switches of suite of the tunnels that take them.
    switches: SwitchHub,
}

/// The handshake a relay server answers. One listener, one handshake: a
/// server set for wire 4.0 refuses a `relay-7` hello as malformed, and the
/// reverse.
enum ServerHandshake {
    /// `relay-7`: the identity of two keys, Falcon-512 signatures,
    /// ML-KEM-768, and a list of clients by fingerprint (finding R1).
    Relay7 {
        identity: Arc<PqKeyExchange>,
        clients: Arc<ClientPolicy>,
    },
    /// Wire 4.0, for a tunnel (`handshake4::Purpose::Tunnel`): the suites,
    /// the named clients and the pins of key delivery. The gateway's
    /// `gateway-handshake` keys sign; a client is let in if its line of the
    /// clients' file says `tunnel=yes`.
    ///
    /// The clients' file is the one in force when a hello arrives; a reload
    /// replaces it (`src/reload.rs`), and a tunnel that the file of a later
    /// moment would no longer open is closed ([`let_in_no_longer`]).
    ///
    /// The order of the root in force, if the gateway trusts a root
    /// (`src/suite_order.rs`), is the one of the moment a hello arrives too;
    /// a tunnel on a suite that an order retires is asked to move from the
    /// order's first moment, if its client answers such asks
    /// (`drive_switch`), and is closed at the moment the order refuses the
    /// suite if it is still on it.
    Wire4 {
        keys: Arc<KeyStore>,
        registry: Arc<Live<ClientRegistry>>,
        orders: Arc<crate::suite_order::Orders>,
    },
}

/// What the audit log says of a tunnel that opened.
struct Opened {
    /// The client: its fingerprint under `relay-7`, its name under wire 4.0.
    client: String,
    wire: &'static str,
    /// The suite of wire 4.0. `relay-7` has no choice of one.
    suite: Option<Suite>,
}

impl Opened {
    fn log(&self, peer: &SocketAddr) {
        let (key_exchange, signature) = match self.suite {
            Some(suite) => (suite.kem().name(), suite.sig().name()),
            // What `relay-7` exchanges keys and signs its handshake with.
            None => ("ML-KEM-768", "Falcon-512"),
        };
        crate::audit::log_tunnel_open(
            peer,
            &crate::audit::TunnelOpened {
                client: &self.client,
                wire: self.wire,
                suite: self.suite.map(|s| s.name()),
                key_exchange,
                signature,
            },
        );
    }
}

/// What a relay server or client hands every session it opens: the physical
/// keys, when configured, and the COMMIT window, whose clones share one
/// count of overruns.
#[derive(Clone, Default)]
struct SessionSetup {
    physical: Option<PhysicalKeys>,
    window: CommitWindow,
}

impl SessionSetup {
    /// Say at startup what every session will do.
    fn announce(&self, who: &str) {
        if let Some(p) = &self.physical {
            info!(
                "{who}: every session takes physical keys, policy {:?}",
                p.policy
            );
        }
        if self.window.length().is_zero() {
            warn!(
                "{who}: the COMMIT window is 0 (relay.commit_window_ms = 0), so COMMIT positions \
                 are not held to a fixed time: their timing can show the physical key policy, \
                 whether a step used a physical key, and ML-KEM use. Meant for tests only."
            );
        } else {
            info!(
                "{who}: every COMMIT position takes {:?}, whatever its work, with at most {} \
                 open at once in all sessions",
                self.window.length(),
                self.window.slots()
            );
        }
    }
}

impl RelayServer {
    pub fn new(
        identity: Arc<PqKeyExchange>,
        backend: SocketAddr,
        max_connections: usize,
        clients: ClientPolicy,
    ) -> Self {
        Self::with_handshake(
            ServerHandshake::Relay7 {
                identity,
                clients: Arc::new(clients),
            },
            backend,
            max_connections,
        )
    }

    /// A relay server whose tunnels open under wire 4.0
    /// (`src/handshake4.rs`): the client offers suites, the server takes
    /// the first of that client's list that was offered, and signs with its
    /// `gateway-handshake` key of the suite's algorithm. `keys` is the
    /// gateway's key store and `registry` its clients' file; a client is
    /// let in only if a line of it says `tunnel=yes`.
    ///
    /// Refused: a key store with no `gateway-handshake` key that still
    /// signs, since such a server could answer nobody.
    #[allow(dead_code)] // The library's: the binary's server is reloaded.
    pub fn for_wire4(
        keys: Arc<KeyStore>,
        registry: Arc<ClientRegistry>,
        backend: SocketAddr,
        max_connections: usize,
    ) -> Result<Self> {
        Self::for_wire4_reloaded(
            keys,
            Arc::new(Live::from_arc(registry)),
            backend,
            max_connections,
        )
    }

    /// [`RelayServer::for_wire4`] with a clients' file that a reload
    /// replaces while the server runs (`src/reload.rs`). A hello is judged
    /// against the file in force when it arrives. A tunnel already open
    /// stays open across a reload if the new file would still open it, for
    /// the same client, with the same key, under the same suite; if not, it
    /// is closed at the reload.
    pub fn for_wire4_reloaded(
        keys: Arc<KeyStore>,
        registry: Arc<Live<ClientRegistry>>,
        backend: SocketAddr,
        max_connections: usize,
    ) -> Result<Self> {
        Self::for_wire4_obeying(
            keys,
            registry,
            crate::suite_order::no_orders(),
            backend,
            max_connections,
        )
    }

    /// [`RelayServer::for_wire4_reloaded`] in a gateway that obeys the
    /// orders of a root (`src/suite_order.rs`). A hello is judged under the
    /// order in force when it arrives: a retired suite gives way to the
    /// suite adopted or to another the client may have, and is refused from
    /// the order's second moment on. A tunnel open on a retired suite is
    /// closed at that moment, or at once when an order whose second moment
    /// has passed is put in force.
    pub fn for_wire4_obeying(
        keys: Arc<KeyStore>,
        registry: Arc<Live<ClientRegistry>>,
        orders: Arc<crate::suite_order::Orders>,
        backend: SocketAddr,
        max_connections: usize,
    ) -> Result<Self> {
        let now = unix_now();
        if !keys
            .with_role(KeyRole::GatewayHandshake)
            .any(|key| !key.ended_at(now))
        {
            return Err(anyhow!(
                "the key store {} has no gateway-handshake key that still signs: a tunnel under \
                 wire {WIRE_4_0} is answered with one (--generate-keys --alg ml-dsa-87 --role \
                 gateway-handshake)",
                keys.folder().display()
            ));
        }
        Ok(Self::with_handshake(
            ServerHandshake::Wire4 {
                keys,
                registry,
                orders,
            },
            backend,
            max_connections,
        ))
    }

    fn with_handshake(how: ServerHandshake, backend: SocketAddr, max_connections: usize) -> Self {
        Self {
            how: Arc::new(how),
            backend,
            max_connections,
            live: Arc::new(AtomicU64::new(0)),
            per_ip: Arc::new(Mutex::new(HashMap::new())),
            guard: Arc::new(Mutex::new(ReplayGuard::new(
                HELLO_REPLAY_WINDOW,
                HELLO_REPLAY_CACHE_ENTRIES,
            ))),
            handshakes: Arc::new(Mutex::new(ClientLimiter::per_minute(
                DEFAULT_CLIENT_HANDSHAKES_PER_MINUTE,
            ))),
            setup: SessionSetup::default(),
            switches: SwitchHub::default(),
        }
    }

    /// Another allowance of handshakes per client and minute than
    /// [`DEFAULT_CLIENT_HANDSHAKES_PER_MINUTE`] (`relay.client_handshakes_per_minute`).
    pub fn with_client_handshakes_per_minute(mut self, per_minute: u32) -> Self {
        self.handshakes = Arc::new(Mutex::new(ClientLimiter::per_minute(per_minute)));
        self
    }

    /// Ask every device whose tunnel is open now, and takes such asks, to
    /// move to `suite` inside its tunnel (`src/tunnel_switch.rs`): the
    /// tunnels opened under wire 4.0 by a client that said it answers them
    /// ([`Wire4Dial::answering_switches`]). Returns how many tunnels were
    /// told. What each one did with it comes on [`Self::switch_reports`].
    ///
    /// A tunnel that runs the switch to its end changes key in both
    /// directions without closing, and is let in from then on for the
    /// suite it moved to and the key that signed for it (`LetIn`).
    // The library's: the binary asks only when an order of the root says
    // so (`drive_switch`).
    #[allow(dead_code)]
    pub fn ask_to_switch(&self, suite: Suite) -> usize {
        self.switches.asks.send(suite).unwrap_or(0)
    }

    /// What the gateway's end of each tunnel says of its switches of suite,
    /// from now on.
    #[allow(dead_code)]
    pub fn switch_reports(&self) -> tokio::sync::broadcast::Receiver<SwitchReport> {
        self.switches.reports.subscribe()
    }

    /// Wait `patience` for a device's hello after an ask, not
    /// [`SWITCH_PATIENCE`].
    #[allow(dead_code)]
    pub fn with_switch_patience(mut self, patience: Duration) -> Self {
        self.switches.patience = patience;
        self
    }

    /// Feed every session's ratchet from `source`, under `policy`
    /// ([`RelaySession::use_physical_keys`]). `source` is this end of the
    /// link to one peer, so the client policy should admit that peer alone;
    /// the binary refuses a pad with any other (`RelayConfig::physical_keys`).
    pub fn with_physical_keys(
        mut self,
        source: Arc<dyn PhysicalKeySource>,
        policy: PhysicalKeyPolicy,
    ) -> Self {
        self.setup.physical = Some(PhysicalKeys { source, policy });
        self
    }

    /// Hold every session's COMMIT positions to `window` instead of the
    /// default ([`DEFAULT_COMMIT_WINDOW`]).
    pub fn with_commit_window(mut self, window: CommitWindow) -> Self {
        self.setup.window = window;
        self
    }

    /// The COMMIT window every session uses, with the count of overruns in
    /// all of them.
    #[allow(dead_code)]
    pub fn commit_window(&self) -> &CommitWindow {
        &self.setup.window
    }

    /// Number of connections currently being relayed. Library API (tests and
    /// operators' tooling); the binary itself never asks, hence the bin-side
    /// allow.
    #[allow(dead_code)]
    pub fn live_connections(&self) -> u64 {
        self.live.load(Ordering::Relaxed)
    }

    pub async fn serve(&self, listener: TcpListener) -> Result<()> {
        match self.how.as_ref() {
            ServerHandshake::Relay7 { identity, clients } => {
                info!(
                    "relay listening on {}, forwarding to {}, identity {} (clients pin this)",
                    listener.local_addr()?,
                    self.backend,
                    ServerPin::of(identity)
                );
                match clients.as_ref() {
                    ClientPolicy::Authorized(list) => {
                        info!("relay accepts {} allow-listed client(s)", list.len())
                    }
                    ClientPolicy::AnyClient => warn!(
                        "relay accepts ANY client that signs its hello: the backend is \
                         reachable by anyone who can reach this port"
                    ),
                }
            }
            ServerHandshake::Wire4 { keys, registry, .. } => {
                let now = unix_now();
                let signing: Vec<String> = keys
                    .with_role(KeyRole::GatewayHandshake)
                    .filter(|key| !key.ended_at(now))
                    .map(|key| key.printed_fingerprint())
                    .collect();
                info!(
                    "relay listening on {}, forwarding to {}, tunnels under wire {WIRE_4_0}. A \
                     client names this gateway by its install identifier, {}, and pins one of \
                     its handshake keys: {}",
                    listener.local_addr()?,
                    self.backend,
                    keys.printed_install_id(),
                    signing.join(", ")
                );
                let registry = registry.now();
                let allowed = registry.tunnel_clients();
                if allowed.is_empty() {
                    warn!(
                        "relay: no client may open a tunnel: no line of the clients' file says \
                         tunnel=yes, so every tunnel is refused"
                    );
                } else {
                    info!("relay: may open a tunnel: {}", allowed.join(", "));
                }
            }
        }
        self.setup.announce("relay");
        loop {
            let (stream, peer) = match listener.accept().await {
                Ok(v) => v,
                Err(e) => {
                    warn!("relay accept failed: {e}");
                    tokio::time::sleep(std::time::Duration::from_millis(100)).await;
                    continue;
                }
            };

            if self.live.load(Ordering::Relaxed) >= self.max_connections as u64 {
                warn!(
                    "relay at capacity ({}), dropping {peer}",
                    self.max_connections
                );
                continue;
            }

            // Per-source cap: check without inserting, so a rejected IP does not
            // leave a zero entry behind (which a flood of one-shot sources could
            // otherwise use to grow the map).
            let ip = peer.ip();
            {
                let mut map = self.per_ip.lock().unwrap();
                let current = *map.get(&ip).unwrap_or(&0);
                if current >= MAX_CONNECTIONS_PER_IP {
                    warn!("relay: {ip} at per-source limit ({MAX_CONNECTIONS_PER_IP}), dropping {peer}");
                    continue;
                }
                *map.entry(ip).or_insert(0) += 1;
            }

            let how = self.how.clone();
            let backend = self.backend;
            let replay = self.guard.clone();
            let handshakes = self.handshakes.clone();
            let setup = self.setup.clone();
            let switches = self.switches.clone();
            self.live.fetch_add(1, Ordering::Relaxed);
            // The guard decrements both counters on drop, so the accounting is
            // correct even if the task below returns early or panics.
            let guard = ConnGuard {
                live: self.live.clone(),
                per_ip: self.per_ip.clone(),
                ip,
            };

            tokio::spawn(async move {
                let _guard = guard;
                if let Err(e) = handle_inbound(
                    stream, peer, how, backend, replay, handshakes, setup, switches,
                )
                .await
                {
                    debug!("relay connection from {peer} ended: {e:#}");
                }
            });
        }
    }
}

// Eight arguments since trunk's limiter of handshakes and the hub of the
// switches of suite met here: each is a part of the server that this
// connection's task holds for itself.
#[allow(clippy::too_many_arguments)]
async fn handle_inbound(
    mut stream: TcpStream,
    peer: SocketAddr,
    how: Arc<ServerHandshake>,
    backend: SocketAddr,
    guard: Arc<Mutex<ReplayGuard>>,
    handshakes: Arc<Mutex<ClientLimiter>>,
    setup: SessionSetup,
    switches: SwitchHub,
) -> Result<()> {
    configure_socket(&stream, "inbound");
    // The backend is dialled after the client is admitted and before the
    // server answers it. A backend that cannot be reached then fails the
    // handshake: the client gets no server hello, no session forms at either
    // end, and neither end draws a physical key. Dialled after the server
    // answered, it would fail only once the client had sealed its opening
    // COMMIT, erasing a key from the client's copy that this end never takes
    // (and so never erases from its own). Admission comes first, so a client
    // that is refused never makes the relay dial.
    let handshake = async {
        let dial = || async {
            TcpStream::connect(backend)
                .await
                .with_context(|| format!("relay could not reach backend {backend}"))
        };
        match how.as_ref() {
            ServerHandshake::Relay7 { identity, clients } => {
                let hello =
                    admit_client(&mut stream, clients, &guard, Some((&handshakes, peer.ip())))
                        .await?;
                // For the audit log: who this tunnel is, by the allow-list's
                // own name.
                let client = format_fingerprint(&compute_identity_fingerprint(
                    &hello.falcon_vk,
                    &hello.slh_dsa_vk,
                ));
                let upstream = dial().await?;
                let session = answer_client(&mut stream, identity, hello).await?;
                let opened = Opened {
                    client,
                    wire: RELAY_VERSION,
                    suite: None,
                };
                // The clients of `relay-7` are in the configuration file,
                // which is read at the start alone.
                Ok::<_, anyhow::Error>((session, upstream, opened, None, None))
            }
            ServerHandshake::Wire4 {
                keys,
                registry,
                orders,
            } => {
                let raw = read_len_prefixed(&mut stream, wire4::MAX_HELLO_BYTES).await?;
                // The clients' file in force now that the hello is here, and
                // the means to learn of each one a reload puts in force
                // after it. The whole hello is judged against this one.
                let (clients, later) = registry.changes();
                // The order of the root in force at the same moment, and
                // each one put in force after it.
                let (order, later_orders) = orders.changes();
                let gateway_for = |purpose| handshake4::Gateway {
                    install_id: keys.install_id(),
                    purpose,
                    registry: &clients,
                    keys,
                    max_skew_secs: HELLO_MAX_SKEW_SECS,
                    // No signed policy changes yet: the serial stays 0.
                    policy_serial: 0,
                    order: order.as_ref().as_ref(),
                };
                let now = unix_now();
                // A tunnel is opened by one of two targets: the second is
                // of a client that answers an ask to move to another suite
                // inside its tunnel (`src/tunnel_switch.rs`). The target is
                // the second check of a hello, after its layout, so a hello
                // for neither has cost two readings of its bytes and
                // nothing more.
                //
                // The allowance is the client's, over all its keys and
                // under either target, and it is counted with first sight
                // as one step (`handshake4::Gateway::admit_counted`): a
                // hello over it is refused and not remembered. A hello
                // refused for its target is refused before that step, so
                // the hello of a tunnel that takes no switch is counted
                // once, at its second reading.
                let at = Instant::now();
                let count = |client: &str| {
                    let counted_as = format!("client:{client}");
                    count_handshake(&handshakes, &counted_as, at)
                        .map_err(|per_minute| over_allowance(&counted_as, per_minute))
                };
                let switching = gateway_for(Purpose::SwitchingTunnel);
                let (gateway, admitted) = match switching.admit_counted(
                    &raw,
                    now,
                    &guard,
                    at,
                    |key| count(&key.client),
                ) {
                    Err(handshake4::NotAdmitted::Refused(handshake4::Refused::WrongTarget)) => {
                        let plain = gateway_for(Purpose::Tunnel);
                        let admitted =
                            plain.admit_counted(&raw, now, &guard, at, |key| count(&key.client));
                        (plain, admitted)
                    }
                    admitted => (switching, admitted),
                };
                // A refusal before the hello's signature has verified is of
                // a stranger who may have copied a client's public key: it
                // names no client.
                let admitted = admitted.map_err(|not_admitted| match not_admitted {
                    handshake4::NotAdmitted::Refused(refusal) => {
                        let who = if refusal.proves_the_client() {
                            "a registered client"
                        } else {
                            "unauthenticated"
                        };
                        anyhow!("wire {WIRE_4_0}, {who}: {refusal}")
                    }
                    handshake4::NotAdmitted::OverAllowance(e) => {
                        anyhow!("wire {WIRE_4_0}, a registered client: {e}")
                    }
                })?;
                let key = admitted.client().clone();
                let client = key.client.clone();
                let upstream = dial().await?;
                // No key from a key manager in a tunnel's handshake yet: a
                // hello that asks for one is answered PqcOnly, which its
                // client accepts or refuses by its own settings.
                let answer = admitted.respond(&gateway, now, None, "")?;
                write_len_prefixed(&mut stream, &answer.server_hello).await?;
                let session = if gateway.purpose == Purpose::SwitchingTunnel {
                    RelaySession::from_wire4_switching(
                        &answer.keys,
                        &answer.transcript,
                        HandshakeEnd::Server,
                        answer.suite,
                    )?
                } else {
                    RelaySession::from_wire4(
                        &answer.keys,
                        &answer.transcript,
                        HandshakeEnd::Server,
                    )?
                };
                // The gateway's end of the tunnel's switches of suite,
                // where the client said it answers them: a hello of a
                // switch is judged with what judged this one.
                // What lets the tunnel in follows it when it moves: the
                // suite it is on, and the key that signed for it.
                let (moved, moves) = tokio::sync::watch::channel(None);
                let place = session.switch_binding().zip(session.switch_keys());
                let link = place.map(|(binding, slot)| {
                    let end = crate::tunnel_switch::GatewaySwitch::new(
                        crate::tunnel_switch::GatewayContext {
                            keys: keys.clone(),
                            registry: registry.clone(),
                            orders: orders.clone(),
                            guard: guard.clone(),
                            max_skew_secs: HELLO_MAX_SKEW_SECS,
                        },
                        client.clone(),
                        answer.suite,
                        binding,
                        slot,
                    )
                    .telling_of_moves(move |suite, key| {
                        let _ = moved.send(Some((suite, key.clone())));
                    });
                    // What this end says goes to whoever listens, and into
                    // the audit log: a line when the tunnel moved, and an
                    // alarm when a switch an order of the root asked for
                    // did not take place.
                    let listeners = switches.said_by(client.clone());
                    let on_suite = Mutex::new(answer.suite);
                    let name = client.clone();
                    let said = move |report: &crate::tunnel_switch::Report, order: Option<u64>| {
                        use crate::tunnel_switch::Report;
                        listeners(report, order);
                        match report {
                            Report::Moved(to) => {
                                let from = std::mem::replace(
                                    &mut *on_suite.lock().unwrap_or_else(|p| p.into_inner()),
                                    *to,
                                );
                                crate::audit::log_tunnel_switch(
                                    &peer,
                                    &crate::audit::TunnelSwitched {
                                        client: &name,
                                        from: from.name(),
                                        to: to.name(),
                                        key_exchange: to.kem().name(),
                                        signature: to.sig().name(),
                                        order,
                                    },
                                );
                            }
                            Report::Failed { suite, why } if order.is_some() => {
                                crate::audit::log_alarm(
                                    "tunnel_switch_failed",
                                    serde_json::json!({
                                        "peer_address": peer.to_string(),
                                        "client": name,
                                        "suite": suite.map(|suite| suite.name()),
                                        "order": order,
                                        "reason": why,
                                    }),
                                );
                            }
                            _ => {}
                        }
                    };
                    SwitchLink::gateway(end, switches.asks.subscribe(), said)
                        .with_patience(switches.patience)
                });
                let opened = Opened {
                    client,
                    wire: WIRE_4_0,
                    suite: Some(answer.suite),
                };
                let let_in = LetIn {
                    key,
                    suite: answer.suite,
                    moves,
                    later,
                    order: order.clone(),
                    later_orders,
                };
                Ok((session, upstream, opened, Some(let_in), link))
            }
        }
    };
    let (session, upstream, opened, let_in, link) =
        match tokio::time::timeout(HANDSHAKE_TIMEOUT, handshake).await {
            Ok(Ok(r)) => r,
            Ok(Err(e)) => {
                crate::audit::log_tunnel_refused(&peer, &format!("{e:#}"));
                return Err(e);
            }
            Err(_) => {
                debug!(
                    "relay: {peer} did not complete the handshake, reaching the backend included, \
                 in {HANDSHAKE_TIMEOUT:?}, dropping"
                );
                return Ok(());
            }
        };
    // Right after the handshake, before anything is sealed (see
    // `PhysicalKeys::attach`).
    if let Some(p) = &setup.physical {
        p.attach(&session)?;
    }
    configure_socket(&upstream, "backend");
    debug!("relay: {peer} handshake complete, spliced to {backend}");
    if let Some(suite) = opened.suite {
        info!(
            "relay: tunnel with {peer} (client {}) under wire {WIRE_4_0}, suite {} ({} with {}){}",
            opened.client,
            suite.name(),
            suite.kem().name(),
            suite.sig().name(),
            if link.is_some() {
                "; its client answers an ask to move to another suite inside the tunnel"
            } else {
                ""
            }
        );
    }
    opened.log(&peer);
    let client = opened.client;
    let spliced = match let_in {
        None => splice_inner(upstream, stream, session, &setup.window, IDLE_TIMEOUT, link).await,
        // A tunnel under wire 4.0 lasts as long as the clients' file would
        // still open it, and as long as no order of the root refuses its
        // suite. The splice is dropped where it stands: both sockets close,
        // and the session's keys go with it.
        Some(let_in) => tokio::select! {
            spliced = splice_inner(upstream, stream, session, &setup.window, IDLE_TIMEOUT, link) => spliced,
            why = let_in_no_longer(let_in) => {
                warn!("relay: tunnel with {peer} (client {client}) closed by the gateway: {why}");
                Err(anyhow!("closed by the gateway: {why}"))
            }
        },
    };
    match &spliced {
        Ok(s) => crate::audit::log_tunnel_closed(&peer, &client, Some((s.sent, s.received)), None),
        Err(e) => crate::audit::log_tunnel_closed(&peer, &client, None, Some(&format!("{e:#}"))),
    }
    let s = spliced?;
    debug!(
        "relay: {peer} closed after {} bytes out, {} bytes in, {} COMMIT window overrun(s)",
        s.sent, s.received, s.overruns
    );
    Ok(())
}

/// What let a client open a tunnel under wire 4.0: its key as the clients'
/// file had it, the suite of the handshake, and the means to learn of each
/// clients' file a reload puts in force afterwards.
struct LetIn {
    key: ClientKey,
    suite: Suite,
    /// Each move of the tunnel to another suite inside it
    /// (`src/tunnel_switch.rs`): the suite it is on from then on, and the
    /// key of its client that signed for it. From then on these two are
    /// what lets the tunnel in.
    moves: tokio::sync::watch::Receiver<Option<(Suite, ClientKey)>>,
    later: tokio::sync::watch::Receiver<Arc<ClientRegistry>>,
    /// The order of the root in force when the tunnel opened, and the means
    /// to learn of each one put in force afterwards.
    order: Arc<Option<crate::suite_order::SuiteOrder>>,
    later_orders: tokio::sync::watch::Receiver<Arc<Option<crate::suite_order::SuiteOrder>>>,
}

impl LetIn {
    /// How long until the order in force refuses this tunnel's suite:
    /// nothing if it does not retire it, zero if the moment has passed.
    fn refused_in(&self) -> Option<(std::time::Duration, u64)> {
        let order = self.order.as_ref().as_ref()?;
        if !order.retire.contains(&self.suite) {
            return None;
        }
        let left = order.refuse_after.saturating_sub(unix_now());
        Some((std::time::Duration::from_secs(left), order.serial))
    }
}

/// Wait for a reload after which the clients' file would no longer open
/// this tunnel, and say why (`ClientRegistry::still_lets_in`). A reload
/// that keeps the client's line as it was, or changes what this tunnel does
/// not rest on, is passed over: the tunnel stays open. Never returns
/// otherwise.
///
/// The check is the one of the handshake, on what a reload can change: the
/// key is in the file, for the same client; the client may open a tunnel;
/// its list has the suite. What rested on the hello alone (its signature,
/// its clock, its random value) is not judged again.
///
/// The same wait covers the orders of the root (`src/suite_order.rs`): it
/// ends at the moment the order in force refuses this tunnel's suite, be it
/// the order the tunnel opened under or one put in force since. The moment
/// is read on the system clock, in whole seconds.
async fn let_in_no_longer(mut let_in: LetIn) -> String {
    // A side whose sender is gone can change nothing any more.
    let mut clients_can_change = true;
    let mut orders_can_change = true;
    let mut tunnel_can_move = true;
    loop {
        let refused_in = let_in.refused_in();
        tokio::select! {
            moved = let_in.moves.changed(), if tunnel_can_move => {
                if moved.is_err() {
                    tunnel_can_move = false;
                    continue;
                }
                if let Some((suite, key)) = let_in.moves.borrow_and_update().clone() {
                    let_in.suite = suite;
                    let_in.key = key;
                }
            }
            changed = let_in.later.changed(), if clients_can_change => {
                if changed.is_err() {
                    clients_can_change = false;
                    continue;
                }
                let clients = let_in.later.borrow_and_update().clone();
                if let Err(why) = clients.still_lets_in(&let_in.key, let_in.suite, true) {
                    return format!("at a reload of the clients' file, {why}");
                }
            }
            changed = let_in.later_orders.changed(), if orders_can_change => {
                if changed.is_err() {
                    orders_can_change = false;
                    continue;
                }
                let_in.order = let_in.later_orders.borrow_and_update().clone();
            }
            _ = wait_for(refused_in.map(|(left, _)| left)) => {
                let serial = refused_in.map(|(_, serial)| serial).unwrap_or_default();
                // The clock is read again: a sleep may end a little early.
                if let_in.refused_in().is_some_and(|(left, _)| left.is_zero()) {
                    return format!(
                        "its suite, {}, is retired by order {serial} of the root and refused \
                         from now on",
                        let_in.suite.name()
                    );
                }
            }
        }
    }
}

/// Sleep for `left`, or for ever when there is nothing to wait for.
async fn wait_for(left: Option<std::time::Duration>) {
    match left {
        Some(left) => tokio::time::sleep(left).await,
        None => std::future::pending().await,
    }
}

/// The handshake a relay client opens its tunnels under.
enum ClientDial {
    /// `relay-7`, with the identity of two keys and a pin of the server's.
    Relay7 {
        identity: Arc<PqKeyExchange>,
        policy: PinPolicy,
    },
    /// Wire 4.0, for a tunnel.
    Wire4(Wire4Dial),
}

/// What a relay client that opens its tunnels under wire 4.0 is set up
/// with: what a client of key delivery is set up with
/// (`handshake4::ClientConfig`, `src/client4.rs`), addressed to the
/// gateway's tunnel.
pub struct Wire4Dial {
    config: ClientConfig,
    keys: Arc<KeyStore>,
    serial_file: Option<String>,
    /// The gateway's install identifier, which `config.target` is a hash of.
    install_id: [u8; 32],
    /// Whether this client answers an ask to move to another suite inside
    /// an open tunnel ([`Self::answering_switches`]).
    switching: bool,
}

impl Wire4Dial {
    /// `config` is the configuration of a client of key delivery at the
    /// same gateway: its target is the gateway's install identifier, and
    /// this turns it into the target of the gateway's tunnel
    /// (`handshake4::tunnel_target`). `keys` holds the client's
    /// `gateway-client` key; `serial_file`, when given, remembers the
    /// highest policy serial seen from the gateway.
    ///
    /// Refused: a configuration that asks for a key from a key manager. A
    /// tunnel's handshake mixes none in yet.
    pub fn new(
        config: ClientConfig,
        keys: Arc<KeyStore>,
        serial_file: Option<String>,
    ) -> Result<Self> {
        if config.qkd_capable || !config.sae_id.is_empty() {
            return Err(anyhow!(
                "a tunnel under wire {WIRE_4_0} takes no key from a key manager yet: its \
                 settings name no sae_id"
            ));
        }
        let install_id = config.target;
        let config = ClientConfig {
            target: handshake4::tunnel_target(&install_id),
            accept_pqc_only: true,
            ..config
        };
        // What the handshake would refuse at every connection is refused
        // here, once: an offer that is no offer, no pin, no key that signs.
        if config.offer.is_empty() {
            return Err(anyhow!("a client offers at least one suite"));
        }
        let now = unix_now();
        let key = client4::client_key(&keys, &config.offer, now)?;
        ClientHandshake::start_with_key(&config, key, now)?;
        Ok(Self {
            config,
            keys,
            serial_file,
            install_id,
            switching: false,
        })
    }

    /// This client answers a gateway's ask to move to another suite inside
    /// an open tunnel (`src/tunnel_switch.rs`): to one of the suites it
    /// offers, with a `gateway-client` key of its store and a pinned key of
    /// the gateway. It says so in the hello that opens each tunnel, by
    /// addressing it to a second target
    /// (`handshake4::switching_tunnel_target`).
    ///
    /// Only for a gateway that knows that target: one from before it
    /// refuses the hello as addressed elsewhere, and no tunnel opens.
    pub fn answering_switches(mut self) -> Self {
        self.config.target = handshake4::switching_tunnel_target(&self.install_id);
        self.switching = true;
        self
    }

    /// The device's end of the switches of a tunnel this dial opened under
    /// `suite`, whose binding is `binding`.
    fn device_switch(
        &self,
        suite: Suite,
        binding: [u8; 32],
        slot: crate::tunnel_switch::KeySlot,
    ) -> crate::tunnel_switch::DeviceSwitch {
        crate::tunnel_switch::DeviceSwitch::new(
            crate::tunnel_switch::DeviceContext {
                install_id: self.install_id,
                accepts: self.config.offer.clone(),
                pins: self.config.pins.clone(),
                keys: self.keys.clone(),
                serial_file: self.serial_file.clone(),
            },
            suite,
            binding,
            slot,
        )
    }
}

/// Client side of a tunnel's handshake under wire 4.0: the hello of
/// `src/handshake4.rs`, addressed to the gateway's tunnel and signed with
/// the client's `gateway-client` key of the first suite it offers, then
/// the checks of the answer in that module's order (the suite is one that
/// was offered, the server's key is pinned, the transcript signature
/// verifies, the policy serial did not go back), then the session
/// ([`RelaySession::from_wire4`]). Returns the suite the server chose.
pub async fn client_handshake_wire4(
    stream: &mut TcpStream,
    dial: &Wire4Dial,
) -> Result<(RelaySession, Suite)> {
    let now = unix_now();
    let seen = client4::read_serial(dial.serial_file.as_deref())?;
    let config = ClientConfig {
        highest_serial_seen: seen,
        ..dial.config.clone()
    };
    let key = client4::client_key(&dial.keys, &config.offer, now)?;
    let handshake = ClientHandshake::start_with_key(&config, key, now)?;
    write_len_prefixed(stream, &handshake.hello_bytes()?).await?;
    let raw = read_len_prefixed(stream, wire4::MAX_HELLO_BYTES)
        .await
        .context(
            "the tunnel's server closed the connection before its hello: it refused, and says \
             why in its own log",
        )?;
    let accepted = handshake.finish(&raw)?;
    let (suite, serial) = (accepted.suite(), accepted.policy_serial());
    let transcript = *accepted.transcript();
    let keys = accepted.keys(None)?;
    if let Some(path) = dial.serial_file.as_deref().filter(|_| serial > seen) {
        client4::write_serial(path, serial)?;
    }
    let session = if dial.switching {
        RelaySession::from_wire4_switching(&keys, &transcript, HandshakeEnd::Client, suite)?
    } else {
        RelaySession::from_wire4(&keys, &transcript, HandshakeEnd::Client)?
    };
    Ok((session, suite))
}

/// Relay client: accept plaintext locally, carry it to a remote relay server.
pub struct RelayClient {
    /// The handshake this client opens its tunnels under.
    dial: Arc<ClientDial>,
    /// The relay server's address, as `TcpStream::connect` takes it.
    remote: String,
    /// Physical keys and the COMMIT window, for every session.
    setup: SessionSetup,
    /// The switches of suite of the tunnels that take them.
    switches: SwitchHub,
}

impl RelayClient {
    pub fn new(identity: Arc<PqKeyExchange>, remote: SocketAddr, policy: PinPolicy) -> Self {
        Self {
            dial: Arc::new(ClientDial::Relay7 { identity, policy }),
            remote: remote.to_string(),
            setup: SessionSetup::default(),
            switches: SwitchHub::default(),
        }
    }

    /// What the device's end of each tunnel says of its switches of suite,
    /// from now on ([`Wire4Dial::answering_switches`]).
    #[allow(dead_code)]
    pub fn switch_reports(&self) -> tokio::sync::broadcast::Receiver<SwitchReport> {
        self.switches.reports.subscribe()
    }

    /// Wait `patience` for the gateway's answer to a hello of a switch, not
    /// [`SWITCH_PATIENCE`].
    #[allow(dead_code)]
    pub fn with_switch_patience(mut self, patience: Duration) -> Self {
        self.switches.patience = patience;
        self
    }

    /// A relay client whose tunnels open under wire 4.0: see [`Wire4Dial`].
    /// `remote` is the relay server's address, `host:port`.
    pub fn for_wire4(dial: Wire4Dial, remote: String) -> Self {
        Self {
            dial: Arc::new(ClientDial::Wire4(dial)),
            remote,
            setup: SessionSetup::default(),
            switches: SwitchHub::default(),
        }
    }

    /// Feed every session's ratchet from `source`, under `policy`
    /// ([`RelaySession::use_physical_keys`]). `source` is this end of the
    /// link to the server this client pins; the binary refuses a pad on an
    /// unpinned client (`RelayConfig::physical_keys`).
    pub fn with_physical_keys(
        mut self,
        source: Arc<dyn PhysicalKeySource>,
        policy: PhysicalKeyPolicy,
    ) -> Self {
        self.setup.physical = Some(PhysicalKeys { source, policy });
        self
    }

    /// Hold every session's COMMIT positions to `window` instead of the
    /// default ([`DEFAULT_COMMIT_WINDOW`]).
    pub fn with_commit_window(mut self, window: CommitWindow) -> Self {
        self.setup.window = window;
        self
    }

    /// The COMMIT window every session uses, with the count of overruns in
    /// all of them.
    #[allow(dead_code)]
    pub fn commit_window(&self) -> &CommitWindow {
        &self.setup.window
    }

    pub async fn serve(&self, listener: TcpListener) -> Result<()> {
        match self.dial.as_ref() {
            ClientDial::Relay7 {
                policy: PinPolicy::Require(pin),
                ..
            } => info!(
                "relay client listening on {}, tunnelling to {}, server pinned to {pin}",
                listener.local_addr()?,
                self.remote
            ),
            ClientDial::Relay7 {
                policy: PinPolicy::Unpinned,
                ..
            } => warn!(
                "relay client listening on {}, tunnelling to {}, server identity UNPINNED: \
                 this client cannot tell the real server from an on-path impostor",
                listener.local_addr()?,
                self.remote
            ),
            ClientDial::Wire4(dial) => info!(
                "relay client listening on {}, tunnelling to {} under wire {WIRE_4_0}, offering \
                 {}, with {} pinned key(s) of the server{}",
                listener.local_addr()?,
                self.remote,
                crate::policy::suite_names(&dial.config.offer),
                dial.config.pins.len(),
                if dial.switching {
                    "; it answers the server's asks to move to another of those suites inside \
                     an open tunnel"
                } else {
                    ""
                }
            ),
        }
        self.setup.announce("relay client");
        loop {
            let (local, peer) = match listener.accept().await {
                Ok(v) => v,
                Err(e) => {
                    warn!("relay client accept failed: {e}");
                    tokio::time::sleep(std::time::Duration::from_millis(100)).await;
                    continue;
                }
            };
            let dial = self.dial.clone();
            let remote = self.remote.clone();
            let setup = self.setup.clone();
            let switches = self.switches.clone();
            tokio::spawn(async move {
                if let Err(e) = handle_outbound(local, dial, remote, setup, switches).await {
                    debug!("relay client connection from {peer} ended: {e:#}");
                }
            });
        }
    }
}

async fn handle_outbound(
    local: TcpStream,
    dial: Arc<ClientDial>,
    remote: String,
    setup: SessionSetup,
    switches: SwitchHub,
) -> Result<()> {
    configure_socket(&local, "local");
    let mut upstream = TcpStream::connect(&remote)
        .await
        .with_context(|| format!("relay client could not reach {remote}"))?;
    configure_socket(&upstream, "upstream");
    let (session, link) = match dial.as_ref() {
        ClientDial::Relay7 { identity, policy } => (
            client_handshake(&mut upstream, identity, *policy).await?,
            None,
        ),
        ClientDial::Wire4(dial) => {
            let (session, suite) = tokio::time::timeout(
                HANDSHAKE_TIMEOUT,
                client_handshake_wire4(&mut upstream, dial),
            )
            .await
            .map_err(|_| {
                anyhow!("the tunnel's server did not answer in {HANDSHAKE_TIMEOUT:?}")
            })??;
            debug!(
                "relay client: tunnel to {remote} under wire {WIRE_4_0}, suite {}",
                suite.name()
            );
            // The device's end of the tunnel's switches of suite, where
            // this client answers them.
            let place = session.switch_binding().zip(session.switch_keys());
            let link = place.map(|(binding, slot)| {
                SwitchLink::device(
                    dial.device_switch(suite, binding, slot),
                    switches.said_by(remote.clone()),
                )
                .with_patience(switches.patience)
            });
            (session, link)
        }
    };
    // Right after the handshake, before `splice` seals anything (see
    // `PhysicalKeys::attach`).
    if let Some(p) = &setup.physical {
        p.attach(&session)?;
    }
    let s = splice_inner(local, upstream, session, &setup.window, IDLE_TIMEOUT, link).await?;
    debug!(
        "relay client: closed after {} bytes out, {} bytes in, {} COMMIT window overrun(s)",
        s.sent, s.received, s.overruns
    );
    Ok(())
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use tokio::io::{AsyncReadExt, AsyncWriteExt};

    // Labels in the comments of the `relay-7` tests. G1-1 to G1-10 and G2-1
    // to G2-12 number the tests of the `relay-7` test plan, G1 for the signed
    // version and G2 for the spare offer; where a test has such a label, its
    // doc comment starts with it (G1-4 and G1-10 are in `tests/kdf_kat.rs`).
    // Rule (a2), "the spare expires", is the rule built ([`RekeyLink`],
    // "Offer slots"). Rule (a), "keep the spare", which keeps it in both
    // outcomes of the opening race, was not built: it appears here only as a
    // model variant, a control that some tests must tell apart. Claims 5, 9
    // and 11 are numbered as in the `relay-7` design; in words, as
    // `docs/KEY-SCHEDULE.md` §6 states them: claim 5, the epoch 1 to 2 change
    // takes fresh ML-KEM material in both outcomes of the opening race,
    // exactly when its sender opened the peer's first data record before
    // sealing it; claim 9, healing after a read of an end's memory is
    // `relay-6`'s; claim 11, every change `relay-6` makes fresh is fresh here
    // too, and the only changes added are epoch 1 to 2 changes in "offer
    // first".

    /// A plaintext TCP echo service, standing in for whatever the relay fronts.
    async fn spawn_echo() -> Result<SocketAddr> {
        let listener = TcpListener::bind("127.0.0.1:0").await?;
        let addr = listener.local_addr()?;
        tokio::spawn(async move {
            loop {
                let Ok((mut s, _)) = listener.accept().await else {
                    break;
                };
                tokio::spawn(async move {
                    let mut buf = vec![0u8; 8192];
                    loop {
                        match s.read(&mut buf).await {
                            Ok(0) | Err(_) => break,
                            Ok(n) => {
                                if s.write_all(&buf[..n]).await.is_err() {
                                    break;
                                }
                            }
                        }
                    }
                });
            }
        });
        Ok(addr)
    }

    /// Stand up echo backend, relay server and relay client. Returns the
    /// address a caller should connect to, and the relay server's listen
    /// address so a test can inspect the encrypted leg directly.
    async fn spawn_relay_pair() -> Result<(SocketAddr, SocketAddr)> {
        let backend = spawn_echo().await?;

        // Every end-to-end test runs pinned AND allow-listed: the client
        // authenticates the server by its pin, the server authenticates the
        // client by its fingerprint and signed hello. Nothing else is the
        // configuration the relay is meant to run in.
        let client_identity = Arc::new(PqKeyExchange::new()?);
        let server_identity = Arc::new(PqKeyExchange::new()?);
        let server_pin = ServerPin::of(&server_identity);
        let server_listener = TcpListener::bind("127.0.0.1:0").await?;
        let server_addr = server_listener.local_addr()?;
        let server = RelayServer::new(
            server_identity,
            backend,
            64,
            ClientPolicy::Authorized(vec![ServerPin::of(&client_identity)]),
        );
        tokio::spawn(async move {
            let _ = server.serve(server_listener).await;
        });

        let client_listener = TcpListener::bind("127.0.0.1:0").await?;
        let client_addr = client_listener.local_addr()?;
        let client = RelayClient::new(client_identity, server_addr, PinPolicy::Require(server_pin));
        tokio::spawn(async move {
            let _ = client.serve(client_listener).await;
        });

        // Let both listeners come up.
        tokio::time::sleep(std::time::Duration::from_millis(60)).await;
        Ok((client_addr, server_addr))
    }

    #[tokio::test]
    async fn bytes_traverse_the_relay_end_to_end() {
        let (entry, _) = spawn_relay_pair().await.expect("relay pair");
        let mut c = TcpStream::connect(entry).await.expect("connect");

        let payload = b"quantumharmony block announce, or anything else over TCP";
        c.write_all(payload).await.expect("write");

        let mut got = vec![0u8; payload.len()];
        c.read_exact(&mut got).await.expect("read");
        assert_eq!(&got, payload, "payload must survive the round trip intact");
    }

    #[tokio::test]
    async fn the_wire_between_relays_is_not_plaintext() {
        // The property that matters. Connect straight to the relay server,
        // perform the handshake as a legitimate client would, then confirm
        // that what actually crosses the socket is not the payload.
        let backend = spawn_echo().await.expect("echo");
        let server_identity = Arc::new(PqKeyExchange::new().expect("id"));
        let server_pin = ServerPin::of(&server_identity);
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let server_addr = listener.local_addr().expect("addr");
        let server = RelayServer::new(server_identity, backend, 8, ClientPolicy::AnyClient);
        tokio::spawn(async move {
            let _ = server.serve(listener).await;
        });
        tokio::time::sleep(std::time::Duration::from_millis(60)).await;

        let client_identity = PqKeyExchange::new().expect("id");
        let mut sock = TcpStream::connect(server_addr).await.expect("connect");
        let mut session =
            client_handshake(&mut sock, &client_identity, PinPolicy::Require(server_pin))
                .await
                .expect("handshake");

        let secret = b"SECRETMARKER-do-not-let-this-appear-on-the-wire";
        session.send.seal_opening_commit().expect("opening COMMIT");
        let record = session.send.seal(secret).expect("seal");

        assert!(
            !record.windows(secret.len()).any(|w| w == secret),
            "the sealed record must not contain the plaintext"
        );
        // The first data record: nonce, type, its two offer slots, the data
        // length, the data padded to the 256-byte floor, and the tag.
        assert_eq!(
            record.len(),
            NONCE_LEN + 1 + 2 * OFFER_SLOT_LEN + DATA_LEN_FIELD + PAD_FLOOR_BYTES + TAG_LEN,
            "a sealed record's size follows the padding, not the plaintext"
        );
    }

    /// Off is the default, and under it too `splice` sends the opening COMMIT
    /// first, as large as under any other policy: the server's first record
    /// on the wire, before any data, is 1,393 bytes.
    #[tokio::test]
    async fn an_off_session_opens_with_a_commit_of_the_uniform_size() {
        let backend = spawn_echo().await.expect("echo");
        let server_identity = Arc::new(PqKeyExchange::new().expect("id"));
        let server_pin = ServerPin::of(&server_identity);
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let server_addr = listener.local_addr().expect("addr");
        let server = RelayServer::new(server_identity, backend, 8, ClientPolicy::AnyClient);
        tokio::spawn(async move {
            let _ = server.serve(listener).await;
        });
        tokio::time::sleep(Duration::from_millis(60)).await;

        let client_identity = PqKeyExchange::new().expect("id");
        let mut sock = TcpStream::connect(server_addr).await.expect("connect");
        let mut session =
            client_handshake(&mut sock, &client_identity, PinPolicy::Require(server_pin))
                .await
                .expect("handshake");
        let first = tokio::time::timeout(
            Duration::from_secs(5),
            read_len_prefixed(&mut sock, MAX_RECORD_BYTES),
        )
        .await
        .expect("the server's opening COMMIT arrives unprompted")
        .expect("read");
        assert_eq!(first.len(), OPENING_COMMIT_LEN);
        assert_eq!(
            first.len(),
            1_393,
            "the size docs/CHANGES-IN-DETAIL-4.0.md states"
        );
        assert_eq!(session.recv.open(&first).expect("opens"), b"");
        assert_eq!(session.recv.epoch(), 1);
        assert_eq!(
            session.recv.last_ratchet_inputs(),
            (false, false),
            "Off: no physical key, and no offer of ours had reached the server"
        );
    }

    #[tokio::test]
    async fn a_tampered_record_is_rejected() {
        let a = PqKeyExchange::new().expect("id");
        let (mut c2s_send, mut c2s_recv) = paired_ciphers();
        let _ = a;

        let mut record = c2s_send.seal(b"authentic payload").expect("seal");
        let last = record.len() - 1;
        record[last] ^= 0x01;

        assert!(
            c2s_recv.open(&record).is_err(),
            "flipping one bit in the tag must fail authentication"
        );
    }

    #[tokio::test]
    async fn a_replayed_record_is_rejected() {
        let (mut send, mut recv) = paired_ciphers();
        let first = send.seal(b"record one").expect("seal");
        let second = send.seal(b"record two").expect("seal");

        recv.open(&first).expect("first record opens");
        assert!(
            recv.open(&first).is_err(),
            "replaying a record must be rejected, the counter has moved on"
        );
        // A rejected record must NOT desynchronise the session. `open` advances
        // the counter only on success, so an injected replay costs an attacker
        // nothing and costs the honest stream nothing either: the next genuine
        // record still opens.
        assert_eq!(
            recv.open(&second)
                .expect("the stream survives a rejected replay"),
            b"record two",
            "a rejected replay must not break the legitimate stream"
        );
    }

    #[tokio::test]
    async fn records_delivered_out_of_order_are_rejected() {
        let (mut send, mut recv) = paired_ciphers();
        let first = send.seal(b"one").expect("seal");
        let second = send.seal(b"two").expect("seal");

        assert!(
            recv.open(&second).is_err(),
            "a record arriving before its predecessor must be rejected"
        );
        let _ = first;
    }

    #[tokio::test]
    async fn the_two_directions_use_different_keys() {
        // If both directions shared a key and a counter, a record sealed by one
        // side could be opened by the other, and the nonce spaces would collide.
        let (mut c2s, mut s2c) = paired_ciphers_from_same_secret();

        let record = c2s.seal_opening_commit().expect("seal");
        assert!(
            s2c.open(&record).is_err(),
            "a record sealed on c2s must not open with the s2c key"
        );
    }

    #[tokio::test]
    async fn an_oversized_frame_is_refused_before_allocation() {
        let (mut a, mut b) = tokio::io::duplex(64);
        // Claim a frame far larger than the cap.
        let huge = (MAX_RECORD_BYTES as u32 + 1).to_be_bytes();
        tokio::spawn(async move {
            let _ = a.write_all(&huge).await;
        });
        let err = read_len_prefixed(&mut b, MAX_RECORD_BYTES)
            .await
            .unwrap_err();
        assert!(
            err.to_string().contains("exceeds"),
            "the length cap must reject before allocating, got: {err}"
        );
    }

    #[tokio::test]
    async fn a_version_mismatch_is_refused() {
        // A peer speaking the gateway protocol must not be accepted as a relay
        // peer, and vice versa.
        let backend = spawn_echo().await.expect("echo");
        let identity = Arc::new(PqKeyExchange::new().expect("id"));
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let addr = listener.local_addr().expect("addr");
        let server = RelayServer::new(identity, backend, 8, ClientPolicy::AnyClient);
        tokio::spawn(async move {
            let _ = server.serve(listener).await;
        });
        tokio::time::sleep(std::time::Duration::from_millis(60)).await;

        let mut sock = TcpStream::connect(addr).await.expect("connect");
        let bogus = RelayHello {
            version: "2.0".to_string(), // the gateway version, not the relay one
            client_random: [0u8; 32],
            kem_ek: vec![0u8; ML_KEM_768_EK_LEN],
            falcon_vk: vec![0u8; FALCON_512_VK_LEN],
            slh_dsa_vk: vec![0u8; SLH_DSA_SHAKE128F_VK_LEN],
            timestamp: 0,
            hello_sig: Vec::new(),
        };
        write_len_prefixed(&mut sock, &bincode::serialize(&bogus).unwrap())
            .await
            .expect("write");

        // The server must close rather than answer.
        let mut buf = [0u8; 4];
        let r = tokio::time::timeout(
            std::time::Duration::from_millis(500),
            sock.read_exact(&mut buf),
        )
        .await;
        assert!(
            matches!(r, Ok(Err(_)) | Err(_)),
            "a version mismatch must not receive a server hello"
        );
    }

    /// A `relay-6` client is refused at the hello, at the version check,
    /// before the server encapsulates: its records would not parse here. The
    /// hello is otherwise genuine. Since `relay-7` its signature covers the
    /// version, so once the version is changed it no longer verifies either
    /// (see [`RELAY_VERSION`]); the version check comes first and names it.
    #[tokio::test]
    async fn a_relay6_client_is_refused_at_the_hello() {
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let client = PqKeyExchange::new().expect("client");
        let (addr, outcome) = accept_one(
            server_identity,
            ClientPolicy::Authorized(vec![ServerPin::of(&client)]),
            fresh_guard(),
        )
        .await;
        let mut hello = signed_hello(&client, unix_now());
        assert!(hello.verify_sig().expect("verify"), "verifies as signed");
        hello.version = "relay-6".to_string();
        assert!(
            !hello.verify_sig().expect("verify"),
            "the version is under the signature"
        );
        let _sock = send_raw_hello(addr, &hello).await;
        let err = outcome
            .await
            .expect("join")
            .expect_err("a relay-6 hello must be refused");
        assert!(
            err.to_string()
                .contains("relay version mismatch: peer offered relay-6, expected relay-7"),
            "got: {err}"
        );
    }

    /// And the other way round: a client refuses a server that answers with
    /// `relay-6`, before it looks at anything else in the answer.
    #[tokio::test]
    async fn a_relay6_server_is_refused_by_the_client() {
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let addr = listener.local_addr().expect("addr");
        tokio::spawn(async move {
            let (mut s, _) = listener.accept().await.expect("accept");
            let _ = read_len_prefixed(&mut s, MAX_HELLO_BYTES).await;
            let answer = RelayServerHello {
                version: "relay-6".to_string(),
                server_random: [0u8; 32],
                falcon_vk: vec![0u8; FALCON_512_VK_LEN],
                slh_dsa_vk: vec![0u8; SLH_DSA_SHAKE128F_VK_LEN],
                kem_ciphertext: vec![0u8; ML_KEM_768_CT_LEN],
                transcript_sig: Vec::new(),
            };
            let _ = write_len_prefixed(&mut s, &bincode::serialize(&answer).unwrap()).await;
            tokio::time::sleep(Duration::from_secs(2)).await;
        });
        let client = PqKeyExchange::new().expect("client");
        let mut sock = TcpStream::connect(addr).await.expect("connect");
        let err = client_handshake(&mut sock, &client, PinPolicy::Unpinned)
            .await
            .expect_err("a relay-6 server must be refused");
        assert!(
            err.to_string()
                .contains("relay version mismatch: peer offered relay-6, expected relay-7"),
            "got: {err}"
        );
    }

    // ---- server identity pinning (Verifpal F2) --------------------------

    #[test]
    fn a_pin_round_trips_through_its_printed_form() {
        let id = PqKeyExchange::new().expect("id");
        let printed = format_fingerprint(&id.identity_fingerprint());
        let pin = ServerPin::parse(&printed).expect("parse");
        assert_eq!(pin, ServerPin::of(&id));
        assert_eq!(pin.to_string(), printed);
        // Padded base64 and surrounding whitespace are tolerated.
        let padded = format!("  {printed}=\n");
        assert_eq!(ServerPin::parse(&padded).expect("padded"), pin);
    }

    #[test]
    fn malformed_pins_are_refused() {
        for bad in [
            "",
            "SHA3-256:",
            "SHA3-256:not*base64",
            "SHA3-256:AAAA", // valid base64, wrong length
            "sha256:AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA",
            "deadbeef",
        ] {
            assert!(ServerPin::parse(bad).is_err(), "{bad:?} must be refused");
        }
    }

    #[tokio::test]
    async fn a_pinned_client_refuses_an_impostor_server() {
        // The impostor is genuine as far as the wire is concerned: its
        // transcript signature verifies under the key it sends. It is simply
        // not the server the client was told to expect. Before the pin this
        // handshake completed (Verifpal F2).
        let backend = spawn_echo().await.expect("echo");
        let impostor = Arc::new(PqKeyExchange::new().expect("impostor"));
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let addr = listener.local_addr().expect("addr");
        let server = RelayServer::new(impostor, backend, 8, ClientPolicy::AnyClient);
        tokio::spawn(async move {
            let _ = server.serve(listener).await;
        });
        tokio::time::sleep(Duration::from_millis(60)).await;

        let expected = PqKeyExchange::new().expect("expected");
        let client_identity = PqKeyExchange::new().expect("client");
        let mut upstream = TcpStream::connect(addr).await.expect("connect");
        let err = match client_handshake(
            &mut upstream,
            &client_identity,
            PinPolicy::Require(ServerPin::of(&expected)),
        )
        .await
        {
            Ok(_) => panic!("an impostor must be refused"),
            Err(e) => e,
        };
        assert!(
            err.to_string().contains("identity mismatch"),
            "refusal must name the pin violation, got: {err}"
        );
    }

    #[tokio::test]
    async fn a_mispinned_relay_client_carries_nothing() {
        // Same failure through the full RelayClient path: bytes written into
        // the local plaintext side must never come back, because no session
        // is ever established with the wrong server.
        let backend = spawn_echo().await.expect("echo");
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let server_listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let server_addr = server_listener.local_addr().expect("addr");
        let server = RelayServer::new(server_identity, backend, 8, ClientPolicy::AnyClient);
        tokio::spawn(async move {
            let _ = server.serve(server_listener).await;
        });

        let wrong_pin = ServerPin::of(&PqKeyExchange::new().expect("other"));
        let client_identity = Arc::new(PqKeyExchange::new().expect("client"));
        let client_listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let client_addr = client_listener.local_addr().expect("addr");
        let client = RelayClient::new(client_identity, server_addr, PinPolicy::Require(wrong_pin));
        tokio::spawn(async move {
            let _ = client.serve(client_listener).await;
        });
        tokio::time::sleep(Duration::from_millis(60)).await;

        let mut c = TcpStream::connect(client_addr).await.expect("connect");
        c.write_all(b"ping").await.expect("write");
        let mut back = [0u8; 4];
        let r = tokio::time::timeout(Duration::from_millis(500), c.read_exact(&mut back)).await;
        assert!(
            matches!(r, Ok(Err(_)) | Err(_)),
            "a mispinned client must close, not echo"
        );
    }

    #[tokio::test]
    async fn an_unpinned_client_still_connects_but_is_an_explicit_choice() {
        // The escape hatch exists for benches on trusted links. It must work,
        // and it must be the caller's explicit decision (there is no default).
        let backend = spawn_echo().await.expect("echo");
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let addr = listener.local_addr().expect("addr");
        let server = RelayServer::new(server_identity, backend, 8, ClientPolicy::AnyClient);
        tokio::spawn(async move {
            let _ = server.serve(listener).await;
        });
        tokio::time::sleep(Duration::from_millis(60)).await;

        let client_identity = PqKeyExchange::new().expect("client");
        let mut upstream = TcpStream::connect(addr).await.expect("connect");
        client_handshake(&mut upstream, &client_identity, PinPolicy::Unpinned)
            .await
            .expect("unpinned handshake completes");
    }

    // ---- client authentication (Verifpal R1, backlog B10) ----------------

    /// Accept exactly one connection and run the server handshake on it with
    /// the given client policy and replay guard. Returns the address to dial
    /// and the handshake's outcome, so a test can assert on the server's
    /// reason for refusing.
    async fn accept_one(
        identity: Arc<PqKeyExchange>,
        clients: ClientPolicy,
        guard: Arc<Mutex<ReplayGuard>>,
    ) -> (SocketAddr, tokio::task::JoinHandle<Result<RelaySession>>) {
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let addr = listener.local_addr().expect("addr");
        let handle = tokio::spawn(async move {
            let (mut s, _) = listener.accept().await?;
            server_handshake(&mut s, &identity, &clients, &guard).await
        });
        (addr, handle)
    }

    fn fresh_guard() -> Arc<Mutex<ReplayGuard>> {
        Arc::new(Mutex::new(ReplayGuard::new(HELLO_REPLAY_WINDOW, 16)))
    }

    /// A hello exactly as `client_handshake` would build it, for tests that
    /// need to tamper with one before sending it.
    fn signed_hello(identity: &PqKeyExchange, timestamp: u64) -> RelayHello {
        signed_hello_as(identity, timestamp, RELAY_VERSION)
    }

    /// The same with `version` in its version field, signed with it.
    fn signed_hello_as(identity: &PqKeyExchange, timestamp: u64, version: &str) -> RelayHello {
        let kem = EphemeralKemKey::new().expect("kem");
        let mut hello = RelayHello {
            version: version.to_string(),
            client_random: random_bytes::<32>(),
            kem_ek: kem.ek_bytes.clone(),
            falcon_vk: identity.falcon_pk_bytes().to_vec(),
            slh_dsa_vk: identity.slh_dsa_pk_bytes().to_vec(),
            timestamp,
            hello_sig: Vec::new(),
        };
        hello.sign(identity).expect("sign hello");
        hello
    }

    async fn send_raw_hello(addr: SocketAddr, hello: &RelayHello) -> TcpStream {
        send_raw_frame(addr, &bincode::serialize(hello).unwrap()).await
    }

    /// Connect and send `payload` as one handshake frame, whatever it holds.
    async fn send_raw_frame(addr: SocketAddr, payload: &[u8]) -> TcpStream {
        let mut sock = TcpStream::connect(addr).await.expect("connect");
        write_len_prefixed(&mut sock, payload)
            .await
            .expect("write hello");
        sock
    }

    /// The R1 attack, refused at the door: a client the server was not told
    /// about, presenting a perfectly well-formed, self-signed hello.
    #[tokio::test]
    async fn an_unauthorized_client_is_refused_before_encapsulation() {
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let server_pin = ServerPin::of(&server_identity);
        let allowed = PqKeyExchange::new().expect("allowed client");
        let stranger = PqKeyExchange::new().expect("stranger");
        let (addr, outcome) = accept_one(
            server_identity,
            ClientPolicy::Authorized(vec![ServerPin::of(&allowed)]),
            fresh_guard(),
        )
        .await;

        let mut sock = TcpStream::connect(addr).await.expect("connect");
        // The stranger's own handshake fails (the server closes on it); what
        // matters is the server's stated reason.
        let _ = client_handshake(&mut sock, &stranger, PinPolicy::Require(server_pin)).await;
        let err = outcome
            .await
            .expect("join")
            .expect_err("stranger must be refused");
        assert!(err.to_string().contains("allow-list"), "got: {err}");
    }

    #[tokio::test]
    async fn an_allow_listed_client_completes_the_handshake() {
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let server_pin = ServerPin::of(&server_identity);
        let client = PqKeyExchange::new().expect("client");
        let (addr, outcome) = accept_one(
            server_identity,
            ClientPolicy::Authorized(vec![ServerPin::of(&client)]),
            fresh_guard(),
        )
        .await;
        let mut sock = TcpStream::connect(addr).await.expect("connect");
        client_handshake(&mut sock, &client, PinPolicy::Require(server_pin))
            .await
            .expect("allow-listed client completes");
        outcome.await.expect("join").expect("server side completes");
    }

    /// Both relay signatures go through `crate::signing::sign` under the
    /// sites that name them on a fault: the client's hello, then the
    /// server's transcript. The server task runs on this test's thread
    /// (`#[tokio::test]` is a current-thread runtime), so both are seen.
    #[tokio::test]
    async fn each_relay_signature_names_its_site_at_the_chokepoint() {
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let server_pin = ServerPin::of(&server_identity);
        let client = PqKeyExchange::new().expect("client");
        let clients = ClientPolicy::Authorized(vec![ServerPin::of(&client)]);
        let ((), sites) = crate::signing::sites::during_async(async {
            let (addr, outcome) = accept_one(server_identity, clients, fresh_guard()).await;
            let mut sock = TcpStream::connect(addr).await.expect("connect");
            client_handshake(&mut sock, &client, PinPolicy::Require(server_pin))
                .await
                .expect("client completes");
            outcome.await.expect("join").expect("server completes");
        })
        .await;
        assert_eq!(
            sites,
            vec![SignSite::RelayClientHello, SignSite::RelayServerTranscript]
        );
    }

    /// A relay server reaches its backend after admitting the client and
    /// before answering it, so with a backend that cannot be reached the
    /// client gets no server hello and no session forms at either end.
    /// Answering first let the client complete, attach its physical keys and
    /// seal its opening COMMIT, spending a key from its copy that the server,
    /// closing at once, never took from its own.
    #[tokio::test]
    async fn a_server_that_cannot_reach_its_backend_does_not_answer_the_hello() {
        // Bound and released at once, so nothing listens there.
        let unreachable = TcpListener::bind("127.0.0.1:0")
            .await
            .expect("bind")
            .local_addr()
            .expect("addr");
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let server_pin = ServerPin::of(&server_identity);
        let client = PqKeyExchange::new().expect("client");
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let addr = listener.local_addr().expect("addr");
        let server = RelayServer::new(
            server_identity,
            unreachable,
            8,
            ClientPolicy::Authorized(vec![ServerPin::of(&client)]),
        );
        tokio::spawn(async move {
            let _ = server.serve(listener).await;
        });

        let mut sock = TcpStream::connect(addr).await.expect("connect");
        let outcome = tokio::time::timeout(
            Duration::from_secs(10),
            client_handshake(&mut sock, &client, PinPolicy::Require(server_pin)),
        )
        .await
        .expect("the server closes in time");
        assert!(
            outcome.is_err(),
            "the client must get no server hello when the backend cannot be reached"
        );
    }

    /// An attacker who knows an allow-listed client's PUBLIC keys presents them
    /// with a hello signed by its own key: passes the allow-list, fails the
    /// signature. (Without the signature this was the F1-shaped attack on the
    /// relay: the server would have encapsulated to the attacker's KEM key.)
    #[tokio::test]
    async fn a_hello_signed_by_another_identity_is_refused() {
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let victim = PqKeyExchange::new().expect("victim");
        let attacker = PqKeyExchange::new().expect("attacker");
        let (addr, outcome) = accept_one(
            server_identity,
            ClientPolicy::Authorized(vec![ServerPin::of(&victim)]),
            fresh_guard(),
        )
        .await;

        let mut hello = signed_hello(&victim, unix_now());
        let attacker_kem = EphemeralKemKey::new().expect("kem");
        hello.kem_ek = attacker_kem.ek_bytes.clone();
        hello.hello_sig = attacker.sign_transcript(&hello.digest()).expect("sig");
        let _sock = send_raw_hello(addr, &hello).await;
        let err = outcome
            .await
            .expect("join")
            .expect_err("forged hello must be refused");
        assert!(err.to_string().contains("signature"), "got: {err}");
    }

    #[tokio::test]
    async fn a_stale_or_future_dated_hello_is_refused() {
        // The margin is 5 s, not 1. The server reads its clock after the test
        // does; with a margin of 1 s, a clock tick in between brought the
        // future-dated hello to exactly the limit, where it is accepted, and
        // the test failed about one run in five.
        const MARGIN: i64 = 5;
        for offset in [
            -(HELLO_MAX_SKEW_SECS as i64) - MARGIN,
            HELLO_MAX_SKEW_SECS as i64 + MARGIN,
        ] {
            let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
            let client = PqKeyExchange::new().expect("client");
            let (addr, outcome) = accept_one(
                server_identity,
                ClientPolicy::Authorized(vec![ServerPin::of(&client)]),
                fresh_guard(),
            )
            .await;
            let ts = (unix_now() as i64 + offset) as u64;
            let hello = signed_hello(&client, ts);
            let _sock = send_raw_hello(addr, &hello).await;
            let err = outcome
                .await
                .expect("join")
                .expect_err("stale hello must be refused");
            assert!(
                err.to_string().contains("timestamp"),
                "offset {offset}: got: {err}"
            );
        }
    }

    /// The replay Verifpal reported on the authenticated model: the same honest
    /// hello presented twice. First sight is admitted, the recording is refused.
    #[tokio::test]
    async fn a_replayed_hello_is_refused() {
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let client = PqKeyExchange::new().expect("client");
        let guard = fresh_guard();
        let policy = ClientPolicy::Authorized(vec![ServerPin::of(&client)]);
        let hello = signed_hello(&client, unix_now());

        let (addr, first) =
            accept_one(server_identity.clone(), policy.clone(), guard.clone()).await;
        let _s1 = send_raw_hello(addr, &hello).await;
        first.await.expect("join").expect("first sight is admitted");

        let (addr, second) = accept_one(server_identity, policy, guard).await;
        let _s2 = send_raw_hello(addr, &hello).await;
        let err = second
            .await
            .expect("join")
            .expect_err("the recording must be refused");
        assert!(err.to_string().contains("replayed"), "got: {err}");
    }

    /// The hello's timestamp is compared with the server's clock in whole
    /// seconds, so a hello is acceptable for `2 * HELLO_MAX_SKEW_SECS + 1`
    /// seconds of real time. A guard built with the relay's window must
    /// still remember, in the last of those seconds, a hello it first saw in
    /// the first. With a window of `2 * HELLO_MAX_SKEW_SECS` it had forgotten
    /// it one second early (found 2026-11-11; the bound is proved for a model
    /// in `lean/PQTGProofs/ReplayGuard.lean`).
    #[test]
    fn the_replay_window_covers_the_whole_interval_a_hello_is_acceptable() {
        let mut guard = ReplayGuard::new(HELLO_REPLAY_WINDOW, 16);
        let id = [7u8; 32];
        let first_sight = Instant::now();
        assert_eq!(guard.check_and_insert(id, first_sight), Verdict::Fresh);

        // First sight while the server's clock read `timestamp - skew`. The
        // last second in which the timestamp check still passes begins
        // `2 * skew` seconds later.
        let last_second = first_sight + Duration::from_secs(2 * HELLO_MAX_SKEW_SECS);
        assert_eq!(
            guard.check_and_insert(id, last_second),
            Verdict::Replay,
            "forgotten at the start of the last acceptable second"
        );
        assert_eq!(
            guard.check_and_insert(id, last_second + Duration::from_millis(999)),
            Verdict::Replay,
            "forgotten before the end of the last acceptable second"
        );

        // The relay's window is the gateway's rule applied to the relay's skew.
        assert_eq!(
            HELLO_REPLAY_WINDOW,
            ReplayGuard::window_for_skew(HELLO_MAX_SKEW_SECS)
        );
    }

    // ---- the signed version (relay-7) ------------------------------------

    /// Lower-case hex of public values, for the known-answer checks.
    fn hex_of(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn from_hex(s: &str) -> Vec<u8> {
        assert!(s.len().is_multiple_of(2), "odd-length hex");
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
            .collect()
    }

    /// A vector input written as `byte[i]=(a*i+b)&255, len bytes`: its
    /// bytes, once the file is checked to describe them that way.
    fn described_pattern(
        inputs: &serde_json::Value,
        key: &str,
        len: usize,
        a: usize,
        b: usize,
    ) -> Vec<u8> {
        assert_eq!(
            inputs[key].as_str().expect(key),
            format!("byte[i]=({a}i+{b})&255, {len} bytes"),
            "{key}"
        );
        (0..len).map(|i| ((i * a + b) & 0xff) as u8).collect()
    }

    /// The hello digest a `relay-6` client signs, the `relay-5` rule: no
    /// version, under the `relay/v4/hello` label that `relay-7` replaced.
    /// For tests that need a genuine `relay-6` hello; checked against the
    /// frozen vectors by `the_relay6_hello_digest_matches_the_frozen_vectors`.
    fn relay6_hello_digest(hello: &RelayHello) -> [u8; 32] {
        kdf::hash(
            &kdf::domain(&["relay", "v4", "hello"]),
            &[
                &hello.client_random[..],
                &hello.timestamp.to_be_bytes()[..],
                &hello.kem_ek[..],
                &hello.falcon_vk[..],
                &hello.slh_dsa_vk[..],
            ],
        )
    }

    /// The peer closed without sending a byte: no server hello came back.
    async fn assert_no_server_hello(sock: &mut TcpStream, what: &str) {
        let mut byte = [0u8; 1];
        match tokio::time::timeout(Duration::from_secs(5), sock.read(&mut byte)).await {
            Ok(Ok(0)) | Ok(Err(_)) => {}
            Ok(Ok(_)) => panic!("{what}: the server answered"),
            Err(_) => panic!("{what}: the server neither answered nor closed"),
        }
    }

    /// A hello of a later, longer layout: every field of this version's,
    /// then one more.
    #[derive(Serialize)]
    struct WithExtraField<'a, T: Serialize> {
        hello: &'a T,
        extra: Vec<u8>,
    }

    /// A test double of a relay server, with a real identity a client can
    /// pin. It reads the client's hello, encapsulates to its key, and signs,
    /// through the chokepoint, a transcript it computes with
    /// `relay_transcript` from the twelve parts written out below in their
    /// documented order, not through `relay_transcript_of`. So a slip in that
    /// helper makes the honest double's handshake fail.
    struct ServerDouble {
        /// The client version the double puts in the transcript it signs:
        /// `None` for the one the client sent.
        signed_version_c: Option<&'static str>,
        /// The server version it puts in the transcript it signs.
        signed_version_s: &'static str,
        /// The server version it sends.
        sent_version_s: &'static str,
        /// Bytes it appends to its encoded server hello.
        trailing: Vec<u8>,
    }

    /// What a double saw and derived.
    struct DoubleSaw {
        /// The client's hello as it arrived: the payload of its frame.
        client_hello: Vec<u8>,
        /// The directional keys the double derived: (c2s, s2c).
        keys: ([u8; 32], [u8; 32]),
    }

    impl ServerDouble {
        fn honest() -> Self {
            Self {
                signed_version_c: None,
                signed_version_s: RELAY_VERSION,
                sent_version_s: RELAY_VERSION,
                trailing: Vec::new(),
            }
        }

        /// Answer one client. Returns the address, the pin of the double's
        /// identity, and what it saw and derived once it has answered.
        async fn spawn(self) -> (SocketAddr, ServerPin, tokio::task::JoinHandle<DoubleSaw>) {
            let identity = PqKeyExchange::new().expect("the double's identity");
            let pin = ServerPin::of(&identity);
            let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
            let addr = listener.local_addr().expect("addr");
            let handle = tokio::spawn(async move {
                let (mut s, _) = listener.accept().await.expect("accept");
                let raw = read_len_prefixed(&mut s, MAX_HELLO_BYTES)
                    .await
                    .expect("the client's hello");
                let hello: RelayHello = bincode::deserialize(&raw).expect("a hello");
                let (kem_ct, secret) = encapsulate_to(&hello.kem_ek).expect("encapsulate");
                let server_random = random_bytes::<32>();
                let transcript = relay_transcript(
                    self.signed_version_c.unwrap_or(hello.version.as_str()),
                    &hello.client_random,
                    hello.timestamp,
                    &hello.kem_ek,
                    &hello.falcon_vk,
                    &hello.slh_dsa_vk,
                    &hello.hello_sig,
                    self.signed_version_s,
                    &server_random,
                    identity.falcon_pk_bytes(),
                    identity.slh_dsa_pk_bytes(),
                    &kem_ct,
                );
                let answer = RelayServerHello {
                    version: self.sent_version_s.to_string(),
                    server_random,
                    falcon_vk: identity.falcon_pk_bytes().to_vec(),
                    slh_dsa_vk: identity.slh_dsa_pk_bytes().to_vec(),
                    kem_ciphertext: kem_ct,
                    transcript_sig: identity.sign_transcript(&transcript).expect("sign"),
                };
                let mut payload = bincode::serialize(&answer).expect("encode");
                payload.extend_from_slice(&self.trailing);
                write_len_prefixed(&mut s, &payload)
                    .await
                    .expect("the answer");
                DoubleSaw {
                    client_hello: raw,
                    keys: (
                        derive_directional_key(&secret, &transcript, &kdf::RELAY_KEY_C2S),
                        derive_directional_key(&secret, &transcript, &kdf::RELAY_KEY_S2C),
                    ),
                }
            });
            (addr, pin, handle)
        }
    }

    /// G1-1. The hello signature covers the version: a signed hello
    /// verifies, and with only its version changed it does not, whatever
    /// the new value. Back to its own version, it verifies again.
    #[test]
    fn the_version_is_under_the_hello_signature() {
        let client = PqKeyExchange::new().expect("client");
        let mut hello = signed_hello(&client, unix_now());
        assert!(hello.verify_sig().expect("verify"), "verifies as signed");
        for other in ["relay-6", "relay-8", ""] {
            hello.version = other.to_string();
            assert!(!hello.verify_sig().expect("verify"), "version {other:?}");
        }
        hello.version = RELAY_VERSION.to_string();
        assert!(hello.verify_sig().expect("verify"), "verifies again");
    }

    /// G1-10, the part about the `relay-6` hello: `relay6_hello_digest`
    /// gives the hello digest of the frozen `relay-5` vectors, which
    /// `relay-6` shared, so the `relay-6` hello G1-2 signs is genuine. The
    /// helper is private to these tests, so this check lives here; the rest
    /// of G1-10 is `kat_relay_v5_frozen` in `tests/kdf_kat.rs`.
    #[test]
    fn the_relay6_hello_digest_matches_the_frozen_vectors() {
        let v: serde_json::Value =
            serde_json::from_str(include_str!("../tests/vectors/relay-v5.json")).expect("json");
        let inputs = &v["inputs"];
        let hello = RelayHello {
            version: "relay-6".to_string(),
            client_random: from_hex(inputs["client_random"].as_str().unwrap())
                .try_into()
                .unwrap(),
            kem_ek: described_pattern(inputs, "kem_ek", 1184, 7, 3),
            falcon_vk: described_pattern(inputs, "client_falcon_vk", 897, 17, 1),
            slh_dsa_vk: from_hex(inputs["slh_dsa_vk"].as_str().unwrap()),
            timestamp: inputs["timestamp"].as_u64().unwrap(),
            hello_sig: Vec::new(),
        };
        assert_eq!(
            hex_of(&relay6_hello_digest(&hello)),
            v["expected"]["hello_digest"].as_str().unwrap()
        );
        assert_ne!(relay6_hello_digest(&hello), hello.digest());
    }

    /// G1-2. A rewritten client version passes the server's version check
    /// (the field says `relay-7`) and is refused at its hello signature
    /// check, which covers the version the client signed. Two cases: a
    /// client that signed the `relay-7` digest form with version `relay-8`,
    /// and a genuine `relay-6` hello (the `relay-6` digest form). The server
    /// refuses before it encapsulates, and sends nothing back. The
    /// encapsulation count is the server's: `#[tokio::test]` runs the server
    /// task on this thread, and the hellos are built before the count is
    /// taken. Positive control: the hello as signed is admitted, and the
    /// server's encapsulations do show in the count.
    #[tokio::test]
    async fn a_rewritten_client_version_is_refused_at_the_hello_signature() {
        use crate::crypto::ml_kem_calls;
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let client = PqKeyExchange::new().expect("client");
        let clients = ClientPolicy::Authorized(vec![ServerPin::of(&client)]);

        let hello = signed_hello(&client, unix_now());
        let (addr, outcome) =
            accept_one(server_identity.clone(), clients.clone(), fresh_guard()).await;
        let before = ml_kem_calls::so_far().1;
        let _sock = send_raw_hello(addr, &hello).await;
        outcome
            .await
            .expect("join")
            .expect("positive control: the hello as signed is admitted");
        assert!(
            ml_kem_calls::so_far().1 > before,
            "positive control: the server's encapsulations show in the count"
        );

        let mut signed_as_relay8 = signed_hello_as(&client, unix_now(), "relay-8");
        signed_as_relay8.version = RELAY_VERSION.to_string();
        let mut relay6 = signed_hello_as(&client, unix_now(), "relay-6");
        relay6.hello_sig = client
            .sign_falcon(SignSite::RelayClientHello, &relay6_hello_digest(&relay6))
            .expect("sign as a relay-6 client does");
        relay6.version = RELAY_VERSION.to_string();

        for (what, hello) in [
            ("signed as relay-8", signed_as_relay8),
            ("a relay-6 hello", relay6),
        ] {
            let (addr, outcome) =
                accept_one(server_identity.clone(), clients.clone(), fresh_guard()).await;
            let before = ml_kem_calls::so_far().1;
            let mut sock = send_raw_hello(addr, &hello).await;
            let err = outcome.await.expect("join").expect_err(what);
            assert!(
                err.to_string().contains(
                    "relay hello signature does not verify under the presented falcon_vk (it \
                     covers the version)"
                ),
                "{what}: got: {err}"
            );
            assert_eq!(
                ml_kem_calls::so_far().1,
                before,
                "{what}: the server encapsulated nothing"
            );
            assert_no_server_hello(&mut sock, what).await;
        }
    }

    /// G1-3. A rewritten version passes the client's version check and is
    /// refused at its transcript check, before it decapsulates. A test
    /// double plays the server ([`ServerDouble`]). Positive control: the
    /// double signing both versions as sent is accepted, and the client's
    /// two keys equal the double's. Case 1: it signs `relay-8` as its own
    /// version and sends `relay-7`. Case 2: it signs `relay-8` as the
    /// client's version. The decapsulation count is the client's, on this
    /// thread: the double only encapsulates.
    #[tokio::test]
    async fn a_rewritten_version_is_refused_at_the_client_transcript_check() {
        use crate::crypto::ml_kem_calls;
        let client = PqKeyExchange::new().expect("client");

        let (addr, pin, keys) = ServerDouble::honest().spawn().await;
        let mut sock = TcpStream::connect(addr).await.expect("connect");
        let before = ml_kem_calls::so_far().2;
        let session = client_handshake(&mut sock, &client, PinPolicy::Require(pin))
            .await
            .expect("positive control: the honest double is accepted");
        assert_eq!(
            ml_kem_calls::so_far().2 - before,
            1,
            "one decapsulation, after the check"
        );
        let (c2s, s2c) = keys.await.expect("the double").keys;
        // Compared without printing them.
        assert!(session.send.key == c2s, "the c2s keys differ");
        assert!(session.recv.key == s2c, "the s2c keys differ");

        for (what, double) in [
            (
                "version_s signed as relay-8",
                ServerDouble {
                    signed_version_s: "relay-8",
                    ..ServerDouble::honest()
                },
            ),
            (
                "version_c signed as relay-8",
                ServerDouble {
                    signed_version_c: Some("relay-8"),
                    ..ServerDouble::honest()
                },
            ),
        ] {
            let (addr, pin, _keys) = double.spawn().await;
            let mut sock = TcpStream::connect(addr).await.expect("connect");
            let before = ml_kem_calls::so_far().2;
            let err = client_handshake(&mut sock, &client, PinPolicy::Require(pin))
                .await
                .expect_err(what);
            assert!(
                err.to_string().contains(
                    "relay server transcript signature did not verify (it covers both versions)"
                ),
                "{what}: got: {err}"
            );
            assert_eq!(
                ml_kem_calls::so_far().2,
                before,
                "{what}: nothing was decapsulated"
            );
        }
    }

    /// G1-4b. The functions both ends use, `RelayHello::digest` and
    /// `relay_transcript_of`, reproduce the `relay-7` vectors from hello
    /// structs built from the vector inputs. A swap of two fields made the
    /// same way at both ends would pass every handshake; it fails here. The
    /// server's own signature is no part of the transcript.
    #[test]
    fn kat_relay_v7_through_the_hello_structs() {
        let v: serde_json::Value =
            serde_json::from_str(include_str!("../tests/vectors/relay-v7.json")).expect("json");
        let inputs = &v["inputs"];
        let text = |key: &str| inputs[key].as_str().expect(key).to_string();
        let want = |key: &str| v["expected"][key].as_str().expect(key).to_string();
        let mut hello = RelayHello {
            version: text("client_version"),
            client_random: from_hex(&text("client_random")).try_into().unwrap(),
            kem_ek: described_pattern(inputs, "kem_ek", 1184, 7, 3),
            falcon_vk: described_pattern(inputs, "client_falcon_vk", 897, 17, 1),
            slh_dsa_vk: from_hex(&text("client_slh_dsa_vk")),
            timestamp: inputs["timestamp"].as_u64().unwrap(),
            hello_sig: described_pattern(inputs, "hello_sig", 809, 19, 7),
        };
        let mut server = RelayServerHello {
            version: text("server_version"),
            server_random: from_hex(&text("server_random")).try_into().unwrap(),
            falcon_vk: described_pattern(inputs, "server_falcon_vk", 897, 13, 5),
            slh_dsa_vk: from_hex(&text("server_slh_dsa_vk")),
            kem_ciphertext: described_pattern(inputs, "kem_ct", 1088, 11, 9),
            transcript_sig: Vec::new(),
        };
        assert_eq!(hex_of(&hello.digest()), want("hello_digest"));
        assert_eq!(
            hex_of(&relay_transcript_of(&hello, &server)),
            want("transcript")
        );
        server.transcript_sig = vec![0x5a; 809];
        assert_eq!(
            hex_of(&relay_transcript_of(&hello, &server)),
            want("transcript"),
            "the server's signature is no part of the transcript"
        );
        let distinct = &inputs["distinct_versions"];
        hello.version = distinct["client_version"].as_str().unwrap().to_string();
        server.version = distinct["server_version"].as_str().unwrap().to_string();
        assert_eq!(
            hex_of(&relay_transcript_of(&hello, &server)),
            want("transcript_distinct_versions")
        );
    }

    /// G1-6. A hello with a byte after its last field is refused, at both
    /// ends, before anything is derived: the server does not encapsulate or
    /// answer, the client does not decapsulate. Positive controls: the same
    /// hellos without that byte are accepted.
    #[tokio::test]
    async fn a_hello_with_trailing_bytes_is_refused() {
        use crate::crypto::ml_kem_calls;
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let client = PqKeyExchange::new().expect("client");
        let clients = ClientPolicy::Authorized(vec![ServerPin::of(&client)]);

        // At the server.
        let (addr, outcome) =
            accept_one(server_identity.clone(), clients.clone(), fresh_guard()).await;
        let _sock = send_raw_hello(addr, &signed_hello(&client, unix_now())).await;
        outcome
            .await
            .expect("join")
            .expect("positive control: the hello without the extra byte is admitted");

        let mut payload = bincode::serialize(&signed_hello(&client, unix_now())).unwrap();
        payload.push(0);
        let (addr, outcome) = accept_one(server_identity, clients, fresh_guard()).await;
        let before = ml_kem_calls::so_far().1;
        let mut sock = send_raw_frame(addr, &payload).await;
        let err = outcome
            .await
            .expect("join")
            .expect_err("a hello with a trailing byte must be refused");
        assert!(
            err.to_string()
                .contains("relay hello does not parse, or has bytes after its last field"),
            "got: {err}"
        );
        assert_eq!(ml_kem_calls::so_far().1, before, "nothing encapsulated");
        assert_no_server_hello(&mut sock, "a trailing byte").await;

        // At the client.
        let (addr, pin, _keys) = ServerDouble::honest().spawn().await;
        let mut sock = TcpStream::connect(addr).await.expect("connect");
        client_handshake(&mut sock, &client, PinPolicy::Require(pin))
            .await
            .expect("positive control: the server hello without the extra byte is accepted");

        let (addr, pin, _keys) = ServerDouble {
            trailing: vec![0],
            ..ServerDouble::honest()
        }
        .spawn()
        .await;
        let mut sock = TcpStream::connect(addr).await.expect("connect");
        let before = ml_kem_calls::so_far().2;
        let err = client_handshake(&mut sock, &client, PinPolicy::Require(pin))
            .await
            .expect_err("a server hello with a trailing byte must be refused");
        assert!(
            err.to_string()
                .contains("relay server hello does not parse, or has bytes after its last field"),
            "got: {err}"
        );
        assert_eq!(ml_kem_calls::so_far().2, before, "nothing decapsulated");
    }

    /// G1-6, continued. Each end reads the peer's version before it parses
    /// the rest of the hello, so a later version whose hello has one more
    /// field gets "relay version mismatch", not a parse error, at both ends.
    /// The extra field comes last, so a strict parse made first would fail
    /// on it.
    #[tokio::test]
    async fn a_later_version_with_an_extra_field_gets_a_version_mismatch() {
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let client = PqKeyExchange::new().expect("client");
        let extra = b"a field relay-7 does not have".to_vec();

        let (addr, outcome) = accept_one(
            server_identity,
            ClientPolicy::Authorized(vec![ServerPin::of(&client)]),
            fresh_guard(),
        )
        .await;
        let later = signed_hello_as(&client, unix_now(), "relay-8");
        let payload = bincode::serialize(&WithExtraField {
            hello: &later,
            extra: extra.clone(),
        })
        .unwrap();
        let _sock = send_raw_frame(addr, &payload).await;
        let err = outcome
            .await
            .expect("join")
            .expect_err("a relay-8 hello must be refused");
        assert!(
            err.to_string()
                .contains("relay version mismatch: peer offered relay-8, expected relay-7"),
            "got: {err}"
        );

        let (addr, pin, _keys) = ServerDouble {
            sent_version_s: "relay-8",
            trailing: bincode::serialize(&extra).unwrap(),
            ..ServerDouble::honest()
        }
        .spawn()
        .await;
        let mut sock = TcpStream::connect(addr).await.expect("connect");
        let err = client_handshake(&mut sock, &client, PinPolicy::Require(pin))
            .await
            .expect_err("a relay-8 server must be refused");
        assert!(
            err.to_string()
                .contains("relay version mismatch: peer offered relay-8, expected relay-7"),
            "got: {err}"
        );
    }

    /// G1-9. Both hellos keep their sizes on the wire, 3,009 and 2,905 bytes
    /// with an 809-byte Falcon-512 signature, and the version's bytes start
    /// at offset 8 of each frame's payload, 12 of the frame. Measured on the
    /// frames each end sends: the client's, as `client_handshake` sends it
    /// to a double, and the server's, as `answer_client` sends it to a raw
    /// client. The outside timing harness and the cross-version check rely
    /// on both.
    #[tokio::test]
    async fn the_hellos_keep_their_sizes_and_the_version_offset() {
        let client = PqKeyExchange::new().expect("client");
        let version = RELAY_VERSION.as_bytes();
        assert_eq!(version.len(), 7, "as long as relay-6, so no size moved");
        let version_at_8 = |payload: &[u8], what: &str| {
            assert_eq!(
                &payload[..8],
                &(version.len() as u64).to_le_bytes()[..],
                "{what}"
            );
            assert_eq!(&payload[8..8 + version.len()], version, "{what}");
        };

        let (addr, pin, double) = ServerDouble::honest().spawn().await;
        let mut sock = TcpStream::connect(addr).await.expect("connect");
        client_handshake(&mut sock, &client, PinPolicy::Require(pin))
            .await
            .expect("handshake");
        let client_hello = double.await.expect("the double").client_hello;
        assert_eq!(client_hello.len(), 3_009);
        version_at_8(&client_hello, "client hello");

        let (addr, outcome) = accept_one(
            Arc::new(PqKeyExchange::new().expect("server")),
            ClientPolicy::Authorized(vec![ServerPin::of(&client)]),
            fresh_guard(),
        )
        .await;
        let mut sock = send_raw_hello(addr, &signed_hello(&client, unix_now())).await;
        let mut frame = vec![0u8; 4 + 2_905];
        sock.read_exact(&mut frame).await.expect("the server hello");
        outcome.await.expect("join").expect("admitted");
        assert_eq!(frame[..4], 2_905u32.to_be_bytes(), "the frame's length");
        version_at_8(&frame[4..], "server hello");
        assert_eq!(&frame[12..12 + version.len()], version);
        // Nothing more in that frame: the next bytes are the server's
        // opening COMMIT, which `server_handshake` does not send.
        let mut more = [0u8; 1];
        assert!(
            matches!(
                tokio::time::timeout(Duration::from_secs(5), sock.read(&mut more)).await,
                Ok(Ok(0)) | Ok(Err(_))
            ),
            "the server hello is 2,905 bytes long, no more"
        );
    }

    #[tokio::test]
    async fn many_concurrent_connections_are_independent() {
        // The property the old tunnel design could not provide: several
        // simultaneous inbound connections, each with its own key schedule.
        let (entry, _) = spawn_relay_pair().await.expect("relay pair");

        let mut handles = Vec::new();
        for i in 0..16u8 {
            handles.push(tokio::spawn(async move {
                let mut c = TcpStream::connect(entry).await.expect("connect");
                let payload = vec![i; 512];
                c.write_all(&payload).await.expect("write");
                let mut got = vec![0u8; payload.len()];
                c.read_exact(&mut got).await.expect("read");
                assert_eq!(
                    got, payload,
                    "connection {i} got another connection's bytes"
                );
            }));
        }
        for h in handles {
            h.await.expect("connection task");
        }
    }

    // ---- ratchet -----------------------------------------------------------

    #[tokio::test]
    async fn the_two_ends_ratchet_in_step_without_exchanging_anything() {
        // The whole point. qssh's in-band rekey races the forwarding reader and
        // desyncs (their client.rs:120); 508 of 508 production rekeys failed.
        // Here nothing crosses the wire, so there is nothing to race.
        let (mut send, mut recv) = paired_ciphers();
        assert_eq!(send.epoch(), 1, "past the opening COMMIT");

        // Push past one full epoch and well into the next.
        let total = REKEY_EVERY_RECORDS + 1_000;
        for i in 0..total {
            let record = send.seal(b"x").expect("seal");
            let out = recv.open(&record).unwrap_or_else(|e| {
                panic!("record {i} failed after ratchet at {REKEY_EVERY_RECORDS}: {e}")
            });
            assert_eq!(out, b"x");
        }

        assert_eq!(send.epoch(), 2, "sender should have advanced one epoch");
        assert_eq!(
            recv.epoch(),
            send.epoch(),
            "both ends must sit in the same epoch, with no message between them"
        );
    }

    #[tokio::test]
    async fn the_ratchet_actually_changes_the_key() {
        let (mut a, _) = paired_ciphers();
        let (mut b, _) = paired_ciphers();

        // Advance `a` one epoch; leave `b` in epoch 1. `b` seals one record
        // first, as `a` did, so neither of the two compared below carries the
        // first record's offer slot.
        for _ in 0..REKEY_EVERY_RECORDS {
            a.seal(b"x").expect("seal");
        }
        b.seal(b"x").expect("seal");
        assert_eq!(a.epoch(), 2);
        assert_eq!(b.epoch(), 1);

        let after = a.seal(b"same plaintext").expect("seal");
        let before = b.seal(b"same plaintext").expect("seal");
        assert_eq!(after.len(), before.len());
        assert_ne!(
            after[NONCE_LEN..],
            before[NONCE_LEN..],
            "the same plaintext must not encrypt identically across epochs"
        );
    }

    #[tokio::test]
    async fn nonces_never_repeat_across_an_epoch_boundary() {
        // The counter restarts each epoch, so the epoch must be inside the
        // nonce or a nonce would repeat under a new key.
        let (mut send, _) = unopened_pair();
        let opening = send.seal_opening_commit().expect("seal")[..NONCE_LEN].to_vec();
        let first_of_one = send.seal(b"first").expect("seal")[..NONCE_LEN].to_vec();
        for _ in 1..REKEY_EVERY_RECORDS {
            send.seal(b"x").expect("seal");
        }
        assert_eq!(send.epoch(), 2, "should have just ratcheted");
        let first_of_two = send.seal(b"first again").expect("seal")[..NONCE_LEN].to_vec();

        assert_ne!(
            first_of_one, first_of_two,
            "the first nonce of a new epoch must differ from the first of the last"
        );
        assert_eq!(
            opening, [0u8; 12],
            "the opening COMMIT: epoch 0, counter 0, the only record of epoch 0"
        );
        assert_eq!(
            first_of_one,
            [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
            "epoch 1 in the top four bytes, the counter restarted"
        );
        assert_eq!(
            &first_of_two[..4],
            &[0, 0, 0, 2],
            "epoch 2 in the top four bytes"
        );
    }

    #[tokio::test]
    async fn a_rejected_record_does_not_advance_the_ratchet() {
        // If a rejected record moved the counter, an attacker could push one
        // side into a different epoch and break the session for free.
        let (mut send, mut recv) = paired_ciphers();
        let good = send.seal(b"legitimate").expect("seal");

        let mut tampered = good.clone();
        let last = tampered.len() - 1;
        tampered[last] ^= 0xff;
        assert!(recv.open(&tampered).is_err());

        assert_eq!(
            recv.open(&good).expect("the genuine record still opens"),
            b"legitimate",
            "a rejected record must leave the session usable"
        );
        assert_eq!(recv.epoch(), 1, "a rejected record must not move the epoch");
    }

    #[tokio::test]
    async fn a_long_lived_connection_survives_several_ratchets() {
        // A validator link lives for days. Prove several epochs in a row rather
        // than only the first boundary.
        let (mut send, mut recv) = paired_ciphers();
        let total = REKEY_EVERY_RECORDS * 3 + 5;
        for i in 0..total {
            let r = send.seal(&i.to_be_bytes()).expect("seal");
            let out = recv.open(&r).unwrap_or_else(|e| panic!("record {i}: {e}"));
            assert_eq!(out, i.to_be_bytes());
        }
        assert_eq!(send.epoch(), 4);
        assert_eq!(recv.epoch(), 4);
    }

    // -- helpers -------------------------------------------------------------

    /// The length on the wire of every opening COMMIT, and of any COMMIT with
    /// up to `PAD_FLOOR_BYTES` of data.
    const OPENING_COMMIT_LEN: usize = NONCE_LEN
        + 1
        + ML_KEM_768_CT_LEN
        + PHYSICAL_KEY_ID_LEN
        + DATA_LEN_FIELD
        + PAD_FLOOR_BYTES
        + TAG_LEN;

    /// Two ciphers sharing one key, a send half and the matching receive
    /// half, before the opening COMMIT.
    fn unopened_pair() -> (DirectionalCipher, DirectionalCipher) {
        // Two endpoints, one direction: the sender's link and the receiver's
        // link are different endpoints' links. The receiver never sends, so it
        // never offers a key and every ratchet on this pair is hash-only.
        let key = [7u8; 32];
        (
            DirectionalCipher::new(&key, RekeyLink::new().expect("link"), Role::Sending),
            DirectionalCipher::new(&key, RekeyLink::new().expect("link"), Role::Receiving),
        )
    }

    /// The same pair past the opening COMMIT, in epoch 1, as `splice` leaves
    /// a direction before its first data record.
    fn paired_ciphers() -> (DirectionalCipher, DirectionalCipher) {
        let (mut send, mut recv) = unopened_pair();
        opening(&mut send, &mut recv);
        (send, recv)
    }

    /// Seal `send`'s opening COMMIT and open it at `recv`.
    fn opening(send: &mut DirectionalCipher, recv: &mut DirectionalCipher) {
        let r = send.seal_opening_commit().expect("opening COMMIT");
        assert_eq!(r.len(), OPENING_COMMIT_LEN);
        assert_eq!(recv.open(&r).expect("the opening COMMIT opens"), b"");
    }

    /// Two full endpoints A and B, both directions wired, small epochs, so the
    /// KEM re-injection can be exercised in a handful of records.
    #[allow(clippy::type_complexity)]
    fn full_duplex_pair(
        records_per_epoch: u64,
    ) -> (
        (DirectionalCipher, DirectionalCipher),
        (DirectionalCipher, DirectionalCipher),
    ) {
        let k_ab = [1u8; 32];
        let k_ba = [2u8; 32];
        // A is the client end, B the server end.
        let link_a = RekeyLink::new().expect("link");
        let link_b = RekeyLink::new().expect("link");
        let mut a_send = DirectionalCipher::new(&k_ab, link_a.clone(), Role::Sending);
        let mut a_recv = DirectionalCipher::new(&k_ba, link_a, Role::Receiving);
        let mut b_send = DirectionalCipher::new(&k_ba, link_b.clone(), Role::Sending);
        let mut b_recv = DirectionalCipher::new(&k_ab, link_b, Role::Receiving);
        for c in [&mut a_send, &mut a_recv, &mut b_send, &mut b_recv] {
            c.records_per_epoch = records_per_epoch;
        }
        ((a_send, a_recv), (b_send, b_recv))
    }

    /// Hash-only next key, computed the way `ratchet(&[])` does, to check that
    /// a real ratchet did NOT take this path.
    fn hash_only_next(key: &[u8; 32], next_epoch: u32) -> [u8; 32] {
        ratchet_step(key, next_epoch, &[], &[])
    }

    // ---- KEM re-injection (backlog B11) ------------------------------------

    /// Both directions flowing: each opens with a COMMIT, A's first data
    /// record offers a key to B, B's first offers one to A, and at A's next
    /// boundary the COMMIT carries an encapsulation to B's offer. Both sides
    /// enter epoch 2 with fresh material, and B immediately owes A a new
    /// offer.
    #[tokio::test]
    async fn a_full_duplex_pair_rekeys_with_fresh_kem_material() {
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
        opening(&mut a_send, &mut b_recv);
        opening(&mut b_send, &mut a_recv);

        // B -> A first, so A holds B's offer before A's boundary.
        let r = b_send.seal(b"hello from b").expect("seal");
        assert_eq!(a_recv.open(&r).expect("open"), b"hello from b");

        let k1 = a_send.key;
        for i in 0..4u8 {
            let r = a_send.seal(&[i]).expect("seal");
            assert_eq!(b_recv.open(&r).expect("open"), [i]);
        }
        assert_eq!(a_send.epoch(), 2);
        assert_eq!(b_recv.epoch(), 2);
        assert_eq!(
            a_send.ratchet_counts(),
            (1, 1),
            "A opened with no fresh input, then ratcheted with fresh material"
        );
        assert_eq!(
            b_recv.ratchet_counts(),
            (1, 1),
            "B followed with the same material"
        );
        assert_eq!(
            a_send.key, b_recv.key,
            "both sides hold the same epoch-2 key"
        );
        assert_ne!(
            a_send.key,
            hash_only_next(&k1, 2),
            "post-compromise security: epoch 2 is not a function of epoch 1 alone"
        );

        // B now owes A a fresh offer; it rides in the slot of B's next record.
        let r = b_send.seal(b"again").expect("seal");
        assert_eq!(a_recv.open(&r).expect("open"), b"again");
        assert_eq!(
            a_send.lock_link().peer_offers.len(),
            1,
            "A must hold a new offer from B for its next boundary"
        );
        // B's first data record carried two offers (its spare void at once,
        // since B had opened A's opening COMMIT without the KEM flag), and
        // this record one.
        assert_eq!(b_send.offer_slots_sent(), (3, 0));
    }

    /// The property in the model (`pqtg-relay-ratchet-kem-leak-k0.vp`): an
    /// attacker holding an epoch's key cannot derive the next when a KEM step
    /// happened, because the shared secret never crossed the wire in clear.
    #[tokio::test]
    async fn an_early_epoch_key_does_not_yield_a_kem_ratcheted_epoch() {
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(2);
        opening(&mut a_send, &mut b_recv);
        opening(&mut b_send, &mut a_recv);
        let r = b_send.seal(b"offer").expect("seal");
        a_recv.open(&r).expect("open");
        let leaked_k1 = a_send.key;
        for i in 0..2u8 {
            let r = a_send.seal(&[i]).expect("seal");
            b_recv.open(&r).expect("open");
        }
        assert_eq!(a_send.epoch(), 2);
        assert_eq!(a_send.last_ratchet_inputs(), (true, false));
        // Everything an attacker with k1 could compute on its own:
        let guess = hash_only_next(&leaked_k1, 2);
        assert_ne!(a_send.key, guess);
        assert_ne!(b_recv.key, guess);
    }

    /// Without the reverse direction there is no offer, so every step,
    /// the opening one included, is hash-only: the relay-2 behaviour, still
    /// in step, and counted.
    #[tokio::test]
    async fn without_an_offer_the_ratchet_is_hash_only_and_still_in_step() {
        let (mut send, mut recv) = paired_ciphers();
        send.records_per_epoch = 3;
        let k1 = send.key;
        for i in 0..3u8 {
            let r = send.seal(&[i]).expect("seal");
            assert_eq!(recv.open(&r).expect("open"), [i]);
        }
        assert_eq!(send.epoch(), 2);
        assert_eq!(recv.epoch(), 2);
        assert_eq!(send.ratchet_counts(), (0, 2));
        assert_eq!(recv.ratchet_counts(), (0, 2));
        assert_eq!(
            send.key,
            hash_only_next(&k1, 2),
            "hash-only step, as documented"
        );
        assert_eq!(send.key, recv.key);
    }

    /// A COMMIT carrying an encapsulation to a key this endpoint never offered
    /// is refused, not guessed at, and leaves the session where it was.
    #[tokio::test]
    async fn a_commit_against_no_offer_is_refused() {
        let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(2);
        opening(&mut a_send, &mut b_recv);
        // Give A an offer from a THIRD party, not from B.
        let stray = EphemeralKemKey::new().expect("kem");
        a_send
            .lock_link()
            .peer_offers
            .push_back((KemAlg::MlKem768, stray.ek_bytes.clone()));
        let r0 = a_send.seal(b"x").expect("seal");
        b_recv.open(&r0).expect("first record opens");
        let r1 = a_send.seal(b"y").expect("seal (commit)");
        let err = b_recv.open(&r1).unwrap_err();
        assert!(err.to_string().contains("offered no key"), "got: {err}");
        assert_eq!(
            (b_recv.epoch(), b_recv.nonce_counter()),
            (1, 1),
            "a refused commit must not move the epoch"
        );
    }

    #[test]
    fn the_previous_epoch_key_is_zeroized_on_ratchet() {
        // Not a memory-forensics test, only that the field no longer holds the
        // old value once the epoch has moved.
        let (mut send, _) = unopened_pair();
        let k0 = send.key;
        send.seal_opening_commit().expect("seal");
        assert_eq!(send.epoch(), 1);
        assert_ne!(send.key, k0);
        send.records_per_epoch = 1;
        let k1 = send.key;
        send.seal(b"x").expect("seal");
        assert_eq!(send.epoch(), 2);
        assert_ne!(send.key, k1);
    }

    #[tokio::test]
    async fn a_connection_where_nothing_moves_is_reaped() {
        // A peer that stops speaking without closing the socket used to hold a
        // task, two file descriptors and a slot in the live-connection count
        // forever, because both directions were blocked on reads that would
        // never return and never error.
        let listener = TcpListener::bind("127.0.0.1:0")
            .await
            .expect("bind encrypted");
        let addr = listener.local_addr().expect("encrypted addr");
        let server_identity = Arc::new(PqKeyExchange::new().expect("server identity"));
        let server_pin = ServerPin::of(&server_identity);
        let accepted = tokio::spawn(async move {
            let (mut s, _) = listener.accept().await.expect("accept encrypted");
            let guard = Mutex::new(ReplayGuard::new(HELLO_REPLAY_WINDOW, 16));
            let session =
                server_handshake(&mut s, &server_identity, &ClientPolicy::AnyClient, &guard)
                    .await
                    .expect("server handshake");
            (s, session)
        });

        let client_identity = PqKeyExchange::new().expect("client identity");
        let mut client = TcpStream::connect(addr).await.expect("connect encrypted");
        let client_session = client_handshake(
            &mut client,
            &client_identity,
            PinPolicy::Require(server_pin),
        )
        .await
        .expect("client handshake");
        // Held open deliberately: the far end is alive, it has simply gone quiet.
        let (_server_stream, _server_session) = accepted.await.expect("join server");

        let plain_listener = TcpListener::bind("127.0.0.1:0").await.expect("bind plain");
        let plain_addr = plain_listener.local_addr().expect("plain addr");
        let plain_accept =
            tokio::spawn(async move { plain_listener.accept().await.expect("accept plain").0 });
        let plain = TcpStream::connect(plain_addr).await.expect("connect plain");
        let _plain_peer = plain_accept.await.expect("join plain");

        let outcome = tokio::time::timeout(
            Duration::from_secs(5),
            splice_with_idle_timeout(plain, client, client_session, Duration::from_millis(200)),
        )
        .await;

        let (sent, received) = outcome
            .expect("splice hung on an idle connection instead of reaping it")
            .expect("splice returned an error");
        assert_eq!(
            (sent, received),
            (0, 0),
            "nothing crossed either direction, so nothing should be counted"
        );
    }

    #[tokio::test]
    async fn every_relay_socket_gets_keepalive_and_no_nagle() {
        // Both are set for a specific measured reason: Nagle cost 120 ms per
        // connection on a 16 ms link, and without keepalive a peer that dies
        // without a FIN is never noticed, so libp2p is never told to redial.
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let addr = listener.local_addr().expect("addr");
        let accept = tokio::spawn(async move { listener.accept().await.expect("accept").0 });
        let stream = TcpStream::connect(addr).await.expect("connect");
        let _peer = accept.await.expect("join");

        configure_socket(&stream, "test");

        assert!(stream.nodelay().expect("read nodelay"), "Nagle must be off");
        assert!(
            SockRef::from(&stream).keepalive().expect("read keepalive"),
            "TCP keepalive must be on"
        );
        // The limit for a link that dies with data in flight. The option
        // exists on Linux only, so this part runs there only.
        #[cfg(target_os = "linux")]
        assert_eq!(
            SockRef::from(&stream)
                .tcp_user_timeout()
                .expect("read the dead-link limit"),
            Some(DEAD_LINK_TIMEOUT),
            "the dead-link limit must be set"
        );
    }

    /// A link that dies with data in flight is given the same time as an idle
    /// peer that stops answering probes: the keepalive budget, one minute.
    /// And far less than the idle reaper, which is for a peer that is alive
    /// and silent.
    #[test]
    fn the_dead_link_limit_is_the_keepalive_budget() {
        assert_eq!(
            DEAD_LINK_TIMEOUT,
            KEEPALIVE_IDLE + KEEPALIVE_INTERVAL * KEEPALIVE_RETRIES
        );
        assert_eq!(DEAD_LINK_TIMEOUT, Duration::from_secs(60));
        assert!(DEAD_LINK_TIMEOUT < IDLE_TIMEOUT);
    }

    /// The opposite direction derived from the same secret and transcript,
    /// which must produce a different key.
    fn paired_ciphers_from_same_secret() -> (DirectionalCipher, DirectionalCipher) {
        let secret = [9u8; 32];
        let transcript = [3u8; 32];
        let c2s = derive_directional_key(&secret, &transcript, &kdf::RELAY_KEY_C2S);
        let s2c = derive_directional_key(&secret, &transcript, &kdf::RELAY_KEY_S2C);
        assert_ne!(c2s, s2c, "directional keys must differ");
        (
            DirectionalCipher::new(&c2s, RekeyLink::new().expect("link"), Role::Sending),
            DirectionalCipher::new(&s2c, RekeyLink::new().expect("link"), Role::Receiving),
        )
    }

    // ---- physical keys in the ratchet (relay-5) ----------------------------

    /// One end of a simulated link to one peer. `simulated_link` builds the
    /// two ends: each holds its own sending stream (`mine`) and a copy of the
    /// peer's (`theirs`), the way two ends of a real link hold the same keys.
    /// Never fed from a device. Records what it handed out and what it gave
    /// up, so a test can check that the two ends used the same bytes.
    struct SimEnd {
        mine: Mutex<SimPool>,
        theirs: Mutex<SimPool>,
        handed: Mutex<Vec<SimKey>>,
        taken: Mutex<Vec<SimKey>>,
    }

    /// One key: (id, key).
    type SimKey = ([u8; 16], [u8; 32]);
    /// One end's sending stream, in the order that end uses it.
    type SimPool = std::collections::VecDeque<SimKey>;

    impl PhysicalKeySource for SimEnd {
        fn next_key(&self) -> Option<PhysicalKey> {
            let (id, key) = self.mine.lock().unwrap().pop_front()?;
            self.handed.lock().unwrap().push((id, key));
            Some(PhysicalKey {
                id,
                key: Zeroizing::new(key),
            })
        }

        fn take_key(&self, id: &[u8; 16]) -> Option<Zeroizing<[u8; 32]>> {
            let mut theirs = self.theirs.lock().unwrap();
            let at = theirs.iter().position(|(i, _)| i == id)?;
            let (_, key) = theirs.remove(at)?;
            self.taken.lock().unwrap().push((*id, key));
            Some(Zeroizing::new(key))
        }
    }

    /// The two ends of one simulated link, `per_end` keys in each end's
    /// sending stream: A's `mine` is B's `theirs`, and the reverse.
    fn simulated_link(per_end: usize) -> (Arc<SimEnd>, Arc<SimEnd>) {
        uneven_link(per_end, per_end)
    }

    /// The same with `a_keys` keys in A's sending stream and `b_keys` in
    /// B's.
    fn uneven_link(a_keys: usize, b_keys: usize) -> (Arc<SimEnd>, Arc<SimEnd>) {
        let stream = |keys: usize| {
            (0..keys)
                .map(|_| (random_bytes::<16>(), random_bytes::<32>()))
                .collect::<SimPool>()
        };
        let (a_sends, b_sends) = (stream(a_keys), stream(b_keys));
        let end = |mine, theirs| {
            Arc::new(SimEnd {
                mine: Mutex::new(mine),
                theirs: Mutex::new(theirs),
                handed: Mutex::new(Vec::new()),
                taken: Mutex::new(Vec::new()),
            })
        };
        (end(a_sends.clone(), b_sends.clone()), end(b_sends, a_sends))
    }

    /// Attach a source and a policy to one endpoint's two directions, as
    /// `RelaySession::use_physical_keys` does.
    fn attach(c: &DirectionalCipher, source: Arc<SimEnd>, policy: PhysicalKeyPolicy) {
        let mut link = c.lock_link();
        link.physical = Some(source);
        link.physical_policy = policy;
    }

    /// The last key `end` handed out.
    fn last_handed(end: &SimEnd) -> SimKey {
        *end.handed
            .lock()
            .unwrap()
            .last()
            .expect("a key was handed out")
    }

    /// A sorted copy, to compare what one end handed out with what the other
    /// took when several sessions interleave.
    fn sorted(log: &Mutex<Vec<SimKey>>) -> Vec<SimKey> {
        let mut v = log.lock().unwrap().clone();
        v.sort();
        v
    }

    /// Encrypt an arbitrary body at the sender's next nonce, to build records
    /// `seal` would never produce (a forger holding that key, or a peer that
    /// breaks the rules).
    fn seal_raw(c: &mut DirectionalCipher, body: &[u8]) -> Vec<u8> {
        let (nonce, ct) = c.position.seal_next(&c.cipher, body).expect("encrypt");
        [nonce.as_slice(), ct.as_slice()].concat()
    }

    /// A record body (see "Record layout") put together field by field, any
    /// of them wrong if a test wants: the type byte, the control area as
    /// given, the data length field (`declared`), the data, then `padding` as
    /// given.
    fn raw_body(kind: u8, control: &[u8], declared: u32, data: &[u8], padding: &[u8]) -> Vec<u8> {
        [
            &[kind][..],
            control,
            &declared.to_be_bytes()[..],
            data,
            padding,
        ]
        .concat()
    }

    /// A well-formed body: the data length right and the data padded with
    /// zeros to the scheme's size.
    fn body_of(kind: u8, control: &[u8], data: &[u8]) -> Vec<u8> {
        let padding = vec![0u8; padded_data_len(data.len()) - data.len()];
        raw_body(kind, control, data.len() as u32, data, &padding)
    }

    /// A well-formed COMMIT body: the type with its flags, the ciphertext
    /// field and the id field (zeros where `None`), then the data.
    fn commit_body(
        ct: Option<&[u8]>,
        id: Option<&[u8; PHYSICAL_KEY_ID_LEN]>,
        data: &[u8],
    ) -> Vec<u8> {
        let mut kind = REC_COMMIT;
        let mut control = vec![0u8; ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN];
        if let Some(ct) = ct {
            kind |= COMMIT_KEM;
            control[..ML_KEM_768_CT_LEN].copy_from_slice(ct);
        }
        if let Some(id) = id {
            kind |= COMMIT_PHYSICAL;
            control[ML_KEM_768_CT_LEN..].copy_from_slice(id);
        }
        body_of(kind, &control, data)
    }

    /// The bytes of a body from its parts, the one way `seal` writes them:
    /// what `Body::parse` took apart, put together again.
    fn rebuilt(body: &Body<'_>) -> Vec<u8> {
        match body {
            Body::Data { slots, data } => match slots {
                Slots::None => body_of(REC_DATA, &[], data),
                Slots::Empty => body_of(REC_DATA_EMPTY_SLOT, &[0u8; OFFER_SLOT_LEN], data),
                Slots::One(offer) => body_of(REC_DATA_OFFER, offer, data),
                Slots::Two(first, spare) => {
                    body_of(REC_DATA_TWO_OFFERS, &[*first, *spare].concat(), data)
                }
            },
            Body::Commit {
                kem_ct,
                physical_id,
                takes_switch,
                data,
            } => {
                let mut body = commit_body(*kem_ct, physical_id.as_ref(), data);
                if *takes_switch {
                    body[0] |= COMMIT_SWITCH_KEY;
                }
                body
            }
        }
    }

    /// Every type byte a body can start with, and a well-formed body of each
    /// with `data_len` bytes of data. Control fields that hold something
    /// hold bytes that are not zero.
    fn one_body_of_each_type(data_len: usize) -> Vec<Vec<u8>> {
        let data = vec![0xd7u8; data_len];
        let ct = [0xc1u8; ML_KEM_768_CT_LEN];
        let id = [0x1du8; PHYSICAL_KEY_ID_LEN];
        vec![
            body_of(REC_DATA, &[], &data),
            body_of(REC_DATA_EMPTY_SLOT, &[0u8; OFFER_SLOT_LEN], &data),
            body_of(REC_DATA_OFFER, &[0xe1u8; OFFER_SLOT_LEN], &data),
            body_of(REC_DATA_TWO_OFFERS, &[0xe2u8; 2 * OFFER_SLOT_LEN], &data),
            commit_body(None, None, &data),
            commit_body(Some(&ct), None, &data),
            commit_body(None, Some(&id), &data),
            commit_body(Some(&ct), Some(&id), &data),
        ]
    }

    /// A body cut short at any length, or with bytes after it, gets a
    /// refusal and never a panic; the whole body, and only it, is taken; and
    /// what is taken, put together again, is the same bytes. For each type
    /// and for data lengths on both sides of the padding floor.
    #[test]
    fn a_body_is_taken_whole_or_refused_at_every_length() {
        for data_len in [0usize, 1, 255, 256, 257, 300] {
            for body in one_body_of_each_type(data_len) {
                let kind = body[0];
                let parsed = Body::parse(&body)
                    .unwrap_or_else(|e| panic!("type {kind:#04x}, {data_len} bytes: {e}"));
                assert_eq!(rebuilt(&parsed), body, "type {kind:#04x}");
                let data = match &parsed {
                    Body::Data { data, .. } | Body::Commit { data, .. } => *data,
                };
                assert_eq!(data.len(), data_len);
                for cut in 0..body.len() {
                    assert!(
                        Body::parse(&body[..cut]).is_err(),
                        "type {kind:#04x}, {data_len} bytes of data: {cut} bytes of {} taken",
                        body.len()
                    );
                }
                for extra in 1..=3 {
                    let mut longer = body.clone();
                    longer.extend(std::iter::repeat_n(0u8, extra));
                    assert!(
                        Body::parse(&longer).is_err(),
                        "type {kind:#04x}: {extra} more"
                    );
                }
            }
        }
    }

    /// Each byte of a body changed, one at a time, for each type: the body
    /// is refused, or it is another body written the one way (put together
    /// again, the same bytes). No changed byte is let through unseen: not in
    /// the padding, not in an unused field, not in the length.
    #[test]
    fn no_byte_of_a_body_changes_unseen() {
        for body in one_body_of_each_type(5) {
            let kind = body[0];
            for at in 0..body.len() {
                for flip in [0x01u8, 0x80, 0xff] {
                    let mut changed = body.clone();
                    changed[at] ^= flip;
                    if let Ok(parsed) = Body::parse(&changed) {
                        assert_eq!(
                            rebuilt(&parsed),
                            changed,
                            "type {kind:#04x}: byte {at} changed by {flip:#04x} was taken and not kept"
                        );
                    }
                }
            }
        }
    }

    /// Each of the 256 type bytes gets a verdict, on a body long enough for
    /// any of them, and the eight known ones are the only ones taken.
    #[test]
    fn every_type_byte_gets_a_verdict_and_eight_are_known() {
        let known: Vec<u8> = one_body_of_each_type(5).iter().map(|b| b[0]).collect();
        assert_eq!(known, [0x30, 0x31, 0x32, 0x33, 0x40, 0x41, 0x42, 0x43]);
        let mut taken = Vec::new();
        for kind in 0..=255u8 {
            // The body of each known type, under this type byte.
            for body in one_body_of_each_type(5) {
                let mut body = body;
                let own = body[0];
                body[0] = kind;
                if Body::parse(&body).is_ok() {
                    // Only a body laid out for this very type is taken under it.
                    let same_layout = match (own, kind) {
                        (a, b) if a == b => true,
                        // An offer slot's bytes under the empty-slot type are
                        // refused (not zeros); zeros under the offer type are
                        // an offer of zeros, which the layout does not judge.
                        (REC_DATA_EMPTY_SLOT, REC_DATA_OFFER) => true,
                        // A COMMIT's unused field is zeros, so the same bytes
                        // are a COMMIT with that flag set and a field of zeros.
                        (a, b) if (a & !3) == REC_COMMIT && (b & !3) == REC_COMMIT => (a & !b) == 0,
                        _ => false,
                    };
                    assert!(
                        same_layout,
                        "a body of type {own:#04x} was taken as {kind:#04x}"
                    );
                    if !taken.contains(&kind) {
                        taken.push(kind);
                    }
                }
            }
        }
        assert_eq!(taken, known);
    }

    /// The mark of a message of a switch is one bit of the type byte, and
    /// a COMMIT so marked may carry the flag that its step takes the secret
    /// of that switch. With them, the same 256 type bytes give twenty that
    /// are taken: the eight known ones, said not to be marked; the same
    /// eight with the mark, read as the unmarked body is in every other
    /// respect; and the four COMMITs with the mark and the flag, read as
    /// the COMMIT without the flag is in every other respect. The flag
    /// without the mark is refused, and nothing else is taken.
    #[test]
    fn the_marks_of_a_switch_add_twelve_type_bytes_and_change_no_layout() {
        let bodies = one_body_of_each_type(5);
        let known: Vec<u8> = bodies.iter().map(|b| b[0]).collect();
        assert_eq!((REC_SWITCH, COMMIT_SWITCH_KEY), (0x08, 0x04));
        assert!(known
            .iter()
            .all(|kind| kind & (REC_SWITCH | COMMIT_SWITCH_KEY) == 0));
        let mut taken = Vec::new();
        for kind in 0..=255u8 {
            for body in &bodies {
                let mut marked = body.clone();
                marked[0] = kind;
                let Ok((parsed, switch)) = Body::parse_marked(&marked, Layout::NARROW) else {
                    // What the marks do not make readable, nothing does.
                    assert!(Body::parse(&marked).is_err());
                    continue;
                };
                assert_eq!(switch, kind & REC_SWITCH != 0, "type {kind:#04x}");
                let takes = matches!(
                    parsed,
                    Body::Commit {
                        takes_switch: true,
                        ..
                    }
                );
                // The flag is of a marked COMMIT, and of nothing else.
                assert_eq!(
                    takes,
                    switch && (kind & 0xf4) == (REC_COMMIT | COMMIT_SWITCH_KEY),
                    "type {kind:#04x}"
                );
                // Put together again, the body is the same bytes without
                // the mark, which is told apart.
                let mut unmarked = marked.clone();
                unmarked[0] = kind & !REC_SWITCH;
                assert_eq!(rebuilt(&parsed), unmarked, "type {kind:#04x}");
                // Without the mark and the flag, the reader of a tunnel
                // that takes no switch takes the same bytes as the same
                // body.
                let mut plain = unmarked.clone();
                if takes {
                    plain[0] &= !COMMIT_SWITCH_KEY;
                }
                let read = Body::parse(&plain).unwrap_or_else(|e| {
                    panic!(
                        "type {kind:#04x} is taken and {:#04x} is not: {e}",
                        plain[0]
                    )
                });
                assert_eq!(rebuilt(&read), plain, "type {kind:#04x}");
                assert_eq!(Body::parse(&marked).is_ok(), !switch, "type {kind:#04x}");
                if !taken.contains(&kind) {
                    taken.push(kind);
                }
            }
        }
        let mut twenty = known.clone();
        twenty.extend(known.iter().map(|kind| kind | REC_SWITCH));
        twenty.extend(
            known
                .iter()
                .filter(|kind| (*kind & 0xfc) == REC_COMMIT)
                .map(|kind| kind | REC_SWITCH | COMMIT_SWITCH_KEY),
        );
        twenty.sort_unstable();
        assert_eq!(taken, twenty);
        assert_eq!(taken.len(), 20);
        assert_eq!(&taken[16..], [0x4c, 0x4d, 0x4e, 0x4f]);
    }

    proptest::proptest! {
        // No file of past failures is kept, as in `tests/session_model.rs`: a
        // failure prints the case, and the fixed tests above cover the edges.
        #![proptest_config(proptest::prelude::ProptestConfig {
            cases: 3000,
            failure_persistence: None,
            ..proptest::prelude::ProptestConfig::default()
        })]

        /// A well-formed body with one thing changed, anywhere: a verdict,
        /// never a panic; and whatever is taken is written the one way
        /// (put together again, it is the same bytes), with no more data
        /// than a record carries.
        #[test]
        fn a_changed_body_gets_a_verdict_and_what_is_taken_is_written_one_way(
            which in 0usize..8,
            data_len in 0usize..700,
            change in 0usize..7,
            word in proptest::prelude::any::<u32>(),
            at in proptest::prelude::any::<usize>(),
            byte in proptest::prelude::any::<u8>(),
        ) {
            let mut body = one_body_of_each_type(data_len).swap_remove(which);
            let control_len = match body[0] {
                REC_DATA => 0,
                REC_DATA_EMPTY_SLOT | REC_DATA_OFFER => OFFER_SLOT_LEN,
                REC_DATA_TWO_OFFERS => 2 * OFFER_SLOT_LEN,
                _ => ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN,
            };
            match change {
                // Nothing changed.
                0 => {}
                // The declared length: any value, then one near the true one.
                1 => body[1 + control_len..1 + control_len + 4].copy_from_slice(&word.to_be_bytes()),
                2 => {
                    let near = (data_len as u32).wrapping_add(word % 5).wrapping_sub(2);
                    body[1 + control_len..1 + control_len + 4].copy_from_slice(&near.to_be_bytes());
                }
                // Cut anywhere, or lengthened.
                3 => body.truncate(at % (body.len() + 1)),
                4 => body.extend(std::iter::repeat_n(byte, 1 + at % 40)),
                // One byte changed anywhere, the type byte included.
                5 => {
                    let i = at % body.len();
                    body[i] = byte;
                }
                // The type byte changed.
                _ => body[0] = byte,
            }
            if let Ok(parsed) = Body::parse(&body) {
                proptest::prop_assert_eq!(&rebuilt(&parsed), &body);
                let data = match &parsed {
                    Body::Data { data, .. } | Body::Commit { data, .. } => *data,
                };
                proptest::prop_assert!(data.len() <= MAX_DATA_BYTES);
            }
        }

        /// Any bytes at all: a verdict, never a panic.
        #[test]
        fn any_bytes_get_a_verdict(body in proptest::collection::vec(proptest::prelude::any::<u8>(), 0..3000)) {
            if let Ok(parsed) = Body::parse(&body) {
                proptest::prop_assert_eq!(&rebuilt(&parsed), &body);
            }
        }
    }

    #[test]
    fn the_two_inputs_occupy_separate_slots_in_the_ratchet_step() {
        let k = [5u8; 32];
        let s = [6u8; 32];
        let w = [7u8; 32];
        let both = ratchet_step(&k, 1, &s, &w);
        assert_ne!(
            both,
            ratchet_step(&k, 1, &s, &[]),
            "the physical key counts"
        );
        assert_ne!(
            both,
            ratchet_step(&k, 1, &[], &w),
            "the ML-KEM secret counts"
        );
        assert_ne!(
            ratchet_step(&k, 1, &s, &[]),
            ratchet_step(&k, 1, &[], &s),
            "a secret in one slot never stands in for the other"
        );
    }

    /// Both directions of one session over several epochs, every boundary
    /// carrying a physical key, the keys at both ends equal throughout, and
    /// each end's sends drawn from its own stream.
    #[test]
    fn physical_keys_feed_both_directions_in_step() {
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(3);
        let (end_a, end_b) = simulated_link(16);
        attach(&a_send, end_a.clone(), PhysicalKeyPolicy::Required);
        attach(&b_send, end_b.clone(), PhysicalKeyPolicy::Required);

        // Each direction opens with a physical-only COMMIT: no data, no offer
        // in hand yet, epoch 1 = PRF(epoch 0, 1, "", w).
        let k0_ab = a_send.key;
        let r = a_send.seal_opening_commit().expect("seal");
        assert_eq!(b_recv.open(&r).expect("open"), b"");
        let (_, w) = last_handed(&end_a);
        assert_eq!(a_send.key, ratchet_step(&k0_ab, 1, &[], &w));
        assert_eq!(b_recv.key, a_send.key);
        let r = b_send.seal_opening_commit().expect("seal");
        assert_eq!(a_recv.open(&r).expect("open"), b"");
        assert_eq!((a_send.epoch(), b_send.epoch()), (1, 1));

        for round in 0..12u8 {
            let r = a_send.seal(&[round]).expect("seal a->b");
            assert_eq!(b_recv.open(&r).expect("open a->b"), [round]);
            let r = b_send.seal(&[round, round]).expect("seal b->a");
            assert_eq!(a_recv.open(&r).expect("open b->a"), [round, round]);
            assert_eq!(a_send.key, b_recv.key, "round {round}: a->b keys agree");
            assert_eq!(b_send.key, a_recv.key, "round {round}: b->a keys agree");
        }
        assert_eq!(a_send.epoch(), 5);
        assert_eq!(b_send.epoch(), 5);
        for c in [&a_send, &a_recv, &b_send, &b_recv] {
            assert_eq!(
                c.physical_ratchets(),
                5,
                "every boundary carried a physical key"
            );
            assert_eq!(c.ratchet_counts().1, 0, "no hash-only step");
        }
        assert!(
            a_send.ratchet_counts().0 >= 1,
            "later boundaries carried ML-KEM material too"
        );
        // What one end handed out, the other end took, in order.
        assert_eq!(*end_a.handed.lock().unwrap(), *end_b.taken.lock().unwrap());
        assert_eq!(*end_b.handed.lock().unwrap(), *end_a.taken.lock().unwrap());
        assert_eq!(end_a.handed.lock().unwrap().len(), 5);
        assert_eq!(end_b.handed.lock().unwrap().len(), 5);
    }

    /// The relay mesh dials both ways: two nodes hold one session in each
    /// role at once, both on the same link (docs/DEVNET-OVER-RELAY-2026-09-08.md,
    /// one relay client per ordered pair). Key streams follow the ends of the
    /// link, not the relay roles, so the two sessions never pick the same key,
    /// even when all four opening COMMITs are sealed before any is opened.
    #[test]
    fn two_sessions_in_opposite_roles_share_one_link() {
        // Session 1: node A is the client. Session 2: node B is the client.
        let ((mut s1_a_send, mut s1_a_recv), (mut s1_b_send, mut s1_b_recv)) = full_duplex_pair(3);
        let ((mut s2_b_send, mut s2_b_recv), (mut s2_a_send, mut s2_a_recv)) = full_duplex_pair(3);
        let (end_a, end_b) = simulated_link(32);
        for c in [&s1_a_send, &s2_a_send] {
            attach(c, end_a.clone(), PhysicalKeyPolicy::Required);
        }
        for c in [&s1_b_send, &s2_b_send] {
            attach(c, end_b.clone(), PhysicalKeyPolicy::Required);
        }

        let mut opening = Vec::new();
        for c in [
            &mut s1_a_send,
            &mut s1_b_send,
            &mut s2_b_send,
            &mut s2_a_send,
        ] {
            opening.push(c.seal_opening_commit().expect("seal"));
            assert!(c.last_ratchet_inputs().1, "a key was ready");
        }
        s1_b_recv.open(&opening[0]).expect("session 1, A to B");
        s1_a_recv.open(&opening[1]).expect("session 1, B to A");
        s2_a_recv.open(&opening[2]).expect("session 2, B to A");
        s2_b_recv.open(&opening[3]).expect("session 2, A to B");

        for round in 0..9u8 {
            for (send, recv) in [
                (&mut s1_a_send, &mut s1_b_recv),
                (&mut s1_b_send, &mut s1_a_recv),
                (&mut s2_b_send, &mut s2_a_recv),
                (&mut s2_a_send, &mut s2_b_recv),
            ] {
                let r = send.seal(&[round]).expect("seal");
                assert_eq!(recv.open(&r).expect("open"), [round]);
                assert_eq!(send.key, recv.key, "round {round}");
            }
        }
        for c in [&s1_a_send, &s1_b_send, &s2_b_send, &s2_a_send] {
            assert_eq!(c.epoch(), 4);
            assert_eq!(c.physical_ratchets(), 4);
        }
        // Each node's sends in both sessions came from its own stream, once.
        assert_eq!(sorted(&end_a.handed), sorted(&end_b.taken));
        assert_eq!(sorted(&end_b.handed), sorted(&end_a.taken));
        assert_eq!(end_a.handed.lock().unwrap().len(), 8);
        assert_eq!(end_b.handed.lock().unwrap().len(), 8);
    }

    /// The property of `pqtg-relay-ratchet-link-open-leak-kem.vp`: someone who
    /// broke ML-KEM holds k0, the handshake key, but the opening step also
    /// needs the physical key. With it the step is reproduced exactly; the
    /// hash-only successor and any other key miss. (Only the PRF makes this
    /// true; a test can only sample it.)
    #[test]
    fn the_opening_step_needs_the_physical_key() {
        let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(3);
        let (end_a, end_b) = simulated_link(4);
        attach(&a_send, end_a.clone(), PhysicalKeyPolicy::Required);
        attach(&b_recv, end_b, PhysicalKeyPolicy::Required);
        let leaked_k0 = a_send.key;
        let r = a_send.seal_opening_commit().unwrap();
        b_recv.open(&r).unwrap();
        let (_, w) = last_handed(&end_a);
        assert_eq!(a_send.key, ratchet_step(&leaked_k0, 1, &[], &w));
        assert_ne!(a_send.key, hash_only_next(&leaked_k0, 1));
        for _ in 0..8 {
            let guess = random_bytes::<32>();
            assert_ne!(a_send.key, ratchet_step(&leaked_k0, 1, &[], &guess));
        }
    }

    #[test]
    fn required_fails_closed_when_no_physical_key_is_ready() {
        // At the start: no key, no opening COMMIT, and no data either.
        let ((mut a_send, _a_recv), _b) = full_duplex_pair(3);
        let (empty, _) = simulated_link(0);
        attach(&a_send, empty, PhysicalKeyPolicy::Required);
        let err = a_send.seal_opening_commit().unwrap_err();
        assert!(err.to_string().contains("requires one"), "got: {err}");
        let err = a_send.seal(b"data").unwrap_err();
        assert!(err.to_string().contains("epoch 0"), "got: {err}");
        assert_eq!((a_send.epoch(), a_send.nonce_counter()), (0, 0));
        {
            let link = a_send.lock_link();
            assert!(link.first_record, "the first data record still to come");
            assert!(!link.opening_sealed, "no opening COMMIT sealed");
            assert!(link.my_offers.is_empty(), "no offer made");
        }
        assert_eq!(a_send.offer_slots_sent(), (0, 0));

        // At a later boundary: A's stream runs dry after the opening key. The
        // refusal must leave the session as it was, the peer's offer included.
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(2);
        let (end_a, end_b) = simulated_link(1);
        attach(&a_send, end_a, PhysicalKeyPolicy::Required);
        attach(&b_send, end_b, PhysicalKeyPolicy::Required);
        let r = a_send.seal_opening_commit().unwrap();
        b_recv.open(&r).unwrap();
        let r = b_send.seal_opening_commit().unwrap();
        a_recv.open(&r).unwrap();
        let r = b_send.seal(b"offer rides here").unwrap();
        a_recv.open(&r).unwrap();
        // A had sealed its opening COMMIT, so it keeps only B's first offer.
        assert_eq!(a_send.lock_link().peer_offers.len(), 1, "A holds B's offer");
        let r = a_send.seal(b"first of epoch 1").unwrap();
        b_recv.open(&r).unwrap();
        let err = a_send.seal(b"would close epoch 1").unwrap_err();
        assert!(err.to_string().contains("requires one"), "got: {err}");
        assert_eq!((a_send.epoch(), a_send.nonce_counter()), (1, 1));
        assert_eq!(
            a_send.lock_link().peer_offers.len(),
            1,
            "a fail-closed seal must not consume the peer's offer"
        );
        // A refusal before anything is taken does not stop the direction.
        assert!(!a_send.stopped);
    }

    /// Required at the receiver, in epoch 0: nothing but the opening COMMIT,
    /// with a physical key and a data length of 0. Every body below is well
    /// formed, so each refusal is the policy's, not the parser's. Each
    /// leaves the session where it was: no key spent, the offer in a refused
    /// record not taken, and B's own outstanding offer kept. (The name is the
    /// one `formal/README.md` cites for the 2026-11-03 fix.)
    #[test]
    fn required_accepts_only_an_empty_physical_commit_in_epoch_zero() {
        let ((mut a_send, _a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(2);
        let (end_a, end_b) = simulated_link(4);
        attach(&a_send, end_a.clone(), PhysicalKeyPolicy::Required);
        attach(&b_recv, end_b.clone(), PhysicalKeyPolicy::Required);
        // B holds offers of its own, so a refusal that spent one would show.
        // B has not opened A's opening COMMIT, so it keeps its spare too.
        b_send.seal_opening_commit().unwrap();
        b_send.seal(b"b").unwrap();
        assert_eq!(b_recv.lock_link().my_offers.len(), 2);
        let held = end_b.theirs.lock().unwrap().len();

        // A forger holding k0, the handshake key (a live ML-KEM break).
        let mut forger =
            DirectionalCipher::new(&a_send.key, RekeyLink::new().expect("link"), Role::Sending);
        let next_id = end_a.mine.lock().unwrap()[0].0;
        let ct = [7u8; ML_KEM_768_CT_LEN];
        for (what, body, refusal) in [
            (
                "an offer",
                body_of(REC_DATA_OFFER, &[1u8; OFFER_SLOT_LEN], b""),
                "a data record in epoch 0",
            ),
            (
                "a DATA record",
                body_of(REC_DATA, &[], b"x"),
                "a data record in epoch 0",
            ),
            (
                "an empty slot",
                body_of(REC_DATA_EMPTY_SLOT, &[0u8; OFFER_SLOT_LEN], b""),
                "a data record in epoch 0",
            ),
            (
                "the opening COMMIT with data",
                commit_body(None, Some(&next_id), b"injected"),
                "carrying data",
            ),
            (
                "a KEM and physical COMMIT with data",
                commit_body(Some(&ct), Some(&next_id), b"x"),
                "carrying data",
            ),
            (
                "an opening COMMIT with no physical key",
                commit_body(None, None, b""),
                "without a physical key",
            ),
            (
                "an opening COMMIT with ML-KEM material and no physical key",
                commit_body(Some(&ct), None, b""),
                "without a physical key",
            ),
        ] {
            forger.set_position(forger.epoch(), 0);
            let r = seal_raw(&mut forger, &body);
            let err = b_recv.open(&r).unwrap_err().to_string();
            assert!(err.contains("epoch 0"), "{what}: got: {err}");
            assert!(err.contains(refusal), "{what}: got: {err}");
            assert_eq!((b_recv.epoch(), b_recv.nonce_counter()), (0, 0), "{what}");
            assert_eq!(
                end_b.theirs.lock().unwrap().len(),
                held,
                "{what}: no key spent"
            );
            let link = b_recv.lock_link();
            assert!(link.peer_offers.is_empty(), "{what}: no offer taken");
            assert_eq!(link.my_offers.len(), 2, "{what}: B's own offers kept");
            assert!(
                !link.slot_due && !link.offer_owed,
                "{what}: nothing made due"
            );
            assert_eq!(
                link.peer_opening_kem, None,
                "{what}: no opening COMMIT recorded, so no spare dropped"
            );
            drop(link);
            assert!(!b_recv.stopped && !b_recv.opened_first_data, "{what}");
        }
        // The genuine opening COMMIT still opens afterwards, without the KEM
        // flag, so B's spare is void now.
        let r = a_send.seal_opening_commit().unwrap();
        assert_eq!(b_recv.open(&r).expect("genuine opening"), b"");
        assert_eq!(b_recv.epoch(), 1);
        assert_eq!(b_recv.lock_link().my_offers.len(), 1);
    }

    /// The opening COMMIT is the first record of its direction and only that:
    /// a second one, before or after data, would ratchet out of schedule (the
    /// epoch in the nonce follows the record count, `docs/THREAT-MODEL.md`
    /// T14). Each refusal draws no key and moves nothing.
    #[test]
    fn the_opening_commit_is_sealed_once_and_first() {
        let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(4);
        let (end_a, end_b) = simulated_link(4);
        attach(&a_send, end_a.clone(), PhysicalKeyPolicy::Preferred);
        attach(&b_recv, end_b, PhysicalKeyPolicy::Preferred);
        opening(&mut a_send, &mut b_recv);
        for when in ["a second time", "after a data record"] {
            if when == "after a data record" {
                let r = a_send.seal(b"x").unwrap();
                assert_eq!(b_recv.open(&r).unwrap(), b"x");
            }
            let at = (a_send.epoch(), a_send.nonce_counter());
            let left = end_a.mine.lock().unwrap().len();
            let err = a_send.seal_opening_commit().unwrap_err();
            assert!(
                err.to_string().contains("first record"),
                "{when}: got: {err}"
            );
            assert_eq!((a_send.epoch(), a_send.nonce_counter()), at, "{when}");
            assert_eq!(
                end_a.mine.lock().unwrap().len(),
                left,
                "{when}: no key drawn"
            );
        }
        let r = a_send.seal(b"y").unwrap();
        assert_eq!(b_recv.open(&r).unwrap(), b"y", "the schedule is intact");
    }

    /// The sending side of the same rule, under every policy: `seal` refuses
    /// anything in epoch 0 before it spends anything, so the first data
    /// record still carries the session's first slot and offer.
    #[test]
    fn a_seal_in_epoch_zero_is_refused_and_spends_nothing() {
        for policy in [
            PhysicalKeyPolicy::Off,
            PhysicalKeyPolicy::Preferred,
            PhysicalKeyPolicy::Required,
        ] {
            let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(4);
            let (end_a, end_b) = simulated_link(4);
            if policy != PhysicalKeyPolicy::Off {
                attach(&a_send, end_a.clone(), policy);
                attach(&b_recv, end_b, policy);
            }
            let err = a_send.seal(b"too early").unwrap_err();
            assert!(
                err.to_string().contains("epoch 0"),
                "{policy:?}: got: {err}"
            );
            assert_eq!((a_send.epoch(), a_send.nonce_counter()), (0, 0));
            {
                let link = a_send.lock_link();
                assert!(link.first_record, "{policy:?}: the two offers still due");
                assert!(link.my_offers.is_empty(), "{policy:?}: no offer made");
            }
            assert!(!a_send.stopped, "{policy:?}");
            assert_eq!(
                end_a.mine.lock().unwrap().len(),
                4,
                "{policy:?}: no key drawn"
            );
            opening(&mut a_send, &mut b_recv);
            let r = a_send.seal(b"first").unwrap();
            assert_eq!(
                r.len(),
                289 + 2 * OFFER_SLOT_LEN,
                "{policy:?}: the first two slots"
            );
            assert_eq!(
                a_send.offer_slots_sent(),
                (2, 0),
                "{policy:?}: with the two offers"
            );
            assert_eq!(b_recv.open(&r).unwrap(), b"first");
        }
    }

    /// Every policy, not only Required, holds epoch 0 to the opening COMMIT
    /// and refuses data before it, or in it, an offer included. A refusal
    /// takes no offer from the refused record and spends none of B's.
    #[test]
    fn every_policy_refuses_data_before_or_in_the_opening_commit() {
        for policy in [
            PhysicalKeyPolicy::Off,
            PhysicalKeyPolicy::Preferred,
            PhysicalKeyPolicy::Required,
        ] {
            let ((a_send, _a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(2);
            if policy != PhysicalKeyPolicy::Off {
                let (_, end_b) = simulated_link(4);
                attach(&b_recv, end_b, policy);
            }
            // B holds offers of its own, so a refusal that spent one would
            // show.
            b_send.seal_opening_commit().unwrap();
            b_send.seal(b"b").unwrap();
            let mut forger =
                DirectionalCipher::new(&a_send.key, RekeyLink::new().expect("link"), Role::Sending);
            for (what, body) in [
                ("DATA", body_of(REC_DATA, &[], b"early")),
                (
                    "an offer",
                    body_of(REC_DATA_OFFER, &[1u8; OFFER_SLOT_LEN], b"early"),
                ),
                ("a COMMIT with data", commit_body(None, None, b"early")),
            ] {
                forger.set_position(forger.epoch(), 0);
                let r = seal_raw(&mut forger, &body);
                let err = b_recv.open(&r).unwrap_err();
                assert!(
                    err.to_string().contains("epoch 0"),
                    "{policy:?}, {what}: got: {err}"
                );
                assert_eq!((b_recv.epoch(), b_recv.nonce_counter()), (0, 0));
                let link = b_recv.lock_link();
                assert!(
                    link.peer_offers.is_empty(),
                    "{policy:?}, {what}: no offer taken"
                );
                assert_eq!(
                    link.my_offers.len(),
                    2,
                    "{policy:?}, {what}: B's offers kept"
                );
                assert!(
                    !link.slot_due && !link.offer_owed,
                    "{policy:?}, {what}: nothing made due"
                );
                assert_eq!(link.peer_opening_kem, None, "{policy:?}, {what}");
            }
        }
    }

    /// Required at the receiver, after epoch 0: a COMMIT without a physical
    /// key, with or without ML-KEM material, is a downgrade.
    #[test]
    fn required_refuses_a_commit_without_a_physical_key() {
        for body in [
            commit_body(Some(&[0u8; ML_KEM_768_CT_LEN]), None, b""),
            commit_body(None, None, b"x"),
        ] {
            let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(2);
            let (_, end_b) = simulated_link(4);
            attach(&b_recv, end_b, PhysicalKeyPolicy::Required);
            // As if epoch 0 had been closed properly.
            b_recv.set_position(1, b_recv.nonce_counter());
            a_send.set_position(1, a_send.nonce_counter());
            let r = seal_raw(&mut a_send, &body);
            let err = b_recv.open(&r).unwrap_err();
            assert!(
                err.to_string().contains("downgrade"),
                "type {}: got: {err}",
                body[0]
            );
            assert_eq!((b_recv.epoch(), b_recv.nonce_counter()), (1, 0));
        }
    }

    /// Preferred with no key ready: the opening COMMIT goes out anyway, with
    /// no physical key, and later steps go without one too.
    #[test]
    fn preferred_ratchets_without_a_physical_key_when_none_is_ready() {
        let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(2);
        let (end_a, end_b) = simulated_link(0);
        attach(&a_send, end_a, PhysicalKeyPolicy::Preferred);
        attach(&b_recv, end_b, PhysicalKeyPolicy::Preferred);
        let r = a_send.seal_opening_commit().unwrap();
        assert_eq!(
            r.len(),
            OPENING_COMMIT_LEN,
            "as large as any opening COMMIT"
        );
        assert_eq!(b_recv.open(&r).unwrap(), b"");
        for i in 0..2u8 {
            let r = a_send.seal(&[i]).unwrap();
            assert_eq!(b_recv.open(&r).unwrap(), [i]);
        }
        assert_eq!((a_send.epoch(), b_recv.epoch()), (2, 2));
        assert_eq!(a_send.physical_ratchets(), 0);
        assert_eq!(a_send.key, b_recv.key);
    }

    #[test]
    fn a_commit_naming_a_key_the_receiver_does_not_hold_is_refused() {
        // Two unrelated links: the id A names is unknown at B.
        let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(2);
        let (end_a, _) = simulated_link(4);
        let (_, other_b) = simulated_link(4);
        attach(&a_send, end_a, PhysicalKeyPolicy::Preferred);
        attach(&b_recv, other_b, PhysicalKeyPolicy::Preferred);
        let r = a_send.seal_opening_commit().unwrap();
        let err = b_recv.open(&r).unwrap_err();
        assert!(err.to_string().contains("does not hold"), "got: {err}");
        assert_eq!((b_recv.epoch(), b_recv.nonce_counter()), (0, 0));

        // A receiver with physical keys Off refuses one too.
        let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(2);
        let (end_a, _) = simulated_link(4);
        attach(&a_send, end_a, PhysicalKeyPolicy::Preferred);
        let r = a_send.seal_opening_commit().unwrap();
        let err = b_recv.open(&r).unwrap_err();
        assert!(
            err.to_string().contains("does not use physical"),
            "got: {err}"
        );
        assert_eq!(b_recv.epoch(), 0);
    }

    #[test]
    fn a_key_id_is_good_for_one_commit_only() {
        // The receiver refuses a second COMMIT naming the same id rather than
        // reuse the key. That refusal comes from the source, after the slot
        // was settled (`open`), but the epoch, the counter and the source's
        // keys stay as they were. Coming after the slot was settled, it
        // stops the direction (`RekeyLink`, "Stopping"): a further open
        // fails at once.
        let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(2);
        let (end_a, end_b) = simulated_link(4);
        attach(&b_recv, end_b.clone(), PhysicalKeyPolicy::Required);
        let first = end_a.next_key().unwrap();
        for _ in 0..2 {
            let body = commit_body(None, Some(&first.id), b"");
            let r = seal_raw(&mut a_send, &body);
            if b_recv.epoch() == 0 {
                b_recv.open(&r).expect("first use opens");
                // Keep A's cipher in step with B's for the second record.
                a_send.ratchet(None, &first.key[..], None).unwrap();
            } else {
                let held = end_b.theirs.lock().unwrap().len();
                let err = b_recv.open(&r).unwrap_err();
                assert!(err.to_string().contains("does not hold"), "got: {err}");
                assert_eq!((b_recv.epoch(), b_recv.nonce_counter()), (1, 0));
                assert_eq!(end_b.theirs.lock().unwrap().len(), held, "no key spent");
                assert_eq!(end_b.taken.lock().unwrap().len(), 1, "taken once");
                let err = b_recv.open(&r).unwrap_err();
                assert!(err.to_string().contains("stopped"), "got: {err}");
                assert_eq!((b_recv.epoch(), b_recv.nonce_counter()), (1, 0));
                assert_eq!(end_b.taken.lock().unwrap().len(), 1, "taken once");
            }
        }
    }

    /// A record whose body breaks the layout is refused after it
    /// authenticates and before anything in it is used: a declared length
    /// that overruns or does not match the padded area, non-zero padding, an
    /// unused field that is not all zeros, a body cut short, an unknown type.
    /// The session stays where it was, and no key or offer is spent.
    #[test]
    fn malformed_records_are_refused() {
        let pad = |len: usize| vec![0u8; padded_data_len(len) - len];
        let mut nonzero_pad = pad(4);
        *nonzero_pad.last_mut().unwrap() = 1;
        let mut stray_ct = vec![0u8; ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN];
        stray_ct[100] = 1;
        let mut stray_id = vec![0u8; ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN];
        stray_id[ML_KEM_768_CT_LEN + 3] = 1;
        let mut stray_slot = vec![0u8; OFFER_SLOT_LEN];
        stray_slot[OFFER_SLOT_LEN - 1] = 1;
        let commit_physical = REC_COMMIT | COMMIT_PHYSICAL;
        let full_id = [
            &[0u8; ML_KEM_768_CT_LEN][..],
            &[9u8; PHYSICAL_KEY_ID_LEN][..],
        ]
        .concat();
        let cases: Vec<(&str, Vec<u8>, &str)> = vec![
            (
                "a declared length past the data area",
                raw_body(REC_DATA, &[], 300, &[1u8; 256], &[]),
                "declares 300 bytes of data in a 256 byte data area",
            ),
            (
                "a declared length over the limit",
                raw_body(REC_DATA, &[], MAX_DATA_BYTES as u32 + 1, &[], &[0u8; 256]),
                "over the 65536 byte limit",
            ),
            (
                "a data area larger than the padding gives",
                raw_body(REC_DATA, &[], 4, b"abcd", &pad(4)[..].repeat(2)),
                "the padding scheme gives 256",
            ),
            (
                "non-zero padding",
                raw_body(REC_DATA, &[], 4, b"abcd", &nonzero_pad),
                "padding is not all zeros",
            ),
            (
                "an unused ciphertext field that is not all zeros",
                body_of(REC_COMMIT, &stray_ct, b""),
                "unused ML-KEM ciphertext field",
            ),
            (
                "an unused key id field that is not all zeros",
                body_of(REC_COMMIT, &stray_id, b""),
                "unused physical key id field",
            ),
            (
                "an empty offer slot that is not all zeros",
                body_of(REC_DATA_EMPTY_SLOT, &stray_slot, b""),
                "empty offer slot is not all zeros",
            ),
            (
                "a COMMIT cut short in its fields",
                vec![commit_physical; 1 + ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN - 1],
                "truncated",
            ),
            (
                "a COMMIT cut short in its data length field",
                [&[commit_physical][..], &full_id[..], &[0u8; 3][..]].concat(),
                "truncated",
            ),
            (
                "an offer slot cut short",
                vec![REC_DATA_OFFER; 1 + OFFER_SLOT_LEN],
                "truncated",
            ),
            (
                "a record with two offers cut short in its second slot",
                vec![REC_DATA_TWO_OFFERS; 1 + 2 * OFFER_SLOT_LEN - 1],
                "truncated",
            ),
            (
                "a record with two offers cut short in its data length field",
                vec![REC_DATA_TWO_OFFERS; 1 + 2 * OFFER_SLOT_LEN + 3],
                "truncated",
            ),
            ("an unknown type", body_of(0x34, &[], b"x"), "unknown type"),
            (
                "a COMMIT with an unknown flag",
                body_of(REC_COMMIT | 0x10, &[0u8; 1104], b""),
                "unknown type",
            ),
            // The flag of a switch of suite, on a COMMIT that carries no
            // message of one: refused by the layout, on any tunnel.
            (
                "a COMMIT that takes the secret of a switch with no message of one",
                body_of(REC_COMMIT | COMMIT_SWITCH_KEY, &[0u8; 1104], b"x"),
                "carries no message of one",
            ),
        ];
        for (what, body, refusal) in cases {
            let ((mut a_send, _a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
            let (end_a, end_b) = simulated_link(4);
            attach(&a_send, end_a, PhysicalKeyPolicy::Preferred);
            attach(&b_recv, end_b.clone(), PhysicalKeyPolicy::Preferred);
            opening(&mut a_send, &mut b_recv);
            // B holds an offer of its own, so a decapsulation would show. B
            // opened A's opening COMMIT, without the KEM flag, before its
            // first data record, so its spare is void at once.
            b_send.seal_opening_commit().unwrap();
            b_send.seal(b"b").unwrap();
            let held = end_b.theirs.lock().unwrap().len();
            let r = seal_raw(&mut a_send, &body);
            let err = b_recv.open(&r).unwrap_err().to_string();
            assert!(err.contains(refusal), "{what}: got: {err}");
            assert_eq!((b_recv.epoch(), b_recv.nonce_counter()), (1, 0), "{what}");
            assert_eq!(
                end_b.theirs.lock().unwrap().len(),
                held,
                "{what}: no key spent"
            );
            assert_eq!(b_recv.lock_link().my_offers.len(), 1, "{what}: offer kept");
            assert!(
                b_recv.lock_link().peer_offers.is_empty(),
                "{what}: no offer taken"
            );
            assert!(
                !b_recv.stopped && !b_recv.opened_first_data,
                "{what}: an early refusal stops nothing"
            );
        }
    }

    /// One the receiver must not trust: a field whose flag is clear never
    /// reaches decapsulation or the physical key source, even when it is
    /// all zeros and so passes the layout check.
    #[test]
    fn a_dummy_ciphertext_is_never_decapsulated_nor_a_dummy_id_taken() {
        /// A source whose `take_key` must never run.
        struct NeverTake;
        impl PhysicalKeySource for NeverTake {
            fn next_key(&self) -> Option<PhysicalKey> {
                None
            }
            fn take_key(&self, _id: &[u8; PHYSICAL_KEY_ID_LEN]) -> Option<Zeroizing<[u8; 32]>> {
                panic!("a dummy id reached take_key");
            }
        }
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
        b_recv.lock_link().physical = Some(Arc::new(NeverTake));
        b_recv.lock_link().physical_policy = PhysicalKeyPolicy::Preferred;
        opening(&mut a_send, &mut b_recv);
        opening(&mut b_send, &mut a_recv);
        // B's first data record carries its first offer (and a spare, void
        // at once): B holds the key behind the first, which a decapsulation
        // would use up.
        b_send.seal(b"b").unwrap();
        assert_eq!(b_recv.lock_link().my_offers.len(), 1);

        // A COMMIT with neither flag: both fields zero, as `seal` writes them.
        let r = seal_raw(&mut a_send, &commit_body(None, None, b"data"));
        assert_eq!(b_recv.open(&r).expect("a hash-only COMMIT opens"), b"data");
        a_send.ratchet(None, &[], None).unwrap();
        assert_eq!(b_recv.epoch(), 2);
        assert_eq!(b_recv.last_ratchet_inputs(), (false, false));
        assert_eq!(
            b_recv.lock_link().my_offers.len(),
            1,
            "the zero ciphertext field was not decapsulated"
        );
        assert!(
            !b_recv.lock_link().offer_owed,
            "a COMMIT that did not use our offer leaves it outstanding"
        );
        // And with a stray byte in the unused ciphertext field: refused before
        // decapsulation could be reached.
        let mut control = vec![0u8; ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN];
        control[0] = 0xff;
        let r = seal_raw(&mut a_send, &body_of(REC_COMMIT, &control, b""));
        assert!(b_recv.open(&r).is_err());
        assert_eq!(b_recv.lock_link().my_offers.len(), 1);
    }

    /// G1-5. If a handshake between two versions ever completed (since
    /// `relay-7` the signed version makes the server refuse it first), the
    /// type byte would still keep the layouts apart: a `relay-6` record of
    /// every type, with its `relay-6` layout, and a `relay-5` record of every
    /// type, under the right key at the right nonce, must be refused here
    /// before any of it is used, in epoch 0 and after it. A `relay-5` record
    /// is refused as too short when it is (the 45-byte opening COMMIT
    /// `relay-5` sealed, or a small data record), and otherwise as an unknown
    /// type; every `relay-6` record is long enough to reach the type check,
    /// and is refused there. Nothing advances, and no offer is stored. (The
    /// reverse holds because `relay-6` and `relay-5` refuse every type but
    /// their own, and every `relay-7` record is long enough to reach that
    /// check.)
    #[test]
    fn relay6_records_are_refused_under_the_right_key_and_nonce() {
        // relay-5's opening COMMIT: type 0x05 and a key id, 45 bytes on the wire.
        let (mut send, mut recv) = unopened_pair();
        let r = seal_raw(
            &mut send,
            &[&[0x05][..], &[5u8; PHYSICAL_KEY_ID_LEN][..]].concat(),
        );
        assert_eq!(r.len(), 45);
        let err = recv.open(&r).unwrap_err();
        assert!(err.to_string().contains("too short"), "got: {err}");
        assert_eq!((recv.epoch(), recv.nonce_counter()), (0, 0));

        // relay-6, every type in its own layout: DATA with no control area,
        // with an empty slot, with an offer; COMMIT with its two fields, under
        // each of the four flag values.
        let ct = [3u8; ML_KEM_768_CT_LEN];
        let id = [5u8; PHYSICAL_KEY_ID_LEN];
        let commit_fields = |ct: &[u8], id: &[u8]| [ct, id].concat();
        let relay6_bodies: [Vec<u8>; 7] = [
            body_of(0x10, &[], b"data"),
            body_of(0x11, &[0u8; OFFER_SLOT_LEN], b"data"),
            body_of(0x12, &[3u8; OFFER_SLOT_LEN], b"data"),
            body_of(
                0x20,
                &commit_fields(&[0u8; ML_KEM_768_CT_LEN], &[0u8; PHYSICAL_KEY_ID_LEN]),
                b"",
            ),
            body_of(0x21, &commit_fields(&ct, &[0u8; PHYSICAL_KEY_ID_LEN]), b""),
            body_of(0x22, &commit_fields(&[0u8; ML_KEM_768_CT_LEN], &id), b""),
            body_of(0x23, &commit_fields(&ct, &id), b""),
        ];
        // relay-5, every type, made long enough to pass the length check, as
        // relay-5 records of that size would be.
        let relay5_bodies: [Vec<u8>; 6] = [
            [&[0x00][..], b"data"].concat(),
            [&[0x01][..], &[3u8; ML_KEM_768_EK_LEN][..], b"data"].concat(),
            [&[0x02][..], &ct[..], b"data"].concat(),
            [&[0x03][..], b"data"].concat(),
            [&[0x04][..], &ct[..], &id[..], b"data"].concat(),
            [&[0x05][..], &id[..]].concat(),
        ]
        .map(|body| [&body[..], &[0u8; 300][..]].concat());
        for opened in [false, true] {
            for body in relay6_bodies.iter().chain(&relay5_bodies) {
                let (mut send, mut recv) = if opened {
                    paired_ciphers()
                } else {
                    unopened_pair()
                };
                let at = (recv.epoch(), recv.nonce_counter());
                let r = seal_raw(&mut send, body);
                assert!(r.len() >= MIN_RECORD_LEN, "type {:#04x}", body[0]);
                let err = recv.open(&r).unwrap_err();
                assert!(
                    err.to_string().contains("unknown type"),
                    "type {:#04x}, epoch {}: got: {err}",
                    body[0],
                    at.0
                );
                assert_eq!((recv.epoch(), recv.nonce_counter()), at);
                assert!(
                    recv.lock_link().peer_offers.is_empty(),
                    "type {:#04x}: no offer stored",
                    body[0]
                );
                assert!(
                    !recv.opened_first_data && !recv.stopped,
                    "type {:#04x}",
                    body[0]
                );
            }
        }
    }

    #[test]
    fn physical_keys_must_be_set_before_the_first_record() {
        let ((mut a_send, a_recv), _b) = full_duplex_pair(4);
        a_send.seal_opening_commit().unwrap();
        let session = RelaySession {
            send: a_send,
            recv: a_recv,
            peer_falcon_vk: Vec::new(),
        };
        let (end_a, _) = simulated_link(1);
        let err = session
            .use_physical_keys(end_a, PhysicalKeyPolicy::Required)
            .unwrap_err();
        assert!(
            err.to_string().contains("before the first record"),
            "got: {err}"
        );
    }

    /// `use_physical_keys`, the call every relay session makes, keeps the
    /// policy it is given. The other policy tests set the link's fields
    /// directly (`attach` above), so they would all still pass if it stored
    /// Preferred whatever it was asked. With no key ready, Required seals
    /// nothing and refuses the peer's opening COMMIT without a physical key;
    /// Preferred seals its opening COMMIT without one and accepts the peer's.
    #[test]
    fn use_physical_keys_keeps_the_policy_it_is_given() {
        for policy in [PhysicalKeyPolicy::Required, PhysicalKeyPolicy::Preferred] {
            let ((a_send, a_recv), (mut b_send, _b_recv)) = full_duplex_pair(4);
            let session = RelaySession {
                send: a_send,
                recv: a_recv,
                peer_falcon_vk: Vec::new(),
            };
            let (no_keys, _) = simulated_link(0);
            session
                .use_physical_keys(no_keys, policy)
                .expect("set before the first record");
            let RelaySession {
                mut send, mut recv, ..
            } = session;
            // The opening COMMIT a Preferred peer with no key ready seals.
            let from_peer = seal_raw(&mut b_send, &commit_body(None, None, b""));
            if policy == PhysicalKeyPolicy::Required {
                assert!(
                    send.seal_opening_commit().is_err(),
                    "Required, no key: no opening COMMIT"
                );
                assert!(send.seal(b"x").is_err(), "no data in epoch 0");
                let err = recv.open(&from_peer).unwrap_err();
                assert!(
                    err.to_string().contains("without a physical key"),
                    "got: {err}"
                );
            } else {
                let r = send.seal_opening_commit().expect("Preferred goes without");
                assert_eq!(r.len(), OPENING_COMMIT_LEN);
                assert_eq!(send.last_ratchet_inputs(), (false, false));
                send.seal(b"x").expect("data in epoch 1");
                assert_eq!(recv.open(&from_peer).expect("Preferred accepts it"), b"");
            }
        }
    }

    /// A COMMIT that did not use our offer must not make us replace it. Here
    /// B's first offer is still on its way to A when A's first epoch ends, so
    /// A's COMMIT carries no ML-KEM material. B opens it, which makes a slot
    /// due in B's next record; the slot must go out empty, and B must keep
    /// the key behind its first offer, because A then commits with ML-KEM to
    /// that offer. Had B sent a second offer and dropped the first key, it
    /// would decapsulate under the wrong key and the two ends would part (the
    /// race relay-3 and relay-4 had after a hash-only COMMIT).
    #[test]
    fn an_offer_in_flight_is_not_replaced_by_a_commit_that_did_not_use_it() {
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(3);
        let (end_a, end_b) = simulated_link(8);
        attach(&a_send, end_a, PhysicalKeyPolicy::Required);
        attach(&b_send, end_b, PhysicalKeyPolicy::Required);

        let a_open = a_send.seal_opening_commit().unwrap();
        let b_open = b_send.seal_opening_commit().unwrap();
        // The peer's opening COMMIT: no slot of its own.
        b_recv.open(&a_open).unwrap();
        // The first data record: two slots, B's first offer and its spare,
        // void at once since A's opening COMMIT did not use B's first offer.
        let b1 = b_send.seal(b"b1").unwrap();
        assert_eq!(b_send.offer_slots_sent(), (2, 0));
        assert_eq!(b1.len(), 289 + 2 * OFFER_SLOT_LEN);
        let b_first = b_send.lock_link().my_offers[0].ek_bytes.clone();
        assert_eq!(b_send.lock_link().my_offers.len(), 1);
        a_recv.open(&b_open).unwrap();

        // A's first epoch, sealed before B's offer reaches A.
        for i in 0..3u8 {
            let r = a_send.seal(&[i]).unwrap();
            assert_eq!(b_recv.open(&r).unwrap(), [i]);
        }
        assert_eq!(
            a_send.last_ratchet_inputs(),
            (false, true),
            "a physical key, no ML-KEM material"
        );
        let b2 = b_send.seal(b"b2").unwrap();
        assert_eq!(b_send.offer_slots_sent(), (2, 1), "the slot went out empty");
        assert_eq!(
            b2.len(),
            289 + OFFER_SLOT_LEN,
            "an empty slot is as large as an offer"
        );
        {
            let link = b_send.lock_link();
            assert_eq!(link.my_offers.len(), 1, "B kept its first offer");
            assert!(
                link.my_offers[0].ek_bytes == b_first,
                "B kept its first offer"
            );
        }

        assert_eq!(a_recv.open(&b1).unwrap(), b"b1"); // A now holds B's first offer
        assert_eq!(a_recv.open(&b2).unwrap(), b"b2");
        for i in 0..3u8 {
            let r = a_send.seal(&[i]).unwrap(); // the third is a KEM and physical COMMIT
            assert_eq!(b_recv.open(&r).unwrap(), [i]);
        }
        assert_eq!(
            a_send.last_ratchet_inputs(),
            (true, true),
            "A used B's offer"
        );
        assert_eq!(a_send.key, b_recv.key, "both ends agree after the crossing");
        let r = a_send.seal(b"after").unwrap();
        assert_eq!(b_recv.open(&r).unwrap(), b"after");
    }

    /// A source that holds one `take_key` at a gate, standing in for a pad's
    /// write and `fsync`, or any slow source. Once armed (`entered` set), the
    /// next `take_key` says it has been entered, then waits until the test
    /// drops the sending end of `release`. `next_key`, and every other
    /// `take_key`, pass straight through.
    struct GatedEnd {
        inner: Arc<SimEnd>,
        entered: Mutex<Option<std::sync::mpsc::Sender<()>>>,
        release: Mutex<std::sync::mpsc::Receiver<()>>,
    }

    impl PhysicalKeySource for GatedEnd {
        fn next_key(&self) -> Option<PhysicalKey> {
            self.inner.next_key()
        }

        fn take_key(&self, id: &[u8; PHYSICAL_KEY_ID_LEN]) -> Option<Zeroizing<[u8; 32]>> {
            let armed = self.entered.lock().unwrap().take();
            if let Some(entered) = armed {
                let _ = entered.send(());
                // Returns once the test drops the sender: the gate opens.
                let _ = self.release.lock().unwrap().recv();
            }
            self.inner.take_key(id)
        }
    }

    /// Opening a COMMIT settles the offer slot it makes due before the
    /// physical key is taken, and takes the key without holding the lock the
    /// sending side needs. So while B's receiving side waits on a slow key
    /// source, B's sending side seals at once, and that record already carries
    /// the slot, holding an offer exactly when the COMMIT used B's last one.
    /// Had the slot been settled after the key (or after the decapsulation),
    /// that record would have gone without it, and the slot would have moved
    /// one record later only for a COMMIT carrying a physical key. Had the key
    /// been taken under the lock, B's sending side would have stopped for as
    /// long, and the application's bytes would have gathered into fewer,
    /// larger records. Run with and without ML-KEM material in the COMMIT;
    /// with it, B must also decapsulate under the key behind the offer the
    /// COMMIT was made to, not the one it sealed meanwhile.
    #[test]
    fn a_commit_settles_its_slot_before_the_key_is_taken() {
        for kem in [true, false] {
            let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(3);
            let (end_a, end_b) = simulated_link(8);
            let (release, gate) = std::sync::mpsc::channel::<()>();
            let gated = Arc::new(GatedEnd {
                inner: end_b,
                entered: Mutex::new(None),
                release: Mutex::new(gate),
            });
            attach(&a_send, end_a, PhysicalKeyPolicy::Required);
            {
                let mut link = b_recv.lock_link();
                link.physical = Some(gated.clone());
                link.physical_policy = PhysicalKeyPolicy::Required;
            }
            opening(&mut a_send, &mut b_recv);
            opening(&mut b_send, &mut a_recv);
            // B's first data record: its first offer, and its spare, void at
            // once since B opened A's opening COMMIT, without the KEM flag,
            // first. So A's COMMIT below, when it carries ML-KEM material,
            // uses B's last valid offer, as in relay-6.
            let b1 = b_send.seal(b"b1").unwrap();
            assert_eq!(b_send.lock_link().my_offers.len(), 1, "kem {kem}");
            if kem {
                a_recv.open(&b1).unwrap(); // A holds B's offer before its boundary
            }
            let r1 = a_send.seal(b"1").unwrap();
            let r2 = a_send.seal(b"2").unwrap();
            let commit = a_send.seal(b"3").unwrap(); // A's first COMMIT after the opening one
            assert_eq!(a_send.last_ratchet_inputs(), (kem, true));
            b_recv.open(&r1).unwrap();
            b_recv.open(&r2).unwrap();
            assert_eq!(b_send.offer_slots_sent(), (2, 0));

            let (entered, inside) = std::sync::mpsc::channel();
            *gated.entered.lock().unwrap() = Some(entered);
            let (opened, record, sealed_at_once) = std::thread::scope(|s| {
                // Dropped on the way out, a panic included, which opens the
                // gate: a failing check cannot leave the opener waiting.
                let release = release;
                let opener = s.spawn(|| b_recv.open(&commit));
                inside
                    .recv_timeout(Duration::from_secs(10))
                    .expect("B's receiving side reaches take_key");
                // Not a boundary (B's epoch 1 has room), so this draws no key.
                let (done, sealed) = std::sync::mpsc::channel();
                let sealer = s.spawn(|| {
                    let done = done;
                    let r = b_send.seal(b"x");
                    let _ = done.send(());
                    r
                });
                let sealed_at_once = sealed.recv_timeout(Duration::from_secs(5)).is_ok();
                drop(release);
                (
                    opener.join().unwrap(),
                    sealer.join().unwrap(),
                    sealed_at_once,
                )
            });
            assert!(
                sealed_at_once,
                "kem {kem}: B's sending side waited for its receiving side's key source"
            );
            assert_eq!(opened.expect("A's COMMIT opens"), b"3");
            let record = record.expect("B seals");
            assert_eq!(
                record.len(),
                289 + OFFER_SLOT_LEN,
                "kem {kem}: the slot rides in this record"
            );
            assert_eq!(
                b_send.offer_slots_sent(),
                if kem { (3, 0) } else { (2, 1) },
                "kem {kem}: an offer exactly when the COMMIT used B's last one"
            );
            assert_eq!(a_send.key, b_recv.key, "kem {kem}: epoch 2 alike");

            // The session goes on: A's next COMMIT, with ML-KEM material to
            // B's outstanding offer, opens at B.
            if !kem {
                a_recv.open(&b1).unwrap();
            }
            assert_eq!(a_recv.open(&record).unwrap(), b"x");
            for i in 0..3u8 {
                let r = a_send.seal(&[i]).unwrap();
                assert_eq!(b_recv.open(&r).unwrap(), [i]);
            }
            assert_eq!(a_send.last_ratchet_inputs(), (true, true), "kem {kem}");
            assert_eq!(a_send.key, b_recv.key, "kem {kem}: epoch 3 alike");
        }
    }

    /// End to end over TCP: two real handshakes, `use_physical_keys` on both
    /// sessions, small epochs, `splice` at both ends. Each direction opens
    /// with a physical COMMIT and every later boundary carries one; the bytes
    /// survive, and what each end handed out the other end took.
    #[tokio::test]
    async fn spliced_sessions_ratchet_with_physical_keys_end_to_end() {
        let backend = spawn_echo().await.expect("echo");
        let (end_client, end_server) = simulated_link(64);

        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let server_pin = ServerPin::of(&server_identity);
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let server_addr = listener.local_addr().expect("addr");
        let server_end = end_server.clone();
        let server = tokio::spawn(async move {
            let (mut s, _) = listener.accept().await.expect("accept");
            let guard = Mutex::new(ReplayGuard::new(HELLO_REPLAY_WINDOW, 16));
            let mut session =
                server_handshake(&mut s, &server_identity, &ClientPolicy::AnyClient, &guard)
                    .await
                    .expect("server handshake");
            session
                .use_physical_keys(server_end, PhysicalKeyPolicy::Required)
                .expect("set");
            session.send.records_per_epoch = 3;
            let upstream = TcpStream::connect(backend).await.expect("backend");
            splice(upstream, s, session).await.expect("splice")
        });

        let client_identity = PqKeyExchange::new().expect("client");
        let mut upstream = TcpStream::connect(server_addr).await.expect("connect");
        let mut session = client_handshake(
            &mut upstream,
            &client_identity,
            PinPolicy::Require(server_pin),
        )
        .await
        .expect("client handshake");
        session
            .use_physical_keys(end_client.clone(), PhysicalKeyPolicy::Required)
            .expect("set");
        session.send.records_per_epoch = 3;

        let plain_listener = TcpListener::bind("127.0.0.1:0").await.expect("bind plain");
        let plain_addr = plain_listener.local_addr().expect("plain addr");
        let client = tokio::spawn(async move {
            let (plain, _) = plain_listener.accept().await.expect("accept plain");
            splice(plain, upstream, session).await.expect("splice")
        });

        let mut app = TcpStream::connect(plain_addr).await.expect("connect plain");
        for i in 0..20u8 {
            let msg = [i; 100];
            app.write_all(&msg).await.expect("write");
            let mut back = [0u8; 100];
            tokio::time::timeout(Duration::from_secs(5), app.read_exact(&mut back))
                .await
                .expect("echo in time")
                .expect("read");
            assert_eq!(back, msg, "round {i}");
        }
        drop(app);
        let _ = tokio::time::timeout(Duration::from_secs(5), client).await;
        let _ = tokio::time::timeout(Duration::from_secs(5), server).await;

        for (sender, receiver, who) in [
            (&end_client, &end_server, "client to server"),
            (&end_server, &end_client, "server to client"),
        ] {
            let handed = sorted(&sender.handed);
            // 20 records at 3 per epoch, plus the opening COMMIT: 7 keys.
            assert!(handed.len() >= 7, "{who}: only {} keys used", handed.len());
            assert_eq!(
                handed,
                sorted(&receiver.taken),
                "{who}: same keys at both ends"
            );
        }
    }

    /// The same with a real pad file (`crate::physical_pad`): two copies of
    /// one pad, side a at the client and side b at the server, each end
    /// keeping `READY` of its own keys drawn ahead (the binary's default),
    /// small epochs so every boundary draws a key. Afterwards each copy has
    /// erased exactly, in its own stream, the keys its end sent and the keys
    /// in its pool (erased before they entered it), and in the peer's stream
    /// the keys its end took, which are the keys the peer sent; and nothing
    /// else.
    #[tokio::test]
    async fn spliced_sessions_ratchet_with_a_pad_at_every_boundary() {
        use crate::physical_pad::{
            generate, PadSide, PhysicalPad, DEFAULT_READY_KEYS, PAD_HEADER_LEN, PAD_KEY_LEN,
        };
        const KEYS: usize = 32;
        const READY: usize = DEFAULT_READY_KEYS;

        let dir = std::env::temp_dir().join(format!("pqtg-relay-pad-{}", uuid::Uuid::new_v4()));
        std::fs::create_dir_all(&dir).expect("temp dir");
        let original = dir.join("link.pad");
        generate(&original, KEYS as u32).expect("pad");
        let generated = std::fs::read(&original).expect("read pad");
        let (client_copy, server_copy) = (dir.join("client.pad"), dir.join("server.pad"));
        std::fs::copy(&original, &client_copy).expect("copy");
        std::fs::copy(&original, &server_copy).expect("copy");
        let open = |copy: &std::path::Path, side| {
            Arc::new(
                PhysicalPad::open(copy, side)
                    .and_then(|pad| pad.with_ready_keys(READY))
                    .expect("open"),
            )
        };
        let client_pad = open(&client_copy, PadSide::A);
        let server_pad = open(&server_copy, PadSide::B);

        let backend = spawn_echo().await.expect("echo");
        let server_identity = Arc::new(PqKeyExchange::new().expect("server"));
        let server_pin = ServerPin::of(&server_identity);
        let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
        let server_addr = listener.local_addr().expect("addr");
        let source: Arc<dyn PhysicalKeySource> = server_pad.clone();
        let server = tokio::spawn(async move {
            let (mut s, _) = listener.accept().await.expect("accept");
            let guard = Mutex::new(ReplayGuard::new(HELLO_REPLAY_WINDOW, 16));
            let mut session =
                server_handshake(&mut s, &server_identity, &ClientPolicy::AnyClient, &guard)
                    .await
                    .expect("server handshake");
            session
                .use_physical_keys(source, PhysicalKeyPolicy::Required)
                .expect("set");
            session.send.records_per_epoch = 3;
            let upstream = TcpStream::connect(backend).await.expect("backend");
            splice(upstream, s, session).await.expect("splice")
        });

        let client_identity = PqKeyExchange::new().expect("client");
        let mut upstream = TcpStream::connect(server_addr).await.expect("connect");
        let mut session = client_handshake(
            &mut upstream,
            &client_identity,
            PinPolicy::Require(server_pin),
        )
        .await
        .expect("client handshake");
        session
            .use_physical_keys(client_pad.clone(), PhysicalKeyPolicy::Required)
            .expect("set");
        session.send.records_per_epoch = 3;

        let plain_listener = TcpListener::bind("127.0.0.1:0").await.expect("bind plain");
        let plain_addr = plain_listener.local_addr().expect("plain addr");
        let client = tokio::spawn(async move {
            let (plain, _) = plain_listener.accept().await.expect("accept plain");
            splice(plain, upstream, session).await.expect("splice")
        });

        let mut app = TcpStream::connect(plain_addr).await.expect("connect plain");
        for i in 0..20u8 {
            let msg = [i; 100];
            app.write_all(&msg).await.expect("write");
            let mut back = [0u8; 100];
            tokio::time::timeout(Duration::from_secs(5), app.read_exact(&mut back))
                .await
                .expect("echo in time")
                .expect("read");
            assert_eq!(back, msg, "round {i}");
        }
        drop(app);
        let _ = tokio::time::timeout(Duration::from_secs(5), client).await;
        let _ = tokio::time::timeout(Duration::from_secs(5), server).await;

        // Each refill thread tops its pool up after the last draw; wait for
        // both to have done so, so the copies stop changing.
        let deadline = Instant::now() + Duration::from_secs(10);
        while client_pad.pooled() < READY || server_pad.pooled() < READY {
            assert!(Instant::now() < deadline, "the pools fill again");
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        // 20 records at 3 per epoch, plus the opening COMMIT: at least 7 keys
        // each way. `remaining` counts the pool's keys as still this end's.
        let sent_by_client = KEYS - client_pad.remaining() as usize;
        let sent_by_server = KEYS - server_pad.remaining() as usize;
        assert!(sent_by_client >= 7, "client sent {sent_by_client} keys");
        assert!(sent_by_server >= 7, "server sent {sent_by_server} keys");
        let slot = |bytes: &[u8], stream: usize, i: usize| {
            let at = PAD_HEADER_LEN + (stream * KEYS + i) * PAD_KEY_LEN;
            bytes[at..at + PAD_KEY_LEN].to_vec()
        };
        for (copy, own_stream, pooled) in [
            (&client_copy, 0, client_pad.pooled()),
            (&server_copy, 1, server_pad.pooled()),
        ] {
            assert_eq!(pooled, READY);
            let now = std::fs::read(copy).expect("read copy");
            for (stream, used) in [(0, sent_by_client), (1, sent_by_server)] {
                let erased = if stream == own_stream {
                    used + pooled
                } else {
                    used
                };
                for i in 0..KEYS {
                    let want = if i < erased {
                        vec![0u8; PAD_KEY_LEN]
                    } else {
                        slot(&generated, stream, i)
                    };
                    assert_eq!(
                        slot(&now, stream, i),
                        want,
                        "{}: stream {stream}, key {i} ({erased} erased)",
                        copy.display()
                    );
                }
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    // ---- uniform, padded records (relay-6) ---------------------------------

    /// Padmé above a 256-byte floor: the values docs/CHANGES-IN-DETAIL-4.0.md states, and the
    /// bounds over every length one record can carry.
    #[test]
    fn padding_is_padme_above_a_256_byte_floor() {
        assert_eq!(PADDING_SCHEME, PaddingScheme::Padme);
        for (len, padded) in [
            (0, 256),
            (1, 256),
            (4, 256),
            (255, 256),
            (256, 256),
            (257, 272),
            (300, 304),
            (511, 512),
            (512, 512),
            (513, 544),
            (1_500, 1_536),
            (4_096, 4_096),
            (4_097, 4_352),
            (32_769, 34_816),
            (34_464, 34_816),
            (64_000, 65_536),
            (65_535, 65_536),
            (65_536, 65_536),
        ] {
            assert_eq!(padded_data_len(len), padded, "length {len}");
        }

        let mut sizes = std::collections::BTreeSet::new();
        // The largest overhead above the floor, as (padding, length).
        let mut worst = (0usize, 1usize);
        let mut previous = 0;
        for len in 0..=MAX_DATA_BYTES {
            let p = padded_data_len(len);
            assert!(p >= len.max(PAD_FLOOR_BYTES), "length {len}");
            assert!(p >= previous, "monotone at {len}");
            assert_eq!(
                padded_data_len(p),
                p,
                "a padded size pads to itself, at {len}"
            );
            assert!(
                NONCE_LEN + 1 + MAX_CONTROL_LEN + DATA_LEN_FIELD + p + TAG_LEN <= MAX_RECORD_BYTES,
                "length {len} fits a frame"
            );
            if len >= PAD_FLOOR_BYTES && (p - len) * worst.1 > worst.0 * len {
                worst = (p - len, len);
            }
            previous = p;
            sizes.insert(p);
        }
        // Under 6.25% above the floor (Padme's general bound is about 11.1%),
        // the most at 32,769 bytes, padded by 2,047.
        assert!(worst.0 * 16 < worst.1, "overhead {worst:?}");
        assert_eq!(worst, (2_047, 32_769));
        // An observer learns which of 129 sizes a record's data area has.
        assert_eq!(sizes.len(), 129);
        assert_eq!(padme(1), 1);
        assert_eq!(padme(2), 2);
        assert_eq!(
            padme(9),
            10,
            "the paper's worst case, 11.1%, below the floor"
        );
    }

    /// `seal` refuses more data than one record carries before anything
    /// else, so the refusal spends nothing: the slot and the offer that were
    /// due are still due, and at a boundary no physical key is drawn and the
    /// peer's offer is kept. The largest record fits the frame limit.
    #[test]
    fn seal_refuses_more_than_one_record_carries_and_spends_nothing() {
        // At a boundary, a physical key ready and the peer's offer in hand.
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(2);
        let (end_a, end_b) = simulated_link(4);
        attach(&a_send, end_a.clone(), PhysicalKeyPolicy::Required);
        attach(&b_send, end_b, PhysicalKeyPolicy::Required);
        opening(&mut a_send, &mut b_recv);
        opening(&mut b_send, &mut a_recv);
        let r = b_send.seal(b"offer").unwrap();
        a_recv.open(&r).unwrap();
        let r = a_send.seal(b"first").unwrap();
        b_recv.open(&r).unwrap();
        let left = end_a.mine.lock().unwrap().len();
        let err = a_send.seal(&vec![0u8; MAX_DATA_BYTES + 1]).unwrap_err();
        assert!(
            err.to_string().contains("over the 65536 byte limit"),
            "got: {err}"
        );
        assert_eq!((a_send.epoch(), a_send.nonce_counter()), (1, 1));
        assert_eq!(
            end_a.mine.lock().unwrap().len(),
            left,
            "no physical key drawn"
        );
        assert_eq!(
            a_send.lock_link().peer_offers.len(),
            1,
            "the peer's offer kept"
        );
        assert!(!a_send.stopped, "a refusal before anything is taken");
        let r = a_send.seal(b"the boundary").unwrap();
        assert_eq!(a_send.last_ratchet_inputs(), (true, true), "both used now");
        assert_eq!(b_recv.open(&r).unwrap(), b"the boundary");
        assert_eq!(a_send.key, b_recv.key);

        // The first data record, with the session's first two offers due.
        let (mut send, mut recv) = paired_ciphers();
        let err = send.seal(&vec![0u8; MAX_DATA_BYTES + 1]).unwrap_err();
        assert!(
            err.to_string().contains("over the 65536 byte limit"),
            "got: {err}"
        );
        assert_eq!((send.epoch(), send.nonce_counter()), (1, 0));
        {
            let link = send.lock_link();
            assert!(link.first_record, "still due");
            assert!(link.my_offers.is_empty(), "no key made");
        }
        assert_eq!(send.offer_slots_sent(), (0, 0));
        assert_eq!(
            send.ml_kem_operations(),
            (0, 1, 0),
            "the opening COMMIT only"
        );
        // The largest record: the first data record, with its two offer
        // slots and a full data area, 67,937 bytes.
        let r = send.seal(&vec![1u8; MAX_DATA_BYTES]).unwrap();
        assert_eq!(
            r.len(),
            NONCE_LEN + 1 + 2 * OFFER_SLOT_LEN + DATA_LEN_FIELD + MAX_DATA_BYTES + TAG_LEN
        );
        assert_eq!(r.len(), 67_937);
        // `MAX_CONTROL_LEN` is the control area of the same record in a
        // tunnel that takes switches of suite, whose slots are wider
        // (`a_tunnel_that_takes_switches_has_wide_fields_under_either_suite`):
        // 768 bytes more.
        assert_eq!(
            r.len() + 2 * (Layout::WIDE.slot_len - OFFER_SLOT_LEN),
            NONCE_LEN + 1 + MAX_CONTROL_LEN + DATA_LEN_FIELD + MAX_DATA_BYTES + TAG_LEN
        );
        assert!(r.len() <= MAX_RECORD_BYTES);
        assert_eq!(recv.open(&r).unwrap(), vec![1u8; MAX_DATA_BYTES]);
        assert_eq!(send.offer_slots_sent(), (2, 0));
    }

    /// The record sizes docs/CHANGES-IN-DETAIL-4.0.md states, sealed for real (lengths of
    /// the record after the four-byte frame length): the opening COMMIT, data
    /// records of 4, 300, 1,500 and 65,536 bytes, the first data record with
    /// its two offer slots, and a COMMIT carrying 4 bytes.
    #[test]
    fn records_have_the_sizes_the_changelog_states() {
        let (mut send, mut recv) = unopened_pair();
        send.records_per_epoch = 6;
        let r = send.seal_opening_commit().unwrap();
        assert_eq!(r.len(), 1_393);
        recv.open(&r).unwrap();
        let first = send.seal(&[0u8; 4]).unwrap();
        assert_eq!(
            first.len(),
            289 + 2 * 1_184,
            "the first data record's two offer slots"
        );
        assert_eq!(first.len(), 2_657);
        recv.open(&first).unwrap();
        for (len, wire) in [(4, 289), (300, 337), (1_500, 1_569), (65_536, 65_569)] {
            let r = send.seal(&vec![0u8; len]).unwrap();
            assert_eq!(r.len(), wire, "{len} bytes");
            recv.open(&r).unwrap();
        }
        let r = send.seal(&[0u8; 4]).unwrap(); // the sixth record of epoch 1
        assert_eq!(send.epoch(), 2);
        assert_eq!(
            r.len(),
            1_393,
            "a COMMIT with 4 bytes, as large as the opening one"
        );
        recv.open(&r).unwrap();
    }

    /// Which end of a scripted session.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum End {
        A,
        B,
    }

    /// One step of scripted traffic: an end seals its opening COMMIT, an end
    /// seals a message of so many bytes, or everything an end has sealed so
    /// far reaches the other end, which opens it in order.
    #[derive(Clone, Copy, Debug)]
    enum Step {
        Open(End),
        Send(End, usize),
        Deliver(End),
    }

    /// What the test knows about a record and an observer does not.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Inside {
        Commit {
            kem: bool,
            physical: bool,
        },
        /// `slots`: the offer slots the record carries (two in the first data
        /// record of a direction, then one when a slot was due, else none);
        /// `filled`: how many of them hold an offer; `after_kem_opening`:
        /// whether the sealing end had opened the peer's opening COMMIT, with
        /// the KEM flag, before this seal.
        Data {
            slots: u8,
            filled: u8,
            after_kem_opening: bool,
        },
    }

    impl Inside {
        /// A data record's one slot after the first record: `Some(true)`
        /// holding an offer, `Some(false)` empty, `None` no slot.
        fn one_slot(&self) -> Option<bool> {
            match *self {
                Inside::Data { slots: 0, .. } => None,
                Inside::Data {
                    slots: 1, filled, ..
                } => Some(filled == 1),
                other => panic!("not a data record with at most one slot: {other:?}"),
            }
        }
    }

    /// One record as an observer on the link records it: its nonce and its
    /// length.
    type Seen = ([u8; NONCE_LEN], usize);

    /// Each direction's records in the order sealed, A to B first, and how
    /// often the run met the two corners of the slot rule.
    struct Transcript {
        seen: [Vec<Seen>; 2],
        inside: [Vec<Inside>; 2],
        /// COMMITs after the opening one sealed while a slot was due, which
        /// then waits for the next record.
        slot_waited: usize,
        /// COMMITs opened while a slot was already due, which then share it.
        slots_shared: usize,
    }

    /// How a main script begins. The orderings differ only in events an
    /// observer cannot see: when A's first data record, which carries A's
    /// first offer and its spare, reaches B, against when B seals its first
    /// two COMMITs.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Opening {
        /// After both: B's opening COMMIT cannot use A's offer, nor can B's
        /// first COMMIT after it, so the slot A owes for that COMMIT goes out
        /// empty. A's spare is void.
        CommitFirst,
        /// Before both: B's opening COMMIT uses A's first offer, so A's
        /// spare stays valid, and B's next COMMIT uses it (which `relay-6`
        /// sealed without ML-KEM material: gap 2). A then owes a new offer,
        /// which goes in the slot that B's next COMMIT makes due. Reached by
        /// a library caller that seals and opens by hand, or with a COMMIT
        /// window of 0; with the default window the binary practically always
        /// takes `CommitFirst` (inferred from the code; the saved board logs
        /// show no opening step with ML-KEM material).
        OfferFirst,
        /// Between the two: B's opening COMMIT goes without A's offer and
        /// B's next COMMIT uses it, so the slot A owes for that COMMIT holds
        /// A's next offer. A's spare is void, as in `CommitFirst`. Every
        /// send, and every point where a COMMIT that makes a slot due is
        /// opened, is where `CommitFirst` has it.
        OfferBeforeFirstBoundary,
    }

    /// The traffic of the main scripts, after `opening`. The application data
    /// is the same in every one, and from B's first epoch on so is the order
    /// in which each end seals its records and opens the peer's.
    fn script(opening: Opening) -> Vec<Step> {
        use End::{A, B};
        use Step::{Deliver, Open, Send};
        // B's first epoch is three records, the third a COMMIT.
        let mut s = match opening {
            Opening::CommitFirst => vec![
                Open(A),
                Open(B),
                Deliver(B),
                Send(A, 0),
                Send(B, 4),
                Send(B, 300),
                Send(B, 1_500),
                Deliver(B),
                Deliver(A),
            ],
            Opening::OfferFirst => vec![
                Open(A),
                Send(A, 0),
                Deliver(A),
                Open(B),
                Deliver(B),
                Send(B, 4),
                Send(B, 300),
                Send(B, 1_500),
                Deliver(B),
                Deliver(A),
            ],
            Opening::OfferBeforeFirstBoundary => vec![
                Open(A),
                Open(B),
                Deliver(B),
                Send(A, 0),
                Send(B, 4),
                Send(B, 300),
                Deliver(A),
                Send(B, 1_500),
                Deliver(B),
                Deliver(A),
            ],
        };
        for (a, b) in [
            (1, 65_536),
            (256, 257),
            (257, 256),
            (65_535, 255),
            (4_096, 1),
            (64_000, 0),
            (2, 513),
            (512, 3),
        ] {
            s.extend([Send(A, a), Deliver(A), Send(B, b), Deliver(B)]);
        }
        // A 100,000-byte message each way, cut as `splice` cuts one that is
        // all there when it reads: a record of 64 KiB, then the rest. Read in
        // smaller pieces it would be cut otherwise; a script fixes the cuts.
        for e in [A, B] {
            s.extend([
                Send(e, MAX_DATA_BYTES),
                Send(e, 100_000 - MAX_DATA_BYTES),
                Deliver(e),
            ]);
        }
        s
    }

    /// A slot falls due just before a boundary: A opens B's first COMMIT
    /// after the opening one right before A seals its own COMMIT, so the
    /// slot waits for A's next record.
    fn script_slot_due_at_a_commit() -> Vec<Step> {
        use End::{A, B};
        use Step::{Deliver, Open, Send};
        vec![
            Open(A),
            Open(B),
            Deliver(A),
            Deliver(B),
            Send(A, 1),
            Send(A, 2),
            Send(B, 1),
            Deliver(A),
            Deliver(B),
            Send(B, 2),
            Send(B, 3), // B's COMMIT, with ML-KEM material to A's offer
            Deliver(B), // A opens it: a slot falls due at A
            Send(A, 3), // A's COMMIT, sealed with the slot due
            Send(A, 4), // the slot, holding an offer
            Deliver(A),
            Send(B, 5),
            Deliver(B),
        ]
    }

    /// Two of B's COMMITs reach A before A seals its next record: they share
    /// one slot, in that record, and the record after it has none.
    fn script_two_commits_share_a_slot() -> Vec<Step> {
        use End::{A, B};
        use Step::{Deliver, Open, Send};
        vec![
            Open(A),
            Open(B),
            Deliver(A),
            Deliver(B),
            Send(A, 1),
            Deliver(A),
            Send(B, 1),
            Send(B, 2),
            Send(B, 3), // B's first COMMIT after the opening one
            Send(B, 4),
            Send(B, 5),
            Send(B, 6), // and its second
            Deliver(B), // A opens both
            Send(A, 2), // the one slot they share
            Send(A, 3), // A's COMMIT
            Send(A, 4), // no second slot
            Deliver(A),
            Send(B, 7),
            Deliver(B),
        ]
    }

    /// The code's offer accounting at end `end` (`send` is its sending
    /// cipher) is the model's (`offer_model`): how many keys it holds, how
    /// many of the peer's offers, whether it owes one, whether a slot is due,
    /// whether its first data record is still to come, and what it knows of
    /// the two opening COMMITs.
    fn assert_link_is_the_model(send: &DirectionalCipher, m: &offer_model::EndModel, what: &str) {
        let link = send.lock_link();
        assert_eq!(
            (
                link.my_offers.len(),
                link.peer_offers.len(),
                link.offer_owed,
                link.slot_due,
                link.first_record,
                link.opening_sealed,
                link.peer_opening_kem,
            ),
            (
                m.mine.len(),
                m.peer.len(),
                m.owed,
                m.due,
                m.first,
                m.opening_sealed,
                m.peer_opening_kem,
            ),
            "{what}: (keys held, offers held, owed, slot due, first record to come, opening \
             sealed, peer's opening COMMIT with the KEM flag), code against model"
        );
    }

    /// Run `steps` with epochs of three records, both ends under `policy`,
    /// each end's stream holding `keys` physical keys (no source at all under
    /// Off). Every record is opened and its data checked.
    ///
    /// Every record an end seals is also checked against the slot rule of
    /// [`RekeyLink`], as this test's own model states it (`offer_model`,
    /// written from the rule text): the first data record of each direction
    /// carries two slots, both filled; after it, an end owes a slot in its
    /// next data record once it has opened any COMMIT of the peer's but the
    /// opening one (sealed in epoch 0); one slot serves every COMMIT opened
    /// before it; a COMMIT carries none, so a slot due at a COMMIT waits for
    /// the next record; the slot holds an offer when one is owed, which is
    /// once the peer has used the last valid one; the spare stays valid only
    /// if the peer's opening COMMIT used the first offer; and a COMMIT
    /// carries ML-KEM material exactly when its sender holds a valid offer of
    /// the peer's. After every step, both ends' offer accounting is the
    /// model's. That catches a slot that a COMMIT drops, or that follows only
    /// some COMMITs, even when it does so alike under every policy.
    fn transcript(policy: PhysicalKeyPolicy, keys: usize, steps: &[Step]) -> Transcript {
        use offer_model::{Rec, Rules, Slots as M};
        let ((a_send, a_recv), (b_send, b_recv)) = full_duplex_pair(3);
        if policy != PhysicalKeyPolicy::Off {
            let (end_a, end_b) = simulated_link(keys);
            attach(&a_send, end_a, policy);
            attach(&b_send, end_b, policy);
        }
        let mut ends = [(a_send, a_recv), (b_send, b_recv)];
        // Sealed, not yet opened: the record, its data, what is inside it,
        // and the epoch it was sealed in.
        type Flight = (Vec<u8>, Vec<u8>, Inside, u32);
        let mut in_flight: [std::collections::VecDeque<Flight>; 2] = Default::default();
        let mut model = offer_model::World::new(Rules::A2);
        let mut corners = offer_model::Corners::default();
        let mut t = Transcript {
            seen: Default::default(),
            inside: Default::default(),
            slot_waited: 0,
            slots_shared: 0,
        };
        for (n, step) in steps.iter().copied().enumerate() {
            match step {
                Step::Open(e) | Step::Send(e, _) => {
                    let i = e as usize;
                    let due_before = model.ends[i].due;
                    let want = model
                        .seal(Rules::A2, i, [3, 3], &mut corners)
                        .unwrap_or_else(|f| panic!("step {n} {step:?}: the model: {f:?}"));
                    let send = &mut ends[i].0;
                    let after_kem_opening = send.lock_link().peer_opening_kem == Some(true);
                    let (epoch, (offers, empty)) = (send.epoch(), send.offer_slots_sent());
                    let data: Vec<u8> = match step {
                        Step::Send(_, len) => (0..len).map(|j| (j * 31 + n) as u8).collect(),
                        _ => Vec::new(),
                    };
                    let record = match step {
                        Step::Open(_) => send.seal_opening_commit(),
                        _ => send.seal(&data),
                    }
                    .unwrap_or_else(|err| panic!("step {n} {step:?}: {err}"));
                    let inside = if send.epoch() != epoch {
                        let (kem, physical) = send.last_ratchet_inputs();
                        Inside::Commit { kem, physical }
                    } else {
                        let now = send.offer_slots_sent();
                        Inside::Data {
                            slots: (now.0 - offers + now.1 - empty) as u8,
                            filled: (now.0 - offers) as u8,
                            after_kem_opening,
                        }
                    };
                    match (want, inside) {
                        (Rec::Commit { closes, used }, Inside::Commit { kem, .. }) => {
                            assert_eq!(
                                kem,
                                used.is_some(),
                                "step {n} {step:?}: ML-KEM material exactly when an offer is held"
                            );
                            if due_before && closes > 0 {
                                t.slot_waited += 1;
                            }
                        }
                        (
                            Rec::Data(slots),
                            Inside::Data {
                                slots: got_slots,
                                filled,
                                ..
                            },
                        ) => {
                            let want_slots = match slots {
                                M::None => (0, 0),
                                M::Empty => (1, 0),
                                M::One(_) => (1, 1),
                                M::Two(..) => (2, 2),
                            };
                            assert_eq!(
                                (got_slots, filled),
                                want_slots,
                                "step {n} {step:?}: the slot rule (slots, filled)"
                            );
                        }
                        (want, got) => {
                            panic!("step {n} {step:?}: the model sealed {want:?}, the code {got:?}")
                        }
                    }
                    let nonce = record[..NONCE_LEN].try_into().expect("a nonce");
                    t.seen[i].push((nonce, record.len()));
                    t.inside[i].push(inside);
                    in_flight[i].push_back((record, data, inside, epoch));
                }
                Step::Deliver(e) => {
                    let (i, peer) = (e as usize, 1 - e as usize);
                    while let Some((record, data, inside, sealed_in)) = in_flight[i].pop_front() {
                        if matches!(inside, Inside::Commit { .. })
                            && sealed_in > 0
                            && model.ends[peer].due
                        {
                            t.slots_shared += 1;
                        }
                        model
                            .deliver(Rules::A2, i, &mut corners)
                            .unwrap_or_else(|f| panic!("step {n} {step:?}: the model: {f:?}"));
                        let got = ends[peer]
                            .1
                            .open(&record)
                            .unwrap_or_else(|err| panic!("step {n} {step:?}: {err}"));
                        assert_eq!(got, data, "step {n} {step:?}");
                    }
                }
            }
            for (i, end) in ends.iter().enumerate() {
                assert_link_is_the_model(&end.0, &model.ends[i], &format!("step {n}, end {i}"));
            }
        }
        assert!(
            in_flight.iter().all(|q| q.is_empty()),
            "the script delivers everything"
        );
        t
    }

    /// The first record where two sequences differ, if any.
    fn first_difference(a: &[Seen], b: &[Seen]) -> Option<usize> {
        (0..a.len().max(b.len())).find(|&i| a.get(i) != b.get(i))
    }

    /// One run of a script under one policy setup.
    struct Run {
        name: String,
        policy: PhysicalKeyPolicy,
        keys: usize,
        t: Transcript,
    }

    /// `steps` under every physical key policy: Off; Preferred with keys,
    /// with none, and running out mid-session; Required.
    fn under_every_policy(label: &str, steps: &[Step]) -> Vec<Run> {
        use PhysicalKeyPolicy::{Off, Preferred, Required};
        [
            ("Off", Off, 0),
            ("Preferred with keys", Preferred, 64),
            ("Preferred with none", Preferred, 0),
            ("Preferred running out", Preferred, 2),
            ("Required", Required, 64),
        ]
        .into_iter()
        .map(|(setup, policy, keys)| Run {
            name: format!("{setup}, {label}"),
            policy,
            keys,
            t: transcript(policy, keys, steps),
        })
        .collect()
    }

    /// Every run shows the observer the same nonces and lengths, both ways.
    fn assert_alike<'a>(runs: impl IntoIterator<Item = &'a Run>) {
        let mut runs = runs.into_iter();
        let reference = runs.next().expect("a run");
        for run in runs {
            for (dir, way) in ["A to B", "B to A"].into_iter().enumerate() {
                let (a, b) = (&run.t.seen[dir], &reference.t.seen[dir]);
                if let Some(i) = first_difference(a, b) {
                    panic!(
                        "{way}, record {i}: \"{}\" shows {:?}, \"{}\" shows {:?}",
                        run.name,
                        a.get(i),
                        reference.name,
                        b.get(i)
                    );
                }
            }
        }
    }

    /// Whether each COMMIT of a run, both ways, carried a physical key.
    fn physical_commits(t: &Transcript) -> Vec<bool> {
        t.inside
            .iter()
            .flatten()
            .filter_map(|x| match x {
                Inside::Commit { physical, .. } => Some(*physical),
                _ => None,
            })
            .collect()
    }

    /// G2-2. The property `relay-6` exists for, kept by `relay-7`. The same
    /// records, by data length, in both directions, under every physical key
    /// policy (Off; Preferred with keys, with none, and running out
    /// mid-session; Required), with epochs of three records so that several
    /// steps happen mid-session: an observer who records each record's nonce
    /// and length sees exactly the same in every run. The main script runs
    /// in three orderings that differ only in when A's first data record,
    /// with A's first offer and its spare, reaches B (both outcomes of the
    /// opening race, and one where it arrives between B's first two
    /// COMMITs), all of which must look alike; two shorter scripts reach the
    /// corners the main one does not: a slot due when a COMMIT is sealed,
    /// and two COMMITs sharing one slot. Every run is also checked against
    /// the slot rule, and both ends' offer accounting against the model, at
    /// every step (`transcript`). The first data record of each direction is
    /// 1,184 bytes larger than in `relay-6`, in every run.
    ///
    /// Inside, the runs differ, and the test checks that they do, or the
    /// equality would prove nothing: which COMMITs carry a physical key,
    /// which carry ML-KEM material, and which slots hold an offer. Last, it
    /// checks that each of these would have broken the equality: the two
    /// `relay-5` leaks (a COMMIT without its unused fields, and a record
    /// without its empty slot), a race-dependent slot (one slot in the first
    /// data record, and a second one in the next data record only after the
    /// end opened an opening COMMIT with the KEM flag), and a
    /// policy-dependent slot (the second slot of the first data record only
    /// under a physical key policy).
    ///
    /// A script fixes where the application's bytes are cut into records and
    /// how the two directions interleave. How timing moves either is outside
    /// this test (`docs/THREAT-MODEL.md`, T14).
    #[test]
    fn an_observer_sees_the_same_records_under_every_policy_and_opening_race() {
        use PhysicalKeyPolicy::{Off, Preferred, Required};
        let main: Vec<(Opening, Run)> = [
            Opening::CommitFirst,
            Opening::OfferFirst,
            Opening::OfferBeforeFirstBoundary,
        ]
        .into_iter()
        .flat_map(|opening| {
            under_every_policy(&format!("{opening:?}"), &script(opening))
                .into_iter()
                .map(move |run| (opening, run))
        })
        .collect();

        // What the observer sees: the same in every run.
        assert_alike(main.iter().map(|(_, run)| run));
        let seen = &main[0].1.t.seen;
        assert_eq!((seen[0].len(), seen[1].len()), (12, 14));
        assert_eq!(seen[0][0], ([0u8; 12], OPENING_COMMIT_LEN));
        assert_eq!(seen[1][0], ([0u8; 12], OPENING_COMMIT_LEN));
        // Each direction's first data record, with its two offer slots: A's
        // carries 0 bytes and B's 4, both padded to the 256-byte floor.
        for (d, records) in seen.iter().enumerate() {
            assert_eq!(
                records[1],
                (
                    [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
                    33 + 2 * OFFER_SLOT_LEN + PAD_FLOOR_BYTES
                ),
                "direction {d}: the first data record"
            );
            assert_eq!(records[1].1, 2_657);
        }

        // Inside, they differ.
        for (opening, run) in &main {
            let (name, t) = (&run.name, &run.t);
            let b_kem: Vec<bool> = t.inside[1]
                .iter()
                .filter_map(|x| match x {
                    Inside::Commit { kem, .. } => Some(*kem),
                    _ => None,
                })
                .take(2)
                .collect();
            // Derived by hand under rule (a2). OfferFirst: `relay-6` had
            // [true, false]; the second `true` is gap 2 closed.
            let (want_kem, want_slot) = match opening {
                Opening::CommitFirst => ([false, false], Some(false)),
                Opening::OfferFirst => ([true, true], Some(true)),
                Opening::OfferBeforeFirstBoundary => ([false, true], Some(true)),
            };
            assert_eq!(
                b_kem, want_kem,
                "{name}: ML-KEM material in B's first two COMMITs"
            );
            for (d, inside) in t.inside.iter().enumerate() {
                assert!(
                    matches!(
                        inside[1],
                        Inside::Data {
                            slots: 2,
                            filled: 2,
                            ..
                        }
                    ),
                    "{name}, direction {d}: the first data record carries two offers"
                );
            }
            assert_eq!(
                t.inside[0][2].one_slot(),
                want_slot,
                "{name}: the slot A owes for B's first COMMIT after the opening one"
            );
            let physical = physical_commits(t);
            assert_eq!(physical.len(), 4 + 5, "{name}: COMMITs");
            let (some, all) = (physical.iter().any(|p| *p), physical.iter().all(|p| *p));
            match (run.policy, run.keys) {
                (Off, _) | (Preferred, 0) => assert!(!some, "{name}"),
                (Preferred, 2) => assert!(some && !all, "{name}"),
                _ => assert!(all, "{name}"),
            }
        }

        // The corners of the slot rule the main script does not reach. Each
        // script must look the same under every policy, and must reach its
        // corner in every run.
        for (label, steps, corner) in [
            (
                "a slot due at a COMMIT",
                script_slot_due_at_a_commit(),
                (|t: &Transcript| t.slot_waited) as fn(&Transcript) -> usize,
            ),
            (
                "two COMMITs sharing a slot",
                script_two_commits_share_a_slot(),
                |t: &Transcript| t.slots_shared,
            ),
        ] {
            let runs = under_every_policy(label, &steps);
            assert_alike(&runs);
            for run in &runs {
                assert!(corner(&run.t) > 0, "{}: the corner is reached", run.name);
                let physical = physical_commits(&run.t);
                match (run.policy, run.keys) {
                    (Off, _) | (Preferred, 0) => assert!(!physical.contains(&true), "{}", run.name),
                    (Required, _) | (Preferred, 64) => {
                        assert!(!physical.contains(&false), "{}", run.name)
                    }
                    _ => {}
                }
            }
        }

        // Positive controls: each of these would have shown. A mutation
        // sees a whole direction of one run, with its policy.
        type Mutation = fn(&Run, &[Seen], &[Inside]) -> Vec<Seen>;
        // relay-5's first leak: a COMMIT without its unused fields.
        let variable_size_commit: Mutation = |_, seen, inside| {
            seen.iter()
                .zip(inside)
                .map(|(&(nonce, len), x)| match *x {
                    Inside::Commit { kem, physical } => {
                        let unused = if kem { 0 } else { ML_KEM_768_CT_LEN }
                            + if physical { 0 } else { PHYSICAL_KEY_ID_LEN };
                        (nonce, len - unused)
                    }
                    _ => (nonce, len),
                })
                .collect()
        };
        // relay-5's second leak: a record without its empty slot.
        let no_empty_slot: Mutation = |_, seen, inside| {
            seen.iter()
                .zip(inside)
                .map(|(&(nonce, len), x)| match *x {
                    Inside::Data { slots, filled, .. } => {
                        (nonce, len - OFFER_SLOT_LEN * usize::from(slots - filled))
                    }
                    _ => (nonce, len),
                })
                .collect()
        };
        // One slot in the first data record, and a second one in the next
        // data record only after the end opened an opening COMMIT with the
        // KEM flag.
        let race_dependent_slot: Mutation = |_, seen, inside| {
            let (mut after_first, mut moved) = (false, false);
            seen.iter()
                .zip(inside)
                .map(|(&(nonce, len), x)| match *x {
                    Inside::Data { slots: 2, .. } => {
                        after_first = true;
                        (nonce, len - OFFER_SLOT_LEN)
                    }
                    Inside::Data {
                        after_kem_opening, ..
                    } if after_first && !moved => {
                        moved = true;
                        let extra = if after_kem_opening { OFFER_SLOT_LEN } else { 0 };
                        (nonce, len + extra)
                    }
                    _ => (nonce, len),
                })
                .collect()
        };
        // The first data record's second slot only under a physical key
        // policy.
        let policy_dependent_slot: Mutation = |run, seen, inside| {
            seen.iter()
                .zip(inside)
                .map(|(&(nonce, len), x)| match *x {
                    Inside::Data { slots: 2, .. } if run.policy == Off => {
                        (nonce, len - OFFER_SLOT_LEN)
                    }
                    _ => (nonce, len),
                })
                .collect()
        };
        let reference = &main[0].1;
        for (what, mutation) in [
            ("variable-size COMMITs", variable_size_commit),
            ("no empty slots", no_empty_slot),
            ("a race-dependent slot", race_dependent_slot),
            ("a policy-dependent slot", policy_dependent_slot),
        ] {
            let mutated = |run: &Run, dir: usize| -> Vec<Seen> {
                mutation(run, &run.t.seen[dir], &run.t.inside[dir])
            };
            let alike = main
                .iter()
                .all(|(_, r)| (0..2).all(|d| mutated(r, d) == mutated(reference, d)));
            assert!(
                !alike,
                "with {what} every run would still look alike, so this test could not catch it"
            );
        }
    }
    /// The padding rule as `docs/KEY-SCHEDULE.md` §6 words it, computed a
    /// second way, without the bit tricks of [`padme`]: above the floor, a
    /// length `L`, with `E = floor(log2 L)` and `S = floor(log2 E) + 1`, is
    /// rounded up to a multiple of `2^(E - S)`, which keeps its leading one
    /// bit and the `S` bits after it.
    #[test]
    fn padding_follows_the_rule_as_the_key_schedule_words_it() {
        let floor_log2 = |x: usize| {
            let (mut e, mut rest) = (0usize, x);
            while rest > 1 {
                rest /= 2;
                e += 1;
            }
            e
        };
        for len in 0..=MAX_DATA_BYTES {
            let l = len.max(PAD_FLOOR_BYTES);
            let e = floor_log2(l);
            let s = floor_log2(e) + 1;
            let step = 1usize << (e - s);
            assert_eq!(
                padded_data_len(len),
                l.div_ceil(step) * step,
                "length {len}"
            );
        }
    }

    // ---- constant ML-KEM work ----------------------------------------------

    /// The body of `record` as `send` sealed it under `key`, its epoch key
    /// at the time.
    fn decrypt_body(key: &[u8; 32], record: &[u8]) -> Vec<u8> {
        let nonce: [u8; NONCE_LEN] = record[..NONCE_LEN].try_into().expect("a nonce");
        provider::current()
            .aead_key(key)
            .open(&nonce, &record[NONCE_LEN..])
            .expect("the record opens under the key it was sealed with")
    }

    /// G2-6. Every COMMIT sealed costs exactly one ML-KEM encapsulation and
    /// every COMMIT opened exactly one decapsulation, whatever its flags;
    /// every offer slot one key generation, filled or empty, so the first
    /// data record two, the spare's included even when it is void at once;
    /// any other record none. A COMMIT without ML-KEM material does its
    /// encapsulation and its decapsulation on the session's throwaway key,
    /// and that work reaches nothing: the epoch key is the key schedule's
    /// step with no fresh input, the offers in hand (the peer's at the
    /// sender; this end's keys and what is owed at the receiver) stay as
    /// they were, and on the wire the ciphertext field is all zeros, as is
    /// every other unused field. The same script runs under Off, Preferred
    /// and Required: under Preferred, with A holding three physical keys
    /// and B one, it reaches all four kinds of COMMIT (neither input, ML-KEM
    /// only, physical only, both); under Off the two without a physical key,
    /// and under Required the two with one; and an empty slot under each.
    /// Each first data record carries two different offers, and every
    /// COMMIT with the KEM flag uses a different offer.
    ///
    /// The work is counted twice: by the direction's own counters
    /// (`ml_kem_operations`), and where `crate::crypto` calls the ML-KEM
    /// primitives, once each has returned (`crypto::ml_kem_calls`). The
    /// second count is what shows the work was done: a counter bumped on
    /// the way to work that is then skipped would still pass the first.
    #[test]
    fn every_commit_costs_one_encapsulation_and_one_decapsulation() {
        use PhysicalKeyPolicy::{Off, Preferred, Required};
        for (policy, a_keys, b_keys, want_kinds) in [
            (Off, 0, 0, vec![(false, false), (true, false)]),
            (
                Preferred,
                3,
                1,
                vec![(false, false), (false, true), (true, false), (true, true)],
            ),
            (Required, 8, 8, vec![(false, true), (true, true)]),
        ] {
            let (kinds, empty_slots) = constant_work(policy, a_keys, b_keys);
            assert_eq!(
                kinds.into_iter().collect::<Vec<_>>(),
                want_kinds,
                "{policy:?}: the kinds of COMMIT (ML-KEM material, physical key)"
            );
            assert!(empty_slots > 0, "{policy:?}: an empty slot");
        }
    }

    /// The script of G2-6 under `policy`, with `a_keys` and `b_keys`
    /// physical keys in A's and B's streams (no source under Off). Returns
    /// the kinds of COMMIT met, and how many empty slots were sealed.
    fn constant_work(
        policy: PhysicalKeyPolicy,
        a_keys: usize,
        b_keys: usize,
    ) -> (std::collections::BTreeSet<(bool, bool)>, usize) {
        use crate::crypto::ml_kem_calls;
        use End::{A, B};
        use Step::{Deliver, Open, Send};
        let ((a_send, a_recv), (b_send, b_recv)) = full_duplex_pair(2);
        let (end_a, end_b) = uneven_link(a_keys, b_keys);
        if policy != PhysicalKeyPolicy::Off {
            attach(&a_send, end_a.clone(), policy);
            attach(&b_send, end_b.clone(), policy);
        }
        let mut ends = [(a_send, a_recv), (b_send, b_recv)];
        let sim = [end_a, end_b];
        // Epochs of two records: every second record after the opening
        // COMMIT is a COMMIT. Under Preferred, as the comments say.
        let script = [
            Open(A), // a physical key, no offer yet
            Open(B), // the same
            Deliver(A),
            Deliver(B),
            Send(B, 1), // B's two first offers, in flight; B's spare void at once
            Send(A, 2), // A's two first offers; A's spare void at once
            Deliver(A),
            Send(A, 3), // A's COMMIT: B's offers not in yet, A's second key
            Deliver(A), // B opens it with its own offer still out: an empty slot due
            Send(B, 4), // B's COMMIT: A's first offer, B has no key left
            Send(B, 5), // the empty slot
            Deliver(B),
            Send(A, 6), // A's new offer, in the slot B's COMMIT made due
            Send(A, 7), // A's COMMIT: B's first offer and A's last key
            Deliver(A),
            Send(A, 8), // no slot due
            Send(A, 9), // A's COMMIT: no offer in hand, no key left
            Deliver(A),
        ];
        let what = |n: usize| format!("{policy:?}, step {n}");
        // Sealed, not yet opened: the record, its data, whether it is a
        // COMMIT and whether that carried ML-KEM material, and the sender's
        // epoch key right after it.
        type Flight = (Vec<u8>, Vec<u8>, bool, bool, [u8; 32]);
        let mut in_flight: [std::collections::VecDeque<Flight>; 2] = Default::default();
        let (mut kinds, mut empty_slots) = (std::collections::BTreeSet::new(), 0);
        let mut used_offers: Vec<Vec<u8>> = Vec::new();
        for (n, step) in script.into_iter().enumerate() {
            match step {
                Open(e) | Send(e, _) => {
                    let i = e as usize;
                    let send = &mut ends[i].0;
                    let key_before = send.key;
                    let epoch_before = send.epoch();
                    let slots_before = send.offer_slots_sent();
                    let ops_before = send.ml_kem_operations();
                    let calls_before = ml_kem_calls::so_far();
                    let peer_offers_before: Vec<Vec<u8>> = send
                        .lock_link()
                        .peer_offers
                        .iter()
                        .map(|(_, ek)| ek)
                        .cloned()
                        .collect();
                    let data: Vec<u8> = match step {
                        Send(_, len) => vec![n as u8; len],
                        _ => Vec::new(),
                    };
                    let record = match step {
                        Open(_) => send.seal_opening_commit(),
                        _ => send.seal(&data),
                    }
                    .unwrap_or_else(|e| panic!("{}: {e}", what(n)));
                    let commit = send.epoch() != epoch_before;
                    let slots_after = send.offer_slots_sent();
                    let slots = (slots_after.0 - slots_before.0) + (slots_after.1 - slots_before.1);
                    let want = (slots, u32::from(commit), 0);
                    assert_eq!(
                        ml_kem_delta(ops_before, send.ml_kem_operations()),
                        want,
                        "{}: one key generation per slot, one encapsulation per COMMIT",
                        what(n)
                    );
                    assert_eq!(
                        ml_kem_delta(calls_before, ml_kem_calls::so_far()),
                        want,
                        "{}: the same, counted at the ML-KEM primitives",
                        what(n)
                    );
                    // On the wire, every field the record does not use is
                    // all zeros.
                    let body = decrypt_body(&key_before, &record);
                    let (kem, physical) = send.last_ratchet_inputs();
                    if commit {
                        let flags =
                            u8::from(kem) * COMMIT_KEM + u8::from(physical) * COMMIT_PHYSICAL;
                        assert_eq!(body[0], REC_COMMIT | flags, "{}", what(n));
                        let (ct, id) = body[1..1 + ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN]
                            .split_at(ML_KEM_768_CT_LEN);
                        assert_eq!(all_zero(ct), !kem, "{}: the ciphertext field", what(n));
                        assert_eq!(all_zero(id), !physical, "{}: the key id field", what(n));
                        kinds.insert((kem, physical));
                        let w = physical.then(|| last_handed(&sim[i]).1);
                        let without_fresh = ratchet_step(
                            &key_before,
                            epoch_before + 1,
                            &[],
                            w.as_ref().map_or(&[][..], |w| &w[..]),
                        );
                        let peer_offers: Vec<Vec<u8>> = send
                            .lock_link()
                            .peer_offers
                            .iter()
                            .map(|(_, ek)| ek)
                            .cloned()
                            .collect();
                        if kem {
                            assert!(
                                send.key != without_fresh,
                                "{}: fresh material entered",
                                what(n)
                            );
                            // It used the oldest offer held, and no COMMIT
                            // before it used that one.
                            assert!(
                                peer_offers[..] == peer_offers_before[1..],
                                "{}: the oldest offer taken",
                                what(n)
                            );
                            assert!(
                                !used_offers.contains(&peer_offers_before[0]),
                                "{}: an offer used twice",
                                what(n)
                            );
                            used_offers.push(peer_offers_before[0].clone());
                        } else {
                            assert!(
                                send.key == without_fresh,
                                "{}: the throwaway encapsulation entered nothing",
                                what(n)
                            );
                            assert!(
                                peer_offers == peer_offers_before,
                                "{}: nor stood in for an offer",
                                what(n)
                            );
                        }
                    } else if slots == 2 {
                        let (first, spare) = two_offers(&body);
                        assert!(first != spare, "{}: two different offers", what(n));
                        assert!(!all_zero(first) && !all_zero(spare), "{}", what(n));
                    } else if slots == 1 {
                        if body[0] == REC_DATA_EMPTY_SLOT {
                            empty_slots += 1;
                            assert!(
                                all_zero(&body[1..1 + OFFER_SLOT_LEN]),
                                "{}: the empty slot",
                                what(n)
                            );
                        } else {
                            assert_eq!(body[0], REC_DATA_OFFER, "{}", what(n));
                        }
                    } else {
                        assert_eq!(body[0], REC_DATA, "{}", what(n));
                    }
                    let key_after = send.key;
                    in_flight[i].push_back((record, data, commit, kem, key_after));
                }
                Deliver(e) => {
                    let (i, peer) = (e as usize, 1 - e as usize);
                    while let Some((record, data, commit, kem, key_after)) =
                        in_flight[i].pop_front()
                    {
                        let recv = &mut ends[peer].1;
                        let ops_before = recv.ml_kem_operations();
                        let calls_before = ml_kem_calls::so_far();
                        let opening = recv.epoch() == 0;
                        let (mine_before, owed_before, spare_void) = {
                            let link = recv.lock_link();
                            (
                                link.my_offers
                                    .iter()
                                    .map(|k| k.ek_bytes.clone())
                                    .collect::<Vec<_>>(),
                                link.offer_owed,
                                opening && !link.first_record,
                            )
                        };
                        assert_eq!(
                            recv.open(&record)
                                .unwrap_or_else(|e| panic!("{}: {e}", what(n))),
                            data,
                            "{}",
                            what(n)
                        );
                        let want = (0, 0, u32::from(commit));
                        assert_eq!(
                            ml_kem_delta(ops_before, recv.ml_kem_operations()),
                            want,
                            "{}: one decapsulation per COMMIT opened",
                            what(n)
                        );
                        assert_eq!(
                            ml_kem_delta(calls_before, ml_kem_calls::so_far()),
                            want,
                            "{}: the same, counted at the ML-KEM primitives",
                            what(n)
                        );
                        if commit {
                            assert!(recv.key == key_after, "{}: both ends in step", what(n));
                            let link = recv.lock_link();
                            let mine: Vec<Vec<u8>> =
                                link.my_offers.iter().map(|k| k.ek_bytes.clone()).collect();
                            if kem {
                                // The key behind the oldest offer was taken.
                                assert!(
                                    mine[..] == mine_before[1..],
                                    "{}: the oldest key taken",
                                    what(n)
                                );
                            } else {
                                // The throwaway decapsulation used no key of
                                // ours; only the peer's opening COMMIT voids
                                // the spare, the newest key.
                                let kept = mine_before.len() - usize::from(spare_void);
                                assert!(
                                    mine[..] == mine_before[..kept],
                                    "{}: the throwaway decapsulation used no key of ours",
                                    what(n)
                                );
                                assert_eq!(
                                    link.offer_owed,
                                    owed_before,
                                    "{}: nor owed one",
                                    what(n)
                                );
                            }
                        }
                    }
                }
            }
        }
        assert!(in_flight.iter().all(|q| q.is_empty()));
        (kinds, empty_slots)
    }

    /// Running out of physical keys with a pool behaves as without one,
    /// under Preferred and Required: the same COMMITs carry a key, and the
    /// first without one goes without (Preferred) or fails closed at the
    /// same record (Required). A pad of three keys per side.
    #[test]
    fn running_out_with_a_pool_behaves_as_without_one() {
        use crate::physical_pad::{generate, PadSide, PhysicalPad};
        for policy in [PhysicalKeyPolicy::Preferred, PhysicalKeyPolicy::Required] {
            let mut outcomes = Vec::new();
            for ready_keys in [0, 4] {
                let dir =
                    std::env::temp_dir().join(format!("pqtg-relay-pool-{}", uuid::Uuid::new_v4()));
                std::fs::create_dir_all(&dir).expect("temp dir");
                generate(dir.join("link.pad"), 3).expect("pad");
                std::fs::copy(dir.join("link.pad"), dir.join("b.pad")).expect("copy");
                let open = |name: &str, side| {
                    Arc::new(
                        PhysicalPad::open(dir.join(name), side)
                            .and_then(|pad| pad.with_ready_keys(ready_keys))
                            .expect("open"),
                    )
                };
                let (a_pad, b_pad) = (open("link.pad", PadSide::A), open("b.pad", PadSide::B));
                let ((mut a_send, _a_recv), (_b_send, mut b_recv)) = full_duplex_pair(2);
                for (c, pad) in [(&a_send, &a_pad), (&b_recv, &b_pad)] {
                    let mut link = c.lock_link();
                    link.physical = Some(pad.clone());
                    link.physical_policy = policy;
                }
                // Every COMMIT, until the session ends: did it carry a key,
                // or how did it fail.
                let mut log = Vec::new();
                let first = a_send.seal_opening_commit().expect("three keys");
                b_recv.open(&first).expect("opens");
                log.push(format!("{:?}", a_send.last_ratchet_inputs()));
                for i in 0..10u8 {
                    let epoch = a_send.epoch();
                    match a_send.seal(&[i]) {
                        Ok(r) => {
                            b_recv.open(&r).expect("opens");
                            if a_send.epoch() != epoch {
                                log.push(format!("{:?}", a_send.last_ratchet_inputs()));
                            }
                        }
                        Err(e) => {
                            log.push(format!("record {i}: {e}"));
                            break;
                        }
                    }
                }
                assert_eq!(
                    a_send.key, b_recv.key,
                    "{policy:?}, ready_keys {ready_keys}"
                );
                assert_eq!(a_pad.remaining(), 0, "{policy:?}, ready_keys {ready_keys}");
                outcomes.push(log);
                drop((a_pad, b_pad));
                let _ = std::fs::remove_dir_all(&dir);
            }
            assert_eq!(
                outcomes[0], outcomes[1],
                "{policy:?}: with and without a pool"
            );
            let log = &outcomes[0];
            assert_eq!(
                &log[..3],
                ["(false, true)", "(false, true)", "(false, true)"]
            );
            match policy {
                PhysicalKeyPolicy::Required => {
                    assert_eq!(log.len(), 4, "{log:?}");
                    assert!(log[3].contains("requires one"), "{log:?}");
                }
                _ => assert!(log[3..].iter().all(|s| s == "(false, false)"), "{log:?}"),
            }
        }
    }

    /// A window of 0 holds nothing, so the relay says so at startup, at
    /// WARN; any other window is announced at INFO only.
    #[test]
    fn a_zero_commit_window_is_warned_about_at_startup() {
        let announce = |ms: u64| {
            crate::test_log::warnings_during(|| {
                SessionSetup {
                    physical: None,
                    window: CommitWindow::new(Duration::from_millis(ms)),
                }
                .announce("relay")
            })
        };
        let warned = announce(0);
        assert_eq!(warned.len(), 1, "{warned:#?}");
        assert!(warned[0].contains("COMMIT window is 0"), "{warned:#?}");
        assert!(warned[0].contains("Meant for tests only"), "{warned:#?}");
        assert!(announce(100).is_empty());
        assert_eq!(CommitWindow::default().length(), DEFAULT_COMMIT_WINDOW);
    }

    // ---- the second offer slot (relay-7, gap 2) ----------------------------

    /// A model of the offer accounting ([`RekeyLink`], "Offer slots"), with
    /// no cryptography, written from the rule text and not from the code: an
    /// offer is a name, a COMMIT carries the name its sender used, and its
    /// receiver takes its own oldest key, as the code does without seeing the
    /// name; the model checks that the two are the same. `Rules::A2` is
    /// `relay-7`'s rule, "the spare expires"; `Rules::Relay6` is `relay-6`'s
    /// accounting; each other variant breaks `relay-7`'s rule in one place,
    /// as a positive control. G2-4a searches it; G2-2, G2-4b and G2-9 run it
    /// beside the code.
    mod offer_model {
        use std::collections::{HashSet, VecDeque};

        /// An offer: (the end that made it, 0 or 1; its number there, from 1).
        pub(super) type Name = (u8, u8);

        /// A data record's offer slots.
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub(super) enum Slots {
            None,
            Empty,
            One(Name),
            /// The first offer, then the spare.
            Two(Name, Name),
        }

        /// A record.
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub(super) enum Rec {
            /// A COMMIT closing epoch `closes`, and the offer it used.
            Commit {
                closes: u8,
                used: Option<Name>,
            },
            Data(Slots),
        }

        /// The rules a run follows.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub(super) enum Rules {
            /// `relay-7`: rule (a2), the spare expires unless the peer's
            /// opening COMMIT used the first offer.
            A2,
            /// `relay-6`: one offer in the first data record, at most one
            /// outstanding.
            Relay6,
            /// Only the offering end drops a void spare.
            DropAtOfferingEndOnly,
            /// Only the committing end drops a void spare.
            DropAtCommittingEndOnly,
            /// The spare never expires: rule (a).
            NeverDrop,
            /// The spare is always dropped.
            AlwaysDrop,
            /// A COMMIT uses the newest offer its sender holds.
            SenderNewest,
            /// A receiver decapsulates under the newest key it holds.
            ReceiverNewest,
        }

        /// One end: its sending side, the link its two directions share, and
        /// its receiving side.
        #[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
        pub(super) struct EndModel {
            pub seals: u8,
            pub send_epoch: u8,
            /// Records sealed in the current epoch, from epoch 1 on.
            pub sent_in_epoch: u8,
            pub next_name: u8,
            /// The peer's valid offers this end holds, oldest first.
            pub peer: Vec<Name>,
            /// This end's valid offers whose keys it holds, oldest first.
            pub mine: Vec<Name>,
            pub owed: bool,
            pub due: bool,
            pub first: bool,
            pub opening_sealed: bool,
            pub peer_opening_kem: Option<bool>,
            pub recv_epoch: u8,
            pub opened_first_data: bool,
            /// For the corners: this end's spare, how many COMMITs with the
            /// KEM flag it has opened, and whether a COMMIT of its own after
            /// the opening one went without ML-KEM material since its last
            /// one with it.
            pub spare: Option<Name>,
            pub kem_opened: u8,
            pub lapsed: bool,
        }

        /// Both ends, and the records in flight each way.
        #[derive(Clone, PartialEq, Eq, Hash, Debug)]
        pub(super) struct World {
            pub ends: [EndModel; 2],
            /// Records end `i` sealed that the other end has not opened,
            /// oldest first.
            pub flight: [VecDeque<Rec>; 2],
            /// Whether a seal checks the gap 2 property (`Fault::Gap2`): on,
            /// except in a model run beside the code as a reference only.
            pub gap2_check: bool,
        }

        /// What went wrong in a run.
        #[derive(Clone, PartialEq, Eq, Debug)]
        pub(super) enum Fault {
            /// A refusal an honest peer must never meet: R1 to R4, or data in
            /// epoch 0.
            Refused(&'static str),
            /// The receiver took another key than the one its peer used.
            Disagree { used: Name, taken: Option<Name> },
            /// A queue held more than two.
            QueueOverTwo,
            /// With nothing in flight, an end's keys are not the peer's held
            /// offers of it, in the same order.
            AtRest { end: usize },
            /// An epoch 1 to 2 change carried ML-KEM material when its sender
            /// had not opened the peer's first data record before sealing
            /// it, or carried none when it had (gap 2).
            Gap2 { end: usize },
            /// A rule of `relay-6`'s own did not hold.
            Broken(&'static str),
        }

        /// How often runs met each corner of the rules.
        #[derive(Clone, Copy, Default, Debug)]
        pub(super) struct Corners {
            pub offer_first: usize,
            pub commit_first: usize,
            pub spare_dropped_at_seal: usize,
            pub spare_dropped_at_opening: usize,
            pub spare_used: usize,
            pub commit_with_replacement_in_flight: usize,
            pub third_valid_offer_used: usize,
            pub lapse_then_recovery: usize,
        }

        impl Corners {
            pub fn add(&mut self, o: &Corners) {
                self.offer_first += o.offer_first;
                self.commit_first += o.commit_first;
                self.spare_dropped_at_seal += o.spare_dropped_at_seal;
                self.spare_dropped_at_opening += o.spare_dropped_at_opening;
                self.spare_used += o.spare_used;
                self.commit_with_replacement_in_flight += o.commit_with_replacement_in_flight;
                self.third_valid_offer_used += o.third_valid_offer_used;
                self.lapse_then_recovery += o.lapse_then_recovery;
            }

            /// Each corner, by name, with its count.
            pub fn all(&self) -> [(&'static str, usize); 8] {
                [
                    ("offer first", self.offer_first),
                    ("COMMIT first", self.commit_first),
                    ("a spare dropped at the seal", self.spare_dropped_at_seal),
                    (
                        "a spare dropped at the opening",
                        self.spare_dropped_at_opening,
                    ),
                    ("the spare used", self.spare_used),
                    (
                        "a COMMIT sealed while a replacement is in flight",
                        self.commit_with_replacement_in_flight,
                    ),
                    ("a third valid offer used", self.third_valid_offer_used),
                    ("a lapse followed by recovery", self.lapse_then_recovery),
                ]
            }
        }

        impl World {
            pub fn new(rules: Rules) -> Self {
                let relay6 = rules == Rules::Relay6;
                let end = EndModel {
                    owed: relay6,
                    due: relay6,
                    first: !relay6,
                    next_name: 1,
                    ..EndModel::default()
                };
                World {
                    ends: [end.clone(), end],
                    flight: Default::default(),
                    gap2_check: true,
                }
            }

            /// End `i` seals its next record, under `rpe` records per epoch
            /// at each end: its opening COMMIT first.
            pub fn seal(
                &mut self,
                rules: Rules,
                i: usize,
                rpe: [u8; 2],
                c: &mut Corners,
            ) -> Result<Rec, Fault> {
                let replacement_in_flight = self.flight[1 - i]
                    .iter()
                    .any(|r| matches!(r, Rec::Data(Slots::One(_))));
                let e = &mut self.ends[i];
                e.seals += 1;
                let mut gap2 = false;
                let rec = if e.send_epoch == 0 || e.sent_in_epoch + 1 >= rpe[i] {
                    let opening = e.send_epoch == 0;
                    if opening {
                        e.opening_sealed = true;
                    }
                    let used = match (e.peer.is_empty(), rules) {
                        (true, _) => None,
                        (false, Rules::SenderNewest) => e.peer.pop(),
                        (false, _) => Some(e.peer.remove(0)),
                    };
                    gap2 = e.send_epoch == 1 && e.opened_first_data != used.is_some();
                    if opening && used.is_some() {
                        c.offer_first += 1;
                    }
                    if !opening {
                        if replacement_in_flight {
                            c.commit_with_replacement_in_flight += 1;
                        }
                        if used.is_none() {
                            e.lapsed = true;
                        } else if std::mem::take(&mut e.lapsed) {
                            c.lapse_then_recovery += 1;
                        }
                    }
                    let closes = e.send_epoch;
                    e.send_epoch += 1;
                    e.sent_in_epoch = 0;
                    Rec::Commit { closes, used }
                } else {
                    e.sent_in_epoch += 1;
                    let slots = if rules == Rules::Relay6 {
                        if std::mem::take(&mut e.due) {
                            if std::mem::take(&mut e.owed) {
                                if !e.mine.is_empty() {
                                    return Err(Fault::Broken(
                                        "relay-6 replaced an outstanding offer",
                                    ));
                                }
                                let n = (i as u8, e.next_name);
                                e.next_name += 1;
                                e.mine.push(n);
                                Slots::One(n)
                            } else {
                                Slots::Empty
                            }
                        } else {
                            Slots::None
                        }
                    } else if std::mem::take(&mut e.first) {
                        e.due = false;
                        let (first, spare) = ((i as u8, e.next_name), (i as u8, e.next_name + 1));
                        e.next_name += 2;
                        e.spare = Some(spare);
                        e.mine.push(first);
                        let keep = match rules {
                            Rules::AlwaysDrop => false,
                            Rules::NeverDrop | Rules::DropAtCommittingEndOnly => true,
                            _ => e.peer_opening_kem != Some(false),
                        };
                        if keep {
                            e.mine.push(spare);
                        } else {
                            c.spare_dropped_at_seal += 1;
                        }
                        Slots::Two(first, spare)
                    } else if std::mem::take(&mut e.due) {
                        if std::mem::take(&mut e.owed) {
                            let n = (i as u8, e.next_name);
                            e.next_name += 1;
                            e.mine.push(n);
                            Slots::One(n)
                        } else {
                            Slots::Empty
                        }
                    } else {
                        Slots::None
                    };
                    Rec::Data(slots)
                };
                self.flight[i].push_back(rec);
                self.check()?;
                if gap2 && self.gap2_check {
                    return Err(Fault::Gap2 { end: i });
                }
                Ok(rec)
            }

            /// The other end opens the oldest record end `i` sealed.
            pub fn deliver(
                &mut self,
                rules: Rules,
                i: usize,
                c: &mut Corners,
            ) -> Result<Rec, Fault> {
                let rec = self.flight[i]
                    .pop_front()
                    .ok_or(Fault::Broken("nothing in flight"))?;
                let r = &mut self.ends[1 - i];
                match rec {
                    Rec::Data(slots) => {
                        if r.recv_epoch == 0 {
                            return Err(Fault::Refused("data in epoch 0"));
                        }
                        let two = matches!(slots, Slots::Two(..));
                        if rules != Rules::Relay6 {
                            if two && r.opened_first_data {
                                return Err(Fault::Refused("R1"));
                            }
                            if !two && !r.opened_first_data {
                                return Err(Fault::Refused("R2"));
                            }
                        }
                        let incoming = match slots {
                            Slots::None | Slots::Empty => Vec::new(),
                            Slots::One(n) => vec![n],
                            Slots::Two(first, spare) => {
                                if r.opening_sealed {
                                    c.commit_first += 1;
                                }
                                let keep = match rules {
                                    Rules::AlwaysDrop => false,
                                    Rules::NeverDrop | Rules::DropAtOfferingEndOnly => true,
                                    _ => !r.opening_sealed,
                                };
                                if keep {
                                    vec![first, spare]
                                } else {
                                    vec![first]
                                }
                            }
                        };
                        if rules == Rules::Relay6 && !incoming.is_empty() && !r.peer.is_empty() {
                            return Err(Fault::Broken("relay-6 replaced an unused offer"));
                        }
                        if r.peer.len() + incoming.len() > 2 {
                            return Err(Fault::Refused("R3"));
                        }
                        r.peer.extend(incoming);
                        r.opened_first_data = true;
                    }
                    Rec::Commit { closes, used } => {
                        if closes != r.recv_epoch {
                            return Err(Fault::Broken("a COMMIT out of order"));
                        }
                        let opening = closes == 0;
                        if used.is_some() && r.mine.is_empty() {
                            return Err(Fault::Refused("R4"));
                        }
                        let taken = match (used, rules) {
                            (None, _) => None,
                            (Some(_), Rules::ReceiverNewest) => r.mine.pop(),
                            (Some(_), _) => Some(r.mine.remove(0)),
                        };
                        if let Some(used) = used {
                            if taken != Some(used) {
                                return Err(Fault::Disagree { used, taken });
                            }
                            r.kem_opened += 1;
                            if r.kem_opened == 3 {
                                c.third_valid_offer_used += 1;
                            }
                            if Some(used) == r.spare {
                                c.spare_used += 1;
                            }
                        }
                        if opening && rules != Rules::Relay6 {
                            r.peer_opening_kem = Some(used.is_some());
                            let drops = !matches!(
                                rules,
                                Rules::NeverDrop
                                    | Rules::DropAtCommittingEndOnly
                                    | Rules::AlwaysDrop
                            );
                            if used.is_none() && !r.first && drops {
                                r.mine.pop();
                                c.spare_dropped_at_opening += 1;
                            }
                        }
                        if used.is_some() && (rules == Rules::Relay6 || r.mine.is_empty()) {
                            r.owed = true;
                        }
                        if !opening {
                            r.due = true;
                        }
                        r.recv_epoch += 1;
                    }
                }
                self.check()?;
                Ok(rec)
            }

            /// No queue past two; and with nothing in flight, each end's keys
            /// are exactly the peer's held offers of it, oldest first.
            fn check(&self) -> Result<(), Fault> {
                for e in &self.ends {
                    if e.mine.len() > 2 || e.peer.len() > 2 {
                        return Err(Fault::QueueOverTwo);
                    }
                }
                if self.flight.iter().all(VecDeque::is_empty) {
                    for end in 0..2 {
                        if self.ends[end].mine != self.ends[1 - end].peer {
                            return Err(Fault::AtRest { end });
                        }
                    }
                }
                Ok(())
            }
        }

        /// Every interleaving of seals (at most `max_seals` per end) and
        /// single-record deliveries, from the start, each state once.
        /// Returns the number of states and the corners met, or the first
        /// fault.
        pub(super) fn search(
            rules: Rules,
            rpe: [u8; 2],
            max_seals: u8,
        ) -> Result<(usize, Corners), Fault> {
            let mut seen = HashSet::new();
            let mut corners = Corners::default();
            let mut stack = vec![World::new(rules)];
            while let Some(w) = stack.pop() {
                if seen.contains(&w) {
                    continue;
                }
                for i in 0..2 {
                    if w.ends[i].seals < max_seals {
                        let mut next = w.clone();
                        next.seal(rules, i, rpe, &mut corners)?;
                        stack.push(next);
                    }
                    if !w.flight[i].is_empty() {
                        let mut next = w.clone();
                        next.deliver(rules, i, &mut corners)?;
                        stack.push(next);
                    }
                }
                seen.insert(w);
            }
            Ok((seen.len(), corners))
        }
    }

    /// The epoch shapes of G2-4: records per epoch at A and at B.
    const EPOCH_SHAPES: [[u8; 2]; 5] = [[1, 1], [2, 2], [3, 3], [2, 3], [1, 3]];

    /// G2-4a. The model of the offer accounting (`offer_model`, rule (a2))
    /// under every order of "seal" and "deliver one record" events at both
    /// ends, up to seven seals per end, for epochs of (1,1), (2,2), (3,3),
    /// (2,3) and (1,3) records: the ends always take the same key for a
    /// COMMIT, no queue passes two, R1 to R4 never fire, with nothing in
    /// flight each end's keys are the peer's held offers of it, and an epoch
    /// 1 to 2 change carries ML-KEM material exactly when its sender opened
    /// the peer's first data record before sealing it (claim 5). It counts
    /// the corners the search reaches and asserts every one is reached. A
    /// search to a bound: "no counterexample within the bound", not a proof.
    ///
    /// Positive controls: the same search finds the gap in `relay-6`'s
    /// accounting, and a fault in each broken variant of the rule (the spare
    /// dropped at one end only, either end; always dropped; the newest offer
    /// used, at either end). Rule (a), which never drops the spare, passes
    /// these checks: it keeps the ends in step, and is told apart by healing
    /// (G2-9).
    #[test]
    fn offer_accounting_model_holds_under_every_interleaving() {
        use offer_model::{search, Fault, Rules};
        const SEALS: u8 = 7;
        let started = Instant::now();
        let mut corners = offer_model::Corners::default();
        for rpe in EPOCH_SHAPES {
            let (states, found) =
                search(Rules::A2, rpe, SEALS).unwrap_or_else(|f| panic!("epochs {rpe:?}: {f:?}"));
            println!("G2-4a: epochs {rpe:?}, {SEALS} seals per end: {states} states, {found:?}");
            // About 10^3 to 10^5 states each (measured: 1,296 to 41,793).
            assert!(
                (1_000..=100_000).contains(&states),
                "epochs {rpe:?}: {states} states, outside the stated bound"
            );
            corners.add(&found);
        }
        for (corner, count) in corners.all() {
            assert!(count > 0, "the search never reached: {corner}");
        }
        type Expect = fn(&Fault) -> bool;
        let gap2: Expect = |f| matches!(f, Fault::Gap2 { .. });
        let parted: Expect = |f| matches!(f, Fault::Disagree { .. } | Fault::AtRest { .. });
        for (rules, expect, what) in [
            (
                Rules::Relay6,
                gap2,
                "relay-6 leaves the epoch 1 to 2 change without ML-KEM material",
            ),
            (
                Rules::AlwaysDrop,
                gap2,
                "a spare always dropped closes nothing",
            ),
            (
                Rules::DropAtOfferingEndOnly,
                parted,
                "the spare dropped at the offering end only",
            ),
            (
                Rules::DropAtCommittingEndOnly,
                parted,
                "the spare dropped at the committing end only",
            ),
            (
                Rules::SenderNewest,
                parted,
                "the newest offer used by the sender",
            ),
            (
                Rules::ReceiverNewest,
                parted,
                "the newest key used by the receiver",
            ),
        ] {
            let faults: Vec<Fault> = EPOCH_SHAPES
                .iter()
                .filter_map(|rpe| search(rules, *rpe, SEALS).err())
                .collect();
            assert!(
                faults.iter().any(expect),
                "{what}: the search found {faults:?}"
            );
        }
        for rpe in EPOCH_SHAPES {
            search(Rules::NeverDrop, rpe, SEALS)
                .unwrap_or_else(|f| panic!("rule (a), epochs {rpe:?}: {f:?}"));
        }
        println!("G2-4a: corners {corners:?}; took {:?}", started.elapsed());
    }

    /// How far a passive follower who read an end's memory follows the peer's
    /// direction: from the end's receiving epoch at the read, through each
    /// of the peer's COMMITs in turn that carries no ML-KEM material or used
    /// an offer whose key the end held at the read. The epoch it reaches.
    fn followed<T: PartialEq>(from: u32, commits: &[(u32, Option<T>)], held: &[T]) -> u32 {
        let mut epoch = from;
        for (closes, used) in commits {
            if *closes < epoch {
                continue;
            }
            if *closes > epoch {
                break;
            }
            match used {
                Some(u) if !held.contains(u) => break,
                _ => epoch += 1,
            }
        }
        epoch
    }

    /// G2-4b and G2-9: two full ends under Off, driven one event at a time
    /// (an end seals its next record, its opening COMMIT first; or the
    /// oldest record one end sealed reaches the other, which opens it),
    /// beside the model of the same rules (`offer_model`, rule (a2)),
    /// `relay-6`'s and rule (a)'s. After every event it checks that the
    /// code's offer accounting is the model's: each end's keys and the
    /// peer's offers it holds, in order (by encapsulation key, against the
    /// offers the model's names stand for), its owed flag, its slot state,
    /// what it knows of the opening COMMITs, its epochs; that every record
    /// carries what the model says; and that each end's receiving key is its
    /// peer's sending key of the same epoch. It also notes, after every
    /// event, the serials of the keys each end holds and its receiving
    /// epoch, and the serial of the key behind the offer each COMMIT used,
    /// for the follower of G2-9 ([`Self::check_healing`]). No key is copied
    /// for the follower: it works on serial numbers.
    struct Lockstep {
        rpe: [u8; 2],
        ends: [(DirectionalCipher, DirectionalCipher); 2],
        flight: [VecDeque<Vec<u8>>; 2],
        /// Per sender: its sending key in each epoch, to check the receiver.
        sending_keys: [Vec<[u8; 32]>; 2],
        model: offer_model::World,
        relay6: offer_model::World,
        rule_a: offer_model::World,
        corners: offer_model::Corners,
        /// The encapsulation key each name of the model stands for.
        eks: HashMap<offer_model::Name, Vec<u8>>,
        /// After every event, for each end: the serials of the keys it holds
        /// and its receiving epoch; the same in names for `relay-6` and for
        /// rule (a).
        reads: Vec<[(Vec<u64>, u32); 2]>,
        reads6: Vec<[(Vec<offer_model::Name>, u32); 2]>,
        reads_a: Vec<[(Vec<offer_model::Name>, u32); 2]>,
        /// Each end's COMMITs: the epoch each closes, and the key behind the
        /// offer it used.
        commits: [Vec<(u32, Option<u64>)>; 2],
        commits6: [Vec<(u32, Option<offer_model::Name>)>; 2],
        commits_a: [Vec<(u32, Option<offer_model::Name>)>; 2],
    }

    impl Lockstep {
        fn new(rpe: [u8; 2]) -> Self {
            use offer_model::{Rules, World};
            let ((mut a_send, a_recv), (mut b_send, b_recv)) = full_duplex_pair(1);
            a_send.records_per_epoch = u64::from(rpe[0]);
            b_send.records_per_epoch = u64::from(rpe[1]);
            let sending_keys = [vec![a_send.key], vec![b_send.key]];
            let mut run = Self {
                rpe,
                ends: [(a_send, a_recv), (b_send, b_recv)],
                flight: Default::default(),
                sending_keys,
                model: World::new(Rules::A2),
                relay6: World {
                    gap2_check: false,
                    ..World::new(Rules::Relay6)
                },
                rule_a: World {
                    gap2_check: false,
                    ..World::new(Rules::NeverDrop)
                },
                corners: Default::default(),
                eks: HashMap::new(),
                reads: Vec::new(),
                reads6: Vec::new(),
                reads_a: Vec::new(),
                commits: Default::default(),
                commits6: Default::default(),
                commits_a: Default::default(),
            };
            run.after("the start");
            run
        }

        /// End `i` seals its next record, with `len` bytes of data unless it
        /// is the opening COMMIT.
        fn seal(&mut self, i: usize, len: usize, what: &str) {
            use offer_model::{Rec, Rules, Slots as M};
            let x = 1 - i;
            let want = self
                .model
                .seal(Rules::A2, i, self.rpe, &mut self.corners)
                .unwrap_or_else(|f| panic!("{what}: the model: {f:?}"));
            let mut unused = offer_model::Corners::default();
            for (world, rules, commits) in [
                (&mut self.relay6, Rules::Relay6, &mut self.commits6),
                (&mut self.rule_a, Rules::NeverDrop, &mut self.commits_a),
            ] {
                let rec = world
                    .seal(rules, i, self.rpe, &mut unused)
                    .unwrap_or_else(|f| panic!("{what}: the {rules:?} model: {f:?}"));
                if let Rec::Commit { closes, used } = rec {
                    commits[i].push((u32::from(closes), used));
                }
            }
            let used_ek = self.ends[i]
                .0
                .lock_link()
                .peer_offers
                .front()
                .map(|(_, ek)| ek.clone());
            let (record, body, epoch_moved) = {
                let send = &mut self.ends[i].0;
                let (key_before, epoch_before) = (send.key, send.epoch());
                let record = if epoch_before == 0 {
                    send.seal_opening_commit()
                } else {
                    send.seal(&vec![i as u8; len])
                }
                .unwrap_or_else(|e| panic!("{what}: {e}"));
                let body = decrypt_body(&key_before, &record);
                if send.epoch() != epoch_before {
                    self.sending_keys[i].push(send.key);
                }
                (record, body, send.epoch() != epoch_before)
            };
            let control = &body[1..];
            match want {
                Rec::Commit { closes, used } => {
                    assert!(epoch_moved, "{what}: the model sealed a COMMIT");
                    let flags = if used.is_some() { COMMIT_KEM } else { 0 };
                    assert_eq!(body[0], REC_COMMIT | flags, "{what}: the COMMIT's flags");
                    let serial = used.map(|n| {
                        let ek = &self.eks[&n];
                        assert!(
                            used_ek.as_ref() == Some(ek),
                            "{what}: the code used the offer the model did, {n:?}"
                        );
                        // The offering end still holds the key behind it: it
                        // opens this COMMIT only later.
                        self.ends[x]
                            .0
                            .lock_link()
                            .my_offers
                            .iter()
                            .find(|k| &k.ek_bytes == ek)
                            .map(|k| k.serial())
                            .unwrap_or_else(|| panic!("{what}: the offering end holds the key"))
                    });
                    self.commits[i].push((u32::from(closes), serial));
                }
                Rec::Data(slots) => {
                    assert!(!epoch_moved, "{what}: the model sealed a data record");
                    let kind = match slots {
                        M::None => REC_DATA,
                        M::Empty => REC_DATA_EMPTY_SLOT,
                        M::One(_) => REC_DATA_OFFER,
                        M::Two(..) => REC_DATA_TWO_OFFERS,
                    };
                    assert_eq!(body[0], kind, "{what}: the record's slots");
                    match slots {
                        M::None => {}
                        M::Empty => assert!(all_zero(&control[..OFFER_SLOT_LEN]), "{what}"),
                        M::One(n) => {
                            self.eks.insert(n, control[..OFFER_SLOT_LEN].to_vec());
                        }
                        M::Two(first, spare) => {
                            self.eks.insert(first, control[..OFFER_SLOT_LEN].to_vec());
                            self.eks.insert(
                                spare,
                                control[OFFER_SLOT_LEN..2 * OFFER_SLOT_LEN].to_vec(),
                            );
                        }
                    }
                }
            }
            self.flight[i].push_back(record);
            self.after(what);
        }

        /// The other end opens the oldest record end `i` sealed.
        fn deliver(&mut self, i: usize, what: &str) {
            use offer_model::Rules;
            self.model
                .deliver(Rules::A2, i, &mut self.corners)
                .unwrap_or_else(|f| panic!("{what}: the model: {f:?}"));
            let mut unused = offer_model::Corners::default();
            for (world, rules) in [
                (&mut self.relay6, Rules::Relay6),
                (&mut self.rule_a, Rules::NeverDrop),
            ] {
                world
                    .deliver(rules, i, &mut unused)
                    .unwrap_or_else(|f| panic!("{what}: the {rules:?} model: {f:?}"));
            }
            let record = self.flight[i].pop_front().expect("a record in flight");
            self.ends[1 - i]
                .1
                .open(&record)
                .unwrap_or_else(|e| panic!("{what}: {e}"));
            self.after(what);
        }

        /// The checks after every event, and the reads for the follower.
        fn after(&mut self, what: &str) {
            for e in 0..2 {
                let m = &self.model.ends[e];
                let (send, recv) = &self.ends[e];
                assert_link_is_the_model(send, m, &format!("{what}, end {e}"));
                {
                    let link = send.lock_link();
                    let named = |names: &[offer_model::Name]| -> Vec<&[u8]> {
                        names.iter().map(|n| &self.eks[n][..]).collect()
                    };
                    let mine: Vec<&[u8]> = link.my_offers.iter().map(|k| &k.ek_bytes[..]).collect();
                    let peer: Vec<&[u8]> = link
                        .peer_offers
                        .iter()
                        .map(|(_, ek)| ek)
                        .map(|o| &o[..])
                        .collect();
                    assert!(
                        mine == named(&m.mine),
                        "{what}: end {e}: the keys held, oldest first, are not the model's {:?}",
                        m.mine
                    );
                    assert!(
                        peer == named(&m.peer),
                        "{what}: end {e}: the peer's offers held, oldest first, are not the \
                         model's {:?}",
                        m.peer
                    );
                }
                assert_eq!(
                    recv.opened_first_data, m.opened_first_data,
                    "{what}: end {e}: the peer's first data record opened"
                );
                assert_eq!(
                    (send.epoch(), recv.epoch()),
                    (u32::from(m.send_epoch), u32::from(m.recv_epoch)),
                    "{what}: end {e}: the epochs"
                );
                assert!(
                    recv.key == self.sending_keys[1 - e][recv.epoch() as usize],
                    "{what}: end {e} does not receive under its peer's sending key of epoch {}",
                    recv.epoch()
                );
            }
            let read = |e: usize| -> (Vec<u64>, u32) {
                let serials = self.ends[e]
                    .0
                    .lock_link()
                    .my_offers
                    .iter()
                    .map(|k| k.serial())
                    .collect();
                (serials, self.ends[e].1.epoch())
            };
            let reads = [read(0), read(1)];
            self.reads.push(reads);
            let named = |w: &offer_model::World, e: usize| {
                (w.ends[e].mine.clone(), u32::from(w.ends[e].recv_epoch))
            };
            self.reads6
                .push([named(&self.relay6, 0), named(&self.relay6, 1)]);
            self.reads_a
                .push([named(&self.rule_a, 0), named(&self.rule_a, 1)]);
        }

        /// G2-9: after every event of the run, a passive follower who read
        /// an end's memory then (the keys behind its valid offers, and its
        /// receiving epoch key) follows the peer's direction to the same
        /// epoch as under `relay-6` for the same events (claim 9). Also
        /// claim 11: every COMMIT that `relay-6` would have sealed with
        /// ML-KEM material, for the same events, the code sealed with it
        /// too, and every COMMIT sealed with it here and not under `relay-6`
        /// is an epoch 1 to 2 change in "offer first" (its sender's opening
        /// COMMIT used an offer). Returns the reads checked, at how many of
        /// them rule (a) would have let the follower reach another epoch
        /// (the positive control of the follower), how many COMMITs were
        /// fresh here and not under `relay-6`, and how many COMMITs rule (a)
        /// would have made fresh, and `relay-6` not, other than an epoch 1
        /// to 2 change in "offer first" (the positive control of that last
        /// check).
        fn check_healing(&self, what: &str) -> (usize, usize, usize, usize) {
            let mut gained = 0;
            let mut rule_a_gains_elsewhere = 0;
            for y in 0..2 {
                assert_eq!(
                    self.commits[y].len(),
                    self.commits6[y].len(),
                    "{what}: end {y}'s COMMITs"
                );
                // End `y`'s opening COMMIT, the first it sealed, used an
                // offer: "offer first" in its direction.
                fn offer_first<T>(commits: &[(u32, Option<T>)]) -> bool {
                    commits
                        .first()
                        .is_some_and(|(closes, used)| *closes == 0 && used.is_some())
                }
                let here_offer_first = offer_first(&self.commits[y]);
                for ((closes, used), (closes6, used6)) in
                    self.commits[y].iter().zip(&self.commits6[y])
                {
                    assert_eq!(closes, closes6, "{what}: end {y}'s COMMITs");
                    assert!(
                        used.is_some() || used6.is_none(),
                        "{what}: end {y}'s COMMIT closing epoch {closes} takes fresh ML-KEM \
                         material under relay-6, and none here"
                    );
                    if used.is_some() && used6.is_none() {
                        assert!(
                            *closes == 1 && here_offer_first,
                            "{what}: end {y}'s COMMIT closing epoch {closes} takes fresh ML-KEM \
                             material here and none under relay-6, and it is not the epoch 1 \
                             to 2 change in \"offer first\""
                        );
                        gained += 1;
                    }
                }
                let rule_a_offer_first = offer_first(&self.commits_a[y]);
                for ((closes, used_a), (_, used6)) in
                    self.commits_a[y].iter().zip(&self.commits6[y])
                {
                    if used_a.is_some() && used6.is_none() && !(*closes == 1 && rule_a_offer_first)
                    {
                        rule_a_gains_elsewhere += 1;
                    }
                }
            }
            let (mut reads, mut rule_a_differs) = (0, 0);
            for (t, ((r7, r6), ra)) in self
                .reads
                .iter()
                .zip(&self.reads6)
                .zip(&self.reads_a)
                .enumerate()
            {
                for x in 0..2 {
                    let y = 1 - x;
                    let (held, epoch) = &r7[x];
                    assert_eq!(*epoch, r6[x].1, "{what}: read {t}, end {x}: the epochs");
                    let got = followed(*epoch, &self.commits[y], held);
                    let want = followed(r6[x].1, &self.commits6[y], &r6[x].0);
                    assert_eq!(
                        got, want,
                        "{what}: a read of end {x} after event {t} follows the peer to epoch \
                         {got}, and to epoch {want} under relay-6"
                    );
                    if followed(ra[x].1, &self.commits_a[y], &ra[x].0) != want {
                        rule_a_differs += 1;
                    }
                    reads += 1;
                }
            }
            (reads, rule_a_differs, gained, rule_a_gains_elsewhere)
        }
    }

    /// Every order of `seals` seals and `seals` openings of the peer's
    /// records at one end: `true` is a seal.
    fn local_orders(seals: usize) -> Vec<Vec<bool>> {
        let n = 2 * seals;
        (0u32..1 << n)
            .filter(|m| m.count_ones() as usize == seals)
            .map(|m| (0..n).map(|b| m >> b & 1 == 1).collect())
            .collect()
    }

    /// One order of the events of both ends that gives each end its local
    /// order (`local_orders`), if the two are consistent: an end opens the
    /// peer's k-th record only after the peer sealed it. Each event is
    /// (a seal, the end): a seal by that end, or the delivery of that end's
    /// oldest record in flight. Every interleaving of the two ends' events
    /// gives each end one of these pairs of local orders, and each end's
    /// state depends only on its own, so running one interleaving per pair
    /// covers them all.
    fn interleave(orders: [&[bool]; 2]) -> Option<Vec<(bool, usize)>> {
        let (mut at, mut sealed, mut opened) = ([0usize; 2], [0usize; 2], [0usize; 2]);
        let mut events = Vec::new();
        loop {
            let mut moved = false;
            for e in 0..2 {
                while at[e] < orders[e].len() {
                    if orders[e][at[e]] {
                        events.push((true, e));
                        sealed[e] += 1;
                    } else {
                        let p = 1 - e;
                        if opened[p] == sealed[p] {
                            break;
                        }
                        events.push((false, p));
                        opened[p] += 1;
                    }
                    at[e] += 1;
                    moved = true;
                }
            }
            if at[0] == orders[0].len() && at[1] == orders[1].len() {
                return Some(events);
            }
            if !moved {
                return None;
            }
        }
    }

    /// G2-4b. The code itself, with real ML-KEM, on the event alphabet of
    /// G2-4a (seal; deliver one record), to a smaller bound: every pair of
    /// local orders of three seals and three openings at each end that the
    /// two ends can produce, for the five epoch shapes, each run under
    /// `Lockstep`, which checks after every event that the code's offer
    /// accounting, in order, is the model's, and that the two ends' epoch
    /// keys agree; so the k-th COMMIT with the KEM flag in a direction uses
    /// the k-th valid offer, whatever crosses what. Each run also checks
    /// healing against `relay-6` (G2-9), that no change `relay-6` would
    /// have made fresh goes without fresh ML-KEM material here, and that
    /// every change fresh here and not under `relay-6` is an epoch 1 to 2
    /// change in "offer first" (claim 11). The bound was chosen by
    /// measuring the run time of the unoptimised test build. Reports the
    /// corners it reached, and asserts the first five. "A COMMIT sealed
    /// while a replacement is in flight" is a property of the global order,
    /// not of either end's: the one interleaving run per pair of local orders
    /// runs each end's events as early as its order allows, which puts such a
    /// COMMIT before the replacement is sealed, so it is reached 0 times
    /// here; any other interleaving of the same pair gives each end the same
    /// state, so the checks above cover it, and G2-4a reaches it.
    #[test]
    fn the_kth_kem_commit_uses_the_kth_valid_offer_under_crossing() {
        const SEALS: usize = 3;
        let started = Instant::now();
        let orders = local_orders(SEALS);
        let mut corners = offer_model::Corners::default();
        let (mut runs, mut reads, mut gained, mut rule_a_elsewhere) = (0, 0, 0, 0);
        for rpe in EPOCH_SHAPES {
            for a in &orders {
                for b in &orders {
                    let Some(events) = interleave([a, b]) else {
                        continue;
                    };
                    let mut run = Lockstep::new(rpe);
                    for (n, &(seal, e)) in events.iter().enumerate() {
                        let what = format!("epochs {rpe:?}, events {events:?}, event {n}");
                        if seal {
                            run.seal(e, 1 + n, &what);
                        } else {
                            run.deliver(e, &what);
                        }
                    }
                    let (r, _, g, e) =
                        run.check_healing(&format!("epochs {rpe:?}, events {events:?}"));
                    reads += r;
                    gained += g;
                    rule_a_elsewhere += e;
                    corners.add(&run.corners);
                    runs += 1;
                }
            }
        }
        println!(
            "G2-4b: {runs} runs of {SEALS} seals per end, {reads} reads, {gained} COMMITs fresh \
             here and not under relay-6, none the other way, {rule_a_elsewhere} COMMITs rule (a) \
             would have made fresh elsewhere, corners {corners:?}, took {:?}",
            started.elapsed()
        );
        assert!(
            gained > 0,
            "the epoch 1 to 2 change in \"offer first\" is reached"
        );
        assert!(
            rule_a_elsewhere > 0,
            "rule (a) gains fresh changes other than the epoch 1 to 2 change in \"offer \
             first\", and the check must see one somewhere, or it proves nothing"
        );
        for (corner, count) in &corners.all()[..5] {
            assert!(*count > 0, "the runs never reached: {corner}");
        }
    }

    /// G2-9. Healing is `relay-6`'s (claim 9): in the scripts of G2-2 (the
    /// three orderings of the main script and the two corner scripts), after
    /// every event, a passive follower who read an end's memory (the keys
    /// behind its valid offers and its receiving epoch key) follows the
    /// peer's direction exactly as far as under `relay-6` for the same
    /// events (`Lockstep::check_healing`, which G2-4b runs too), and every
    /// change `relay-6` makes fresh is fresh here too, and the only changes
    /// added are epoch 1 to 2 changes in "offer first" (claim 11). Positive
    /// controls: under rule (a), which keeps the spare, the follower gets
    /// another depth at some of the same reads; and some change is fresh
    /// here and not under `relay-6` (in "offer first", B's epoch 1 to 2
    /// change).
    #[test]
    fn healing_follows_relay6() {
        let scripts = [
            ("CommitFirst", script(Opening::CommitFirst)),
            ("OfferFirst", script(Opening::OfferFirst)),
            (
                "OfferBeforeFirstBoundary",
                script(Opening::OfferBeforeFirstBoundary),
            ),
            ("a slot due at a COMMIT", script_slot_due_at_a_commit()),
            (
                "two COMMITs sharing a slot",
                script_two_commits_share_a_slot(),
            ),
        ];
        let (mut reads, mut rule_a_differs, mut gained) = (0, 0, 0);
        for (name, steps) in &scripts {
            let mut run = Lockstep::new([3, 3]);
            for (n, step) in steps.iter().enumerate() {
                let what = format!("{name}, step {n} {step:?}");
                match *step {
                    Step::Open(e) => run.seal(e as usize, 0, &what),
                    Step::Send(e, len) => run.seal(e as usize, len, &what),
                    Step::Deliver(e) => {
                        while !run.flight[e as usize].is_empty() {
                            run.deliver(e as usize, &what);
                        }
                    }
                }
            }
            let (r, d, g, _) = run.check_healing(name);
            reads += r;
            rule_a_differs += d;
            gained += g;
        }
        assert!(reads > 100, "{reads} reads");
        // OfferFirst: B's epoch 1 to 2 change, which relay-6 sealed without
        // ML-KEM material.
        assert!(gained > 0, "no change fresh here and not under relay-6");
        assert!(
            rule_a_differs > 0,
            "rule (a) heals otherwise than relay-6, and the follower must see it somewhere, or \
             the comparison proves nothing"
        );
    }

    /// (key generations, encapsulations, decapsulations) from `before` to
    /// `after`.
    fn ml_kem_delta(before: (u32, u32, u32), after: (u32, u32, u32)) -> (u32, u32, u32) {
        (after.0 - before.0, after.1 - before.1, after.2 - before.2)
    }

    /// The two offers of a first data record's body: the first, the spare.
    fn two_offers(body: &[u8]) -> (&[u8], &[u8]) {
        assert_eq!(body[0], REC_DATA_TWO_OFFERS, "a first data record");
        body[1..1 + 2 * OFFER_SLOT_LEN].split_at(OFFER_SLOT_LEN)
    }

    /// G2-1. Under Off, Preferred and Required, the first data record has
    /// the type with two offers, two different offers, and 2,368 bytes of
    /// control area; its counters read two offers and no empty slot; it
    /// costs two key generations, at the ML-KEM primitives too. Its sender
    /// keeps both keys, in slot order, or only the first if it had already
    /// opened the peer's opening COMMIT without the KEM flag; and the peer,
    /// which sealed its own opening COMMIT first, keeps only the first offer.
    #[test]
    fn the_first_data_record_carries_two_offers() {
        use crate::crypto::ml_kem_calls;
        use PhysicalKeyPolicy::{Off, Preferred, Required};
        for policy in [Off, Preferred, Required] {
            for opened_first in [false, true] {
                let what =
                    format!("{policy:?}, peer's opening COMMIT opened first: {opened_first}");
                let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
                if policy != Off {
                    let (end_a, end_b) = simulated_link(8);
                    attach(&a_send, end_a, policy);
                    attach(&b_send, end_b, policy);
                }
                opening(&mut a_send, &mut b_recv);
                let b_open = b_send.seal_opening_commit().unwrap();
                if opened_first {
                    a_recv.open(&b_open).unwrap();
                }
                let key = a_send.key;
                let (ops, calls) = (a_send.ml_kem_operations(), ml_kem_calls::so_far());
                let r = a_send.seal(b"first").unwrap();
                assert_eq!(
                    r.len(),
                    33 + 2 * OFFER_SLOT_LEN + padded_data_len(5),
                    "{what}"
                );
                assert_eq!(r.len(), 2_657, "{what}");
                let body = decrypt_body(&key, &r);
                let (first, spare) = two_offers(&body);
                assert!(first != spare, "{what}: two different offers");
                assert!(!all_zero(first) && !all_zero(spare), "{what}: both real");
                assert_eq!(a_send.offer_slots_sent(), (2, 0), "{what}");
                assert_eq!(
                    ml_kem_delta(ops, a_send.ml_kem_operations()),
                    (2, 0, 0),
                    "{what}: two key generations"
                );
                assert_eq!(
                    ml_kem_delta(calls, ml_kem_calls::so_far()),
                    (2, 0, 0),
                    "{what}: the same at the primitives"
                );
                {
                    let link = a_send.lock_link();
                    let held: Vec<&[u8]> = link.my_offers.iter().map(|k| &k.ek_bytes[..]).collect();
                    if opened_first {
                        assert!(held == [first], "{what}: the first offer's key only");
                    } else {
                        assert!(held == [first, spare], "{what}: both keys, in slot order");
                    }
                }
                assert_eq!(b_recv.open(&r).unwrap(), b"first");
                assert!(
                    b_send
                        .lock_link()
                        .peer_offers
                        .iter()
                        .map(|(_, ek)| ek)
                        .eq([first.to_vec()].iter()),
                    "{what}: B sealed its opening COMMIT first, so it keeps the first offer only"
                );
                if !opened_first {
                    // B's opening COMMIT had no offer to use: the spare is void.
                    a_recv.open(&b_open).unwrap();
                    let link = a_send.lock_link();
                    assert_eq!(link.my_offers.len(), 1, "{what}");
                    assert!(link.my_offers[0].ek_bytes == first, "{what}");
                }
            }
        }
    }

    /// Each end's receiving key is its peer's sending key, in each direction
    /// whose two ends are in the same epoch.
    fn assert_in_step(
        a: &(DirectionalCipher, DirectionalCipher),
        b: &(DirectionalCipher, DirectionalCipher),
        what: &str,
    ) {
        for (way, send, recv) in [("A to B", &a.0, &b.1), ("B to A", &b.0, &a.1)] {
            if send.epoch() == recv.epoch() {
                assert!(
                    send.key == recv.key,
                    "{what}: {way}: the two ends' keys differ"
                );
            }
        }
    }

    /// G2-3. The epoch 1 to 2 change gets fresh ML-KEM material in both
    /// outcomes of the opening race (claim 5), under Off to keep physical
    /// keys out. A offers; B commits, one record per epoch, so every record
    /// of B's after its opening COMMIT is a COMMIT.
    ///
    /// - "Offer first": B opens A's first data record before sealing its
    ///   opening COMMIT, which then uses A's first offer, and B's epoch 1 to
    ///   2 COMMIT uses the spare (`relay-6` had nothing there). A then owes,
    ///   and its next data record's slot holds an offer.
    /// - "COMMIT first": B seals its opening COMMIT first, without ML-KEM
    ///   material, and keeps only A's first offer; A, on opening it, wipes
    ///   the spare's key and holds one. B's epoch 1 to 2 COMMIT uses the
    ///   first offer, and A's next data record's slot holds an offer, as in
    ///   `relay-6`. Under rule (a), which keeps the spare, it would be empty.
    ///
    /// In both, B's next COMMIT uses that new offer, and both ends' keys
    /// agree after every step.
    #[test]
    fn the_first_scheduled_change_is_fresh_in_both_race_outcomes() {
        use crate::crypto::kem_keys;
        for offer_first in [true, false] {
            let what = if offer_first {
                "offer first"
            } else {
                "COMMIT first"
            };
            let ((a_send, a_recv), (mut b_send, b_recv)) = full_duplex_pair(4);
            b_send.records_per_epoch = 1;
            let (mut a, mut b) = ((a_send, a_recv), (b_send, b_recv));
            let a0 = a.0.seal_opening_commit().unwrap();
            let f = a.0.seal(b"F").unwrap();
            let [first, spare] = a.0.made_keys[..] else {
                panic!("{what}: two keys made");
            };
            let b0 = if offer_first {
                b.1.open(&a0).unwrap();
                b.1.open(&f).unwrap();
                assert_eq!(b.0.lock_link().peer_offers.len(), 2, "{what}: B holds both");
                let b0 = b.0.seal_opening_commit().unwrap();
                assert_eq!(
                    b.0.last_ratchet_inputs(),
                    (true, false),
                    "{what}: the opening COMMIT carries ML-KEM material"
                );
                b0
            } else {
                let b0 = b.0.seal_opening_commit().unwrap();
                assert_eq!(b.0.last_ratchet_inputs(), (false, false), "{what}");
                b.1.open(&a0).unwrap();
                b.1.open(&f).unwrap();
                assert_eq!(
                    b.0.lock_link().peer_offers.len(),
                    1,
                    "{what}: B keeps the first offer only"
                );
                b0
            };
            assert_in_step(&a, &b, what);
            assert!(
                kem_keys::is_live(spare),
                "{what}: the spare's key held so far"
            );
            a.1.open(&b0).unwrap();
            assert_in_step(&a, &b, what);
            {
                let link = a.0.lock_link();
                assert_eq!(link.my_offers.len(), 1, "{what}: A holds one key");
                assert!(!link.offer_owed, "{what}: nothing owed yet");
            }
            if offer_first {
                assert!(
                    !kem_keys::is_live(first),
                    "{what}: the first offer's key used"
                );
                assert!(kem_keys::is_live(spare), "{what}: the spare stays valid");
            } else {
                assert!(
                    kem_keys::is_live(first),
                    "{what}: the first offer's key held"
                );
                assert!(!kem_keys::is_live(spare), "{what}: the spare's key wiped");
            }

            // B's epoch 1 to 2 COMMIT.
            let b1 = b.0.seal(b"B1").unwrap();
            assert_eq!(b.0.epoch(), 2);
            assert_eq!(
                b.0.last_ratchet_inputs(),
                (true, false),
                "{what}: the epoch 1 to 2 change carries ML-KEM material"
            );
            a.1.open(&b1).unwrap();
            assert_in_step(&a, &b, what);
            assert_eq!(a.1.last_ratchet_inputs(), (true, false), "{what}");
            {
                let link = a.0.lock_link();
                assert!(
                    link.my_offers.is_empty() && link.offer_owed,
                    "{what}: A owes"
                );
            }
            assert!(
                !kem_keys::is_live(first) && !kem_keys::is_live(spare),
                "{what}"
            );

            // A's second record with a slot: it holds an offer.
            let key = a.0.key;
            let r = a.0.seal(b"second").unwrap();
            assert_eq!(
                decrypt_body(&key, &r)[0],
                REC_DATA_OFFER,
                "{what}: the slot holds an offer"
            );
            assert_eq!(a.0.offer_slots_sent(), (3, 0), "{what}");
            b.1.open(&r).unwrap();
            assert_in_step(&a, &b, what);

            // B's next COMMIT uses it, and A decapsulates under its key.
            let b2 = b.0.seal(b"B2").unwrap();
            assert_eq!(b.0.last_ratchet_inputs(), (true, false), "{what}");
            a.1.open(&b2).unwrap();
            assert_in_step(&a, &b, what);
            assert_eq!(
                a.1.ratchet_counts().0,
                if offer_first { 3 } else { 2 },
                "{what}"
            );
        }
    }

    /// G2-11. Offers are used oldest first, at both ends. After A's first
    /// data record opens at B, the front of B's queue is the first slot's
    /// offer, then the spare. In "offer first", once B's opening COMMIT used
    /// the first offer, the offer left at B and the key left at A both
    /// belong to the second slot. Every key-agreement test passes with
    /// "newest first at both ends"; this one does not.
    #[test]
    fn offers_are_used_oldest_first() {
        use crate::crypto::kem_keys;
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
        let a0 = a_send.seal_opening_commit().unwrap();
        let key = a_send.key;
        let f = a_send.seal(b"F").unwrap();
        let body = decrypt_body(&key, &f);
        let (first, spare) = two_offers(&body);
        {
            let link = a_send.lock_link();
            let held: Vec<&[u8]> = link.my_offers.iter().map(|k| &k.ek_bytes[..]).collect();
            assert!(held == [first, spare], "A's keys, in slot order");
        }
        b_recv.open(&a0).unwrap();
        b_recv.open(&f).unwrap();
        {
            let link = b_send.lock_link();
            let held: Vec<&[u8]> = link
                .peer_offers
                .iter()
                .map(|(_, ek)| ek)
                .map(|o| &o[..])
                .collect();
            assert!(
                held == [first, spare],
                "B's queue: the first slot's offer in front"
            );
        }
        let b0 = b_send.seal_opening_commit().unwrap();
        assert_eq!(b_send.last_ratchet_inputs(), (true, false), "offer first");
        {
            let link = b_send.lock_link();
            assert!(
                link.peer_offers
                    .iter()
                    .map(|(_, ek)| ek)
                    .eq([spare.to_vec()].iter()),
                "the offer left at B is the second slot's"
            );
        }
        a_recv.open(&b0).unwrap();
        {
            let link = a_send.lock_link();
            assert_eq!(link.my_offers.len(), 1);
            assert!(
                link.my_offers[0].ek_bytes == spare,
                "the key left at A is the second slot's"
            );
        }
        let [first_key, spare_key] = a_send.made_keys[..] else {
            panic!("two keys made");
        };
        assert!(!kem_keys::is_live(first_key) && kem_keys::is_live(spare_key));
        assert!(a_recv.key == b_send.key, "the keys agree");
    }

    /// G2-5. A receiver refuses a record that breaks the slot schedule (R1
    /// to R4, sealed by a forger holding the epoch key), before using any of
    /// it: each refusal leaves the epoch, the counter, both queues, the first
    /// data record mark and the physical key source as they were, stops
    /// nothing, and the genuine record at that place still opens.
    ///
    /// - R2: a first data record without two offers (`0x30`, `0x31`,
    ///   `0x32`).
    /// - R1: a record with two offers after the first data record.
    /// - R3: an offer that would make B hold a third valid offer of A's (B
    ///   opened A's first data record before sealing its opening COMMIT, so
    ///   it holds two).
    /// - R4: a COMMIT with the KEM flag when B has no valid offer
    ///   outstanding (also `a_commit_against_no_offer_is_refused`).
    #[test]
    fn records_that_break_the_slot_schedule_are_refused() {
        /// What must not move at B.
        #[derive(PartialEq)]
        struct State {
            epoch: u32,
            counter: u64,
            opened_first_data: bool,
            stopped: bool,
            peer_offers: Vec<Vec<u8>>,
            my_offers: Vec<Vec<u8>>,
            owed_and_due: (bool, bool),
            source_keys: usize,
        }
        fn state(b_recv: &DirectionalCipher, end_b: &SimEnd) -> State {
            let link = b_recv.lock_link();
            State {
                epoch: b_recv.epoch(),
                counter: b_recv.nonce_counter(),
                opened_first_data: b_recv.opened_first_data,
                stopped: b_recv.stopped,
                peer_offers: link.peer_offers.iter().map(|(_, ek)| ek).cloned().collect(),
                my_offers: link.my_offers.iter().map(|k| k.ek_bytes.clone()).collect(),
                owed_and_due: (link.offer_owed, link.slot_due),
                source_keys: end_b.theirs.lock().unwrap().len(),
            }
        }
        /// A forger at A's next place, holding A's epoch key.
        fn forger(a_send: &DirectionalCipher) -> DirectionalCipher {
            let mut f =
                DirectionalCipher::new(&a_send.key, RekeyLink::new().expect("link"), Role::Sending);
            f.set_position(a_send.epoch(), a_send.nonce_counter());
            f
        }
        let offer = vec![5u8; OFFER_SLOT_LEN];
        let ct = vec![6u8; ML_KEM_768_CT_LEN];
        for rule in ["R2", "R1", "R3", "R4"] {
            let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
            let (end_a, end_b) = simulated_link(8);
            attach(&a_send, end_a, PhysicalKeyPolicy::Preferred);
            attach(&b_send, end_b.clone(), PhysicalKeyPolicy::Preferred);
            let a0 = a_send.seal_opening_commit().unwrap();
            let bodies: Vec<Vec<u8>> = match rule {
                "R2" => {
                    b_recv.open(&a0).unwrap();
                    vec![
                        body_of(REC_DATA, &[], b"x"),
                        body_of(REC_DATA_EMPTY_SLOT, &[0u8; OFFER_SLOT_LEN], b"x"),
                        body_of(REC_DATA_OFFER, &offer, b"x"),
                    ]
                }
                "R1" => {
                    // B seals its opening COMMIT first, so it keeps only A's
                    // first offer, and a second record with two offers would
                    // add one valid offer, not two: R3 would let it through,
                    // and only R1 refuses it.
                    b_send.seal_opening_commit().unwrap();
                    b_recv.open(&a0).unwrap();
                    b_recv.open(&a_send.seal(b"F").unwrap()).unwrap();
                    assert_eq!(b_send.lock_link().peer_offers.len(), 1, "B holds one");
                    vec![body_of(
                        REC_DATA_TWO_OFFERS,
                        &[offer.clone(), offer.clone()].concat(),
                        b"x",
                    )]
                }
                "R3" => {
                    b_recv.open(&a0).unwrap();
                    b_recv.open(&a_send.seal(b"F").unwrap()).unwrap();
                    assert_eq!(b_send.lock_link().peer_offers.len(), 2, "B holds two");
                    vec![body_of(REC_DATA_OFFER, &offer, b"x")]
                }
                _ => {
                    b_recv.open(&a0).unwrap();
                    // B's own first data record is not sealed: no offer of B's
                    // is outstanding.
                    let b0 = b_send.seal_opening_commit().unwrap();
                    a_recv.open(&b0).unwrap();
                    assert!(b_send.lock_link().my_offers.is_empty());
                    vec![commit_body(Some(&ct), None, b"")]
                }
            };
            for body in bodies {
                let what = format!("{rule}, type {:#04x}", body[0]);
                let before = state(&b_recv, &end_b);
                let r = seal_raw(&mut forger(&a_send), &body);
                let err = b_recv.open(&r).unwrap_err().to_string();
                assert!(err.contains(&format!("({rule})")), "{what}: got: {err}");
                assert!(state(&b_recv, &end_b) == before, "{what}: something moved");
            }
            // The genuine record at that place still opens.
            let r = a_send.seal(b"genuine").unwrap();
            assert_eq!(b_recv.open(&r).expect(rule), b"genuine", "{rule}");
        }
    }

    /// G2-7. A test-only count of `EphemeralKemKey` creations and drops
    /// (`crypto::kem_keys`, per key by serial number, so the tests running in
    /// parallel do not disturb it) shows each key behind an offer dropped,
    /// and so wiped: once a void spare is known, one drop (the spare's);
    /// once both first offers are used ("offer first"), the queue empty and
    /// two drops; once the receiving direction stops (a late refusal) or is
    /// dropped with offers outstanding, the queue empty and every key
    /// dropped, the debt cleared, a later slot sent as zeros and a first data
    /// record sealed after it keeping neither key; once the receiving
    /// direction stops at any lock step of a seal whose slot holds an owed
    /// offer, no key kept; and at the session's end, every key it made
    /// dropped. Not a memory-forensics test: the wipe is
    /// `paraxiom_pqc`'s, and a compile-time check below pins that the handle
    /// that holds the key is `ZeroizeOnDrop` (`src/provider.rs` pins that the
    /// key type behind the handle is).
    #[test]
    fn offer_keys_are_dropped_when_used_voided_stopped_and_at_session_end() {
        use crate::crypto::kem_keys::{is_live, totals};
        fn wiped_on_drop<T: zeroize::ZeroizeOnDrop>() {}
        wiped_on_drop::<crate::provider::KemKeyHandle>();
        let made_before = totals().0;

        // A void spare: one drop.
        {
            let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
            opening(&mut a_send, &mut b_recv);
            let b0 = b_send.seal_opening_commit().unwrap();
            a_send.seal(b"F").unwrap();
            let [first, spare] = a_send.made_keys[..] else {
                panic!("two keys");
            };
            assert!(is_live(first) && is_live(spare));
            a_recv.open(&b0).unwrap();
            assert!(is_live(first) && !is_live(spare), "one drop: the spare's");
            assert_eq!(a_send.lock_link().my_offers.len(), 1);
        }

        // "Offer first": both first offers used, two drops.
        {
            let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
            b_send.records_per_epoch = 1;
            let a0 = a_send.seal_opening_commit().unwrap();
            let f = a_send.seal(b"F").unwrap();
            b_recv.open(&a0).unwrap();
            b_recv.open(&f).unwrap();
            let [first, spare] = a_send.made_keys[..] else {
                panic!("two keys");
            };
            a_recv.open(&b_send.seal_opening_commit().unwrap()).unwrap();
            a_recv.open(&b_send.seal(b"B1").unwrap()).unwrap();
            assert!(
                a_send.lock_link().my_offers.is_empty(),
                "the queue is empty"
            );
            assert!(!is_live(first) && !is_live(spare), "two drops");
        }

        // The receiving direction stops after a late refusal, owing an offer:
        // B holds both its first offers, A's opening COMMIT uses the first
        // and A's next COMMIT the spare, and that next COMMIT names a
        // physical key B's source does not hold. Its checks took the spare's
        // key and made B owe an offer and a slot before the refusal.
        {
            let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
            a_send.records_per_epoch = 2;
            let (end_a, end_b) = simulated_link(4);
            attach(&a_send, end_a, PhysicalKeyPolicy::Preferred);
            attach(&b_send, end_b.clone(), PhysicalKeyPolicy::Preferred);
            let b0 = b_send.seal_opening_commit().unwrap();
            let bf = b_send.seal(b"F").unwrap();
            a_recv.open(&b0).unwrap();
            a_recv.open(&bf).unwrap();
            let [first, spare] = b_send.made_keys[..] else {
                panic!("two keys");
            };
            assert_eq!(b_send.lock_link().my_offers.len(), 2, "B holds both");
            let a0 = a_send.seal_opening_commit().unwrap();
            b_recv.open(&a0).unwrap();
            assert!(
                !is_live(first) && is_live(spare),
                "the first used, the spare valid"
            );
            b_recv.open(&a_send.seal(b"F").unwrap()).unwrap();
            // A's next physical key, which B's source will not hold.
            end_b.theirs.lock().unwrap().pop_front().expect("a key");
            let a1 = a_send.seal(b"COMMIT").unwrap();
            assert_eq!(a_send.last_ratchet_inputs(), (true, true), "the spare used");
            let err = b_recv.open(&a1).unwrap_err();
            assert!(err.to_string().contains("does not hold"), "got: {err}");
            {
                let link = b_send.lock_link();
                assert!(link.receiving_stopped, "the receiving direction stopped");
                assert!(link.my_offers.is_empty(), "no key held");
                assert!(!link.offer_owed, "nothing owed any more");
                assert!(link.slot_due, "the refused COMMIT's slot is still due");
            }
            assert!(!is_live(spare), "the spare's key dropped at the stop");
            // That slot goes out as zeros, and its key is not kept.
            let key = b_send.key;
            let r = b_send.seal(b"after").unwrap();
            assert_eq!(decrypt_body(&key, &r)[0], REC_DATA_EMPTY_SLOT);
            assert!(b_send.lock_link().my_offers.is_empty());
            assert!(!is_live(*b_send.made_keys.last().expect("a slot key")));
        }

        // A first data record sealed after the receiving direction stopped:
        // two real offers on the wire, neither key kept.
        {
            let ((_a_send, _a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(2);
            b_send.seal_opening_commit().unwrap();
            b_recv.stopped = true;
            b_recv.lock_link().stop_receiving();
            let key = b_send.key;
            let r = b_send.seal(b"F").unwrap();
            let body = decrypt_body(&key, &r);
            let (first, spare) = two_offers(&body);
            assert!(!all_zero(first) && !all_zero(spare) && first != spare);
            assert!(b_send.lock_link().my_offers.is_empty());
            assert!(
                b_send.made_keys.iter().all(|s| !is_live(*s)),
                "neither key kept"
            );
        }

        // The receiving direction dropped with offers outstanding.
        {
            let ((_a_send, _a_recv), (mut b_send, b_recv)) = full_duplex_pair(2);
            b_send.seal_opening_commit().unwrap();
            b_send.seal(b"F").unwrap();
            assert_eq!(b_send.lock_link().my_offers.len(), 2);
            drop(b_recv);
            {
                let link = b_send.lock_link();
                assert!(link.receiving_stopped && link.my_offers.is_empty() && !link.offer_owed);
            }
            assert!(
                b_send.made_keys.iter().all(|s| !is_live(*s)),
                "both keys dropped"
            );
        }

        // A later slot sealed while the receiving direction stops: B owes an
        // offer and a slot is due (A's two COMMITs used B's first offer and
        // its spare), and B's receiving cipher is dropped, as `splice` drops
        // it when its receiving task ends, before each of the seal's
        // acquisitions of the link lock in turn, and once after the seal. In
        // every case B keeps no key from the stop on, and the slot goes out
        // either as zeros (the stop came before the seal found the offer
        // owed) or holding a real offer whose key is gone (it came after),
        // in a record of the same size.
        {
            let mut kinds = std::collections::BTreeSet::new();
            let mut sizes = std::collections::BTreeSet::new();
            let mut at = 1;
            loop {
                let what = format!("the stop at lock step {at} of B's seal");
                let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
                a_send.records_per_epoch = 2;
                let b0 = b_send.seal_opening_commit().unwrap();
                let bf = b_send.seal(b"F").unwrap();
                a_recv.open(&b0).unwrap();
                a_recv.open(&bf).unwrap();
                b_recv.open(&a_send.seal_opening_commit().unwrap()).unwrap();
                b_recv.open(&a_send.seal(b"F").unwrap()).unwrap();
                b_recv.open(&a_send.seal(b"COMMIT").unwrap()).unwrap();
                assert_eq!(
                    a_send.ratchet_counts().0,
                    2,
                    "{what}: both of B's first offers used"
                );
                {
                    let link = b_send.lock_link();
                    assert!(
                        link.my_offers.is_empty() && link.offer_owed && link.slot_due,
                        "{what}: B owes an offer, in a slot now due"
                    );
                }
                let key = b_send.key;
                let (sealed, held) =
                    at_lock_step(at, || b_send.seal(b"after"), move || drop(b_recv));
                let r = sealed.expect("B's record");
                {
                    let link = b_send.lock_link();
                    assert!(
                        link.receiving_stopped,
                        "{what}: the receiving direction stopped"
                    );
                    assert!(link.my_offers.is_empty(), "{what}: no key kept");
                }
                assert!(
                    b_send.made_keys.iter().all(|s| !is_live(*s)),
                    "{what}: every key B made for its slots is dropped"
                );
                let body = decrypt_body(&key, &r);
                assert!(
                    [REC_DATA_EMPTY_SLOT, REC_DATA_OFFER].contains(&body[0]),
                    "{what}: a slot"
                );
                if body[0] == REC_DATA_EMPTY_SLOT {
                    assert!(all_zero(&body[1..1 + OFFER_SLOT_LEN]), "{what}: zeros");
                }
                kinds.insert(body[0]);
                sizes.insert(r.len());
                if !held {
                    break;
                }
                at += 1;
            }
            assert!(at > 1, "the seal was held at one lock step at least");
            println!(
                "G2-7: the stop at each of the seal's {} lock steps, then after it",
                at - 1
            );
            assert_eq!(
                kinds,
                [REC_DATA_EMPTY_SLOT, REC_DATA_OFFER].into(),
                "the stop came before and after the seal found the offer owed"
            );
            assert_eq!(sizes.len(), 1, "one record size: {sizes:?}");
        }

        // At the session's end every key it made is dropped, whatever was
        // held: a run of G2-4b's kind, with replacements.
        {
            let mut run = Lockstep::new([2, 2]);
            for (n, (seal, e)) in [
                (true, 0),
                (true, 0),
                (true, 1),
                (false, 0),
                (false, 0),
                (true, 1),
                (false, 1),
                (false, 1),
                (true, 0),
                (true, 1),
                (false, 1),
                (true, 0),
                (true, 0),
                (true, 1),
            ]
            .into_iter()
            .enumerate()
            {
                let what = format!("event {n}");
                if seal {
                    run.seal(e, n, &what);
                } else {
                    run.deliver(e, &what);
                }
            }
            let made: Vec<u64> = run
                .ends
                .iter()
                .flat_map(|(s, _)| s.made_keys.clone())
                .collect();
            assert!(made.len() >= 4, "{made:?}");
            assert!(
                made.iter().any(|s| is_live(*s)),
                "some keys held mid-session"
            );
            drop(run);
            assert!(
                made.iter().all(|s| !is_live(*s)),
                "every key dropped at the end"
            );
        }
        assert!(totals().0 > made_before);
    }

    /// G2-10. A direction stops after an error that came once it had changed
    /// the offer accounting for a record (`RekeyLink`, "Stopping").
    ///
    /// - Open side: B holds both of its first offers ("offer first" in A's
    ///   direction, so A's opening COMMIT uses B's first offer). That COMMIT
    ///   names a physical key B's source does not hold yet: refused in
    ///   `finish_open`, after the key behind B's first offer was taken. Then
    ///   the source learns the key, and the same record is opened again:
    ///   refused with "stopped", and no decapsulation runs. Without the stop,
    ///   it would take the key behind the spare and decapsulate a ciphertext
    ///   made for the first offer: no error, and the two ends would part.
    ///   The stop also wiped B's offer keys.
    /// - Seal side: a test hook makes the encapsulation fail after the
    ///   opening COMMIT took A's oldest offer of B's; the next seal fails
    ///   with "stopped", and takes no other offer.
    /// - Early refusals do not stop a direction: G2-5 and the refusal tests.
    #[test]
    fn a_direction_stops_after_a_late_error() {
        use crate::crypto::{kem_keys::is_live, ml_kem_calls};
        // The open side.
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
        let (end_a, end_b) = simulated_link(4);
        attach(&a_send, end_a, PhysicalKeyPolicy::Preferred);
        attach(&b_send, end_b.clone(), PhysicalKeyPolicy::Preferred);
        let b0 = b_send.seal_opening_commit().unwrap();
        let bf = b_send.seal(b"F").unwrap();
        a_recv.open(&b0).unwrap();
        a_recv.open(&bf).unwrap();
        let [first, spare] = b_send.made_keys[..] else {
            panic!("two keys");
        };
        // A's next key, which B's source will not hold yet.
        let held_back = end_b.theirs.lock().unwrap().pop_front().expect("a key");
        let a0 = a_send.seal_opening_commit().unwrap();
        assert_eq!(
            a_send.last_ratchet_inputs(),
            (true, true),
            "B's first offer used"
        );
        let err = b_recv.open(&a0).unwrap_err();
        assert!(err.to_string().contains("does not hold"), "got: {err}");
        assert_eq!((b_recv.epoch(), b_recv.nonce_counter()), (0, 0));
        // The source learns the key, and the same record is opened again.
        // Without the stop this would open, under the spare's key: no
        // error, and the two ends would part.
        end_b.theirs.lock().unwrap().push_front(held_back);
        let (ops, calls) = (b_recv.ml_kem_operations(), ml_kem_calls::so_far());
        let taken = end_b.taken.lock().unwrap().len();
        let err = b_recv.open(&a0).unwrap_err();
        assert!(err.to_string().contains("stopped"), "got: {err}");
        assert_eq!(b_recv.ml_kem_operations(), ops, "no decapsulation");
        assert_eq!(
            ml_kem_calls::so_far(),
            calls,
            "none at the primitives either"
        );
        assert_eq!(end_b.taken.lock().unwrap().len(), taken, "no key taken");
        assert_eq!((b_recv.epoch(), b_recv.nonce_counter()), (0, 0));
        // The stop also wiped B's offer keys.
        assert!(b_recv.stopped);
        assert!(
            b_send.lock_link().my_offers.is_empty(),
            "B's offer keys wiped"
        );
        assert!(!is_live(first) && !is_live(spare));

        // The seal side.
        let ((mut a_send, mut a_recv), (mut b_send, _b_recv)) = full_duplex_pair(4);
        let b0 = b_send.seal_opening_commit().unwrap();
        let bf = b_send.seal(b"F").unwrap();
        a_recv.open(&b0).unwrap();
        a_recv.open(&bf).unwrap();
        assert_eq!(a_send.lock_link().peer_offers.len(), 2);
        a_send.fail_next_encapsulation = true;
        let err = a_send.seal_opening_commit().unwrap_err();
        assert!(
            err.to_string().contains("encapsulation failed"),
            "got: {err}"
        );
        assert_eq!(
            a_send.lock_link().peer_offers.len(),
            1,
            "the oldest was taken"
        );
        // Without the stop, the retry would take the spare and seal the
        // opening COMMIT to it, while B decapsulates under its first offer.
        for (what, retry) in [
            ("the opening COMMIT again", a_send.seal_opening_commit()),
            ("data", a_send.seal(b"x")),
        ] {
            let err = retry.unwrap_err();
            assert!(err.to_string().contains("stopped"), "{what}: got: {err}");
        }
        assert!(a_send.stopped);
        assert_eq!(
            a_send.lock_link().peer_offers.len(),
            1,
            "no other offer taken"
        );
        assert_eq!((a_send.epoch(), a_send.nonce_counter()), (0, 0));
    }

    /// Run `op` on a thread of its own, held just before its `at`-th
    /// acquisition of the link lock (`lock_steps`, counted from 1), and run
    /// `other` on this thread while `op` is held there, or once `op` has
    /// returned, if it took the lock fewer times than that. Returns what
    /// `op` returned, and whether it was held.
    fn at_lock_step<R: Send>(
        at: usize,
        op: impl FnOnce() -> R + Send,
        other: impl FnOnce(),
    ) -> (R, bool) {
        use std::sync::mpsc::{channel, RecvTimeoutError};
        let (reached, wait) = channel();
        let (go, resume) = channel();
        std::thread::scope(|s| {
            let worker = s.spawn(move || {
                lock_steps::hold_at(at, reached, resume);
                let out = op();
                (out, lock_steps::release())
            });
            let held = match wait.recv_timeout(Duration::from_secs(10)) {
                Ok(()) => true,
                // The hold was dropped unused: `op` returned first.
                Err(RecvTimeoutError::Disconnected) => false,
                Err(RecvTimeoutError::Timeout) => {
                    panic!("lock step {at}: the operation was neither held nor done after 10 s")
                }
            };
            let (out, was_held) = if held {
                other();
                drop(go);
                worker.join().expect("the operation's thread")
            } else {
                let done = worker.join().expect("the operation's thread");
                other();
                done
            };
            assert_eq!(
                held, was_held,
                "lock step {at}: whether the operation was held"
            );
            (out, held)
        })
    }

    /// G2-12. The two decisions about the spare are each made in one
    /// critical section ([`RekeyLink`]): the other direction of the same end,
    /// acting on a second thread while a seal or an open is held, cannot
    /// split them.
    ///
    /// - A's first data record is held between its two key generations and
    ///   the critical section that keeps their keys (a test-only pause
    ///   point), while A's receiving side opens B's opening COMMIT, without
    ///   the KEM flag. After the seal goes on, A holds one key, and the
    ///   spare's was dropped.
    /// - B's opening COMMIT is held before the critical section that takes
    ///   B's oldest offer of A's (a test-only pause point), while B's
    ///   receiving side opens A's first data record. After it goes on, either
    ///   the COMMIT used A's first offer and B holds the spare, or it used
    ///   none and B holds the first offer only: never "no KEM flag" with two
    ///   offers held. And A, on opening it, agrees.
    /// - Then each of the four halves of the two decisions, the sealing and
    ///   the opening one of each, is held before every one of its
    ///   acquisitions of the link lock in turn (`lock_steps`), and once not
    ///   held at all, while the other half acts on this thread: so the other
    ///   half comes between any two critical sections of the half held, and
    ///   before and after all of them. Whatever the place, both ends keep
    ///   the same valid offers, and the spare's key is dropped exactly when
    ///   the spare is void. A pause point alone would miss a decision split
    ///   into two critical sections both after it; this does not, as long as
    ///   every acquisition goes through `lock_link`, the only place a seal
    ///   or an open takes the link lock. Each sweep also checks that the
    ///   other half came on both sides of the decision at least once.
    #[test]
    fn the_spare_decisions_are_atomic() {
        use crate::crypto::kem_keys::is_live;
        use std::sync::mpsc::channel;
        let hold = |c: &mut DirectionalCipher, at: PausePoint| {
            let (reached, wait) = channel();
            let (go, resume) = channel();
            c.pause = Some(Pause {
                at,
                reached,
                resume,
            });
            (wait, go)
        };

        // The first data record against the peer's opening COMMIT.
        let ((mut a_send, mut a_recv), (mut b_send, _b_recv)) = full_duplex_pair(4);
        let b0 = b_send.seal_opening_commit().unwrap();
        a_send.seal_opening_commit().unwrap();
        let (wait, go) = hold(&mut a_send, PausePoint::FirstRecordKeep);
        let sealed = std::thread::scope(|s| {
            let sealer = s.spawn(|| a_send.seal(b"F"));
            wait.recv_timeout(Duration::from_secs(10))
                .expect("the seal reaches the pause point");
            a_recv.open(&b0).expect("B's opening COMMIT opens");
            drop(go);
            sealer.join().expect("the sealer")
        });
        sealed.expect("A's first data record");
        let [first, spare] = a_send.made_keys[..] else {
            panic!("two keys");
        };
        assert_eq!(a_send.lock_link().my_offers.len(), 1, "A holds one key");
        assert!(
            is_live(first) && !is_live(spare),
            "the spare's key was dropped"
        );

        // The opening COMMIT against the peer's first data record.
        let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
        let a0 = a_send.seal_opening_commit().unwrap();
        let key = a_send.key;
        let f = a_send.seal(b"F").unwrap();
        let body = decrypt_body(&key, &f);
        let (first, spare) = two_offers(&body);
        b_recv.open(&a0).unwrap();
        let (wait, go) = hold(&mut b_send, PausePoint::OpeningTake);
        let b0 = std::thread::scope(|s| {
            let sealer = s.spawn(|| b_send.seal_opening_commit());
            wait.recv_timeout(Duration::from_secs(10))
                .expect("the seal reaches the pause point");
            b_recv.open(&f).expect("A's first data record opens");
            drop(go);
            sealer.join().expect("the sealer")
        })
        .expect("B's opening COMMIT");
        let kem = b_send.last_ratchet_inputs().0;
        {
            let link = b_send.lock_link();
            let held: Vec<&[u8]> = link
                .peer_offers
                .iter()
                .map(|(_, ek)| ek)
                .map(|o| &o[..])
                .collect();
            if kem {
                assert!(held == [spare], "used the first offer: B holds the spare");
            } else {
                assert!(held == [first], "used none: B holds the first offer only");
            }
        }
        a_recv.open(&b0).unwrap();
        let mine: Vec<Vec<u8>> = a_send
            .lock_link()
            .my_offers
            .iter()
            .map(|k| k.ek_bytes.clone())
            .collect();
        let theirs: Vec<Vec<u8>> = b_send
            .lock_link()
            .peer_offers
            .iter()
            .map(|(_, ek)| ek)
            .cloned()
            .collect();
        assert!(mine == theirs, "A's keys are B's offers of A's, in order");
        assert!(a_recv.key == b_send.key, "the keys agree");

        // The sweep, at the offering end A: sealing its first data record
        // (keeping the keys) against opening B's opening COMMIT without the
        // KEM flag (recording the flag and dropping the spare's key).
        for seal_held in [true, false] {
            let half = if seal_held {
                "A's first data record held"
            } else {
                "A's opening of B's opening COMMIT held"
            };
            // How many keys A held right after the other half acted, which
            // tells on which side of the decision it came.
            let mut sides = std::collections::BTreeSet::new();
            let mut at = 1;
            loop {
                let what = format!("{half} at lock step {at}");
                let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
                let b0 = b_send.seal_opening_commit().unwrap();
                let a0 = a_send.seal_opening_commit().unwrap();
                let mut f = None;
                let mut keys_then = 0;
                let held = if seal_held {
                    let (sealed, held) = at_lock_step(
                        at,
                        || a_send.seal(b"F"),
                        || {
                            a_recv.open(&b0).expect("B's opening COMMIT opens");
                            keys_then = a_recv.lock_link().my_offers.len();
                        },
                    );
                    f = Some(sealed.expect("A's first data record"));
                    held
                } else {
                    let (opened, held) = at_lock_step(
                        at,
                        || a_recv.open(&b0),
                        || {
                            f = Some(a_send.seal(b"F").expect("A's first data record"));
                            keys_then = a_send.lock_link().my_offers.len();
                        },
                    );
                    opened.expect("B's opening COMMIT opens");
                    held
                };
                sides.insert(keys_then);
                let f = f.expect("the first data record");
                let [first, spare] = a_send.made_keys[..] else {
                    panic!("{what}: two keys");
                };
                assert_eq!(
                    a_send.lock_link().my_offers.len(),
                    1,
                    "{what}: A holds one key"
                );
                assert!(
                    is_live(first) && !is_live(spare),
                    "{what}: the spare's key was dropped"
                );
                // B sealed its opening COMMIT first, so it keeps only A's
                // first offer: the one A holds the key for.
                b_recv.open(&a0).expect("A's opening COMMIT opens");
                b_recv.open(&f).expect("A's first data record opens");
                let mine: Vec<Vec<u8>> = a_send
                    .lock_link()
                    .my_offers
                    .iter()
                    .map(|k| k.ek_bytes.clone())
                    .collect();
                let theirs: Vec<Vec<u8>> = b_send
                    .lock_link()
                    .peer_offers
                    .iter()
                    .map(|(_, ek)| ek)
                    .cloned()
                    .collect();
                assert!(mine == theirs, "{what}: A's key is behind B's offer of A's");
                if !held {
                    break;
                }
                at += 1;
            }
            assert!(at > 1, "{half}: held at one lock step at least");
            println!(
                "G2-12: {half} at each of its {} lock steps, then not held",
                at - 1
            );
            // Before the decision the other half finds no key kept yet (the
            // seal held) or both (the opening held); after it, one.
            let both: std::collections::BTreeSet<usize> =
                if seal_held { [0, 1] } else { [1, 2] }.into();
            assert_eq!(sides, both, "{half}: the other half came on both sides");
        }

        // The sweep, at the committing end B: sealing its opening COMMIT
        // (taking the oldest offer and marking the COMMIT sealed) against
        // opening A's first data record (reading that mark and keeping the
        // offers).
        for seal_held in [true, false] {
            let half = if seal_held {
                "B's opening COMMIT held"
            } else {
                "B's opening of A's first data record held"
            };
            // How many of A's offers B held right after the other half acted.
            let mut sides = std::collections::BTreeSet::new();
            let mut at = 1;
            loop {
                let what = format!("{half} at lock step {at}");
                let ((mut a_send, mut a_recv), (mut b_send, mut b_recv)) = full_duplex_pair(4);
                let a0 = a_send.seal_opening_commit().unwrap();
                let key = a_send.key;
                let f = a_send.seal(b"F").unwrap();
                let body = decrypt_body(&key, &f);
                let (first, spare) = two_offers(&body);
                b_recv.open(&a0).unwrap();
                let mut b0 = None;
                let mut offers_then = 0;
                let held = if seal_held {
                    let (sealed, held) = at_lock_step(
                        at,
                        || b_send.seal_opening_commit(),
                        || {
                            b_recv.open(&f).expect("A's first data record opens");
                            offers_then = b_recv.lock_link().peer_offers.len();
                        },
                    );
                    b0 = Some(sealed.expect("B's opening COMMIT"));
                    held
                } else {
                    let (opened, held) = at_lock_step(
                        at,
                        || b_recv.open(&f),
                        || {
                            b0 = Some(b_send.seal_opening_commit().expect("B's opening COMMIT"));
                            offers_then = b_send.lock_link().peer_offers.len();
                        },
                    );
                    opened.expect("A's first data record opens");
                    held
                };
                sides.insert(offers_then);
                let b0 = b0.expect("B's opening COMMIT");
                let kem = b_send.last_ratchet_inputs().0;
                {
                    let link = b_send.lock_link();
                    let held_offers: Vec<&[u8]> = link
                        .peer_offers
                        .iter()
                        .map(|(_, ek)| ek)
                        .map(|o| &o[..])
                        .collect();
                    if kem {
                        assert!(
                            held_offers == [spare],
                            "{what}: used the first offer: B holds the spare"
                        );
                    } else {
                        assert!(
                            held_offers == [first],
                            "{what}: used none: B holds the first offer only"
                        );
                    }
                }
                a_recv.open(&b0).expect("B's opening COMMIT opens");
                let mine: Vec<Vec<u8>> = a_send
                    .lock_link()
                    .my_offers
                    .iter()
                    .map(|k| k.ek_bytes.clone())
                    .collect();
                let theirs: Vec<Vec<u8>> = b_send
                    .lock_link()
                    .peer_offers
                    .iter()
                    .map(|(_, ek)| ek)
                    .cloned()
                    .collect();
                assert!(mine == theirs, "{what}: A's keys are B's offers of A's");
                assert!(a_recv.key == b_send.key, "{what}: the keys agree");
                if !held {
                    break;
                }
                at += 1;
            }
            assert!(at > 1, "{half}: held at one lock step at least");
            println!(
                "G2-12: {half} at each of its {} lock steps, then not held",
                at - 1
            );
            // Before the decision the other half finds both offers kept (the
            // COMMIT held, which then uses the first) or none yet (the
            // opening held, whose COMMIT then used none); after it, one.
            let both: std::collections::BTreeSet<usize> =
                if seal_held { [1, 2] } else { [0, 1] }.into();
            assert_eq!(sides, both, "{half}: the other half came on both sides");
        }
    }

    // ---- messages of a switch of suite (`REC_SWITCH`) -----------------------

    /// A pair past its opening COMMIT whose two ends were opened to take
    /// the messages of a switch of suite.
    fn switching_pair() -> (DirectionalCipher, DirectionalCipher) {
        let (mut send, mut recv) = paired_ciphers();
        send.switch_binding = Some([9u8; 32]);
        recv.switch_binding = Some([9u8; 32]);
        // Each cipher is of another end of the tunnel: each end has its
        // own place for what a handshake of a switch gives it.
        send.switch_keys = Some(crate::tunnel_switch::KeySlot::new());
        recv.switch_keys = Some(crate::tunnel_switch::KeySlot::new());
        (send, recv)
    }

    /// [`switching_pair`] whose two ends hold, as after the handshake of a
    /// switch, what the direction of the pair takes: `at_sender` where it
    /// is sealed, `at_receiver` where it is opened. The other direction's
    /// part is another value at each end.
    fn switching_pair_holding(
        at_sender: &[u8; 32],
        at_receiver: &[u8; 32],
    ) -> (DirectionalCipher, DirectionalCipher) {
        let (send, recv) = switching_pair();
        send.switch_keys
            .as_ref()
            .unwrap()
            .put(at_sender, &[0xeeu8; 32], KemAlg::MlKem768);
        recv.switch_keys
            .as_ref()
            .unwrap()
            .put(&[0xddu8; 32], at_receiver, KemAlg::MlKem768);
        (send, recv)
    }

    /// A message of a switch is the data of one record, which is as long on
    /// the wire as a record of the application's data of that length and
    /// moves the position as it does; the receiver gets it back, marked as
    /// not the application's, and the stream goes on. The first record
    /// after the opening COMMIT is the one with two offers: it can be a
    /// message of a switch as well.
    #[test]
    fn a_message_of_a_switch_rides_a_record_like_data_of_its_length() {
        for len in [1usize, 10, 256, 257, 5000, MAX_DATA_BYTES] {
            let message = vec![0xa5u8; len];
            let (mut send, mut recv) = switching_pair();
            let (mut plain_send, mut plain_recv) = paired_ciphers();
            let marked = send.seal_switch(&message).expect("seal");
            let plain = plain_send.seal(&message).expect("seal");
            assert_eq!(marked.len(), plain.len(), "{len} bytes");
            assert_eq!(
                recv.open_any(&marked).expect("open"),
                OpenedRecord::Switch(message.clone())
            );
            assert_eq!(
                plain_recv.open_any(&plain).expect("open"),
                OpenedRecord::Data(message.clone())
            );
            assert_eq!(
                (recv.epoch(), recv.nonce_counter()),
                (plain_recv.epoch(), plain_recv.nonce_counter())
            );
            assert_eq!(send.offer_slots_sent(), plain_send.offer_slots_sent());
            assert_eq!(send.ml_kem_operations(), plain_send.ml_kem_operations());
            // The two offers of the first data record were kept all the same.
            assert_eq!(
                recv.lock_link().peer_offers.len(),
                plain_recv.lock_link().peer_offers.len()
            );
            let after = send.seal(b"after").expect("seal");
            assert_eq!(
                recv.open_any(&after).expect("open"),
                OpenedRecord::Data(b"after".to_vec())
            );
            let again = send.seal_switch(b"again").expect("seal");
            assert_eq!(
                recv.open_any(&again).expect("open"),
                OpenedRecord::Switch(b"again".to_vec())
            );
        }
        // More than one record carries is refused, as for data.
        let (mut send, _recv) = switching_pair();
        let err = send
            .seal_switch(&vec![0u8; MAX_DATA_BYTES + 1])
            .unwrap_err();
        assert!(err.to_string().contains("byte limit"), "{err}");
    }

    /// A tunnel that was not opened to take the messages of a switch seals
    /// none and refuses any it is sent; `open`, which is for the
    /// application's data, refuses one on any tunnel; a marked record with
    /// no data is refused. Each refusal comes before any change: the
    /// position and the offers stay as they were.
    #[test]
    fn a_marked_record_is_refused_where_it_has_no_place() {
        let untouched = |recv: &DirectionalCipher, at: (u32, u64)| {
            assert_eq!((recv.epoch(), recv.nonce_counter()), at);
            assert!(recv.lock_link().peer_offers.is_empty());
            assert!(!recv.opened_first_data);
        };

        // The sending end of a tunnel that does not take them.
        let (mut send, _recv) = paired_ciphers();
        let at = (send.epoch(), send.nonce_counter());
        let err = send.seal_switch(b"message").unwrap_err();
        assert!(err.to_string().contains("not opened to take"), "{err}");
        assert_eq!((send.epoch(), send.nonce_counter()), at);
        assert_eq!(send.seal(b"data").expect("still seals").len(), {
            let (mut other, _) = paired_ciphers();
            other.seal(b"data").expect("seal").len()
        });

        // The receiving end of a tunnel that does not take them, sent one
        // by a peer that seals it all the same.
        let (mut send, mut recv) = paired_ciphers();
        send.switch_binding = Some([9u8; 32]);
        let marked = send.seal_switch(b"message").expect("seal");
        let at = (recv.epoch(), recv.nonce_counter());
        for attempt in [
            recv.open_any(&marked).map(|_| ()),
            recv.open(&marked).map(|_| ()),
        ] {
            let err = attempt.unwrap_err();
            assert!(err.to_string().contains("not opened to take them"), "{err}");
            untouched(&recv, at);
        }

        // `open` on a tunnel that does take them: refused with nothing
        // changed, so `open_any` still opens the same record.
        let (mut send, mut recv) = switching_pair();
        let marked = send.seal_switch(b"message").expect("seal");
        let at = (recv.epoch(), recv.nonce_counter());
        let err = recv.open(&marked).unwrap_err();
        assert!(err.to_string().contains("not opened to take them"), "{err}");
        untouched(&recv, at);
        assert_eq!(
            recv.open_any(&marked).expect("open"),
            OpenedRecord::Switch(b"message".to_vec())
        );

        // No data: not sealed, and refused if a peer seals it all the same,
        // as a data record and as a COMMIT.
        let (mut send, mut recv) = switching_pair();
        let err = send.seal_switch(b"").unwrap_err();
        assert!(err.to_string().contains("is not empty"), "{err}");
        let empty = [
            body_of(REC_DATA | REC_SWITCH, &[], b""),
            body_of(
                REC_DATA_TWO_OFFERS | REC_SWITCH,
                &[1u8; 2 * OFFER_SLOT_LEN],
                b"",
            ),
            body_of(
                REC_COMMIT | REC_SWITCH,
                &[0u8; ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN],
                b"",
            ),
        ];
        for body in &empty {
            let (mut forger, _) = switching_pair();
            let record = seal_raw(&mut forger, body);
            let at = (recv.epoch(), recv.nonce_counter());
            let err = recv.open_any(&record).unwrap_err();
            assert!(err.to_string().contains("with no data"), "{err}");
            untouched(&recv, at);
        }

        // The mark makes no unknown type known.
        for kind in [
            0x34 | REC_SWITCH,
            REC_COMMIT | 0x10 | REC_SWITCH,
            REC_SWITCH,
        ] {
            let (mut forger, mut recv) = switching_pair();
            let record = seal_raw(&mut forger, &body_of(kind, &[], b"x"));
            let err = recv.open_any(&record).unwrap_err();
            assert!(
                err.to_string().contains("unknown type"),
                "{kind:#04x}: {err}"
            );
        }

        // Epoch 0 holds the opening COMMIT alone, marked or not.
        let (mut send, mut recv) = unopened_pair();
        send.switch_binding = Some([9u8; 32]);
        recv.switch_binding = Some([9u8; 32]);
        let err = send.seal_switch(b"message").unwrap_err();
        assert!(err.to_string().contains("epoch 0"), "{err}");
        let record = seal_raw(
            &mut send,
            &body_of(
                REC_COMMIT | REC_SWITCH,
                &[0u8; ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN],
                b"message",
            ),
        );
        let err = recv.open_any(&record).unwrap_err();
        assert!(err.to_string().contains("epoch 0 carries no data"), "{err}");
    }

    /// A message of a switch that falls on the last record of an epoch is a
    /// COMMIT like any other: both ends ratchet after it, and it is as long
    /// as a COMMIT with the application's data of that length.
    #[test]
    fn a_message_of_a_switch_can_be_the_last_record_of_its_epoch() {
        let (mut send, mut recv) = switching_pair();
        let (mut plain_send, _plain_recv) = paired_ciphers();
        send.records_per_epoch = 2;
        plain_send.records_per_epoch = 2;
        let first = send.seal(b"data").expect("seal");
        plain_send.seal(b"data").expect("seal");
        assert_eq!(
            recv.open_any(&first).expect("open"),
            OpenedRecord::Data(b"data".to_vec())
        );
        assert!(send.next_seal_commits());
        let commit = send.seal_switch(b"message").expect("seal");
        assert_eq!(
            commit.len(),
            plain_send.seal(b"message").expect("seal").len()
        );
        assert_eq!(send.epoch(), 2);
        assert_eq!(
            recv.open_any(&commit).expect("open"),
            OpenedRecord::Switch(b"message".to_vec())
        );
        assert_eq!(recv.epoch(), 2);
        let after = send.seal(b"in the next epoch").expect("seal");
        assert_eq!(
            recv.open_any(&after).expect("open"),
            OpenedRecord::Data(b"in the next epoch".to_vec())
        );
    }

    /// The record after which a direction takes the secret of a switch of
    /// suite: a COMMIT wherever it falls in the epoch, as long on the wire
    /// as any COMMIT with that data, which carries a message of the switch.
    /// Both ends step at it, to the key the published rule gives from the
    /// key before and the secret, which is not the key a step without the
    /// secret gives. Each end's part is taken once, the other direction's
    /// part stays, and the stream goes on.
    #[test]
    fn the_record_that_takes_the_secret_of_a_switch_moves_both_ends_at_it() {
        let secret = [0x5au8; 32];
        let (mut send, mut recv) = switching_pair_holding(&secret, &secret);
        let (mut plain_send, _plain_recv) = paired_ciphers();
        // Some records first: the COMMIT comes well before the end of the
        // epoch, which is 65,536 records long.
        for i in 0..3u8 {
            let r = send.seal(&[i; 10]).expect("seal");
            assert_eq!(
                recv.open_any(&r).expect("open"),
                OpenedRecord::Data(vec![i; 10])
            );
            plain_send.seal(&[i; 10]).expect("seal");
        }
        assert!(!send.next_seal_commits());
        let (epoch, before) = (send.epoch(), send.key);
        assert_eq!(recv.key, before);

        let record = send.seal_switch_commit(b"done").expect("seal");
        // As long as the COMMIT that ends an epoch with that data.
        plain_send.records_per_epoch = plain_send.nonce_counter() + 1;
        assert_eq!(record.len(), plain_send.seal(b"done").expect("seal").len());
        assert_eq!((send.epoch(), send.nonce_counter()), (epoch + 1, 0));
        assert_eq!(
            recv.open_any(&record).expect("open"),
            OpenedRecord::SwitchWithKey(b"done".to_vec())
        );
        assert_eq!((recv.epoch(), recv.nonce_counter()), (epoch + 1, 0));

        // The key both ends stand on, by the rule; the pair took no ML-KEM
        // material and no physical key at this step.
        assert_eq!(send.last_ratchet_inputs(), (false, false));
        let want = ratchet_step_with_switch(&before, epoch + 1, &[], &[], &secret);
        assert_eq!(send.key, want);
        assert_eq!(recv.key, want);
        assert_ne!(want, ratchet_step(&before, epoch + 1, &[], &[]));
        assert_ne!(want, ratchet_step(&before, epoch + 1, &secret, &[]));
        assert_ne!(want, ratchet_step(&before, epoch + 1, &[], &secret));
        assert_eq!((send.switch_ratchets(), recv.switch_ratchets()), (1, 1));
        assert!(send.last_ratchet_switch && recv.last_ratchet_switch);
        // It is no step without fresh input.
        assert_eq!(send.ratchet_counts().1, plain_send.ratchet_counts().1 - 1);
        assert_eq!(
            ratchet_log_label(&send, true),
            "with the secret of a switch of suite"
        );

        // Taken once at each end, and the other direction's part is left.
        let (at_send, at_recv) = (
            send.switch_keys.clone().unwrap(),
            recv.switch_keys.clone().unwrap(),
        );
        assert!(!at_send.holds_sending() && at_send.holds_receiving());
        assert!(!at_recv.holds_receiving() && at_recv.holds_sending());

        // The stream goes on, under the new key, with marked records too.
        for message in [&b"after"[..], b"again"] {
            let r = send.seal(message).expect("seal");
            assert_eq!(
                recv.open_any(&r).expect("open"),
                OpenedRecord::Data(message.to_vec())
            );
        }
        let r = send.seal_switch(b"a message").expect("seal");
        assert_eq!(
            recv.open_any(&r).expect("open"),
            OpenedRecord::Switch(b"a message".to_vec())
        );
        assert!(!send.last_ratchet_switch || send.epoch() == epoch + 1);

        // The next step, at the end of that epoch, is an ordinary one.
        send.records_per_epoch = send.nonce_counter() + 1;
        let key = send.key;
        let r = send.seal(b"last").expect("seal");
        recv.open_any(&r).expect("open");
        assert_eq!(send.key, ratchet_step(&key, epoch + 2, &[], &[]));
        assert_eq!(recv.key, send.key);
        assert!(!send.last_ratchet_switch && !recv.last_ratchet_switch);
        assert_eq!((send.switch_ratchets(), recv.switch_ratchets()), (1, 1));
    }

    /// What the sending side refuses, each before any change: a tunnel
    /// that was not opened to take the messages of a switch, an empty
    /// message, one too long, epoch 0, and an end that holds nothing for
    /// the direction it sends in, be it that no handshake finished there
    /// or that its secret was taken.
    #[test]
    fn the_secret_of_a_switch_is_sealed_in_only_where_one_is_held() {
        let secret = [0x5au8; 32];

        let (mut send, _recv) = paired_ciphers();
        let at = (send.epoch(), send.nonce_counter());
        let err = send.seal_switch_commit(b"done").unwrap_err();
        assert!(err.to_string().contains("not opened to take"), "{err}");
        assert_eq!((send.epoch(), send.nonce_counter()), at);

        // Nothing held.
        let (mut send, _recv) = switching_pair();
        let at = (send.epoch(), send.nonce_counter());
        let err = send.seal_switch_commit(b"done").unwrap_err();
        assert!(err.to_string().contains("no secret of a switch"), "{err}");
        assert_eq!((send.epoch(), send.nonce_counter()), at);
        assert!(!send.stopped);

        let (mut send, mut recv) = switching_pair_holding(&secret, &secret);
        let at = (send.epoch(), send.nonce_counter());
        for (message, word) in [
            (Vec::new(), "is not empty"),
            (vec![0u8; MAX_DATA_BYTES + 1], "byte limit"),
        ] {
            let err = send.seal_switch_commit(&message).unwrap_err();
            assert!(err.to_string().contains(word), "{err}");
            assert_eq!((send.epoch(), send.nonce_counter()), at);
            assert!(send.switch_keys.as_ref().unwrap().holds_sending());
        }
        // Held, taken at one record, and held no more: a second such
        // record is refused, and the session stays where it was.
        let r = send.seal_switch_commit(b"done").expect("seal");
        recv.open_any(&r).expect("open");
        let at = (send.epoch(), send.nonce_counter());
        let err = send.seal_switch_commit(b"done").unwrap_err();
        assert!(err.to_string().contains("no secret of a switch"), "{err}");
        assert_eq!((send.epoch(), send.nonce_counter()), at);
        assert!(!send.stopped);
        let r = send.seal(b"still sealing").expect("seal");
        assert_eq!(
            recv.open_any(&r).expect("open"),
            OpenedRecord::Data(b"still sealing".to_vec())
        );

        // Epoch 0 holds the opening COMMIT alone.
        let (mut send, _recv) = unopened_pair();
        send.switch_binding = Some([9u8; 32]);
        let slot = crate::tunnel_switch::KeySlot::new();
        slot.put(&secret, &secret, KemAlg::MlKem768);
        send.switch_keys = Some(slot.clone());
        let err = send.seal_switch_commit(b"done").unwrap_err();
        assert!(err.to_string().contains("epoch 0"), "{err}");
        assert_eq!((send.epoch(), send.nonce_counter()), (0, 0));
        assert!(slot.holds_sending());
    }

    /// What the receiving side refuses, each before any change: such a
    /// record where this end holds nothing for the direction it receives
    /// in, on a tunnel that was not opened to take the messages of a
    /// switch, and through `open`, which is for the application's data. A
    /// record refused so costs no key and no offer, and what the end holds
    /// for the other direction is left.
    #[test]
    fn a_record_that_takes_a_secret_is_refused_where_none_is_held() {
        let secret = [0x5au8; 32];
        let untouched = |recv: &DirectionalCipher, at: (u32, u64)| {
            assert_eq!((recv.epoch(), recv.nonce_counter()), at);
            assert!(!recv.stopped);
            assert_eq!(recv.switch_ratchets(), 0);
        };

        // The receiving end holds nothing.
        let (mut send, mut recv) = switching_pair();
        send.switch_keys
            .as_ref()
            .unwrap()
            .put(&secret, &[0u8; 32], KemAlg::MlKem768);
        let key = recv.key;
        let at = (recv.epoch(), recv.nonce_counter());
        let record = send.seal_switch_commit(b"done").expect("seal");
        let err = recv.open_any(&record).unwrap_err();
        assert!(err.to_string().contains("this end holds none"), "{err}");
        untouched(&recv, at);
        assert_eq!(recv.key, key);

        // It holds a part for the other direction alone: the same refusal,
        // and that part is left.
        let (mut send, mut recv) = switching_pair_holding(&secret, &secret);
        let slot = recv.switch_keys.clone().unwrap();
        assert!(slot.take_receiving().is_some());
        let at = (recv.epoch(), recv.nonce_counter());
        let record = send.seal_switch_commit(b"done").expect("seal");
        let err = recv.open_any(&record).unwrap_err();
        assert!(err.to_string().contains("this end holds none"), "{err}");
        untouched(&recv, at);
        assert!(slot.holds_sending());

        // `open`, which is for the application's data, takes no such
        // record, and what was held is still held.
        let (mut send, mut recv) = switching_pair_holding(&secret, &secret);
        let at = (recv.epoch(), recv.nonce_counter());
        let record = send.seal_switch_commit(b"done").expect("seal");
        let err = recv.open(&record).unwrap_err();
        assert!(err.to_string().contains("not opened to take"), "{err}");
        untouched(&recv, at);
        assert!(recv.switch_keys.as_ref().unwrap().holds_receiving());
        // Taken through `open_any`, the same record opens.
        assert_eq!(
            recv.open_any(&record).expect("open"),
            OpenedRecord::SwitchWithKey(b"done".to_vec())
        );

        // A tunnel that was not opened to take the messages of a switch.
        let (mut forger, _) = switching_pair_holding(&secret, &secret);
        let (_, mut recv) = paired_ciphers();
        let at = (recv.epoch(), recv.nonce_counter());
        let record = forger.seal_switch_commit(b"done").expect("seal");
        let err = recv.open_any(&record).unwrap_err();
        assert!(err.to_string().contains("not opened to take"), "{err}");
        untouched(&recv, at);

        // The flag on a COMMIT that is not marked as carrying a message of
        // a switch, or that carries none: refused by the layout.
        for (kind, data, word) in [
            (
                REC_COMMIT | COMMIT_SWITCH_KEY,
                &b"x"[..],
                "carries no message of one",
            ),
            (
                REC_COMMIT | COMMIT_SWITCH_KEY | REC_SWITCH,
                &b""[..],
                "with no data",
            ),
        ] {
            let (mut forger, mut recv) = switching_pair_holding(&secret, &secret);
            let body = body_of(kind, &[0u8; ML_KEM_768_CT_LEN + PHYSICAL_KEY_ID_LEN], data);
            let at = (recv.epoch(), recv.nonce_counter());
            let record = seal_raw(&mut forger, &body);
            let err = recv.open_any(&record).unwrap_err();
            assert!(err.to_string().contains(word), "{kind:#04x}: {err}");
            untouched(&recv, at);
            assert!(recv.switch_keys.as_ref().unwrap().holds_receiving());
        }
    }

    /// Two ends that hold different secrets, as they would if the handshake
    /// of the switch had not been the same at both: the record that takes
    /// the secret opens, since it is sealed under the key before, and the
    /// first record after it does not. The direction fails closed.
    #[test]
    fn two_ends_that_hold_different_secrets_part_at_the_next_record() {
        let (mut send, mut recv) = switching_pair_holding(&[0x5au8; 32], &[0x5bu8; 32]);
        let record = send.seal_switch_commit(b"done").expect("seal");
        assert_eq!(
            recv.open_any(&record).expect("open"),
            OpenedRecord::SwitchWithKey(b"done".to_vec())
        );
        assert_eq!(recv.epoch(), send.epoch());
        assert_ne!(recv.key, send.key);
        let next = send.seal(b"under the sender's key").expect("seal");
        let err = recv.open_any(&next).unwrap_err();
        assert!(err.to_string().contains("authentication failed"), "{err}");
    }

    /// A session opened to take the messages of a switch knows its binding
    /// at both ends, and one that was not knows none.
    #[test]
    fn a_switching_session_has_the_same_binding_at_both_ends() {
        let keys = DirectionKeys {
            c2s: [3u8; 32],
            s2c: [4u8; 32],
        };
        let transcript = [5u8; 32];
        let client = RelaySession::from_wire4_switching(
            &keys,
            &transcript,
            HandshakeEnd::Client,
            Suite::Std3,
        )
        .unwrap();
        let server = RelaySession::from_wire4_switching(
            &keys,
            &transcript,
            HandshakeEnd::Server,
            Suite::Std3,
        )
        .unwrap();
        let binding = client.switch_binding().expect("a binding");
        assert_eq!(server.switch_binding(), Some(binding));
        assert_eq!(binding, crate::tunnel_switch::binding(&keys, &transcript));
        assert!(client.send.takes_switch() && client.recv.takes_switch());
        let plain = RelaySession::from_wire4(&keys, &transcript, HandshakeEnd::Client).unwrap();
        assert_eq!(plain.switch_binding(), None);
        assert!(!plain.send.takes_switch() && !plain.recv.takes_switch());
        // Another opening, another binding: by the transcript, and by the key.
        let mut other = transcript;
        other[0] ^= 1;
        assert_ne!(crate::tunnel_switch::binding(&keys, &other), binding);
        let moved = DirectionKeys {
            c2s: [6u8; 32],
            s2c: [4u8; 32],
        };
        assert_ne!(crate::tunnel_switch::binding(&moved, &transcript), binding);
    }

    /// The task that holds one end's part of the switches, with a peer that
    /// says nothing: the ask is given up after the patience and not before,
    /// a hello that comes after is told it is too late and nothing more is
    /// said of it, an ask made while another is awaited starts the patience
    /// anew, and the task ends with the receiving side.
    #[tokio::test]
    async fn the_task_of_a_switch_gives_an_ask_up_after_its_patience() {
        use crate::tunnel_switch::{Cannot, GatewayContext, GatewaySwitch, Message, Report};
        use tokio::sync::{broadcast, mpsc};

        const PATIENCE: Duration = Duration::from_millis(300);
        let dir = std::env::temp_dir().join(format!("pqtg-switch-task-{}", uuid::Uuid::new_v4()));
        let end = GatewaySwitch::new(
            GatewayContext {
                keys: Arc::new(crate::keystore::KeyStore::create(&dir).expect("a key store")),
                registry: Arc::new(crate::live::Live::new(
                    crate::policy::ClientRegistry::parse(""),
                )),
                orders: crate::suite_order::no_orders(),
                guard: Arc::new(Mutex::new(crate::replay::ReplayGuard::for_skew(120, 16))),
                max_skew_secs: 120,
            },
            "sensor".to_owned(),
            Suite::Std3,
            [7u8; 32],
            crate::tunnel_switch::KeySlot::new(),
        );
        let (asks, _) = broadcast::channel(4);
        let (said_tx, mut said) = mpsc::unbounded_channel();
        let link = SwitchLink::gateway(end, asks.subscribe(), move |report, order| {
            // No order is in force in this test: every ask is the caller's.
            assert_eq!(order, None);
            let _ = said_tx.send(report.clone());
        })
        .with_patience(PATIENCE);
        let (in_tx, in_rx) = mpsc::channel(SWITCH_QUEUE);
        let (out_tx, mut out_rx) = mpsc::channel(SWITCH_QUEUE);
        let task = tokio::spawn(drive_switch(link, in_rx, out_tx));
        // No message of this test is one whose record takes a key.
        let sent = |message: Option<SwitchMessage>| {
            let (bytes, with_key) = message.expect("a message");
            assert!(!with_key);
            Message::decode(&bytes).unwrap()
        };
        let gave_up = |report: Option<Report>| match report {
            Some(Report::Failed {
                suite: Some(Suite::Std5),
                why,
            }) if why.contains("the device sent no hello in 300ms") => {}
            other => panic!("expected the ask given up, got {other:?}"),
        };

        let asked_at = std::time::Instant::now();
        asks.send(Suite::Std5).expect("the task listens");
        assert_eq!(
            sent(out_rx.recv().await),
            Message::Ask {
                number: 1,
                suite: Suite::Std5
            }
        );
        assert_eq!(said.recv().await, Some(Report::Asked(Suite::Std5)));
        gave_up(said.recv().await);
        assert!(asked_at.elapsed() >= PATIENCE, "{:?}", asked_at.elapsed());

        // The hello comes after: too late, and nothing is said of it.
        let late = Message::Hello {
            number: 1,
            hello: vec![1],
        };
        in_tx
            .send((late.encode().unwrap(), false))
            .await
            .expect("the task takes it");
        assert_eq!(
            sent(out_rx.recv().await),
            Message::Cannot {
                number: 1,
                why: Cannot::TooLate
            }
        );

        // A second ask, and a third when two thirds of the second's
        // patience have gone: the third is given up a whole patience after
        // it was made, not a third of one.
        asks.send(Suite::Std5).expect("the task listens");
        assert_eq!(sent(out_rx.recv().await).number(), 2);
        assert_eq!(said.recv().await, Some(Report::Asked(Suite::Std5)));
        tokio::time::sleep(PATIENCE * 2 / 3).await;
        let third_at = std::time::Instant::now();
        asks.send(Suite::Std5).expect("the task listens");
        assert_eq!(sent(out_rx.recv().await).number(), 3);
        assert!(matches!(
            said.recv().await,
            Some(Report::Failed { suite: Some(Suite::Std5), why }) if why.contains("asked again")
        ));
        assert_eq!(said.recv().await, Some(Report::Asked(Suite::Std5)));
        gave_up(said.recv().await);
        assert!(third_at.elapsed() >= PATIENCE, "{:?}", third_at.elapsed());

        // The receiving side ends, and the task with it.
        drop(in_tx);
        tokio::time::timeout(Duration::from_secs(30), task)
            .await
            .expect("the task ends")
            .expect("without a panic");
        assert!(said.try_recv().is_err());
        let _ = std::fs::remove_dir_all(dir);
    }

    // ---- the key encapsulation of a tunnel that takes switches --------------

    /// The two ends of a tunnel that takes switches of suite, as opened
    /// under `suite`, with epochs of `records_per_epoch` records, before
    /// any record.
    fn switching_ends(suite: Suite, records_per_epoch: u64) -> (RelaySession, RelaySession) {
        let keys = DirectionKeys {
            c2s: [3u8; 32],
            s2c: [4u8; 32],
        };
        let transcript = [5u8; 32];
        let mut client =
            RelaySession::from_wire4_switching(&keys, &transcript, HandshakeEnd::Client, suite)
                .unwrap();
        let mut server =
            RelaySession::from_wire4_switching(&keys, &transcript, HandshakeEnd::Server, suite)
                .unwrap();
        client.send.records_per_epoch = records_per_epoch;
        server.send.records_per_epoch = records_per_epoch;
        (client, server)
    }

    /// [`switching_ends`], each end's opening COMMIT sealed and opened.
    fn switching_tunnel(suite: Suite, records_per_epoch: u64) -> (RelaySession, RelaySession) {
        let (mut client, mut server) = switching_ends(suite, records_per_epoch);
        let up = client.send.seal_opening_commit().unwrap();
        server.recv.open_any(&up).unwrap();
        let down = server.send.seal_opening_commit().unwrap();
        client.recv.open_any(&down).unwrap();
        (client, server)
    }

    /// One record of data each way, opened at the other end: each
    /// direction's key is the same at its two ends after it.
    #[track_caller]
    fn one_record_each_way(client: &mut RelaySession, server: &mut RelaySession) {
        let up = client.send.seal(b"up").unwrap();
        assert_eq!(
            server.recv.open_any(&up).unwrap(),
            OpenedRecord::Data(b"up".to_vec())
        );
        let down = server.send.seal(b"down").unwrap();
        assert_eq!(
            client.recv.open_any(&down).unwrap(),
            OpenedRecord::Data(b"down".to_vec())
        );
        assert_eq!(client.send.key, server.recv.key);
        assert_eq!(server.send.key, client.recv.key);
    }

    /// The key encapsulation of the four directions: what the client
    /// sends, at its two ends, then what the server sends, at its two.
    fn key_encapsulations(client: &RelaySession, server: &RelaySession) -> [KemAlg; 4] {
        [
            client.send.key_encapsulation(),
            server.recv.key_encapsulation(),
            server.send.key_encapsulation(),
            client.recv.key_encapsulation(),
        ]
    }

    /// The key encapsulations of the offers an end holds: the peer's, then
    /// the keys behind its own.
    fn offers_held(end: &RelaySession) -> (Vec<KemAlg>, Vec<KemAlg>) {
        let link = end.send.lock_link();
        (
            link.peer_offers.iter().map(|(kem, _)| *kem).collect(),
            link.my_offers.iter().map(EphemeralKemKey::kem).collect(),
        )
    }

    /// A tunnel that takes switches of suite has the wide fields from its
    /// first record, under a suite of ML-KEM-768 as under one of
    /// ML-KEM-1024: the records have the same sizes under both, a key of
    /// ML-KEM-768 sits at the start of its slot with zeros after it, and
    /// the offers are of the suite's key encapsulation. A tunnel that
    /// takes no switch has the sizes it had.
    #[test]
    fn a_tunnel_that_takes_switches_has_wide_fields_under_either_suite() {
        const SLOT: usize = 1568;
        const CT: usize = 1568;
        assert_eq!((Layout::WIDE.slot_len, Layout::WIDE.ct_len), (SLOT, CT));
        assert_eq!(
            (Layout::NARROW.slot_len, Layout::NARROW.ct_len),
            (1184, 1088)
        );
        let commit_len =
            |ct: usize| NONCE_LEN + 1 + ct + PHYSICAL_KEY_ID_LEN + DATA_LEN_FIELD + 256 + TAG_LEN;
        let mut sizes = Vec::new();
        for suite in [Suite::Std3, Suite::Std5] {
            let kem = suite.kem();
            let (mut client, mut server) = switching_ends(suite, 3);
            assert_eq!(key_encapsulations(&client, &server), [kem; 4], "{suite:?}");

            // The opening COMMIT: no offer yet, both fields zeros.
            let key = client.send.key;
            let opening = client.send.seal_opening_commit().unwrap();
            assert_eq!(opening.len(), commit_len(CT));
            let body = decrypt_body(&key, &opening);
            assert_eq!(body[0], REC_COMMIT);
            assert!(all_zero(&body[1..1 + CT + PHYSICAL_KEY_ID_LEN]));
            server.recv.open_any(&opening).unwrap();
            let down = server.send.seal_opening_commit().unwrap();
            client.recv.open_any(&down).unwrap();

            // The first data record: two slots, each one key of the
            // suite's key encapsulation, then zeros to the slot's end.
            let key = client.send.key;
            let first = client.send.seal(b"first").unwrap();
            assert_eq!(
                first.len(),
                NONCE_LEN + 1 + 2 * SLOT + DATA_LEN_FIELD + 256 + TAG_LEN
            );
            let body = decrypt_body(&key, &first);
            assert_eq!(body[0], REC_DATA_TWO_OFFERS);
            for slot in body[1..1 + 2 * SLOT].chunks(SLOT) {
                let (ek, rest) = slot.split_at(kem.ek_len());
                assert!(!all_zero(ek) && all_zero(rest), "{suite:?}");
            }
            assert_eq!(
                server.recv.open_any(&first).unwrap(),
                OpenedRecord::Data(b"first".to_vec())
            );
            {
                let link = server.send.lock_link();
                assert!(!link.peer_offers.is_empty());
                for (of, ek) in &link.peer_offers {
                    assert_eq!((*of, ek.len()), (kem, kem.ek_len()), "{suite:?}");
                }
            }

            // The largest record there is: a first data record with a full
            // data area.
            let largest = server.send.seal(&vec![1u8; MAX_DATA_BYTES]).unwrap();
            assert_eq!(
                largest.len(),
                NONCE_LEN + 1 + MAX_CONTROL_LEN + DATA_LEN_FIELD + MAX_DATA_BYTES + TAG_LEN
            );
            assert_eq!(largest.len(), 68_705);
            assert!(largest.len() <= MAX_RECORD_BYTES);
            assert_eq!(
                client.recv.open_any(&largest).unwrap(),
                OpenedRecord::Data(vec![1u8; MAX_DATA_BYTES])
            );
            sizes.push((opening.len(), first.len(), largest.len()));
        }
        assert_eq!(sizes[0], sizes[1], "the suite does not show in a size");

        // A tunnel under wire 4.0 that takes no switch: as before.
        let keys = DirectionKeys {
            c2s: [3u8; 32],
            s2c: [4u8; 32],
        };
        for suite_does_not_matter in 0..2 {
            let mut plain =
                RelaySession::from_wire4(&keys, &[5u8; 32], HandshakeEnd::Client).unwrap();
            assert_eq!(plain.send.key_encapsulation(), KemAlg::MlKem768);
            assert_eq!(
                plain.send.seal_opening_commit().unwrap().len(),
                commit_len(1088),
                "{suite_does_not_matter}"
            );
            assert_eq!(
                plain.send.seal(b"first").unwrap().len(),
                NONCE_LEN + 1 + 2 * 1184 + DATA_LEN_FIELD + 256 + TAG_LEN
            );
            assert_eq!(plain.send.ml_kem_1024_operations(), (0, 0, 0));
        }
    }

    /// A tunnel that takes switches of suite renews its keys with the key
    /// encapsulation of the suite it opened under: every step that takes
    /// fresh material takes it from that one, at both ends, and so is
    /// every ML-KEM operation of the tunnel, the throwaway ones included.
    #[test]
    fn a_tunnel_that_takes_switches_renews_with_the_key_encapsulation_of_its_suite() {
        for suite in [Suite::Std3, Suite::Std5] {
            let kem = suite.kem();
            let (mut client, mut server) = switching_tunnel(suite, 3);
            let mut fresh_steps = 0;
            for _ in 0..12 {
                let before = (client.send.epoch(), server.send.epoch());
                one_record_each_way(&mut client, &mut server);
                for (send, recv, was) in [
                    (&client.send, &server.recv, before.0),
                    (&server.send, &client.recv, before.1),
                ] {
                    if send.epoch() == was {
                        continue;
                    }
                    assert_eq!(send.epoch(), recv.epoch());
                    let of = send.last_ratchet_key_encapsulation();
                    assert_eq!(of, recv.last_ratchet_key_encapsulation());
                    if send.last_ratchet_inputs().0 {
                        assert_eq!(of, Some(kem), "{suite:?}");
                        fresh_steps += 1;
                    } else {
                        assert_eq!(of, None);
                    }
                }
            }
            assert!(fresh_steps >= 4, "{suite:?}: {fresh_steps}");
            for direction in [&client.send, &client.recv, &server.send, &server.recv] {
                let all = direction.ml_kem_operations();
                assert_ne!(all, (0, 0, 0));
                let of_1024 = direction.ml_kem_1024_operations();
                match kem {
                    KemAlg::MlKem1024 => assert_eq!(of_1024, all),
                    KemAlg::MlKem768 => assert_eq!(of_1024, (0, 0, 0)),
                }
                assert_eq!(direction.key_encapsulation(), kem);
            }
            assert_eq!(
                offers_held(&client).0.iter().filter(|k| **k != kem).count(),
                0
            );
        }
    }

    /// A switch of suite changes the key encapsulation of each direction
    /// at the record at which that direction takes the secret of the
    /// switch, at both ends, and of that direction alone. An offer made
    /// before is used, once, with the key encapsulation it was made with;
    /// the offers made after are of the suite moved to. While one
    /// direction has moved and the other has not, the two stay in step
    /// through any number of key changes. No size changes. And back.
    #[test]
    fn a_switch_changes_the_key_encapsulation_of_each_direction_at_its_own_record() {
        use KemAlg::{MlKem1024 as K1024, MlKem768 as K768};

        let (mut client, mut server) = switching_tunnel(Suite::Std3, 4);
        for _ in 0..9 {
            one_record_each_way(&mut client, &mut server);
        }
        assert_eq!(key_encapsulations(&client, &server), [K768; 4]);
        // Each end holds an offer of the peer's, made with ML-KEM-768.
        assert_eq!(offers_held(&client).0, [K768]);
        assert_eq!(offers_held(&server).0, [K768]);
        let sizes_before = (
            client.send.seal(b"up").unwrap().len(),
            server.send.seal(b"down").unwrap().len(),
        );
        // (Those two records are not opened: put the directions back.)
        let (mut client, mut server) = switching_tunnel(Suite::Std3, 4);
        for _ in 0..9 {
            one_record_each_way(&mut client, &mut server);
        }

        // The handshake of a switch to a suite of ML-KEM-1024 has finished
        // at both ends.
        let (up, down) = ([0x11u8; 32], [0x22u8; 32]);
        client.switch_keys().unwrap().put(&up, &down, K1024);
        server.switch_keys().unwrap().put(&down, &up, K1024);

        // The client's DONE: what the client sends moves, at both ends.
        // The COMMIT that carries it uses the offer made before, with the
        // key encapsulation it was made with.
        let done = client.send.seal_switch_commit(b"done").unwrap();
        assert_eq!(
            server.recv.open_any(&done).unwrap(),
            OpenedRecord::SwitchWithKey(b"done".to_vec())
        );
        assert_eq!(
            key_encapsulations(&client, &server),
            [K1024, K1024, K768, K768]
        );
        assert_eq!(client.send.last_ratchet_key_encapsulation(), Some(K768));
        assert_eq!(server.recv.last_ratchet_key_encapsulation(), Some(K768));
        assert_eq!(client.send.key, server.recv.key);
        {
            let (at_client, at_server) = (client.send.lock_link(), server.send.lock_link());
            assert_eq!(
                (at_client.sending_kem, at_client.receiving_kem),
                (K1024, K768)
            );
            assert_eq!(
                (at_server.sending_kem, at_server.receiving_kem),
                (K768, K1024)
            );
        }

        // One direction moved, the other not: any number of key changes.
        // What the client sends now carries offers of ML-KEM-1024, which
        // the server's COMMITs use; what the server sends still carries
        // offers of ML-KEM-768, which the client's COMMITs use.
        for _ in 0..13 {
            one_record_each_way(&mut client, &mut server);
        }
        assert_eq!(server.send.last_ratchet_key_encapsulation(), Some(K1024));
        assert_eq!(client.recv.last_ratchet_key_encapsulation(), Some(K1024));
        assert_eq!(client.send.last_ratchet_key_encapsulation(), Some(K768));
        assert_eq!(server.recv.last_ratchet_key_encapsulation(), Some(K768));
        assert_eq!(
            key_encapsulations(&client, &server),
            [K1024, K1024, K768, K768]
        );

        // The server's DONE: the other direction moves.
        let back = server.send.seal_switch_commit(b"done").unwrap();
        assert_eq!(
            client.recv.open_any(&back).unwrap(),
            OpenedRecord::SwitchWithKey(b"done".to_vec())
        );
        assert_eq!(key_encapsulations(&client, &server), [K1024; 4]);
        for _ in 0..13 {
            one_record_each_way(&mut client, &mut server);
        }
        for direction in [&client.send, &client.recv, &server.send, &server.recv] {
            assert_eq!(direction.last_ratchet_key_encapsulation(), Some(K1024));
        }
        // No offer of ML-KEM-768 is left at either end.
        for end in [&client, &server] {
            let (peers, mine) = offers_held(end);
            assert!(peers.iter().chain(&mine).all(|kem| *kem == K1024));
        }
        // The same records have the sizes they had before the switch.
        assert_eq!(done.len(), back.len());
        let mut again = switching_tunnel(Suite::Std3, 4);
        for _ in 0..9 {
            one_record_each_way(&mut again.0, &mut again.1);
        }
        again.0.switch_keys().unwrap().put(&up, &down, K768);
        assert_eq!(
            again.0.send.seal_switch_commit(b"done").unwrap().len(),
            done.len()
        );
        assert_eq!(
            sizes_before,
            (
                {
                    let (mut c, mut s) = switching_tunnel(Suite::Std5, 4);
                    for _ in 0..9 {
                        one_record_each_way(&mut c, &mut s);
                    }
                    c.send.seal(b"up").unwrap().len()
                },
                {
                    let (mut c, mut s) = switching_tunnel(Suite::Std5, 4);
                    for _ in 0..9 {
                        one_record_each_way(&mut c, &mut s);
                    }
                    s.send.seal(b"down").unwrap().len()
                },
            ),
            "the same record under ML-KEM-1024 from the start"
        );

        // And back to a suite of ML-KEM-768.
        client.switch_keys().unwrap().put(&up, &down, K768);
        server.switch_keys().unwrap().put(&down, &up, K768);
        let done = client.send.seal_switch_commit(b"done").unwrap();
        server.recv.open_any(&done).unwrap();
        let back = server.send.seal_switch_commit(b"done").unwrap();
        client.recv.open_any(&back).unwrap();
        assert_eq!(key_encapsulations(&client, &server), [K768; 4]);
        for _ in 0..13 {
            one_record_each_way(&mut client, &mut server);
        }
        for direction in [&client.send, &client.recv, &server.send, &server.recv] {
            assert_eq!(direction.last_ratchet_key_encapsulation(), Some(K768));
        }
    }

    /// In a wide field, what comes after a key or a ciphertext of
    /// ML-KEM-768 is zeros: a record where it is not is refused before
    /// anything changes, and the record it should have been is then taken.
    #[test]
    fn what_a_wide_field_holds_after_ml_kem_768_material_is_zeros() {
        const SLOT: usize = 1568;
        let (mut client, mut server) = switching_tunnel(Suite::Std3, 3);

        // An offer slot: the first data record, with one byte set after
        // the spare's key.
        let keys = [
            EphemeralKemKey::new_of(KemAlg::MlKem768).unwrap(),
            EphemeralKemKey::new_of(KemAlg::MlKem768).unwrap(),
        ];
        let mut control = vec![0u8; 2 * SLOT];
        for (slot, key) in control.chunks_mut(SLOT).zip(&keys) {
            slot[..key.ek_bytes.len()].copy_from_slice(&key.ek_bytes);
        }
        let honest = body_of(REC_DATA_TWO_OFFERS, &control, b"first");
        let at = (client.send.epoch(), client.send.nonce_counter());
        for stray in [1 + SLOT + 1184, 1 + SLOT - 1, 1 + 2 * SLOT - 1] {
            let mut body = honest.clone();
            body[stray] = 1;
            client.send.set_position(at.0, at.1);
            let record = seal_raw(&mut client.send, &body);
            let err = server.recv.open_any(&record).unwrap_err().to_string();
            assert!(
                err.contains("offer slot refused: it does not hold one ML-KEM-768 key"),
                "{stray}: {err}"
            );
            assert!(!server.recv.stopped && !server.recv.opened_first_data);
            assert!(server.send.lock_link().peer_offers.is_empty());
        }
        client.send.set_position(at.0, at.1);
        let record = seal_raw(&mut client.send, &honest);
        assert_eq!(
            server.recv.open_any(&record).unwrap(),
            OpenedRecord::Data(b"first".to_vec())
        );
        assert_eq!(offers_held(&server).0, [KemAlg::MlKem768]);

        // A ciphertext field: a COMMIT to an offer of ML-KEM-768, with one
        // byte set after the ciphertext.
        let (mut client, mut server) = switching_tunnel(Suite::Std3, 3);
        one_record_each_way(&mut client, &mut server);
        one_record_each_way(&mut client, &mut server);
        assert!(client.send.next_seal_commits());
        let (kem, ek) = client
            .send
            .lock_link()
            .peer_offers
            .front()
            .cloned()
            .expect("an offer of the server's");
        assert_eq!(kem, KemAlg::MlKem768);
        let (ct, _) = encapsulate_to_of(kem, &ek).unwrap();
        let mut control = vec![0u8; Layout::WIDE.commit_control_len()];
        control[..ct.len()].copy_from_slice(&ct);
        let honest = body_of(REC_COMMIT | COMMIT_KEM, &control, b"x");
        let at = (client.send.epoch(), client.send.nonce_counter());
        let held = offers_held(&server).1;
        assert_eq!(held, [KemAlg::MlKem768]);
        for stray in [1 + 1088, 1 + 1567] {
            let mut body = honest.clone();
            body[stray] = 1;
            client.send.set_position(at.0, at.1);
            let record = seal_raw(&mut client.send, &body);
            let err = server.recv.open_any(&record).unwrap_err().to_string();
            assert!(
                err.contains(
                    "ciphertext field refused: it does not hold one ML-KEM-768 ciphertext"
                ),
                "{stray}: {err}"
            );
            assert!(!server.recv.stopped);
            assert_eq!(offers_held(&server).1, held, "the key is not taken");
            assert_eq!(server.recv.epoch(), at.0);
        }
        // The record `seal` makes there is taken.
        client.send.set_position(at.0, at.1);
        let record = client.send.seal(b"x").unwrap();
        assert_eq!(
            server.recv.open_any(&record).unwrap(),
            OpenedRecord::Data(b"x".to_vec())
        );
        assert_eq!(client.send.key, server.recv.key);
        assert_eq!(
            server.recv.last_ratchet_key_encapsulation(),
            Some(KemAlg::MlKem768)
        );
    }

    /// While one direction has moved and the other has not, the throwaway
    /// work is of the key encapsulation the real work in its place would
    /// have had: a COMMIT sealed with no offer encapsulates with that of
    /// the offers the peer makes now, and a COMMIT opened without the KEM
    /// flag, by an end with no offer outstanding, decapsulates with that
    /// of the offers this end makes now.
    #[test]
    fn in_a_tunnel_half_moved_the_throwaway_work_is_of_the_offers_it_stands_for() {
        use KemAlg::{MlKem1024 as K1024, MlKem768 as K768};

        let (mut client, mut server) = switching_tunnel(Suite::Std3, 4);
        for _ in 0..9 {
            one_record_each_way(&mut client, &mut server);
        }
        let (up, down) = ([0x11u8; 32], [0x22u8; 32]);
        client.switch_keys().unwrap().put(&up, &down, K1024);
        server.switch_keys().unwrap().put(&down, &up, K1024);
        let done = client.send.seal_switch_commit(b"done").unwrap();
        server.recv.open_any(&done).unwrap();
        // What the client sends is on ML-KEM-1024, what the server sends
        // on ML-KEM-768.
        assert_eq!(
            key_encapsulations(&client, &server),
            [K1024, K1024, K768, K768]
        );
        // No offer is held or outstanding at either end from here on, so
        // every COMMIT goes without the KEM flag.
        for end in [&client, &server] {
            let mut link = end.send.lock_link();
            link.peer_offers.clear();
            link.my_offers.clear();
            link.offer_owed = false;
        }
        /// Seal records in one direction up to and with its next COMMIT,
        /// opened at the other end: the ML-KEM-1024 encapsulations of the
        /// sender and decapsulations of the receiver that the COMMIT cost,
        /// out of one each.
        #[track_caller]
        fn a_commit(send: &mut DirectionalCipher, recv: &mut DirectionalCipher) -> (u32, u32) {
            while !send.next_seal_commits() {
                let record = send.seal(b"x").unwrap();
                recv.open_any(&record).unwrap();
            }
            let before = (
                send.ml_kem_operations().1,
                recv.ml_kem_operations().2,
                send.ml_kem_1024_operations().1,
                recv.ml_kem_1024_operations().2,
            );
            let record = send.seal(b"x").unwrap();
            recv.open_any(&record).unwrap();
            assert!(!send.last_ratchet_inputs().0, "no offer was held");
            assert_eq!(send.key, recv.key);
            assert_eq!(send.ml_kem_operations().1, before.0 + 1);
            assert_eq!(recv.ml_kem_operations().2, before.1 + 1);
            (
                send.ml_kem_1024_operations().1 - before.2,
                recv.ml_kem_1024_operations().2 - before.3,
            )
        }
        // The client's COMMIT stands for one to an offer of the server's,
        // which the server would make with ML-KEM-768.
        assert_eq!(a_commit(&mut client.send, &mut server.recv), (0, 0));
        // The server's COMMIT stands for one to an offer of the client's,
        // which the client would make with ML-KEM-1024.
        assert_eq!(a_commit(&mut server.send, &mut client.recv), (1, 1));
    }

    // ---- timing at COMMIT positions (`CommitWindow`) -----------------------

    /// These tests measure time: what they compare is the relay's timing
    /// and, with it, how the host schedules their threads. Run among the
    /// several hundred other tests, many of which load every core, they
    /// failed in some runs on a busy machine, on unchanged code (seen on
    /// 2026-11-12 and again on 2026-11-15, when half of four full runs had
    /// one or two of them fail and three runs of them alone all passed).
    /// So each is set aside from the plain run and they are run on their
    /// own, after the rest:
    ///
    /// ```text
    /// cargo test relay::tests::timing -- --ignored
    /// ```
    ///
    /// `tests/timing_tests_run_alone.rs` holds that every test of this
    /// module is set aside so, and that the continuous integration and the
    /// contributing guide run them.
    mod timing {
        use super::*;
        use std::io::{Read as _, Write as _};
        use std::net::Shutdown;
        use std::sync::mpsc;

        /// A key source that sleeps in every draw and take: a stand-in for a
        /// pad on slow storage, whose write and `fsync` take `delay` each.
        struct SlowEnd {
            inner: Arc<SimEnd>,
            delay: Duration,
        }

        impl PhysicalKeySource for SlowEnd {
            fn next_key(&self) -> Option<PhysicalKey> {
                std::thread::sleep(self.delay);
                self.inner.next_key()
            }

            fn take_key(&self, id: &[u8; PHYSICAL_KEY_ID_LEN]) -> Option<Zeroizing<[u8; 32]>> {
                std::thread::sleep(self.delay);
                self.inner.take_key(id)
            }
        }

        /// What each end's application writes, in milliseconds from the
        /// start, and how many bytes. Epochs are three records, so the third
        /// message is a boundary COMMIT, and the fourth is written while
        /// that COMMIT's window is open. B writes `B_LATER_MS` after A, so no
        /// end seals a record at the moment it opens the other's COMMIT,
        /// which would make where an offer slot falls a matter of
        /// microseconds. The 40 ms gaps are wider than the 5 to 15 ms by
        /// which a thread on a busy machine wakes late, so no two messages
        /// merge and no slot moves.
        const MESSAGES: [(u64, usize); 4] = [(150, 100), (190, 200), (230, 300), (270, 400)];
        const B_LATER_MS: u64 = 40;

        /// What one run shows, in time from the moment both ends started
        /// `splice_with`: each direction's frames on the wire (A to B, then
        /// B to A: the length, and when the observer had read it whole);
        /// when each of the peer's messages was whole at each application
        /// (at B, A's; at A, B's); and the overruns, at each end and in all.
        #[derive(Clone, Debug)]
        struct Timeline {
            frames: [Vec<(usize, Duration)>; 2],
            delivered: [Vec<Duration>; 2],
            /// When each application had written each of its messages (A's,
            /// then B's): the inputs, for reading a failure.
            written: [Vec<Duration>; 2],
            overruns: [u64; 2],
            total_overruns: u64,
        }

        /// How late each event of a run came, in milliseconds, against when
        /// the window and the inputs say it should: per direction (A to B,
        /// then B to A), the five frames and then the four deliveries, each
        /// with its name. The inputs are the application's own write times
        /// and the frames before, so a thread that wakes late (which the
        /// operating system allows, by several milliseconds on a busy
        /// machine) moves what is expected with it. With `window` the length
        /// of the window:
        ///
        /// - the opening COMMIT: `window` after the start;
        /// - a data record: when its bytes were written, or when the frame
        ///   before it left if that was later (the read waits for it);
        /// - the boundary COMMIT: the same, then `window`;
        /// - a delivery: when its frame arrived, or when the window of the
        ///   last COMMIT before it ended if that was later; for the COMMIT's
        ///   own data, `window` after it arrived.
        ///
        /// A negative value is an event that came early: for a COMMIT or what
        /// follows it, the window failed to hold. Work that the window does
        /// not hide shows as lateness.
        fn lateness(t: &Timeline, window: Duration) -> [Vec<(&'static str, f64)>; 2] {
            let ms = |d: Duration| d.as_secs_f64() * 1e3;
            let w = ms(window);
            std::array::from_fn(|d| {
                assert_eq!(t.frames[d].len(), 5, "direction {d}: {t:#?}");
                assert_eq!(t.delivered[d].len(), 4, "direction {d}: {t:#?}");
                let f: Vec<f64> = t.frames[d].iter().map(|x| ms(x.1)).collect();
                let wr: Vec<f64> = t.written[d].iter().map(|x| ms(*x)).collect();
                let dl: Vec<f64> = t.delivered[d].iter().map(|x| ms(*x)).collect();
                vec![
                    ("the opening COMMIT", f[0] - w),
                    ("the first data record", f[1] - wr[0].max(f[0])),
                    ("the second data record", f[2] - wr[1].max(f[1])),
                    ("the boundary COMMIT", f[3] - (wr[2].max(f[2]) + w)),
                    ("the record after the boundary", f[4] - wr[3].max(f[3])),
                    ("the first delivery", dl[0] - f[1].max(f[0] + w)),
                    ("the second delivery", dl[1] - f[2].max(f[0] + w)),
                    ("the boundary COMMIT's delivery", dl[2] - (f[3] + w)),
                    (
                        "the delivery after the boundary",
                        dl[3] - f[4].max(f[3] + w),
                    ),
                ]
            })
        }

        /// Frames an observer has seen one way: each one's length, and when
        /// it had been read whole.
        type FramesSeen = Arc<Mutex<Vec<(usize, Instant)>>>;

        /// Pass frames from `from` to `to`, noting each one's length and when
        /// it had been read whole; pass the close on.
        fn forward_frames(
            mut from: std::net::TcpStream,
            mut to: std::net::TcpStream,
            seen: FramesSeen,
        ) {
            loop {
                let mut len = [0u8; 4];
                if from.read_exact(&mut len).is_err() {
                    break;
                }
                let mut body = vec![0u8; u32::from_be_bytes(len) as usize];
                if from.read_exact(&mut body).is_err() {
                    break;
                }
                seen.lock().unwrap().push((body.len(), Instant::now()));
                if to.write_all(&[&len[..], &body[..]].concat()).is_err() {
                    break;
                }
            }
            let _ = to.shutdown(Shutdown::Write);
        }

        /// One end's application, on threads of its own: write `MESSAGES`
        /// at their times plus `later`, note when each of the peer's
        /// messages is whole, and close once its own are written and the
        /// peer's have all come.
        fn application(
            stream: std::net::TcpStream,
            go: mpsc::Receiver<Instant>,
            later: Duration,
        ) -> std::thread::JoinHandle<(Vec<Instant>, Vec<Instant>)> {
            std::thread::spawn(move || {
                let t0 = go.recv().unwrap();
                let mut reader = stream.try_clone().unwrap();
                let writer = std::thread::spawn(move || {
                    let mut stream = stream;
                    let mut written = Vec::new();
                    for (i, (at, len)) in MESSAGES.iter().enumerate() {
                        let when = t0 + Duration::from_millis(*at) + later;
                        if let Some(wait) = when.checked_duration_since(Instant::now()) {
                            std::thread::sleep(wait);
                        }
                        stream.write_all(&vec![i as u8 + 1; *len]).unwrap();
                        written.push(Instant::now());
                    }
                    (stream, written)
                });
                let ends: Vec<usize> = MESSAGES
                    .iter()
                    .scan(0, |sum, (_, len)| {
                        *sum += len;
                        Some(*sum)
                    })
                    .collect();
                let (mut whole, mut total, mut buf) = (Vec::new(), 0, vec![0u8; 4096]);
                while whole.len() < ends.len() {
                    let n = reader.read(&mut buf).unwrap_or(0);
                    if n == 0 {
                        break;
                    }
                    total += n;
                    let now = Instant::now();
                    while whole.len() < ends.len() && total >= ends[whole.len()] {
                        whole.push(now);
                    }
                }
                let (stream, written) = writer.join().unwrap();
                let _ = stream.shutdown(Shutdown::Write);
                while matches!(reader.read(&mut buf), Ok(n) if n > 0) {}
                (whole, written)
            })
        }

        /// Two ends, A and B, spliced through an observer on the encrypted
        /// path, each with an application on its plaintext side, both under
        /// `policy` with `keys` physical keys a side behind sources that
        /// take `delay` per draw and per take (no source under Off), and
        /// every COMMIT position held to `window`. Each end runs on a tokio
        /// runtime of its own (`ends`), its sockets registered there, as two
        /// relays on two hosts would: one end's work then cannot hold up the
        /// other end's timers, I/O or blocking pool.
        fn run(
            ends: &Ends,
            policy: PhysicalKeyPolicy,
            keys: usize,
            delay: Duration,
            window: Duration,
        ) -> Timeline {
            let ((a_send, a_recv), (b_send, b_recv)) = full_duplex_pair(3);
            let session = |send, recv| RelaySession {
                send,
                recv,
                peer_falcon_vk: Vec::new(),
            };
            let (a, b) = (session(a_send, a_recv), session(b_send, b_recv));
            if policy != PhysicalKeyPolicy::Off {
                let (end_a, end_b) = simulated_link(keys);
                for (s, inner) in [(&a, end_a), (&b, end_b)] {
                    s.use_physical_keys(Arc::new(SlowEnd { inner, delay }), policy)
                        .expect("set");
                }
            }
            let nodelay = |s: &std::net::TcpStream| s.set_nodelay(true).expect("nodelay");
            // A loopback connection: the end that connected, the end
            // accepted.
            let pair = || {
                let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
                let near =
                    std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
                let (far, _) = listener.accept().expect("accept");
                nodelay(&near);
                nodelay(&far);
                (near, far)
            };

            // The encrypted path, through the observer: A to the observer,
            // the observer to B.
            let (a_enc, from_a) = pair();
            let (to_b, b_enc) = pair();
            let seen: [FramesSeen; 2] = Default::default();
            let watching = {
                let [a_to_b, b_to_a] = seen.clone();
                std::thread::spawn(move || {
                    let (back_a, back_b) = (from_a.try_clone().unwrap(), to_b.try_clone().unwrap());
                    let forth = std::thread::spawn(move || forward_frames(from_a, to_b, a_to_b));
                    forward_frames(back_b, back_a, b_to_a);
                    forth.join().unwrap();
                })
            };

            // The plaintext sides, each with its application.
            let (mut plain, mut apps, mut go) = (Vec::new(), Vec::new(), Vec::new());
            for later in [Duration::ZERO, Duration::from_millis(B_LATER_MS)] {
                let (app, relay_side) = pair();
                let (tx, rx) = mpsc::channel();
                apps.push(application(app, rx, later));
                go.push(tx);
                plain.push(relay_side);
            }
            let b_plain = plain.pop().unwrap();
            let a_plain = plain.pop().unwrap();

            let (rt_a, rt_b) = (&ends.a, &ends.b);
            let window = CommitWindow::new(window);
            // One end on its own runtime, its sockets moved there.
            let end = |rt: &tokio::runtime::Runtime,
                       plain: std::net::TcpStream,
                       enc: std::net::TcpStream,
                       session: RelaySession,
                       window: CommitWindow| {
                rt.spawn(async move {
                    let tokio_side = |s: std::net::TcpStream| {
                        s.set_nonblocking(true).expect("non-blocking");
                        TcpStream::from_std(s).expect("into the runtime")
                    };
                    splice_with(
                        tokio_side(plain),
                        tokio_side(enc),
                        session,
                        &window,
                        IDLE_TIMEOUT,
                    )
                    .await
                })
            };
            let t0 = Instant::now();
            for tx in &go {
                tx.send(t0).unwrap();
            }
            let tasks = [
                (rt_a, end(rt_a, a_plain, a_enc, a, window.clone())),
                (rt_b, end(rt_b, b_plain, b_enc, b, window.clone())),
            ];
            let mut overruns = [0; 2];
            for (i, (rt, task)) in tasks.into_iter().enumerate() {
                overruns[i] = rt
                    .block_on(async { tokio::time::timeout(Duration::from_secs(20), task).await })
                    .expect("the session ends")
                    .expect("join")
                    .expect("splice")
                    .overruns;
            }
            let since = |t: Instant| t.saturating_duration_since(t0);
            let mut delivered: [Vec<Duration>; 2] = Default::default();
            let mut written: [Vec<Duration>; 2] = Default::default();
            // apps[0] is A's application, which receives B's messages.
            for (i, app) in apps.into_iter().enumerate() {
                let (whole, wrote) = app.join().unwrap();
                delivered[1 - i] = whole.into_iter().map(since).collect();
                written[i] = wrote.into_iter().map(since).collect();
            }
            watching.join().unwrap();
            let frames = seen.map(|s| {
                s.lock()
                    .unwrap()
                    .iter()
                    .map(|&(len, at)| (len, since(at)))
                    .collect()
            });
            Timeline {
                frames,
                delivered,
                written,
                overruns,
                total_overruns: window.overruns(),
            }
        }

        /// The two ends' runtimes, two worker threads each, kept for every
        /// run of a test so that each run finds their threads, blocking pool
        /// included, already started, as a relay that has been up for a
        /// while does.
        struct Ends {
            a: tokio::runtime::Runtime,
            b: tokio::runtime::Runtime,
        }

        impl Ends {
            fn new() -> Self {
                let runtime = || {
                    tokio::runtime::Builder::new_multi_thread()
                        .worker_threads(2)
                        .enable_all()
                        .build()
                        .expect("a runtime")
                };
                Self {
                    a: runtime(),
                    b: runtime(),
                }
            }
        }

        /// Timing tests run one at a time, so that each sees the machine as
        /// the others leave it.
        static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

        fn alone() -> std::sync::MutexGuard<'static, ()> {
            ONE_AT_A_TIME.lock().unwrap_or_else(|p| p.into_inner())
        }

        /// The least lateness of each event over `RUNS` runs of one setup,
        /// with every run checked on its own first: the frames `lengths`
        /// gives (when given), no overrun, and, under a window, nothing
        /// early. Scheduling noise on a busy machine only ever makes an event
        /// later, by up to about 20 ms on the machine these tests were
        /// written on (a load average above 30 on ten cores), so the least
        /// of a few runs is the setup's own timing; one slow wake-up in one
        /// run says nothing about the policy.
        fn least_lateness(
            ends: &Ends,
            name: &str,
            setup: (PhysicalKeyPolicy, usize),
            window: Duration,
            lengths: Option<&[Vec<usize>; 2]>,
        ) -> [Vec<(&'static str, f64)>; 2] {
            /// How early anything may seem to come: a write's time is noted
            /// once `write_all` has returned, and the relay may read the
            /// bytes a moment before that.
            const SLOP: f64 = 1.0;
            const RUNS: usize = 5;
            /// Runs the host may push past the window, per setup, before the
            /// test says the work does not fit.
            const SET_ASIDE: usize = 3;
            const DELAY: Duration = Duration::from_millis(30);
            let mut least: Option<[Vec<(&'static str, f64)>; 2]> = None;
            let (mut kept, mut set_aside) = (0, 0);
            while kept < RUNS {
                let run_no = kept + set_aside;
                let t = run(ends, setup.0, setup.1, DELAY, window);
                if !window.is_zero() {
                    // Nothing early, in any run: an overrun only makes a
                    // record later.
                    for (d, (frames, delivered)) in t.frames.iter().zip(&t.delivered).enumerate() {
                        let (Some(first), Some(_)) = (frames.first(), delivered.first()) else {
                            panic!("{name}, run {run_no}, direction {d}: nothing went: {t:#?}");
                        };
                        assert!(
                            first.1 >= window,
                            "{name}, run {run_no}, direction {d}: the opening COMMIT went \
                             before its window ended: {t:#?}"
                        );
                    }
                }
                if t.total_overruns > 0 {
                    // The host held the work up past the window: the relay
                    // counted it, and that run's timing is outside what the
                    // window claims. Run again.
                    set_aside += 1;
                    assert!(
                        set_aside <= SET_ASIDE,
                        "{name}: {set_aside} runs overran the window; the work does not fit \
                         in it: {t:#?}"
                    );
                    continue;
                }
                assert_eq!(t.overruns, [0, 0], "{name}, run {run_no}: {t:#?}");
                kept += 1;
                if let Some(lengths) = lengths {
                    for (d, want) in lengths.iter().enumerate() {
                        let got: Vec<usize> = t.frames[d].iter().map(|f| f.0).collect();
                        assert_eq!(&got, want, "{name}, run {run_no}, direction {d}: {t:#?}");
                    }
                }
                let late = lateness(&t, window);
                if !window.is_zero() {
                    for (d, events) in late.iter().enumerate() {
                        for &(what, x) in events {
                            assert!(
                                x >= -SLOP,
                                "{name}, run {run_no}, direction {d}: {what} came {:.1} ms \
                                 before its window ended: {t:#?}",
                                -x
                            );
                        }
                    }
                }
                least = Some(match least {
                    None => late,
                    Some(mut least) => {
                        for d in 0..2 {
                            for (l, x) in least[d].iter_mut().zip(&late[d]) {
                                l.1 = l.1.min(x.1);
                            }
                        }
                        least
                    }
                });
            }
            least.expect("at least one run")
        }

        /// The guarantee: with key sources that take 30 ms per draw and per
        /// take, inside an 80 ms window, every frame on the wire (the opening
        /// COMMITs, the first data records, a boundary COMMIT each way and
        /// the record after it) and every delivery to the applications comes
        /// when it does under Off, within a small tolerance, with no overrun:
        /// under Preferred, under Preferred with the keys run out, and under
        /// Required. The frames are the same, length for length, in every
        /// run. Times are measured as lateness against what the window and
        /// the applications' own write times say ([`lateness`]), because the
        /// applications' threads themselves wake late by several
        /// milliseconds, and compared as the least of five runs
        /// ([`least_lateness`]); in every run nothing comes early, so every
        /// window is seen to hold. A run in which the host itself held the
        /// work up past the window (an overrun, which the relay counts and
        /// logs) is outside what the window claims; it is set aside and run
        /// again, at most three times per setup, and more than that fails the
        /// test, since the work would then not fit in the window.
        ///
        /// The positive control, in the same test: with the window at 0, the
        /// same sources make Preferred later than Off by about the draw at
        /// the opening COMMIT and at the boundary, and by about the take in
        /// the delivery of the boundary COMMIT's data.
        #[test]
        #[ignore = "a timing test, run on its own: cargo test relay::tests::timing -- --ignored"]
        fn commit_positions_take_the_same_time_under_every_policy() {
            use PhysicalKeyPolicy::{Off, Preferred, Required};
            const WINDOW: Duration = Duration::from_millis(80);
            /// How much later or earlier than under Off an event may come.
            const TOLERANCE: f64 = 10.0;
            let _alone = alone();
            let ends = Ends::new();

            // Per direction: the opening COMMIT, the first data record with
            // its two offer slots, a data record, the boundary COMMIT with
            // 300 bytes, and the 400-byte message written during that
            // COMMIT's window. B's last record carries the slot A's COMMIT
            // made due (its fill does not change its size); A opens B's
            // COMMIT only after its own last record.
            let lengths = [
                vec![1_393, 2_657, 289, 1_441, 433],
                vec![1_393, 2_657, 289, 1_441, 1_617],
            ];
            let off = least_lateness(&ends, "Off", (Off, 0), WINDOW, Some(&lengths));
            for (name, setup) in [
                ("Preferred", (Preferred, 16)),
                ("Preferred, out of keys", (Preferred, 0)),
                ("Required", (Required, 16)),
            ] {
                let late = least_lateness(&ends, name, setup, WINDOW, Some(&lengths));
                for d in 0..2 {
                    for (&(what, x), &(_, at_off)) in late[d].iter().zip(&off[d]) {
                        assert!(
                            (x - at_off).abs() <= TOLERANCE,
                            "{name}, direction {d}: {what} {x:.1} ms late, {at_off:.1} under \
                             Off: {late:?}, Off: {off:?}"
                        );
                    }
                }
            }

            // The positive control: no window. The draw at the opening
            // COMMIT and at the boundary, and the take in the delivery of
            // the boundary COMMIT's data, 30 ms each, now show.
            let off = least_lateness(&ends, "Off, no window", (Off, 0), Duration::ZERO, None);
            let slow = least_lateness(
                &ends,
                "Preferred, no window",
                (Preferred, 16),
                Duration::ZERO,
                None,
            );
            for d in 0..2 {
                for i in [0, 3, 7] {
                    let (what, x) = slow[d][i];
                    let more = x - off[d][i].1;
                    assert!(
                        more >= 25.0,
                        "direction {d}: without a window {what} should show the 30 ms of \
                         work, but came {more:.1} ms after Off: {slow:?}, Off: {off:?}"
                    );
                }
            }
        }

        /// Work that takes longer than the window: every COMMIT position
        /// overruns, at both ends, sending and receiving; each is counted,
        /// per session and in total, and logged at WARN with the time the
        /// work took; and each record goes out at the end of the first whole
        /// number of windows the work fits in, not as soon as the work is
        /// done, so the time shows only how many windows the work took.
        #[test]
        #[ignore = "a timing test, run on its own: cargo test relay::tests::timing -- --ignored"]
        fn an_overrun_is_counted_and_logged() {
            const DELAY: Duration = Duration::from_millis(60);
            const WINDOW: Duration = Duration::from_millis(20);
            let _alone = alone();
            let mark = crate::test_log::mark();
            let t = run(&Ends::new(), PhysicalKeyPolicy::Required, 16, DELAY, WINDOW);
            // At each end: its opening COMMIT and its boundary COMMIT
            // (drawing a key), and the peer's two (taking one).
            assert_eq!(t.overruns, [4, 4], "{t:#?}");
            assert_eq!(t.total_overruns, 8, "{t:#?}");
            let lines: Vec<String> = crate::test_log::warnings_since(mark)
                .into_iter()
                .filter(|l| l.contains("COMMIT window overrun"))
                .filter(|l| l.contains("longer than the 20ms window"))
                .collect();
            assert_eq!(lines.len(), 8, "{lines:#?}");
            for what in [
                "sealing the opening COMMIT",
                "sealing a COMMIT",
                "opening a COMMIT",
            ] {
                assert!(lines.iter().any(|l| l.contains(what)), "{what}: {lines:#?}");
            }
            assert!(lines.iter().all(|l| l.contains(" took ")), "{lines:#?}");
            assert!(
                lines.iter().any(|l| l.contains("8 in total")),
                "the running total: {lines:#?}"
            );
            assert!(
                lines.iter().all(|l| l.contains(" windows (")),
                "how many windows each was held to: {lines:#?}"
            );
            // The opening COMMIT's 60 ms of work, and a little ML-KEM, fit in
            // four 20 ms windows and no fewer: it goes out at the end of the
            // fourth, not when the work is done.
            for d in 0..2 {
                assert!(t.frames[d][0].1 >= 4 * WINDOW, "{t:#?}");
            }
        }

        /// A key source whose draws and takes run one at a time, each taking
        /// `delay`, as a pad's run under its disk lock: a stand-in for a pad
        /// without a pool on storage whose write and `fsync` take `delay`.
        struct SerialEnd {
            inner: Arc<SimEnd>,
            delay: Duration,
            disk: Mutex<()>,
        }

        impl PhysicalKeySource for SerialEnd {
            fn next_key(&self) -> Option<PhysicalKey> {
                let _disk = self.disk.lock().unwrap_or_else(|p| p.into_inner());
                std::thread::sleep(self.delay);
                self.inner.next_key()
            }

            fn take_key(&self, id: &[u8; PHYSICAL_KEY_ID_LEN]) -> Option<Zeroizing<[u8; 32]>> {
                let _disk = self.disk.lock().unwrap_or_else(|p| p.into_inner());
                std::thread::sleep(self.delay);
                self.inner.take_key(id)
            }
        }

        /// What a burst shows: at A and at B, when each session's
        /// application had the peer's message whole, sorted, from the moment
        /// the sessions started; and the overruns at each end.
        #[derive(Debug)]
        struct Burst {
            delivered: [Vec<Duration>; 2],
            overruns: [u64; 2],
        }

        /// One application of a burst: once told to go, write one message of
        /// `len` bytes, wait until the peer's is whole, and close. Returns
        /// when the peer's message was whole.
        fn one_message(
            stream: std::net::TcpStream,
            go: mpsc::Receiver<()>,
            len: usize,
        ) -> std::thread::JoinHandle<Instant> {
            std::thread::spawn(move || {
                let mut stream = stream;
                go.recv().expect("go");
                stream.write_all(&vec![7u8; len]).expect("write");
                let mut got = vec![0u8; len];
                stream.read_exact(&mut got).expect("the peer's message");
                let whole = Instant::now();
                let _ = stream.shutdown(Shutdown::Write);
                let mut rest = [0u8; 64];
                while matches!(stream.read(&mut rest), Ok(n) if n > 0) {}
                whole
            })
        }

        /// The two ends of a simulated link of `keys` keys a side, each
        /// running its draws and takes one at a time, `delay` each.
        fn serial_link(keys: usize, delay: Duration) -> [Arc<dyn PhysicalKeySource>; 2] {
            let (end_a, end_b) = simulated_link(keys);
            [end_a, end_b].map(|inner| -> Arc<dyn PhysicalKeySource> {
                Arc::new(SerialEnd {
                    inner,
                    delay,
                    disk: Mutex::new(()),
                })
            })
        }

        /// `sessions` sessions between two ends A and B, all started at
        /// once: each end on its runtime, with one key source (`sources`, A's
        /// then B's; none under Off) and one window of `slots` places for all
        /// its sessions, as a relay has. Epochs are long, so each direction of
        /// each session has only its opening COMMIT. Each application writes
        /// one message at once and waits for the peer's.
        fn burst(
            ends: &Ends,
            policy: PhysicalKeyPolicy,
            sources: Option<&[Arc<dyn PhysicalKeySource>; 2]>,
            sessions: usize,
            window: Duration,
            slots: usize,
        ) -> Burst {
            const MESSAGE: usize = 100;
            let windows = [
                CommitWindow::new(window).with_slots(slots),
                CommitWindow::new(window).with_slots(slots),
            ];
            let pair = || {
                let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
                let near =
                    std::net::TcpStream::connect(listener.local_addr().unwrap()).expect("connect");
                let (far, _) = listener.accept().expect("accept");
                near.set_nodelay(true).expect("nodelay");
                far.set_nodelay(true).expect("nodelay");
                (near, far)
            };
            // Everything is set up first, so that the sessions start within
            // a moment of each other.
            let (mut ready, mut apps, mut go) = (Vec::new(), Vec::new(), Vec::new());
            for _ in 0..sessions {
                let ((a_send, a_recv), (b_send, b_recv)) = full_duplex_pair(REKEY_EVERY_RECORDS);
                let (a_enc, b_enc) = pair();
                let both = [(a_send, a_recv, a_enc), (b_send, b_recv, b_enc)];
                for (i, (send, recv, enc)) in both.into_iter().enumerate() {
                    let session = RelaySession {
                        send,
                        recv,
                        peer_falcon_vk: Vec::new(),
                    };
                    if let Some(sources) = sources {
                        session
                            .use_physical_keys(sources[i].clone(), policy)
                            .expect("set");
                    }
                    let (app, plain) = pair();
                    let (tx, rx) = mpsc::channel();
                    apps.push((i, one_message(app, rx, MESSAGE)));
                    go.push(tx);
                    ready.push((i, session, plain, enc));
                }
            }
            let t0 = Instant::now();
            for tx in &go {
                tx.send(()).unwrap();
            }
            let tasks: Vec<_> = ready
                .into_iter()
                .map(|(i, session, plain, enc)| {
                    let rt = if i == 0 { &ends.a } else { &ends.b };
                    let window = windows[i].clone();
                    let task = rt.spawn(async move {
                        let tokio_side = |s: std::net::TcpStream| {
                            s.set_nonblocking(true).expect("non-blocking");
                            TcpStream::from_std(s).expect("into the runtime")
                        };
                        splice_with(
                            tokio_side(plain),
                            tokio_side(enc),
                            session,
                            &window,
                            IDLE_TIMEOUT,
                        )
                        .await
                    });
                    (rt, task)
                })
                .collect();
            for (rt, task) in tasks {
                rt.block_on(async { tokio::time::timeout(Duration::from_secs(30), task).await })
                    .expect("the session ends")
                    .expect("join")
                    .expect("splice");
            }
            let mut delivered: [Vec<Duration>; 2] = Default::default();
            for (i, app) in apps {
                let whole = app.join().unwrap();
                delivered[i].push(whole.saturating_duration_since(t0));
            }
            for d in &mut delivered {
                d.sort();
            }
            Burst {
                delivered,
                overruns: [windows[0].overruns(), windows[1].overruns()],
            }
        }

        /// A burst of sessions opening at once, on key sources that run their
        /// draws and takes one at a time, as a pad's disk lock does
        /// (`docs/THREAT-MODEL.md` T14). The guarantee: with the window's
        /// places (two), no window overruns under Required, and every
        /// session's message reaches the peer when it does under Off, within
        /// a small tolerance; the sessions wait for places the same way under
        /// both. The positive control, in the same test: with a place for
        /// every window, the same burst overruns under Required, the work of
        /// the queued sessions piling up inside their windows, and not under
        /// Off, which was the leak (review of 2026-11-04).
        #[test]
        #[ignore = "a timing test, run on its own: cargo test relay::tests::timing -- --ignored"]
        fn a_burst_of_sessions_waits_for_places_the_same_way_under_every_policy() {
            use PhysicalKeyPolicy::{Off, Required};
            const SESSIONS: usize = 8;
            const SLOTS: usize = 2;
            const DELAY: Duration = Duration::from_millis(15);
            const WINDOW: Duration = Duration::from_millis(100);
            const RUNS: usize = 3;
            /// How much later or earlier than under Off a delivery may come.
            const TOLERANCE: f64 = 20.0;
            let _alone = alone();
            let ends = Ends::new();
            let ms = |d: Duration| d.as_secs_f64() * 1e3;

            let sources = |policy| (policy != Off).then(|| serial_link(SESSIONS, DELAY));

            // The least of a few runs of each delivery, sorted, at each end:
            // scheduling noise only ever makes a delivery later.
            let least = |policy| {
                let mut least: Option<[Vec<f64>; 2]> = None;
                for run in 0..RUNS {
                    let sources = sources(policy);
                    let b = burst(&ends, policy, sources.as_ref(), SESSIONS, WINDOW, SLOTS);
                    assert_eq!(b.overruns, [0, 0], "{policy:?}, run {run}: {b:#?}");
                    for d in &b.delivered {
                        assert_eq!(d.len(), SESSIONS, "{b:#?}");
                        // The peer's opening COMMIT window, then this end's.
                        assert!(
                            d.iter().all(|&t| ms(t) >= 2.0 * ms(WINDOW) - 1.0),
                            "{policy:?}, run {run}: a delivery before two windows: {b:#?}"
                        );
                    }
                    let times = b
                        .delivered
                        .map(|d| d.into_iter().map(ms).collect::<Vec<_>>());
                    least = Some(match least {
                        None => times,
                        Some(mut least) => {
                            for (l, t) in least.iter_mut().zip(&times) {
                                for (l, t) in l.iter_mut().zip(t) {
                                    *l = l.min(*t);
                                }
                            }
                            least
                        }
                    });
                }
                least.expect("at least one run")
            };
            let off = least(Off);
            let required = least(Required);
            for d in 0..2 {
                for (k, (r, o)) in required[d].iter().zip(&off[d]).enumerate() {
                    assert!(
                        (r - o).abs() <= TOLERANCE,
                        "end {d}, delivery {k}: {r:.1} ms under Required, {o:.1} under Off: \
                         {required:?}, Off: {off:?}"
                    );
                }
            }
            // The places are what made them wait: the last delivery comes
            // several windows after the first.
            for d in 0..2 {
                let (first, last) = (off[d][0], off[d][SESSIONS - 1]);
                assert!(
                    last - first >= 2.0 * ms(WINDOW),
                    "end {d}: deliveries from {first:.1} to {last:.1} ms: {off:?}"
                );
            }

            // The positive control: a place for every window.
            let unlimited = 2 * SESSIONS;
            let b = burst(&ends, Off, None, SESSIONS, WINDOW, unlimited);
            assert_eq!(b.overruns, [0, 0], "Off, no limit: {b:#?}");
            let sources = sources(Required);
            let b = burst(
                &ends,
                Required,
                sources.as_ref(),
                SESSIONS,
                WINDOW,
                unlimited,
            );
            assert!(
                b.overruns.iter().sum::<u64>() > 0,
                "Required, no limit: the queued draws and takes should overrun: {b:#?}"
            );
        }

        /// The same burst over two real copies of a pad, at the defaults: a
        /// window of `DEFAULT_COMMIT_WINDOW`, `DEFAULT_COMMIT_SLOTS` places,
        /// Required at both ends, sixteen sessions opening at once, with the
        /// default pool of keys drawn ahead and with none. No window overruns
        /// at either end. Without the places, a burst like this overran in
        /// most sessions on the Mac where it was measured, two copies of the
        /// pad flushing to one drive (review of 2026-11-04), and this test
        /// fails there in every run. Both ends here share that drive, which
        /// a deployment does not, and other programs may use it too: a run
        /// in which some window overran is run once more, on new copies, and
        /// the second run must not overrun.
        #[test]
        #[ignore = "a timing test, run on its own: cargo test relay::tests::timing -- --ignored"]
        fn a_burst_of_sessions_over_real_pads_does_not_overrun_the_default_window() {
            use crate::physical_pad::{generate, PadSide, PhysicalPad, DEFAULT_READY_KEYS};
            const SESSIONS: usize = 16;
            const RUNS: usize = 2;
            let _alone = alone();
            let ends = Ends::new();
            for ready_keys in [DEFAULT_READY_KEYS, 0] {
                for run in 1..=RUNS {
                    let dir = std::env::temp_dir()
                        .join(format!("pqtg-relay-burst-{}", uuid::Uuid::new_v4()));
                    std::fs::create_dir_all(&dir).expect("temp dir");
                    generate(dir.join("a.pad"), 64).expect("pad");
                    std::fs::copy(dir.join("a.pad"), dir.join("b.pad")).expect("copy");
                    let open = |name: &str, side| -> Arc<dyn PhysicalKeySource> {
                        Arc::new(
                            PhysicalPad::open(dir.join(name), side)
                                .and_then(|pad| pad.with_ready_keys(ready_keys))
                                .expect("open"),
                        )
                    };
                    let sources = [open("a.pad", PadSide::A), open("b.pad", PadSide::B)];
                    let b = burst(
                        &ends,
                        PhysicalKeyPolicy::Required,
                        Some(&sources),
                        SESSIONS,
                        DEFAULT_COMMIT_WINDOW,
                        DEFAULT_COMMIT_SLOTS,
                    );
                    drop(sources);
                    let _ = std::fs::remove_dir_all(&dir);
                    for d in &b.delivered {
                        assert_eq!(d.len(), SESSIONS, "ready_keys {ready_keys}: {b:#?}");
                    }
                    if b.overruns == [0, 0] {
                        break;
                    }
                    assert!(
                        run < RUNS,
                        "ready_keys {ready_keys}: run {run} overran too: {b:#?}"
                    );
                }
            }
        }
    }
}
