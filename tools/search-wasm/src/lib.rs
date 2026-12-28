//! A synchronous guest with one fixed input/output buffer and no host imports.
#[path = "../../../examples/support/search.rs"]
mod search;

use pasco::decision::temporal::{Action, Signal, repair};
use pasco::protocol::Request;
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

const MAX_REPLY: usize = 8192;
static BUFFER: [AtomicU8; MAX_REPLY + 34] = [const { AtomicU8::new(0) }; MAX_REPLY + 34];

fn graph(bytes: &[u8]) -> Option<Vec<u8>> {
    let mut req = Request::decode(bytes).ok()?;
    req.max_bytes = req.max_bytes.min(MAX_REPLY);
    let graph = search::best(&req).ok()??;
    graph.encode_width(req.width, req.head).ok()
}

// Rebuild the table from the public masks on every round. Each regular
// cell is immediately followed by its deadline cell. Prefer the same
// decision at the deadline, replacing a hold with a pause.
fn strategy(bytes: &[u8]) -> Option<Vec<u8>> {
    use Action::{Advance, Hold, Pause, Rollback};

    let request = repair::Request::decode(bytes).ok()?;
    let mut deadline = Pause;
    request
        .reply(|cell| {
            if cell.deadline && cell.allows(deadline) {
                return deadline;
            }
            let preference = match cell.signal {
                Signal::Healthy => [Advance, Hold, Pause, Rollback],
                Signal::Failed => [Hold, Rollback, Pause, Advance],
                Signal::Inconclusive => [Pause, Rollback, Hold, Advance],
            };
            let choice = preference
                .into_iter()
                .find(|&a| cell.allows(a))
                .unwrap_or(Pause);
            deadline = if choice == Hold { Pause } else { choice };
            choice
        })
        .ok()
}

// SAFETY: These two names are unique exports of this standalone Wasm module.
// The host writes the request between calls and reads the reply on return.
#[unsafe(no_mangle)]
pub extern "C" fn request() -> i32 {
    BUFFER.as_ptr() as i32
}

// SAFETY: As above. No host-provided pointers are dereferenced.
#[unsafe(no_mangle)]
pub extern "C" fn propose(len: i32) -> i32 {
    let Some(input) = usize::try_from(len).ok().and_then(|n| BUFFER.get(..n)) else {
        return 0;
    };
    let bytes: Vec<_> = input.iter().map(|b| b.load(Relaxed)).collect();
    let reply = if bytes.starts_with(b"PTQ1") {
        strategy(&bytes)
    } else {
        graph(&bytes)
    };
    let Some(reply) = reply else {
        return 0;
    };
    if reply.len() > MAX_REPLY {
        return 0;
    }
    let Ok(out_len) = i32::try_from(reply.len()) else {
        return 0;
    };
    for (dst, src) in BUFFER.iter().zip(&reply) {
        dst.store(*src, Relaxed);
    }
    out_len
}
