//! A synchronous guest with one fixed input/output buffer and no host imports.
#[path = "../../../examples/support/search.rs"]
mod search;

use pasco::protocol::Request;
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

const MAX_REPLY: usize = 8192;
static BUFFER: [AtomicU8; MAX_REPLY + 34] = [const { AtomicU8::new(0) }; MAX_REPLY + 34];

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
    let Ok(mut req) = Request::decode(&bytes) else {
        return 0;
    };
    req.max_bytes = req.max_bytes.min(MAX_REPLY);
    let Ok(Some(graph)) = search::best(&req) else {
        return 0;
    };
    let Ok(reply) = graph.encode_width(req.width, req.head) else {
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
