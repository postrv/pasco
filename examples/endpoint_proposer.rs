//! A one-shot external optimizer. See docs/proposer.md for how to run it.
use pasco::graph::proposer::Strategy;
use pasco::protocol::{Decision, serve_with};
use std::io;

fn main() -> io::Result<()> {
    serve_with(io::stdin().lock(), io::stdout().lock(), |request| {
        if request.previous != Decision::Initial {
            return Ok(None);
        }
        request.first_candidate([Strategy::Endpoints])
    })
}
