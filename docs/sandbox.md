# Sandboxed proposers

Run a WebAssembly optimizer over Pasco’s [public proposer protocol](proposer.md).
The Rust host keeps the batch, disclosure grants, verifier and logbook. The
guest sees a copy of the public request and can return one candidate per turn.

## Try the search guest

Run these commands from the repository root. The CLI embeds the runner
and resolves the interpreter at `target/sandbox-env/bin/python3` under
the source directory used at build time. Keep this environment trusted
and recreate it after `cargo clean`. Use `--sandbox` with `evolve` for
weight graphs or with [`compete`](agency.md) for rollout strategies.
The latter uses a separate [table protocol](strategy-protocol.md).
Neither mode can be combined with a native `--proposer` command. The Python dependency lives in
a local virtual environment. The Rust host has no Wasmtime dependency.

```sh
python3 -m venv target/sandbox-env
target/sandbox-env/bin/python3 -I -m pip install --only-binary=:all: -r tools/requirements-sandbox.txt
target/sandbox-env/bin/python3 -I tools/test_sandbox.py -v

rustup target add wasm32-unknown-unknown
cargo build --locked --release --target wasm32-unknown-unknown \
  --manifest-path tools/search-wasm/Cargo.toml --target-dir target/search-wasm
guest=target/search-wasm/wasm32-unknown-unknown/release/pasco_search.wasm
cargo run --locked --release --bin pasco -- evolve examples/farm.pasco --sandbox "$guest"
```

The [search guest](../tools/search-wasm/src/lib.rs) combines the projection
and endpoint rewrites. On a fresh farm deployment it reaches 38 fuel and
depth 5 in a single proposal costing 307 verifier units.

For direct protocol testing, run `target/sandbox-env/bin/python3 -I tools/sandbox.py FILE.wasm`.
The [runner](../tools/sandbox.py) reads and writes binary messages with
four-byte little-endian lengths. Diagnostic messages go to stderr.

## Guest interface

Supply a binary WebAssembly core module with no imports. Export a wasm32
linear memory named `memory` and two functions.

| Export | Signature | Meaning |
| --- | --- | --- |
| `request` | `() -> i32` | Return the byte offset of the input/output buffer in guest memory. |
| `propose` | `(i32) -> i32` | Receive the request size and return the reply size at the same offset. |

For graph search the runner calls `request` for each turn and copies the raw `PGQ1` bytes to
that offset. A buffer of 8,226 bytes accommodates every supported request.
On return from `propose`, a positive length selects the raw `PGR1` bytes
to send back. Zero ends the conversation successfully. The runner owns
both stream length prefixes. The guest keeps its memory between turns.
It receives no host pointers.

The runner rejects invalid offsets, sizes and message magic. Pasco checks
the complete graph, proof, head, costs and grants. The host may stop at
its attempt or verifier limit without making a further call.

## Limits and trust

| Resource | Limit |
| --- | --- |
| Binary module | 4 MiB before compilation |
| Guest instances | One per process |
| Linear memory | One unshared wasm32 memory, at most 32 MiB including growth |
| Tables | At most one, up to 4,096 elements |
| Wasm stack | 512 KiB |
| Wasmtime execution fuel | 20,000,000 for initialization, then a fresh 20,000,000 shared by each pair of calls |
| Graph request and reply | 8,226 and 8,192 bytes respectively |

The runner uses [Wasmtime’s store limits and fuel metering](https://bytecodealliance.github.io/wasmtime-py/).
It supplies no WASI or host functions. This leaves the guest without file,
network, clock, environment or process APIs. See [Wasmtime’s security
model](https://docs.wasmtime.dev/security.html) for the runtime boundary.

These limits apply to guest execution. Python, Wasmtime, module compilation
and the operating system remain trusted. The process can use more memory
than the guest’s linear memory limit. Fuel measures Wasmtime work independently
of Pasco’s verification and execution balances. For graph search, the outer host’s
`--timeout-ms` bounds elapsed time per exchange, including startup and
compilation on the first turn. Keep the runner and its environment under
host control. Native commands launched through `--proposer` retain the
local account’s privileges.
