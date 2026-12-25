# Owner-side kernels and timing

Build in release mode. Use a new Logbook path to start from revision 1.

```sh
cargo build --release
pasco=target/release/pasco
"$pasco" evolve examples/farm.pasco --logbook farm.logbook
"$pasco" emit examples/farm.pasco --logbook farm.logbook --wasm farm.wasm
"$pasco" bench examples/farm.pasco --logbook farm.logbook
"$pasco" bench examples/farm.pasco --logbook farm.logbook --wasm
```

Omit the Logbook on `emit` to compile the anchor. The destination must be
new. Both commands accept checked weight graphs. Tagged selectors have
a separate input and result format and remain on the Rust execution path.

## What is measured

The host independently deploys revision 1 and replays the saved history.
It compares every slot on a deterministic synthetic batch without posting
anything. Normal admission has already established the same observation
per slot for all inputs. The timed loop excludes verification, compilation,
parsing, setup and printing. The host warms up, alternates measurement
order and reports median nanoseconds per batch and throughput over seven
samples. `--iterations N` sets the batches per sample (1 to 10,000,000).
The default scales down with anchor work.

- The default measures the native Rust interpreter, including fuel
  reservation, the checked dispatch and construction of the sealed result.
  A preallocated arena and stack result storage keep allocations outside
  the loop. The result passes through an optimization barrier.
- `--wasm` runs both generated modules in Node.js. It checks both against
  Rust and times copying the same input and calling the kernel, including
  input clearing. The loop reuses one memory buffer per instance. Runtime
  compilation, JIT behavior and the JS call boundary can affect timings.

Compare revisions **within** a backend. Smaller fuel or dependency depth
does not imply fewer machine instructions or less elapsed time. On the
16-reading farm a short regular scan can beat the network, especially
when the interpreter must dispatch each compare-swap. No timing sample
can change the grant or decide admission.

### One farm measurement

On an Apple M1 Max with Rust 1.98.0 and Node.js 26.13.0, revisions 1 and 3
gave the following medians for seven samples of 500,000 batches each.
Each batch contained the same 16 synthetic readings.

| Backend | Scan (46 fuel, depth 17) | Network (38 fuel, depth 5) |
| --- | ---: | ---: |
| Rust | 109.35 ns/batch | 244.64 ns/batch |
| Wasm | 33.12 ns/batch | 39.89 ns/batch |

For a local comparison, add `--iterations 500000` to each `bench` command
above. Hardware, compiler and runtime versions can change the result.

## Wasm interface

The [emitter](../src/wasm.rs) accepts a deployed session and emits an
import-free core module. It uses scalar selects for comparison networks,
public scan lengths and a fixed 64 KiB memory. The code contains the
verified schedule and parameters. It carries no readings or board handle.

| Export | Meaning |
| --- | --- |
| `memory` | One page with no growth |
| `width`, `slots` | Immutable i32 input and ordered output counts |
| `input`, `output` | Byte offsets 0 and 8192 |
| `run() -> i32` | Clear input after evaluation and return the output offset |
| `clear()` | Clear input and output |

Write exactly `width` unsigned 16-bit weights in little-endian order.
Read two little-endian u16 lanes per output in the checked source order.
For a pair or extrema use both. For a scalar use the first, with flags
encoded as 0 or 1. Call `clear` after reading. The owner sees all slots.
The module has no release mechanism. Retain the owner-side boundary and
use the Pasco host for authorized yard publication.

The emitter and engine are trusted. [Differential tests](../tests/wasm.rs)
compare Rust and Wasm on edge cases including singleton and 4,096-wide
inputs. They do not establish a formal compiler correctness theorem.
