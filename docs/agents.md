# Searching for rewrites

The [farm service](../examples/farm.pasco) has five clients of the same scan.
The search proposer finds three improvements. It can send any one of them
as a single [PGR1 construction proof](proposer.md).

| Changes | Work | Depth | Verification units |
| --- | ---: | ---: | ---: |
| Starting graph | 46 | 17 | 0 |
| Bypass the intermediate difference for both tests | 46 | 16 | 91 |
| Replace the scan with an endpoint network | 38 | 6 | 307 |
| Make both changes | 38 | 5 | 307 |

The two 307-unit proofs have the same length. The last one also changes two
parent indices. That makes the two tests independent of the difference
projection at no extra verification cost.

## Try it locally

From the repository root, build the CLI and the [native proposer](../examples/search_proposer.rs).

```sh
cargo build --locked --bin pasco --example search_proposer
target/debug/pasco evolve examples/farm.pasco \
  --proposer target/debug/examples/search_proposer
```

Expect one accepted proposal and a second revision with work 38 and depth 5.
Try `verify <= 91` in a copy of the source to make the cheaper bypass the only
affordable option. The host always checks the actual proof and the grant.

The [search](../examples/support/search.rs) explores at most 24 distinct
graphs, including the starting graph, up to four transformations deep. It
tries removing identity projections, pruning unused nodes, sharing scans,
bypassing differences, fusing independent flags and replacing an endpoint
scan with a tournament. It keeps intermediate states even when they would
not qualify for deployment on their own.

The proposer compares the ordered observations, estimates execution work,
depth and verifier charges, and filters by the public policy. Under Pareto it
chooses the least work, then least depth, then lowest verification charge
among eligible graphs. Under a depth objective it prioritizes depth. These
are bounded search results without a guarantee of optimality. The search
skips graphs containing probe-based flag schedules. It stops on a decline.

## Use the same search inside Wasmtime

Follow the [sandbox setup and build instructions](sandbox.md). The
[guest](../tools/search-wasm/src/lib.rs) compiles the same Rust search to
`wasm32-unknown-unknown`. Its only exports are memory and the two entry points
`request` and `propose`. The runner handles the transport prefix. A shared
8,226-byte buffer holds a raw PGQ1 request or a PGR1 reply of up to 8,192 bytes.

## Let a model choose a plan

The [Python adapter](../tools/llm_proposer.py) invokes a command you specify.
It works offline with a local model that reads one JSON object from stdin,
writes one JSON answer to stdout and exits. It needs Python 3 and the
native proposer built above. The following example uses a deterministic
stand-in to choose the lowest depth. It makes no model or network calls.

```sh
python=$(python3 -c 'import sys; print(sys.executable)')
target/debug/pasco evolve examples/farm.pasco \
  --proposer "$python" -I tools/llm_proposer.py \
  --helper "$PWD/target/debug/examples/search_proposer" -- \
  "$python" -I -c '
import json, sys
menu = json.load(sys.stdin)
pick = min(menu["choices"], key=lambda c: c["depth"])
print(json.dumps({"choice": pick["id"]}))
'
```

Replace the program and arguments after `--` with your model command.
The adapter invokes it directly without a shell and passes an empty
environment. Use absolute executable paths. A model call has three seconds
by default. For a slower command, set `--model-timeout 20` before the
adapter's `--` and `--timeout-ms 30000` before the host's `--proposer`.
The outer deadline also covers search and process startup.

The JSON object has three fields.

- `task` gives the selection instructions.
- `graph` includes width, revision, objective, current cost, verifier
  allowance, node descriptions in index order and output producer indices.
- `choices` contains numeric IDs, rewrite sequences, work, depth and
  estimated verifier cost. The adapter keeps the encoded proofs locally.

Return `{"choice": 1}` for menu entry 1 or `{"choice": 0}` to stop. The
adapter rejects unknown IDs, additional fields, non-integer choices and
answers over 1,024 bytes. On an empty menu it stops without calling the
model. The adapter sends the selected proposal to the host for verification.

The adapter and model command run as **native programs** with the local
account's permissions. Use trusted executables. The prompt carries public
graph structure and excludes private readings, host capabilities and board
identity. A networked command can send the prompt outside the machine.
Review the proposed disclosure before configuring such a command.

## Checks

```sh
cargo test --locked --example search_proposer
python3 -I tools/test_agents.py -v
```

The process tests use a local stand-in. They also compare the complete
native and Wasm revision traces when the sandbox environment and guest are
present.
