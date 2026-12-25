# External proposers

`pasco evolve` starts a live, in-memory service from a checked source file.
The Rust host keeps the batch, authorization handles, verifier balance and
revision history. A separate process receives a public plan and can propose
a replacement. Every candidate goes through the same graph checker as an
in-process proposal.

```sh
cargo build --release
target/release/pasco evolve examples/farm.pasco --proposer builtin
target/release/pasco evolve examples/farm.pasco --proposer target/release/pasco proposer
```

Both commands start the [deterministic proposer](../src/graph/proposer.rs)
as a child. The second shows how to supply an executable and arguments.
Put host options **before** `--proposer`. Everything following the executable
is passed to that program verbatim except the reserved `--sandbox` flag.
Use [`--sandbox MODULE.wasm`](sandbox.md) on its own for a guest without
host imports. Pasco does no shell evaluation.

With no batch, the host binds an inert placeholder and checks revisions
without executing the graph or releasing a result. To run the final graph
on the host, supply `--batch -` and pipe in exactly the declared number of
weights. Only the final accepted graph runs. Each CLI invocation starts
a fresh service, batch and board.

```sh
printf '%s\n' '52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59' |
  target/release/pasco evolve examples/farm.pasco --batch - --proposer builtin
```

The sample starts at 46 fuel and depth 17. The first proposal spends 91
verification units and lowers depth to 16. The next spends 307 and reaches
38 fuel and depth 5. The host can then display four private owner views and
post one true flag to the local board.

## Write a proposer in Rust

The [one-shot example](../examples/endpoint_proposer.rs) uses
`pasco::protocol::serve_with` to handle framing, attach the current head
and flush each reply. Its callback tries one endpoint network and stops
when the host returns its decision. You can substitute a search over
`request.plan` and return `Ok(Some(candidate))` or `Ok(None)` to finish.

```sh
cargo build --release --bin pasco --example endpoint_proposer
target/release/pasco evolve examples/farm.pasco --proposer target/release/examples/endpoint_proposer
```

This version reaches 38 fuel and depth 6 in one submission for 307
verification units. The band and flag still read the intermediate gap.
The built-in proposer removes that extra dependency to reach depth 5.

## Protocol version 1

Use binary stdin and stdout. Every message has a four-byte unsigned
little-endian length **excluding the length itself**. Read exactly that many
bytes. Flush after every write. All integers below are unsigned and
little-endian. The host speaks first and there is one reply per request.

| Request offset | Size | Meaning |
| ---: | ---: | --- |
| 0 | 4 | ASCII `PGQ1` |
| 4 | 1 | Previous decision. 0 starts the conversation, 1 means accepted, 2 means declined. |
| 5 | 1 | Objective. 1 for work, 2 for depth, 3 for Pareto. |
| 6 | 8 | Current worst-case execution fuel |
| 14 | 8 | Current dependency depth |
| 22 | 8 | Source verification allowance per attempt |
| 30 | 4 | Maximum reply size in bytes |
| 34 | remaining | Complete [PGR1 frame](milestone-7.md#frame-and-limits) for the incumbent, including width, revision and head digest |

Reply with a length-prefixed **PGR1** candidate that names the current
revision and digest. Supply one producer per output in the original order.
Omit grants, destinations, weights and costs. The checker derives the
meaning and cost itself. On acceptance, start again from the new request.
On a decline, try a different rewrite of the unchanged plan. To finish,
write four zero bytes, flush and exit successfully. A host that reaches its
budget may close the conversation without another request.

The [Rust protocol module](../src/protocol.rs) provides `Request::decode`
and a complete reference loop. Other programs can use the same wire format.
A deployment with the same public policy and history can have the same
digest. A digest detects stale or different histories. Authority to submit
comes from the host opening the channel, and the host always rechecks the
actual bindings.

## Limits and history

| Option | Default | Scope |
| --- | ---: | --- |
| `--attempts` | 128 | Total candidate submissions. The host can lower this ceiling. |
| `--verify-total` | 256000 | Shared verification balance. A decline still spends the work already reserved. |
| `--timeout-ms` | 5000 | Deadline per exchange and for clean shutdown. |
| `--logbook FILE` | off | Create or resume a [verified history](logbook.md) with accepted proofs. |
| `--ledger FILE` | off | Save the verified compact chain to a new file. Existing files are preserved. |

The source’s `verify` clause also caps each attempt. The default reply cap
is 8 KiB. The host rejects oversized lengths before allocating the body.
A malformed complete candidate is declined. A broken exchange, timeout or
failed clean shutdown ends the session with an error.

An optional ledger contains consecutive 134-byte [NLR3 records](../src/evolution/ledger.rs).
The three farm revisions occupy 402 bytes. Each record commits to the
previous digest and the accepted material. Keep an independently trusted
head to compare histories. The compact file alone cannot reconstruct the
graphs, and the next invocation does not resume from it.

## Trust boundary

The host clears the child’s environment and uses dedicated pipes. The
request contains no source path, sample weights, private result, owner key,
board identity or detailed rejection log. A native proposer still runs with the
local account’s operating-system privileges. Only run executables you trust
on that account or supply your own isolated launcher. The host limits
protocol traffic and verification work. It does not impose a system-wide
CPU, memory, filesystem or network sandbox.

## Tagged selection

For a `Flock<N>` service, the host launches `pasco selection-proposer`
by default. The same transport carries [PSQ1 requests](../src/selection_protocol.rs).
The first 34 bytes use the graph request layout with magic `PSQ1`, work
measured in merges and the byte limit applying to the inner NLG1 proof.
Then come the revision (u64), head digest (32 bytes), lemma count (u8),
one 32-byte digest per local ID in order and a proof-free NLG1 selection
snapshot. These carry neither tags nor readings.

The reply is `PSR1`, the same revision and digest, a kind byte and a
complete [NLG1 proof](../src/proof/wire.rs). Kind 3 proposes a primitive
lemma and kind 1 proposes a replacement using primitive steps or registered
IDs. Zero length ends the session. The host charges ingress and the
45-byte envelope, checks the head, then meters the inner proof. The
host independently checks the observation, candidate, cost and primitive
derivation before any change. Duplicates cannot advance the revision.
