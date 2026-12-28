# Write a strategy proposer

An agent can learn a legal action table from counterexamples without
seeing rollout data. It starts with six unconstrained choices per node.
Each time the [monitor checker](monitors.md#language-and-admission)
rejects a choice, the host teaches the agent all permitted actions for
that cell. The agent may reconsider every choice, provided it respects
all earlier corrections.

For example, the canary permits a hold on the first failure. If the
proposer also chooses hold on the second failure, the shortest witness
can be `failed, failed`. The next request restricts the failed signal at
the node `red` with positive remaining holds to rollback. That restriction
persists even if the proposer changes its earlier choices.

The guest gets only a monitor digest, round number, node count and
masks. Treat these as public before starting. Neither raw measurements,
released histories, labels, scores nor host credentials cross this
interface. Keep the holdout outside the search process. An admitted
strategy still needs separate owner review and evidence of improvement.

## Run an import-free guest

Follow the [sandbox setup](sandbox.md#try-the-search-guest). Use the
same wasm32 memory, `request()` and `propose(len)` exports. For direct
binary protocol tests, launch
`target/sandbox-env/bin/python3 -I tools/sandbox.py --strategy FILE.wasm`.
The host selects the protocol once when it starts the child. A strategy
guest cannot switch to the graph protocol.

The [Rust helpers](../src/decision/temporal/repair.rs) decode a request
and build an answer. This minimal function picks the first available
action in wire order. A real proposer can consider all `request.cells()`
and use different preferences for each node, signal and deadline.

```rust
use pasco::decision::temporal::Action;
use pasco::decision::temporal::repair::Request;

fn propose_bytes(bytes: &[u8]) -> Result<Vec<u8>, &'static str> {
    let request = Request::decode(bytes)?;
    request.reply(|cell| cell.allowed().next().unwrap_or(Action::Pause))
}
```

## Wire format

Each process message starts with a little-endian u32 byte length,
excluding the prefix itself. The runner handles the prefix. The guest
sees the body alone. A zero-length reply ends search voluntarily.
There is exactly one outstanding request and no trailing padding.

| PTQ1 request offset | Size | Meaning |
| ---: | ---: | --- |
| 0 | 4 | ASCII `PTQ1` |
| 4 | 32 | Raw owner monitor ID |
| 36 | 2 | Little-endian u16 round, starting at zero |
| 38 | 1 | Node count N, from 1 through 64 |
| 39 | 6N | One action mask per cell |

| PTR1 reply offset | Size | Meaning |
| ---: | ---: | --- |
| 0 | 4 | ASCII `PTR1` |
| 4 | 32 | Raw SHA-256 of the exact PTQ1 body, including its magic |
| 36 | 6N | One action tag per cell in request order |

Nodes follow lexicographic name order. Each node has three pairs for
healthy, failed and inconclusive, in that order. A pair starts with
the action when at least one hold remains, followed by the action at
the deadline. Tags 0, 1, 2 and 3 mean hold, advance, rollback and pause.
A cell permits a proposed tag `t` when bit `1 << t` is set. The initial
mask 15 means the guest can try any tag. Only after a violation does
the host supply the exact owner mask for the disputed cell. The round
counts these corrections. Each learned mask is nonzero and excludes
at least one action. For example, rollback alone has mask 4.

The largest bodies are 423 bytes and 420 bytes respectively. The
[runner](../tools/sandbox.py) checks the mode, size and guest memory
bounds. The Rust host independently checks the entire answer including
the request digest, exact length, every tag and every earlier correction.
The digest binds an answer to a particular request. Anyone with that
request can produce a matching digest.

## What the host checks

The host supplies all node names and renders a complete
`.strategy.pasco` with an explicit deadline action for each signal.
It runs full monitor admission on **every** proposed table. A witness
describes a prefix of owner-permitted holds followed by one illegal
choice. The host replays the prefix, verifies the final node, remaining
budget and allowed actions, then teaches one new mask. Invalid replies,
repeated mistakes, incomplete checks and resource exhaustion grant no
authority.

With enough resources, one correction per cell and one final request
suffice. Even a 64-node table needs at most 385 requests for a compliant
proposer. The owner can impose tighter limits. See the
[Lean model and assumptions](temporal.md#from-a-permitted-strategy-to-a-measured-improvement)
and the [sandbox limits](sandbox.md#limits-and-trust).
