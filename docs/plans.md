# Check the plan that will run

Two implementations of the latency gate have identical [normalized evidence](lean.md). One reads rank 94 for 3,232 logical work units. The other counts six slow readings for 100. A physical plan binds the approved contract, instructions, declared price and mathematical evidence together. The Rust collector loads the exact approved bytes.

## Review a replacement

Use a trusted build and a protected owner law. The author of a replacement supplies only the implementation. Export to **new** paths. These commands run entirely on public specifications.

```sh
cargo build --locked --offline --bin pasco
pasco=target/debug/pasco
law=examples/latency.law.pasco
work=$(mktemp -d)
"$pasco" owner "$law" --out "$work/release.pdo"
"$pasco" plan --law "$law" --impl examples/latency.impl.pasco --out "$work/count.pdp"
sh proofs/check.sh --plan "$work/release.pdo" "$work/count.pdp"
```

The first command producing a file exports a canonical typed owner. Approve it independently of the proposer. For review of an external artifact, supply the previously approved owner file to Lean. Never take the approval from a candidate's copy of the law.

The plan exporter prints three SHA-256 identifiers as lowercase hex.

| Identifier | Binds |
| --- | --- |
| `contract_id` | The entire typed owner file, including unused declarations, recipient order, costs and window policy |
| `impl_id` | The physical implementation section, including scalar, width and ordered expressions |
| `plan_digest` | The complete PDP1 artifact, including the exact owner, physical instructions, price and evidence |

After verification, protect the approved plan digest separately from the deployed file. In a real review, verify and hash the same immutable snapshot. A digest provides identity. The owner controls which digests have approval.

The CLI checks for a regular file of at most 512 KiB before opening it, compares the opened handle with the path before and after opening, and bounds the read independently. On Unix it compares device and inode. [Supported Unix targets](../src/cli/decisions/plan_file.rs) also open with nonblocking and no-follow flags so a substituted FIFO cannot make the CLI wait for a writer. Use a trusted, stable directory on other targets. These checks cannot prevent in-place writes. The digest check covers the exact bytes used for execution.

For this example the following pin belongs to the six-count implementation of the original latency law. A different version needs its own review.

```sh
pin=c172aaaa50cf96bb2df7a495d200777a2ca051a13c761477dc4681a403c6f10c
"$pasco" verify-plan --law "$law" --plan "$work/count.pdp" --expect-plan "$pin"
python3 -c 'print(*([200]*94 + [201]*6))' |
  "$pasco" run "$law" --plan "$work/count.pdp" --expect-plan "$pin" --batch -
```

This preview returns `breach = true` and spends 100 logical work units. It prints all slots to the local owner. No delivery occurs. An incorrect pin, changed contract, malformed artifact or failed check stops before batch intake. The Rust commands exit 0 on success and 1 on failure. For detailed comparison outcomes and witnesses use [diff](diff.md).

## Use a prepared service

The host supplies the independently compiled law, an approved artifact digest and a [window grant](windows.md). Prepare once per approved change. Pass the checked instructions to the same permit, ledger and borrowed-buffer path as any other prepared service.

```rust
use pasco::decision::{Decision, PreparedService, WindowGrant};
use pasco::digest::Digest;

fn prepare(
    approved_law: &Decision,
    plan_bytes: &[u8],
    approved_digest: Digest,
    grant: WindowGrant,
) -> Result<PreparedService, String> {
    PreparedService::from_plan(approved_law, plan_bytes, approved_digest, grant)
}
```

The [loader](../src/decision/plan.rs) checks host ceilings before replay. It decodes the input slice once, rebuilds evidence from the physical code, and prepares that in-memory decision. File replacement after loading cannot alter execution. A collector still needs an independent sink map and one ledger per physical destination, retained across upgrades and restarts. It reserves full plan work even when evaluating only one recipient. Neither a new digest nor a code rollback replenishes the release budget.

Use `Decision::plan_bytes()` on any admitted decision, including `history.active()`. Keep a trusted [history head](decision-history.md) separately when freshness matters. Plan admission accepts equal cost within the grant. History upgrades additionally require strict improvement under the live objective.

## What the proof establishes

1. [PlanBytes](../proofs/PlanBytes.lean) compares the embedded contract byte-for-byte with the separate input. It checks typed postfix programs, both instruction limits, scalar bounds, recipient quotas, global slot order, declared laws and consistent implementations for repeated names.
2. [Owner](../proofs/Owner.lean) reconstructs the reference problem and every named theory, including unused ones. It checks reference work, combined disclosure, the optimization objective for each rule and the shared verifier allowance. `Plan.checkOwner_rules` establishes theory agreement on every valid window.
3. [Physical](../proofs/Physical.lean) models the executable queries, including the descending bit scan used for rank selection, extrema, counts and every comparison. It proves agreement with the reference semantics and proves the logical work and depth of the physical evaluation.
4. [Plan](../proofs/Plan.lean) reconstructs ordered normalized laws, views and plan expressions from the physical instructions. It checks the embedded statement, global recipient sequence and canonical PDC version, and replays under the owner's verifier ceiling. `Plan.admit_sound` proves that for every well-typed window of the approved width, the modeled execution agrees with each recipient's ordered laws, equal authorized observations produce equal outputs, the recomputed work and depth match the advertised pair, and work fits the grant. `Plan.checkedSensor` supplies that result to the [temporal model](temporal.md).

The theorem is relative to Lean's interpretation of the two byte strings. Approval of the typed law, source parsing and expansion, correctness of the compiled Rust interpreter, wall-clock behavior, history freshness, physical routing, scheduling, durable storage and delivery remain separate responsibilities. Structural byte limits bound decoding. Verification units and execution work are separate logical measures.

The independent checker exits 0 for acceptance, 1 for malformed input or a tool error, 2 for a failed semantic, binding or price check and 4 for an incomplete proof (budget exhaustion or an unproved PDC3 projection). Every nonzero exit blocks admission. Run `python3 -I tools/test_plans.py` after a debug build to compare Rust and Lean on valid and deliberately corrupted inputs. The test driver and admission command have separate entry points.

## Wire format

All integers are unsigned little-endian. Strings use a u16 byte length followed by an ASCII identifier of at most 96 bytes. The optional nominal unit may be empty. Every expression starts with its u16 instruction count, with 1 through 128 operations before and after normalization. No padding or trailing extension fields are permitted.

| PDP1 field in order | Encoding |
| --- | --- |
| Version | ASCII `PDP1`, fixing the cost schedule below |
| Owner | u32 byte count and exact typed owner file |
| Price | u64 work and u64 depth |
| Implementation | `Pasco decision implementation v1` plus NUL, u8 scalar bits, u16 width, u8 slot count and one expression per slot |
| Evidence | Remaining bytes, exactly one [PDC1, PDC2 or PDC3](lean.md) statement |

Limits are 384 KiB for the owner, 512 KiB for the full plan and 64 KiB for the evidence. The [owner encoding](../src/decision.rs) starts with `Pasco decision contract v1` plus NUL, or v2 for services with theories. Then come service name, nominal unit, u8 scalar bits, u16 width, u64 fuel and verify limits, u8 objective (1 work, 2 depth, 3 Pareto), u8 disjoint flag, u64 cadence and u64 window budget. Zero denotes an absent cadence or budget. Next come the named laws and, in v2, theory bodies. Each map starts with its u8 size and stores name/expression pairs in ascending name order. The u8 domain count precedes name, u8 quota, u8 view count and view expressions for each domain. The u8 output count precedes name, u8 zero-based domain index and reference expression for each ordered slot.

Physical opcodes 0 and 1 push false and true. Tags 2, 3 and 4 denote NOT, AND and OR. Tags 5 through 9 select rank (u16 index), minimum, maximum, count at least (u64 threshold) and count below (u64 threshold). Each query ends with a u8 comparator (0 ≥, 1 >, 2 <, 3 ≤) and u64 literal. Equality and inequality expand before encoding. Every expression leaves one Boolean on the stack.

For width `n` and scalar width `b`, rank costs `b × (n + 1)`, other queries cost `n`. A comparison has depth one plus its query work. A Boolean operator adds one level above its deepest operand. Literals have zero work and depth. Both operands contribute their work. Across slots sum work and take maximum depth.
