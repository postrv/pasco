# Evolving a decision

Use `pasco diff` for a read-only review. Use `pasco evolve` to adopt a
strict improvement and `pasco verify` to reconstruct the accepted history.
Only a trusted host with a [release ledger](windows.md) can turn an
admitted implementation into a live decision service.

## Try it

```sh
cargo build --locked --bin pasco
pasco=target/debug/pasco
law=examples/latency.law.pasco
work=$(mktemp -d)
book="$work/latency.plb"

"$pasco" evolve "$law" --logbook "$book" | tee "$work/admission"
head=$(awk '$1 == "head_digest" {print $2}' "$work/admission")
"$pasco" verify "$law" --logbook "$book" --expect-head "$head" --out "$work/active.pdc"
awk 'BEGIN { for (i = 1; i <= 100; ++i) print (i <= 94 ? 200 : 201) }' |
    "$pasco" run "$law" --logbook "$book" --expect-head "$head" --batch -
"$pasco" rollback "$law" --logbook "$book" --expect-head "$head"
```

The default proposer rewrites the law's comparisons into threshold counts.
Here revision 2 uses 100 work and the preview returns `breach = true`.
Rollback appends revision 3 with the original 3,232-work plan. It leaves
earlier evidence intact. Reusing the revision 2 pin now fails. To replay
the exported revision 2 statement independently, run
`sh proofs/check.sh "$work/active.pdc"` with [Lean installed](lean.md).

Supply `--impl examples/latency.impl.pasco` to propose a specific file
once. Without `--logbook` the session is temporary. The host applies
the same checker to files, external programs and built-in suggestions.
It tests semantic agreement with the **owner law** and compares costs
against the **current implementation**. A neutral rewrite can pass
review and still fail admission. The verifier also charges the proposal
bytes on live admission. A tight law budget may need more headroom
than a read-only comparison.

## Try a proposer that learns from mistakes

The [example Python process](../tools/latency_proposer.py) knows the gate
counts readings of at least 201 ms. It searches for the count cutoff by
inspecting synthetic counterexamples. It starts at 50 and learns 6. Its
first rejected guesses are expected. No observed traffic enters the loop.

```sh
"$pasco" evolve "$law" --logbook "$work/learned.plb" --attempts 8 \
    --proposer python3 -I tools/latency_proposer.py
"$pasco" verify "$law" --logbook "$work/learned.plb"
```

Run only trusted local commands. A native child inherits the user's OS
authority despite its cleared environment, piped standard streams and
deadline. The existing [Wasm sandbox](sandbox.md) handles graph proposals
only. For agents outside your trust boundary, exchange implementation
files as data and verify them on a trusted host. Treat source code and
proposal text, including retained comments, as public.

### Decision pipe protocol

Each message starts with a four-byte unsigned little-endian body length.
The host sends one UTF-8 JSON request per attempt. Each body has these fields.

| Field | Purpose |
| --- | --- |
| `schema` | `pasco.propose/v1` |
| `law` | Public owner source with line comments removed |
| `contract_id`, `impl_id`, `head` | Lowercase hexadecimal identities |
| `work`, `depth` | Live costs |
| `verify` | Minimum of remaining session allowance and per-attempt law limit |
| `previous` | Initially null, then the prior [diff report](diff.md), including any synthetic witnesses |

A reply has a zero-length body to end negotiation, or the ASCII bytes
`PDI1`, the **32 raw bytes** of the current head and 1 through 8,192
bytes of UTF-8 implementation source. Flush each reply. On stdin EOF
exit successfully without trailing output. A stale head, malformed
frame, deadline violation or failed exit cancels the entire session.
A semantic refusal instead allows another attempt on the same head.
A session with only refusals fails without saving. Successful admissions
are published together after clean process termination.

The defaults are 128 attempts, 256,000 verifier units for the session
and 5 seconds for each exchange and shutdown. Set `--attempts` (1 to 128),
`--verify-total` (clamped at 2,000,000) and `--timeout-ms` (1 to 3,600,000)
before `--proposer`. Proposal text and verification work cost fuel even
when the candidate loses. Invalid envelopes are refused before admission.
The [process tests](../tests/decision_agent.rs) include an independent reader.

## Three identities

- `contract_id` commits to the compiled owner service, input type and unit,
  every named reference expression and theory implementation, ordered
  output laws, grants and objective. Both declaration maps are encoded
  in name order, including unused entries. Formatting and comments vanish.
  Separate `*.impl.pasco` proposals never change this identity.
- `impl_id` commits to the executable expressions, scalar type and width.
  Rolling back restores the original implementation ID.
- `head_digest` commits to the ordered history, including the predecessor,
  accepted source and proof. Two histories reaching the same plan can
  have different heads. Pin the expected head in independent trusted
  storage. A checksum alone cannot identify the latest version or the
  owner who authorized it.

On an existing archive, `--expect-head` applies to `verify`, `run`,
`evolve` and `rollback`. For a mutation it checks the old head. Persist
the new head only after successful publication. Coordinate pin updates
and recovery in the host. A deployment should also bind the approved
contract and physical recipient independently. A rollback leaves the
release ledger and spent allowances untouched.

### Migrating a development build

A service without theories retains its v1 contract ID. Earlier development
builds omitted theory implementations from that ID. Services with theories
now use a v2 contract ID. Retire any old pins for those services, including
pins for removed theories. Verify the old history with the original trusted
build, review the complete law again and admit the desired proposal into a
fresh history. Archive the old evidence separately. Updating a digest in
place would bypass this review.

For a live sink, retain the same release ledger and coordinate an
[owner-approved epoch transition](windows.md#what-counts-as-a-release)
at the next authorized budget boundary. The new contract cannot reuse
the old epoch. Changing a contract must never reset spent releases early.

## PLB2 format and trust boundary

[DecisionHistory](../src/decision/history.rs) uses PLB2. Existing graph
and tagged [PLB1 histories](logbook.md) retain their format. All lengths
and counts are unsigned little endian. All digests are 32-byte SHA-256.

| In order | Bytes |
| --- | --- |
| Header | ASCII `PLB2`, contract ID, u16 record count |
| Each record | u8 action, predecessor digest, implementation ID, u16 source length, u32 evidence length, source, evidence, record digest |
| Trailer | Digest of all preceding archive bytes |

Action 0 is the unique initial anchor. Its parent is all zeroes and its
source is empty. Action 1 is an accepted upgrade. Both carry normalized
[PDC1, PDC2 or PDC3 evidence](lean.md). Action 2 restores the anchor with empty source
and evidence. Each record digest covers `Pasco decision record v2` followed
by a zero byte, the contract ID and the record up to its digest.

Opening a history compiles the trusted source, redoes admission and
regenerates every record for byte comparison. Each record's certificate
version selects its [verification schedule](lean.md#verification-schedules).
A legacy archive can still be extended with PDC2 upgrades. Its existing
head digest and historical charges remain unchanged on replay. The host rejects trailing
data, an inconsistent cost or proof, over 128 records, over
1,066,310 bytes, or over 2,000,000 units of cumulative upgrade verification.
An upgrade must leave room for a rollback. Use a trusted local directory
with locking, hard-link and rename support. Writers stage a synced
temporary file, check the prior contents under a directory lock and
publish atomically. Directory sync after publication is best effort.
Keep deployment pins and release state separate.

The Lean checker independently verifies decision equality and disclosure
for the normalized statement. Rust binds the statement to the actual
program, checks resource and authority limits and replays the history.
Neither file type carries a batch, delivery permission or spent ledger.
