# Prepared decisions and release windows

[The Rust example](../examples/windows.rs) binds the
[latency law](../examples/latency.law.pasco) and an
[equivalent counting plan](../examples/latency.impl.pasco) to a host sink.
It detects one disagreement with an old Rust predicate, then independently
demonstrates three synthetic releases and rejection of a repeated window.

```sh
cargo run --locked --release --example windows
cargo test --locked --test decision_runtime
cargo test --locked --doc -- runtime
```

## A collector in Rust

The trusted host owns the baseline law, the clock, the stream of readings
and the map from physical trust domains to sink IDs. It pins the approved
contract independently of the implementation. Compile, verify and prepare
once per admitted revision. Reuse the sink's ledger on every transition,
including upgrades, rollbacks and restarts.

```rust
use pasco::Fuel;
use pasco::decision::{Decision, MemoryLedger, PreparedService, WindowGrant, WindowId};

fn example() -> Result<(), Box<dyn std::error::Error>> {
    let law = Decision::compile(include_str!("../examples/latency.law.pasco"))?;
    let approved = WindowGrant {
        contract_id: law.contract_id(),
        recipient: "release".into(),
        sink_id: 17,
        epoch: 1,
        first_tick: 0,
        max_windows: 3,
        max_fuel: 3232,
        max_verify: 2000,
    };
    let candidate = law.with_impl(include_str!("../examples/latency.impl.pasco"))
        .map_err(|r| r.message)?;
    let service = PreparedService::new(candidate, approved)?;

    let mut ledger = MemoryLedger::default();
    let id = WindowId { epoch: 1, start: 0, tick: 0 };
    let permit = service.permit(&mut ledger, 17, id)?;
    let readings = [200_u32; 100];
    let released = service.run_window_u32(&readings, &mut Fuel::new(100), permit)?;
    assert_eq!(released.sink_id(), 17);
    assert!(released.values().eq([false]));
    Ok(())
}
```

The [prepared service](../src/decision/runtime.rs) keeps only the selected
recipient's output expressions. Preparation rejects a different contract,
an unauthorized recipient, private-only slots or a source requesting more
fuel or verifier work than the host allows. The contract ID covers the
nominal unit and machine type. The collector must supply readings in that
unit. Pick the entry point matching the collector's actual buffer.

| Borrowed input | Prepared service | Legacy comparison |
| --- | --- | --- |
| `&[u16]` | `run_window_u16` | `ShadowGate::new_u16` |
| `&[u32]` | `run_window_u32` | `ShadowGate::new_u32` |
| `&[u64]` | `run_window` | `ShadowGate::new` |

Every entry point borrows the original buffer without copying it. When
the declared scalar can represent every input value, the runtime skips the
range scan. A wider buffer, such as `u32` readings for a `u16` law, gets
a full range check before release. The law retains its original thresholds
and rank precision even for a narrower buffer. Changing storage width
does not change the grant, fuel charge, schedule or release budget.

A permit borrows the service and the ledger. It moves into one execution
attempt. An unused permit spends nothing. A wrong service, invalid width
or insufficient balance leaves fuel intact. The runtime reserves the full
checked plan charge before examining values. An invalid reading or ledger
refusal can consume fuel. No failure returns a payload. A success returns
the ordered Boolean slots for this recipient, along with public routing
metadata. Only the host can perform the actual external delivery.

## What counts as a release?

One claim covers all emitted slots for a single sink and window. Both
Boolean values consume the same allowance. A domain's quota bounds the
number of slots in the message. A budget bounds the number of messages.

- **Offsets.** Assign a global stream index to the first reading in each
  window. Starts must increase. Under `window disjoint`, the next start
  must be at least the previous start plus its width. Without the clause,
  overlapping windows are allowed and may reveal additional information.
- **Cadence.** The collector supplies trusted ticks. Under `cadence fixed(10)`
  the first tick must equal the host's `first_tick` and the next must equal
  the previous tick plus ten. A skipped slot fails closed. With no fixed
  cadence the first tick is a lower bound and time cannot move backwards.
- **Budget.** The smaller of `budget` and the host's `max_windows` applies
  per sink and epoch. A single physical trust domain needs one stable
  sink ID and one shared ledger. Rebinding an alias, changing the law,
  altering the effective allowance or moving the schedule in the same
  epoch fails. Changing the implementation leaves the spent state intact.
- **Migration.** A host-authorized higher epoch starts a new budget on its
  first successful claim. It must continue after the last window and
  cannot reuse the last tick if the new cadence is fixed. Later attempts
  from older epochs fail. Retire the old service at migration and coordinate
  the switch across producers before accepting the first new claim.

The collector must prevent forged offsets, repeated samples under new
identities and attacker-selected windows. Pasco checks the supplied public
metadata. It cannot attest the origin of a slice, guarantee delivery times
or prevent the trusted host from opening a second ledger. Keep private
errors and shadow diagnostics off the release channel.

## Restart and delivery

Use `MemoryLedger` for a single process lifetime. For a trusted local
directory with advisory locking and sync, provision a new
[`FileLedger`](../src/decision/runtime/ledger.rs) once with
`FileLedger::create(path)`. On restart call `FileLedger::open(path)`.
Never automatically recreate a missing file. The creation path refuses
to overwrite an existing ledger. Keep the path and its parents private
and stable. Opening rejects symlinks and special files. On Unix, Pasco
compares the path's device and inode with those of the open handle and
rechecks them under lock before and after each update. Each claim takes
a nonblocking exclusive file lock. Lock contention fails the claim.

The 116-byte PWL1 checkpoint stores a grant digest, sink, epoch, window
bounds, tick, spent count and integrity checksum. It contains no readings
or decisions. A healthy file has two copies, at byte offsets 0 and 4,096,
for a logical length of 4,212 bytes. The checksummed start offset strictly
increases across epochs, so it also orders the copies. An empty checkpoint
precedes the first window, including one beginning at offset zero.

Each claim writes and syncs the missing or older copy first, then writes
and syncs its mirror before returning any bits. When both copies agree,
the first write alternates within the epoch. After an interrupted update,
Pasco uses the newest intact checkpoint. If that claim reached disk but
delivery never happened, it still counts as spent. Loss of either copy
after a successful release cannot make the window available again. A
legacy single-copy PWL1 file upgrades on its next successful claim.

This assumes a trusted local filesystem that honors sync and isolates
the two writes. A failed read, contradictory copies or two damaged
checkpoints require investigation. Recover from trusted current state
only. A checksum cannot prevent restoring an older valid file. Protect the
ledger against rollback independently of the public proof archive.

The release guarantee is **at most once**. A crash after a durable claim
can lose a message. If the transport retries, deduplicate delivery by sink
and window identity. For multi-host use, implement `ReleaseLedger` with a
trusted transactional store. Serialize writers for the same physical sink,
load the latest `MemoryLedger::decode` checkpoint, apply `claim`, and commit
`encode` before returning success. An ambiguous commit must fail closed.
An implementation that always reports success defeats the policy.

## Shadowing and timing

For one Boolean slot, `ShadowGate::new_u32(&service, legacy)` accepts a
trusted Rust predicate over `&[u32]`. Each call to
`gate.observe(&readings, &mut fuel)` passes the same validated slice to
the prepared decision and the predicate.
The owner can read totals through `observed()` and `disagreements()`.
The gate has no permit or release path. The legacy predicate sees raw
input and its own work is outside Pasco fuel accounting. Investigate any
difference before switching over. Agreement on sampled traffic cannot
prove the original Rust code equivalent.

```sh
cargo run --locked --release --example windows -- --bench
```

The benchmark uses a separate synthetic grant with room for all trials.
It times permit creation, validation, fuel, ledger claim and execution on
alternating borrowed `[u32; 100]` arrays at the five/six boundary.
Each call gets a fresh stream offset and tick. The in-memory path uses
no heap allocation, atomic counter
or mutex per window. Each reported median includes seven samples of
100,000 calls after warmup. Preparation, collection, durable storage and
delivery lie outside the timed loop. Compare the two plans on this workload
separately from the farm session benchmark.
