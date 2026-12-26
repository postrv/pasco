# Resuming a verified service

For decision laws, see [PLB2 and pinned replay](decision-history.md).
This page describes PLB1 graph and tagged selection archives.

A Logbook stores the public evidence Pasco needs to repeat every accepted
decision. Use a new path for the first command. These examples assume
`cargo build --release` and run from the project directory.

```sh
pasco=target/release/pasco
"$pasco" evolve examples/farm.pasco --logbook farm.logbook --attempts 1
"$pasco" evolve examples/farm.pasco --logbook farm.logbook --proposer builtin
"$pasco" verify examples/farm.pasco --logbook farm.logbook
printf '%s\n' '52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59' |
  "$pasco" run examples/farm.pasco --logbook farm.logbook --batch -
"$pasco" rollback examples/farm.pasco --logbook farm.logbook
```

The first process reaches revision 2. The next starts at 2 and reaches
3. The run costs 38 fuel. Rollback appends revision 4 with the original
46-fuel graph. It retains the earlier proofs and refuses a second rollback
without another upgrade. Only `evolve` may create a Logbook.

## What gets checked

The [loader](../src/logbook.rs) starts from the freshly compiled source,
constructs the anchor again and replays every upgrade through normal admission
with its own source-limited verification allowance. It invokes the owner
rollback operation for each rollback. It compares every regenerated record
byte for byte and checks the resulting chain. The next optimization session
gets its own attempt and verification budgets. The 128-record history limit
continues across sessions, including the reserved rollback slot.

A run with a saved graph first checks the archive before reading the batch,
then replays under the live owner's bindings. Batches, keys, noticeboards,
refused proposals and spent release bits stay out of the file. Every CLI
invocation represents a new batch. A host that needs to prevent repeat
releases across invocations must retain its own batch identity and authority.

## PLB1

All integers use unsigned little-endian encoding. After the four bytes
`PLB1`, store a 32-byte compiled source digest and a two-byte entry count.
The graph digest hashes the domain separator `Pasco source v1` followed by
a zero byte, the four-byte service name length, the name and the canonical
deployment record. The record commits to the checked graph, ordered slot
bindings, grants, objective and resource limits. Comments and local names
that compile away do not change the digest.

Each entry has a 134-byte NLR3 header, a four-byte payload length and up
to 8192 bytes of evidence. Deployment stores the canonical PGR1 anchor
with a zero predecessor. Upgrades store the original accepted PGR1
frames. Rollback has an empty payload and reuses the anchor. A final
SHA-256 digest covers all preceding bytes. Trailing data is invalid.

The host saves a successful session using a synced temporary file and
an atomic publication on the same filesystem. Concurrent Pasco writers
compare the previous content under a short advisory directory lock.
Use a trusted local directory that supports locks, hard links and rename.
Directory sync after publication is best effort. Failed proposals cannot
write files through this protocol. A native child still has OS privileges.

Keep an independently trusted copy of the last verified head if freshness
matters. A valid older history or a different valid history can pass replay.
The digest provides integrity, and carries no signature from an owner.

For tagged selection the source digest also binds the verification cap
and the selector-specific deployment record. The initial tag-order fold
is determined by the source and the deployment payload is empty.
Lemma registration and upgrades store the original NLG1 proofs. Replay
rebuilds the ordered lemma table through the same metered admission path.
Rollback leaves that table intact.
