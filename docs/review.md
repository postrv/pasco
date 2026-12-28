# Review a pull request in your own repository

A maintainer approves the rule and the checks. A contributor changes an
implementation or a controller. Review runs a pinned Pasco binary on
public source data from the two commits. It needs Git and Python 3.10+.
Read the [license](../LICENSE) and [installation instructions](install.md)
before using the release.

## Bring one decision

Start with an owner-reviewed base commit. In this example the owner
copies [the evaluation law](../examples/evaluation.law.pasco) to
`gates/evaluation.law.pasco`. The initial `gates/evaluation.impl.pasco`
contains one implementation.

```pasco
implement pass = !(CountBelow(batch, 80Score) > 5 || CountBelow(batch, 40Score) > 0)
```

Commit the following as `.pasco.json` in the repository root.

```json
{
  "schema": "pasco.review/v1",
  "gates": [
    {
      "name": "evaluation",
      "law": "gates/evaluation.law.pasco",
      "recipient": "release",
      "implementation": "gates/evaluation.impl.pasco",
      "required": ["cases", "sensor"]
    }
  ]
}
```

For a Python-only application start with `"required": ["cases"]` and omit
`implementation`. The base check validates generation of synthetic tests.
Run the team's Python function against those tests in a **separate
application job**. For example, adapt the [release test](../examples/test_evaluation.py)
and run it with pytest. Set `PASCO` to the trusted CLI. Review the contract
ID and independent oracle whenever adapting the example to another law.

## Reproduce locally

Run `bundle="$PWD"` inside the trusted unpacked release, then change to
the repository you want to review. Supply the exact approved base and proposed merge
commits. For a local exercise, commit the example above, change `40Score`
to `39Score` in the implementation and commit that change on a test branch.
Use the two successive commits from the root of that repository.

```sh
python3 -I "$bundle/tools/pasco_review.py" --pasco "$bundle/bin/pasco" \
  --base "$(git rev-parse HEAD^)" --candidate "$(git rev-parse HEAD)"
```

This example should exit 1 with a blocked sensor check. Restore the
threshold and run the same command with the original base ID and the
corrected proposal. A completed review emits one `pasco.review-result/v1`
JSON object. Only exit 0 with `status` equal to `passed` succeeds. The
report records both commit IDs, the manifest digest and the scope of each
check. Review stops at the first failure. A missing or malformed report
must block CI too. Uncommitted files are ignored.

## Choose what the check means

| Required check | Evidence | Extra manifest fields |
| --- | --- | --- |
| `cases` | A complete, untruncated `pasco.case/v1` stream with stable IDs, input types, sequence and recipient. No application runs. | None |
| `sensor` | The proposed Pasco implementation preserves the ordered laws and disclosure policy under the owner's budget. | `implementation` |
| `controller` | The strategy respects all reachable obligations, including inherited state. Requires `sensor`. | `strategy` |
| `composition` | The checked sensor plan, monitor, controller, stage work and owner-approved effects fit together. Requires `sensor` and `controller`. | `effects` |

For a [composed evaluation](https://github.com/postrv/pasco/tree/v0.2.0/examples/signalbook)
use the following gate in the same manifest. The effect grant belongs
to the owner. The candidate can propose a different strategy.

```json
{
  "name": "promotion",
  "law": "examples/signalbook/evaluation.law.pasco",
  "recipient": "release",
  "implementation": "examples/evaluation.impl.pasco",
  "strategy": "examples/signalbook/two.strategy.pasco",
  "effects": "examples/signalbook/evaluation.effects",
  "required": ["cases", "sensor", "controller", "composition"]
}
```

The review generates the physical plan locally, checks its digest and
uses the grant from the approved commit. This binds the artifacts for
review. Deployment still requires independent plan approval and a host.
No review releases private data, grants a permit or compares rollout
outcomes. A faster implementation is optional.

Each manifest has 1–16 uniquely named gates. Name only the fields needed
for the selected checks. Each path must identify a nonempty, non-executable
regular Git blob up to 64 KiB, encoded in UTF-8. Use relative paths up to
256 ASCII characters with letters, digits, underscores, dots, hyphens and
directory separators. Duplicate keys, unknown fields, symlinks, incomplete
streams, unproved results, and edits to the manifest, law or required grant
block review. Use `--manifest PATH` to select a different file locally.

## Add GitHub Actions

1. Review the Linux x86-64 archive digest from the [release](https://github.com/postrv/pasco/releases/tag/v0.2.0).
   Set the repository Actions variable `PASCO_LINUX_SHA256` to its 64 lowercase
   hex digits. The workflow checks that pin before extracting the package.
2. Commit the caller below as `.github/workflows/pasco.yml`. Keep the
   full commit pin. Review workflow changes and the archive digest
   together before upgrading.
3. Protect the caller and its required status check through repository
   rules. Require the separate application test job if it tests foreign
   code. Bootstrap and change owner policy in a separately authorized
   owner review. The ordinary implementation check intentionally blocks
   policy edits even if the new policy would accept the candidate.

```yaml
name: Release gates
on: pull_request
permissions:
  contents: read
jobs:
  pasco:
    uses: postrv/pasco/.github/workflows/review.yml@1b54f38d32787ebd7214fc1de60b32aeebbb8315 # v0.2.0
```

The v0.2.0 workflow above always reads `.pasco.json`. The next revision
also shows failure reasons and synthetic counterexamples in the GitHub
step summary. After pinning a revision with the optional `manifest` input,
add the following alongside `uses` to override the default. Keep the path
fixed in the owner-reviewed caller.

```yaml
    with:
      manifest: approved/release.json
```

The [workflow](https://github.com/postrv/pasco/blob/v0.2.0/.github/workflows/review.yml)
fetches the proposed GitHub merge and both parents into a bare repository.
Only the fetch step receives the read token. A stale or missing merge
blocks review. The checker reads Git objects directly and copies approved
paths into fresh temporary files. It never checks out the proposed tree,
accepts a checker from the proposal or executes a proposed Python script.
Keep secrets and production data out of both jobs. The reviewing workflow,
approved base revision, release pin, Git, runner and owner configuration
remain trusted. An unprotected caller could skip the check entirely.
