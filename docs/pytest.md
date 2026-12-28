# Test an existing Python function with Pasco

[Install Pasco 0.2.1](install.md) and copy [`tools/pasco_pytest.py`](../tools/pasco_pytest.py)
next to your test file. Keep the [license](../LICENSE) with the copy.
The helper uses only the Python 3.10+ standard library. Pytest is optional.
The trusted CLI evaluates the law. Your test supplies the function you
already use to make the decision.

## Run the example

Starting in the unpacked archive with pytest in your Python environment,
set `PASCO` to the verified binary and make a separate test directory.

```sh
export PASCO="$PWD/bin/pasco"
work=$(mktemp -d)
cp tools/pasco_pytest.py examples/evaluation.law.pasco LICENSE "$work/"
cd "$work"
```

Save the following as `test_gate.py`. The function has a deliberately
weakened floor of 39. In a real project import your function instead.

```python
from pathlib import Path

import pytest
from pasco_pytest import cases

OWNER = dict(
    recipient="release",
    contract_id="8d0af4515f12776d77d80ebca73cf2ec11d3890528d049d26e430a1ada4f9b7b",
)
LAW = Path(__file__).with_name("evaluation.law.pasco")
SUITE = cases(LAW, **OWNER)


def release(scores):
    return sum(x >= 80 for x in scores) >= 95 and min(scores) >= 39


@pytest.mark.parametrize("case", SUITE, ids=lambda case: case.id)
def test_release(case):
    case.assert_matches(release(case.input))
```

Run `python3 -m pytest -q -x test_gate.py`. The failure includes the
case ID and a synthetic window with a single 39 among 99 scores of 80.
Change 39 to 40 and rerun that exact case using the node ID from pytest.
Then run the full suite.

```sh
python3 -m pytest -q 'test_gate.py::test_release[ed367d890fb496d04d9bc9f9bf05826b65767d52a5473fbfcf1983e55ff79e25]'
python3 -m pytest -q test_gate.py
```

## Adapt it to your law

1. Review the law and who may receive each output. Use a trusted CLI to
   inspect `pasco cases LAW --recipient NAME --jsonl`. Record the approved
   `contract_id` and `recipient` in your test. Never derive the expected
   pin from the stream under test. Update it only after reviewing a policy
   change.
2. For a temporal law, inspect `cases LAW --sensor --recipient NAME --jsonl`
   and also supply `monitor_id=` with the reviewed digest. This selects
   sensor examples only. [Controller and composition checks](review.md)
   remain separate.
3. Call `cases(law, **OWNER)`. Pass `pasco=` for an explicit binary path.
   Otherwise the helper uses `PASCO` or the `pasco` command on PATH.
   It expects version 0.2.1. The version check detects mismatches. Verify
   the executable independently using the approved archive digest.

You can also loop over the returned tuple in plain Python. Each immutable
`Case` has an ordered `input` tuple, ordered `outputs` names, `expected`
Boolean tuple, `scalar`, `unit`, `reason`, `id` and the approval fields.
For one output pass a Boolean to `assert_matches`. For several outputs
pass a tuple or list of Booleans in emission order, retaining duplicates.
Integers such as 0 and 1 are rejected. If the application modifies its
input, pass it a copy with `list(case.input)`.

## Keep a regression offline

After a failure, select the example by ID from the validated suite and
write a new file. Run this once from the test directory.

```python
from test_gate import SUITE

failed_id = "ed367d890fb496d04d9bc9f9bf05826b65767d52a5473fbfcf1983e55ff79e25"
case = next(c for c in SUITE if c.id == failed_id)
print(case.save("floor.json"))
```

Review the file and record the printed SHA-256 independently. A case ID
covers the contract, recipient and ordered readings. It excludes the
expected answer. An approved file digest also covers the answer.
A standalone offline test needs only the helper, the saved fixture,
your application and the reviewed pins. Avoid importing a test module
that calls `cases()` during collection when running without the CLI.

```python
from pasco_pytest import load_fixture

case = load_fixture(
    "floor.json",
    contract_id="8d0af4515f12776d77d80ebca73cf2ec11d3890528d049d26e430a1ada4f9b7b",
    recipient="release",
    fixture_sha256="26786c141adc649ba6729b78394ae0ae9e383d7b562f38fd063f948b644ebf4f",
)
scores = case.input
case.assert_matches(sum(x >= 80 for x in scores) >= 95 and min(scores) >= 40)
```

Alternatively, supply `oracle=` with an independent function taking the
input tuple and returning the correct Boolean or ordered Booleans. The
helper checks both when given both. The oracle is optional for live
generation. Offline replay requires an oracle or a separately approved
digest and accepts both `pasco.fixture/v1` and the
[worked example's](../examples/test_evaluation.py) `pasco.evaluation-fixture/v1`.
Saving refuses to overwrite an existing file.

## Failure behaviour

The helper checks the process exit, schema, sensor scope, pins, machine
types, output shape, ordered sequence, case count, SHA-256 case identities
and truncation before returning any example. Limits are 256 cases, 131,072
readings, 16 MiB of CLI output, 128 KiB per saved file and 30 seconds per
CLI invocation. A failed command, invalid stream or missing binary stops
collection. A mismatched application result raises `AssertionError` even
when Python assertions are disabled.

Passing samples establish agreement only for those inputs. Use these
diagnostics on public synthetic examples in the application test job.
Keep private readings and deployment credentials out of the tests.
