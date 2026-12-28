# Catch a Python release gate regression

This worked example includes an independent Python oracle. To test a
different application directly against the CLI's answers, start with
the [reusable pytest helper](pytest.md).

An evaluation has 100 scores. The owner requires at least 95 scores of
80 or higher and a minimum of 40. The [law](../examples/evaluation.law.pasco)
exposes only the combined pass bit. The [Python function](../examples/test_evaluation.py)
counts scores independently. A reviewer wants to know whether the function
still enforces both conditions.

## See a failure and keep the input

Use Python 3.10+ and the Pasco CLI. Run these commands from the repository
root. Set `PASCO` to a trusted binary, or build one with
`cargo build --locked --offline --bin pasco`. The example chooses `PASCO`,
then the checkout's `target/debug/pasco`, then `pasco` on PATH.

```sh
work=$(mktemp -d)
python3 -I examples/test_evaluation.py --floor 39 --save "$work/regression.json"
```

This command intentionally exits 1. Only the Python implementation's floor
changes. A score of 39 gets through while enough other scores reach 80.
The failure shows the ordered synthetic input, the two results, both
boundary checks and a replay command. Paste that command to rerun the
failure by ID. The example validates the complete [case stream](cases.md)
before selecting an ID, so a partial stream cannot make a single test pass.

The saved JSON is portable. Reproduce the bug without Pasco, then drop the
override to run the corrected gate on the same input and on the full suite.

```sh
python3 -I examples/test_evaluation.py --fixture "$work/regression.json" --floor 39
# Expected exit 1 above. Both commands below should pass.
python3 -I examples/test_evaluation.py --fixture "$work/regression.json"
python3 -I examples/test_evaluation.py
```

With pytest installed, run `python3 -m pytest examples/test_evaluation.py`.
To keep a regression, review the synthetic scores, commit the saved file
alongside the test and add a second test in `test_evaluation.py`.

```python
def test_floor_regression():
    check([load_fixture(HERE / "regression.json")])
```

The CLI exits 0 on agreement, 1 on disagreement and 2 on invalid input or
a failed operation. `--save` writes the first failing example only and refuses
to overwrite a file. Use a new path for every capture.

## Boundaries of this test

The example pins this specific contract, recipient, types and output.
It recomputes each case ID over the ordered scores, checks the expected
Boolean against the owner's rank rule, then calls the Python implementation.
It rejects duplicates, missing records and truncation. Case IDs survive
changes to position and diagnostic wording. The generator's choices may
evolve, so save the fixture to keep an input indefinitely.

A `pasco.evaluation-fixture/v1` file contains one input, its expected bit,
the case ID and the interface fields. It omits the generator's sequence
metadata. The ID identifies the example. Anyone can construct a valid
synthetic example, so review the file's origin before committing it.
Offline replay trusts the pin and the independently coded rule in the test.
If you adapt this to another law, review both and update them together.

Run this harness in the ordinary application test job using synthetic
inputs only. It prints scores and diagnostics suitable for the owner.
Agreement on a finite suite gives no guarantee about other inputs,
information disclosure or arbitrary Python code. Use [decision
verification](decisions.md) to check a Pasco implementation universally.
