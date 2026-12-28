#!/bin/sh
# Type-check every proof using local sources, then replay PDC1 or PDC2 evidence.
# No checkout-supplied .olean files or project Lake commands are used.
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/pasco-lean.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work"
run_lean() {
    elan run leanprover/lean4:v4.10.0 lean -DwarningAsError=true --root="$src" "$@"
}
for module in RankThreshold Bucket Decision Witness PDC Canary Temporal; do
    run_lean -o "$work/$module.olean" "$src/$module.lean"
done
run_lean --run "$src/DecisionTests.lean"
run_lean --run "$src/CheckDecision.lean" "$@"
