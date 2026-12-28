# Shared, sourced only from check.sh and test_plans.sh.
# No checkout-supplied .olean files or project Lake commands are used.
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/pasco-lean.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work"
run_lean() {
    elan run leanprover/lean4:v4.10.0 lean -DwarningAsError=true --root="$src" "$@"
}
for module in RankThreshold Bucket Decision Witness PDC Canary Temporal Monitor Recovery Register Delivery Search Agency AgencyPilot DeliveryPilot Physical PlanBytes Owner Plan Composition Streak SignalSensor Signalbook; do
    run_lean -o "$work/$module.olean" "$src/$module.lean"
done
