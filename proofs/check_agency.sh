#!/bin/sh
# Keep diagnostics out of the metrics stream.
set -eu
. "$(dirname -- "$0")/build.sh" >&2
run_lean --run "$src/CheckAgency.lean"
