#!/usr/bin/env bash
# Run with a local checkout of the pinned geometric source data.
set -euo pipefail
if [[ $# -ne 1 ]]; then
    echo "Usage: bash scripts/geometric/run_checklist.sh /path/to/frontier-math-m23-cover-investigation" >&2
    exit 2
fi
source_repo=$(cd "$1" && pwd)
cd "$(dirname "$0")/../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(
    cd lean
    lake build
    lake env lean -DautoImplicit=false -DmaxSynthPendingDepth=3 \
        ../scripts/geometric/Inventory.lean > "$out/Inventory.log"
)
python3 -B scripts/geometric/audit_inventory.py "$out/Inventory.log" "$out"
python3 -B scripts/geometric/check_frobenius.py
python3 -B scripts/geometric/check_local.py .
python3 -B scripts/geometric/check_models.py "$source_repo/data"
python3 -B scripts/geometric/scale_branch.py "$source_repo/data"
python3 -B scripts/geometric/normalize.py "$source_repo/data"
python3 -B scripts/geometric/check_branch_cycles.py "$source_repo/verification/hurwitz_branch_cycle_summary.json"
echo "Automated checks passed. See notes/geometric-acceptance.md for the external assumptions."
