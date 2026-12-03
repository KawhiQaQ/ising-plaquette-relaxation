#!/bin/sh
# Builds the actual default target and checks its transitive Lean axioms.
set -eu
cd "$(dirname "$0")"
LAKE_BIN=${LAKE_BIN:-lake}
"$LAKE_BIN" build >&2
audit_tmp=$(mktemp)
trap 'rm -f "$audit_tmp"' EXIT
"$LAKE_BIN" env lean Audit.lean > "$audit_tmp"
python3 - "$audit_tmp" <<'PY'
from pathlib import Path
import re
import sys
audit = Path(sys.argv[1]).read_text()
expected = {"paper_theorem", "actual_iat_resolvent", "two_tile_separation", "sampling_crossover",
            "parity_targeted_refresh", "missed_even_refresh", "parity_targeted_sweep", "missed_even_sweep",
            "checkerboard_mixed_kernel", "forward_reverse_rayleigh"}
matches = re.findall(r"'PlaquetteGap\.(?:Ising\.)?(\w+)' depends on axioms:\s*\[([^\]]*)\]", audit)
if {name for name, _ in matches} != expected:
    raise SystemExit("Incomplete theorem audit")
for name, dependencies in matches:
    axioms = {s.strip() for s in dependencies.split(",")}
    unexpected = axioms - {"propext", "Classical.choice", "Quot.sound"}
    if unexpected:
        raise SystemExit(f"{name} uses unapproved axioms {unexpected}")
print(audit, end="")
PY
