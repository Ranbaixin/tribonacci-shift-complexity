#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build CutoffSolution
lake env leanchecker --verbose CutoffSolution
lake env lean CutoffChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import CutoffSolution
#print axioms Multinacci.Late.cutoff
#print axioms Multinacci.Late.precise
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['Multinacci.Late.cutoff', 'Multinacci.Late.precise']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS
