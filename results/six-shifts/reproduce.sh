#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Solution
lake env leanchecker --verbose Solution
lake env lean Challenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Solution
#print axioms Tribonacci.Shift33.exact_count
#print axioms Tribonacci.Shift34.exact_count
#print axioms Tribonacci.Shift43.exact_count
#print axioms Tribonacci.Shift45.exact_count
#print axioms Tribonacci.Shift80.exact_count
#print axioms Tribonacci.Shift82.exact_count
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['Tribonacci.Shift33.exact_count', 'Tribonacci.Shift34.exact_count', 'Tribonacci.Shift43.exact_count', 'Tribonacci.Shift45.exact_count', 'Tribonacci.Shift80.exact_count', 'Tribonacci.Shift82.exact_count']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS
