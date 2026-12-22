#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build FactorEqualityLower
lake env leanchecker --verbose FactorEqualityLower
lake env lean Challenge.lean
out=$(lake env lean --stdin <<'LEAN'
import FactorEqualityLower
#print axioms FactorEquality.p_state_input
#print axioms FactorEquality.quadratic_lower
#print axioms FactorEquality.worst_case_lower
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FactorEquality.p_state_input', 'FactorEquality.quadratic_lower', 'FactorEquality.worst_case_lower']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then
  echo 'Invalid variant accepted' >&2
  exit 1
fi
grep -qi 'type mismatch' <<<"$error"
