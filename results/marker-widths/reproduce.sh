#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Boundaries
lake env leanchecker --verbose FactorialInput
lake env leanchecker --verbose Marker
lake env leanchecker --verbose Absence
lake env leanchecker --verbose Live
lake env leanchecker --verbose Suffix
lake env leanchecker --verbose Realize
lake env leanchecker --verbose Refine
lake env leanchecker --verbose Coordinates
lake env leanchecker --verbose Layers
lake env leanchecker --verbose Intervals
lake env leanchecker --verbose Windows
lake env leanchecker --verbose Observations
lake env leanchecker --verbose Signals
lake env leanchecker --verbose Probe
lake env leanchecker --verbose Recover
lake env leanchecker --verbose ZeroSplit
lake env leanchecker --verbose Saturated
lake env leanchecker --verbose Census
lake env leanchecker --verbose Realization
lake env leanchecker --verbose Late
lake env leanchecker --verbose LateWitness
lake env leanchecker --verbose LateCount
lake env leanchecker --verbose BaseCount
lake env leanchecker --verbose Gap
lake env leanchecker --verbose Moving
lake env leanchecker --verbose Bonus
lake env leanchecker --verbose Growth
lake env leanchecker --verbose Limits
lake env leanchecker --verbose Boundaries
lake env lean BoundaryChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Boundaries
#print axioms MarkerWindows.zero_size
#print axioms MarkerWindows.full_size
#print axioms MarkerWindows.late_size
#print axioms MarkerWindows.lower
#print axioms MarkerWindows.tight
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['MarkerWindows.zero_size', 'MarkerWindows.full_size', 'MarkerWindows.late_size', 'MarkerWindows.lower', 'MarkerWindows.tight']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 5
test "$(grep -ic "error:" <<<"$error")" = 5
grep -Fq -- 'total p k (vz p) 1 R ^ 2' <<<"$error"
grep -Fq -- 'total p k (vz p) 1 R ^ 3' <<<"$error"
grep -Fq -- 'total p k (va p) 1 R + 1' <<<"$error"
grep -Fq -- 'lateNumber p k R + 1' <<<"$error"
grep -Fq -- 'credit p k L + 1 ≤ m' <<<"$error"
grep -Fq -- '↔ p ≤ k + 2' <<<"$error"
printf "%s\n" "Five negative type checks passed."
