#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Oscillation
lake env leanchecker --verbose Contributions
lake env leanchecker --verbose Charge
lake env leanchecker --verbose Fees
lake env leanchecker --verbose Blocks
lake env leanchecker --verbose Mean
lake env leanchecker --verbose Buckets
lake env leanchecker --verbose Returns
lake env leanchecker --verbose Oscillation
lake env lean OscillationChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Oscillation
#print axioms PrimePowerOsc.dyadic_mean
#print axioms PrimePowerOsc.density
#print axioms PrimePowerOsc.small
#print axioms PrimePowerOsc.plateaux
#print axioms PrimePowerOsc.no_escape
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['PrimePowerOsc.dyadic_mean', 'PrimePowerOsc.density', 'PrimePowerOsc.small', 'PrimePowerOsc.plateaux', 'PrimePowerOsc.no_escape']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 5
test "$(grep -ic "error:" <<<"$error")" = 5
grep -Fq -- 'dyadic_mean N' <<<"$error"
grep -Fq -- 'density N hn' <<<"$error"
grep -Fq -- 'small M' <<<"$error"
grep -Fq -- 'plateaux B r' <<<"$error"
grep -Fq -- no_escape <<<"$error"
printf "%s\n" "Five negative type checks passed."
