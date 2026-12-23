#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build ProbeCount
lake env leanchecker --verbose MultinacciSpec
lake env leanchecker --verbose LayerBound
lake env leanchecker --verbose MultiCut
lake env leanchecker --verbose MultiGrowth
lake env leanchecker --verbose CanonicalPoint
lake env leanchecker --verbose Phase
lake env leanchecker --verbose Frame
lake env leanchecker --verbose Triple
lake env leanchecker --verbose Opposite
lake env leanchecker --verbose Placement
lake env leanchecker --verbose ProbeLift
lake env leanchecker --verbose Ruler
lake env leanchecker --verbose Nearby
lake env leanchecker --verbose Far
lake env leanchecker --verbose Reply
lake env leanchecker --verbose OneProbe
lake env leanchecker --verbose ProbeWidth
lake env leanchecker --verbose ProbeCount
lake env lean ProbeChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import ProbeCount
#print axioms Multinacci.Probes.one_probe
#print axioms Multinacci.Probes.unique_small
#print axioms Multinacci.Probes.exactly_two
#print axioms Multinacci.Probes.width
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['Multinacci.Probes.one_probe', 'Multinacci.Probes.unique_small', 'Multinacci.Probes.exactly_two', 'Multinacci.Probes.width']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 3
test "$(grep -ic "error: application type mismatch" <<<"$error")" = 2
test "$(grep -ic "error:" <<<"$error")" = 5
grep -Fq -- ':6:69: error: Application type mismatch' <<<"$error"
grep -Fq -- ':7:64: error: Application type mismatch' <<<"$error"
grep -Fq -- ':9:49: error: Type mismatch' <<<"$error"
grep -Fq -- ':11:56: error: Type mismatch' <<<"$error"
grep -Fq -- ':13:19: error: Type mismatch' <<<"$error"
grep -Fq -- 's < 2 ^ (d - 1)' <<<"$error"
grep -Fq -- 's < 2 ^ d' <<<"$error"
grep -Fq -- '1 ≤ d' <<<"$error"
grep -Fq -- '2 ≤ d' <<<"$error"
grep -Fq -- 'd - 1 ≤ w.length' <<<"$error"
grep -Fq -- 's - 2 ^ (d - 1)' <<<"$error"
grep -Fq -- 's - 2 ^ (d - 2)' <<<"$error"
grep -Fq -- 'Probe d s false' <<<"$error"
grep -Fq -- 'Probe d s true' <<<"$error"
printf "%s\n" "Five negative type checks passed."
