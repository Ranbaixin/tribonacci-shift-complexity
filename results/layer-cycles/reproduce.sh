#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build LayerOrbit
lake env leanchecker --verbose PairTools
lake env leanchecker --verbose PairRank
lake env leanchecker --verbose PairLoop
lake env leanchecker --verbose PairUniform
lake env leanchecker --verbose LayerBlocks
lake env leanchecker --verbose LayerCount
lake env leanchecker --verbose OrbitSize
lake env leanchecker --verbose UniformRows
lake env leanchecker --verbose CycleRows
lake env leanchecker --verbose Reachable
lake env leanchecker --verbose Landau
lake env leanchecker --verbose AllLengths
lake env leanchecker --verbose ExactPeriod
lake env leanchecker --verbose ExactLandau
lake env leanchecker --verbose Paper
lake env leanchecker --verbose LayerOrbit
lake env lean LayerChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import LayerOrbit
#print axioms NP13.classify
#print axioms NP13.exact_permutation
#print axioms NP13.Paper.original
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['NP13.classify', 'NP13.exact_permutation', 'NP13.Paper.original']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 3
test "$(grep -ic "error:" <<<"$error")" = 3
grep -Fq -- classify <<<"$error"
grep -Fq -- exact_permutation <<<"$error"
grep -Fq -- original <<<"$error"
printf "%s\n" "Three negative type checks passed."
