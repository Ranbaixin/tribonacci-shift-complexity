#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build TwoStarts
lake env leanchecker --verbose RepeatBlock
lake env leanchecker --verbose Translate
lake env leanchecker --verbose WindowTest
lake env leanchecker --verbose ClosePair
lake env leanchecker --verbose Masks
lake env leanchecker --verbose SingleHit
lake env leanchecker --verbose Spacing
lake env leanchecker --verbose Covered
lake env leanchecker --verbose Interior
lake env leanchecker --verbose StartTest
lake env leanchecker --verbose AtStart
lake env leanchecker --verbose MaskGraph
lake env leanchecker --verbose TwoStarts
lake env lean SharpChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import TwoStarts
#print axioms DiscreteTheory.Rows.optimal_mask
#print axioms DiscreteTheory.Rows.weak_mask
#print axioms DiscreteTheory.Rows.fixed_start
#print axioms DiscreteTheory.Rows.optimal_at
#print axioms DiscreteTheory.Rows.optimal_two
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['DiscreteTheory.Rows.optimal_mask', 'DiscreteTheory.Rows.weak_mask', 'DiscreteTheory.Rows.fixed_start', 'DiscreteTheory.Rows.optimal_at', 'DiscreteTheory.Rows.optimal_two']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 5
test "$(grep -ic "error:" <<<"$error")" = 5
grep -Fq -- 'coversEnds n (D + 1 - K) S' <<<"$error"
grep -Fq -- 'coversEnds n (D - K) S' <<<"$error"
grep -Fq -- 'coversAll n S' <<<"$error"
grep -Fq -- 'coversAll (n + 1) S' <<<"$error"
grep -Fq -- 'reliable α n 0 1 S' <<<"$error"
grep -Fq -- 'reliable α n 1 1 S' <<<"$error"
grep -Fq -- 'reliableAt α n D (k + 1) f S' <<<"$error"
grep -Fq -- 'reliableAt α n D k f S' <<<"$error"
grep -Fq -- 'pairRule n D f S' <<<"$error"
grep -Fq -- 'pairRule n D (f + 1) S' <<<"$error"
printf "%s\n" "Five negative type checks passed."
