#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Palette
lake env leanchecker --verbose FactorialInput
lake env leanchecker --verbose ManyCRT
lake env leanchecker --verbose CycleTable
lake env leanchecker --verbose EqualBlocks
lake env leanchecker --verbose MarkClass
lake env leanchecker --verbose Partitions
lake env leanchecker --verbose PermRows
lake env leanchecker --verbose RowsBound
lake env leanchecker --verbose ColorCount
lake env leanchecker --verbose Palette
lake env lean PaletteChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Palette
#print axioms FactorBound.Many.partitions
#print axioms FactorBound.Many.rows
#print axioms FactorBound.many_factorials
#print axioms FactorBound.Many.palette
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FactorBound.Many.partitions', 'FactorBound.Many.rows', 'FactorBound.many_factorials', 'FactorBound.Many.palette']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 4
test "$(grep -ic "error:" <<<"$error")" = 4
grep -Fq -- 't.factorial ^ l ≤ v' <<<"$error"
grep -Fq -- 't.factorial ^ l + 1 ≤ v' <<<"$error"
grep -Fq -- 't ≤ p i' <<<"$error"
grep -Fq -- 't < p i' <<<"$error"
grep -Fq -- 'c ≤ m' <<<"$error"
grep -Fq -- 'c + 1 ≤ m' <<<"$error"
grep -Fq -- 'c * b.factorial' <<<"$error"
grep -Fq -- descFactorial <<<"$error"
printf "%s\n" "Four negative type checks passed."
