#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build WidthTheorems
lake env leanchecker --verbose EdgeRows
lake env leanchecker --verbose Periods
lake env leanchecker --verbose Counting
lake env leanchecker --verbose Signals
lake env leanchecker --verbose Colors
lake env leanchecker --verbose Onset
lake env leanchecker --verbose Output
lake env leanchecker --verbose Sharp
lake env leanchecker --verbose Fourteen
lake env leanchecker --verbose WidthTheorems
lake env lean WidthChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import WidthTheorems
#print axioms ExactWidth.uniform_shift
#print axioms ExactWidth.onset_bound
#print axioms ExactWidth.tight
#print axioms ExactWidth.cyclic_test
#print axioms ExactWidth.period_120
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ExactWidth.uniform_shift', 'ExactWidth.onset_bound', 'ExactWidth.tight', 'ExactWidth.cyclic_test', 'ExactWidth.period_120']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 4
test "$(grep -ic "error: application type mismatch" <<<"$error")" = 1
test "$(grep -ic "error:" <<<"$error")" = 5
grep -Fq -- uniform_shift <<<"$error"
grep -Fq -- onset_bound <<<"$error"
grep -Fq -- 'tight k' <<<"$error"
grep -Fq -- cyclic_test <<<"$error"
grep -Fq -- period_120 <<<"$error"
printf "%s\n" "Five negative type checks passed."
