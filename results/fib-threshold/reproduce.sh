#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build SharpCount
lake env leanchecker --verbose Digits
lake env leanchecker --verbose Rotation
lake env leanchecker --verbose Separation
lake env leanchecker --verbose Lower
lake env leanchecker --verbose Reach
lake env leanchecker --verbose Minimal
lake env leanchecker --verbose Count
lake env leanchecker --verbose Jump
lake env leanchecker --verbose Formula
lake env leanchecker --verbose Conjecture
lake env leanchecker --verbose Small
lake env leanchecker --verbose Parity
lake env leanchecker --verbose Counters
lake env leanchecker --verbose Linear
lake env leanchecker --verbose Solution
lake env leanchecker --verbose ZeroDigits
lake env leanchecker --verbose Hankel
lake env leanchecker --verbose LegalDigits
lake env leanchecker --verbose LegalRank
lake env leanchecker --verbose HankelInverse
lake env leanchecker --verbose OverRing
lake env leanchecker --verbose ParityRank
lake env leanchecker --verbose Distinct
lake env leanchecker --verbose Saturation
lake env leanchecker --verbose SmallCounts
lake env leanchecker --verbose Threshold
lake env leanchecker --verbose SharpCount
lake env lean ThresholdChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import SharpCount
#print axioms FibShift.Over.zero_separated
#print axioms FibShift.Over.legal_separated
#print axioms FibShift.Over.one_iff
#print axioms FibShift.Over.legal_two
#print axioms FibShift.Over.zero_low
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FibShift.Over.zero_separated', 'FibShift.Over.legal_separated', 'FibShift.Over.one_iff', 'FibShift.Over.legal_two', 'FibShift.Over.zero_low']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 5
test "$(grep -ic "error:" <<<"$error")" = 5
grep -Fq -- 'IsLeast (ZeroDimensions R) 9' <<<"$error"
grep -Fq -- 'IsLeast (ZeroDimensions R) 8' <<<"$error"
grep -Fq -- 'IsLeast (LegalDimensions R) 6' <<<"$error"
grep -Fq -- 'IsLeast (LegalDimensions R) 5' <<<"$error"
grep -Fq -- 'IsLeast (LegalDimensions R) 1 ↔ 3 = 4' <<<"$error"
grep -Fq -- 'IsLeast (LegalDimensions R) 1 ↔ 4 = 5' <<<"$error"
grep -Fq -- 'IsLeast (LegalDimensions R) 2' <<<"$error"
grep -Fq -- 'IsLeast (LegalDimensions R) 1' <<<"$error"
grep -Fq -- 'IsLeast (ZeroDimensions R) 2' <<<"$error"
grep -Fq -- 'IsLeast (ZeroDimensions R) 1' <<<"$error"
printf "%s\n" "Five negative type checks passed."
