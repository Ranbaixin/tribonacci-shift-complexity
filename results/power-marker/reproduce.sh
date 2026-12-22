#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Quartic
lake env leanchecker --verbose FactorialInput
lake env leanchecker --verbose Marker
lake env leanchecker --verbose Absence
lake env leanchecker --verbose Generator
lake env leanchecker --verbose Live
lake env leanchecker --verbose PowerTests
lake env leanchecker --verbose Suffix
lake env leanchecker --verbose Double
lake env leanchecker --verbose History
lake env leanchecker --verbose Window
lake env leanchecker --verbose Threshold
lake env leanchecker --verbose Scale
lake env leanchecker --verbose Realize
lake env leanchecker --verbose Upper
lake env leanchecker --verbose Quartic
lake env lean MarkerChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Quartic
#print axioms FactorBound.PowerTests.generator_minimum
#print axioms FactorBound.PowerTests.quartic
#print axioms FactorBound.PowerTests.upper
#print axioms FactorBound.Live.totalize
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FactorBound.PowerTests.generator_minimum', 'FactorBound.PowerTests.quartic', 'FactorBound.PowerTests.upper', 'FactorBound.Live.totalize']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 4
test "$(grep -ic "error:" <<<"$error")" = 4
grep -Fq -- 'generator_minimum hk s' <<<"$error"
grep -Fq -- '} (s + 2)' <<<"$error"
grep -Fq -- 'quartic k s hk r q f out correct' <<<"$error"
grep -Fq -- '≤ 5 * r' <<<"$error"
grep -Fq -- 'upper k s hk' <<<"$error"
grep -Fq -- '8191 * (s + 1)' <<<"$error"
grep -Fq -- 'totalize hk h hp per start f out correct' <<<"$error"
grep -Fq -- '(z : Fin n), g u d = z' <<<"$error"
printf "%s\n" "Four negative type checks passed."
