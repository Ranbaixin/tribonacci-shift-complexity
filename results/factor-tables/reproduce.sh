#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Profiles
lake env leanchecker --verbose RepeatBlock
lake env leanchecker --verbose Bands
lake env leanchecker --verbose WordRows
lake env leanchecker --verbose Extremes
lake env leanchecker --verbose Offsets
lake env leanchecker --verbose Dictionary
lake env leanchecker --verbose Pulses
lake env leanchecker --verbose Ends
lake env leanchecker --verbose Records
lake env leanchecker --verbose Borders
lake env leanchecker --verbose Tokens
lake env leanchecker --verbose Profiles
lake env lean ProfileChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Profiles
#print axioms DiscreteTheory.Rows.extremal_overlap
#print axioms DiscreteTheory.Rows.isolated_bound
#print axioms DiscreteTheory.Rows.cyclic_pulses
#print axioms DiscreteTheory.Rows.all_shifts
#print axioms DiscreteTheory.Rows.response_bound
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['DiscreteTheory.Rows.extremal_overlap', 'DiscreteTheory.Rows.isolated_bound', 'DiscreteTheory.Rows.cyclic_pulses', 'DiscreteTheory.Rows.all_shifts', 'DiscreteTheory.Rows.response_bound']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 5
test "$(grep -ic "error:" <<<"$error")" = 5
grep -Fq -- 'witness Q N X Y (t + 1)' <<<"$error"
grep -Fq -- 'witness Q N X Y t' <<<"$error"
grep -Fq -- 'Fintype.card I ≤ 3 * Fintype.card M ^ 2' <<<"$error"
grep -Fq -- 'isolated (signals P) Q (d + 1)' <<<"$error"
grep -Fq -- 'all_shifts b h' <<<"$error"
grep -Fq -- '2 * ↑b * ↑b + 1) ≤ d' <<<"$error"
grep -Fq -- '1 + 4 * Fintype.card M ^ 2' <<<"$error"
grep -Fq -- '2 + 4 * Fintype.card M ^ 2' <<<"$error"
printf "%s\n" "Five negative type checks passed."
