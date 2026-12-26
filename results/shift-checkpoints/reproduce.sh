#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build BoundsSolution
lake env leanchecker --verbose MultinacciSpec
lake env leanchecker --verbose LayerBound
lake env leanchecker --verbose MultiCut
lake env leanchecker --verbose MultiGrowth
lake env leanchecker --verbose CanonicalPoint
lake env leanchecker --verbose Phase
lake env leanchecker --verbose Frame
lake env leanchecker --verbose Triple
lake env leanchecker --verbose Coding
lake env leanchecker --verbose SmallShift
lake env leanchecker --verbose SmallExact
lake env leanchecker --verbose Weight
lake env leanchecker --verbose BoundsSolution
lake env lean BoundsChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import BoundsSolution
#print axioms Multinacci.Dyadic.exact_one
#print axioms Multinacci.Dyadic.exact_two
#print axioms Multinacci.CanonicalPoint.weight_bound
#print axioms Multinacci.CanonicalPoint.tribonacci_weight_bound
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['Multinacci.Dyadic.exact_one', 'Multinacci.Dyadic.exact_two', 'Multinacci.CanonicalPoint.weight_bound', 'Multinacci.CanonicalPoint.tribonacci_weight_bound']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
python3 -IB - "$error" <<'PY'
from pathlib import Path
import hashlib, re, sys
if hashlib.sha256(Path('Negative.txt').read_bytes()).hexdigest() != '8aaa0ad342135e89ab7cbd269dc44508ab695912553f88fc5a7a3b714218545f':
    raise SystemExit('Negative.txt changed')
def rejected(log, controls, *, origin="Wrong.lean"):
    """Compare ordered diagnostics. Ignore wrapping and generated metavariable numbers only."""
    if origin not in {"Wrong.lean", "<stdin>"} or not controls:
        raise ValueError("Invalid negative-test inputs")
    records = re.split(r"(?=^" + re.escape(origin) + r":)", log, flags=re.M)
    if records[0] or len(records) != 1 + len(controls):
        raise ValueError("Unexpected source or number of Lean diagnostics")
    for diagnostic, (line, col, term, actual, wrong, app) in zip(records[1:], controls, strict=True):
        kind = "Application type mismatch: The argument" if app else "Type mismatch"
        header = f"{origin}:{line}:{col}: error: {kind}\n"
        if not diagnostic.startswith(header):
            raise ValueError(f"Wrong diagnostic at {line}:{col}")
        head, parts = diagnostic[len(header):].split("\nhas type\n")
        lhs, rest = parts.split("\nbut is expected to have type\n")
        rhs, sep, context = rest.partition("\nin the application\n")
        head, lhs, rhs, context = [" ".join(x.split()) for x in (head, lhs, rhs, context)]
        if term == "weight_bound 2 1 ?m ?m n a ok":
            match = re.fullmatch(
                r"weight_bound 2 1 \?m\.(0|[1-9][0-9]*) \?m\.(0|[1-9][0-9]*) n a ok", head)
            if not match or match[1] == match[2]:
                raise ValueError("Unexpected weight_bound proof term")
            head = term
        if bool(sep) != bool(app) or (head, lhs, rhs, context) != (term, actual, wrong, app):
            raise ValueError(f"Different term, type or argument at {line}:{col}")
    return len(controls)

print(rejected(sys.argv[1], [(6, 44, '(exact_one d hd).left', 'IsLeast (full d 1) (2 * d - 1)', 'IsLeast (full d 1) (2 * d - 2)', ''), (7, 48, '(exact_two d hd).right', 'IsLeast (positive d 2) (3 * d - 2)', 'IsLeast (positive d 2) (3 * d - 1)', ''), (8, 48, '(exact_two d hd).right', 'IsLeast (positive d 2) (3 * d - 2)', 'IsLeast (positive d 3) (3 * d - 2)', ''), (9, 69, 'h', '1 ≤ d', '2 ≤ d', 'exact_two d h'), (15, 21, 'tribonacci_weight_bound m hm n a ok', '2 * m + 3 ≤ n', '2 * m + 4 ≤ n', ''), (20, 13, 'weight_bound 2 1 ?m ?m n a ok', '2 + (2 - 1) * 1 ≤ n', '4 ≤ n', ''), (25, 47, 'hm', '0 ≤ m', '1 ≤ m', 'tribonacci_weight_bound m hm')], origin='<stdin>'), 'signature changes rejected')
PY
