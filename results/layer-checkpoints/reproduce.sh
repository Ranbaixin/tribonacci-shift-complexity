#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build LayerSolution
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
lake env leanchecker --verbose PeriodCost
lake env leanchecker --verbose CostRules
lake env leanchecker --verbose CostPhi
lake env leanchecker --verbose CostMul
lake env leanchecker --verbose Subexp
lake env leanchecker --verbose LayerGrowth
lake env leanchecker --verbose CostBlockDefs
lake env leanchecker --verbose CostBlocks
lake env leanchecker --verbose PermWeight
lake env leanchecker --verbose PermShift
lake env leanchecker --verbose PermGrowth
lake env leanchecker --verbose LayerSolution
lake env lean LayerChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import LayerSolution
#print axioms NP13.weight_dilate
#print axioms NP13.weight_of_blocks
#print axioms NP13.subexponential
#print axioms NP13.layer_subexp_of_blocks
#print axioms NP13.permuted_period
#print axioms NP13.permuted_bound
#print axioms NP13.permuted_subexponential
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['NP13.weight_dilate', 'NP13.weight_of_blocks', 'NP13.subexponential', 'NP13.layer_subexp_of_blocks', 'NP13.permuted_period', 'NP13.permuted_bound', 'NP13.permuted_subexponential']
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
if hashlib.sha256(Path('Negative.txt').read_bytes()).hexdigest() != 'bd450b9d8e0edb2f2a09191a7101d3707387be844169142a3b5d6452560b5707':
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

print(rejected(sys.argv[1], [(5, 35, 'weight_dilate ha hn', 'max 1 (weight (a * n)) ≤ a * max 1 (weight n)', 'weight (a * n) ≤ a * weight n', ''), (7, 63, 'weight_of_blocks cert', 'weight P ≤ n - 1', 'weight P < n - 1', ''), (11, 54, 'subexponential m hm', '∃ n₀, ∀ (n : ℕ), n₀ ≤ n → ∀ (s N : ℕ), 0 < N → s ≤ max 1 (n - 2) * n.choose 2 → weight N ≤ n - 1 → (s + N) ^ m < 2 ^ n', '∃ n₀, ∀ (n : ℕ), n₀ ≤ n → ∀ (s N : ℕ), 0 < N → s ≤ max 1 (n - 2) * n.choose 2 → (s + N) ^ m < 2 ^ n', ''), (16, 40, 'layer_subexp_of_blocks m hm', '∃ n₀, ∀ (Q B : Type) [inst : Fintype Q], n₀ ≤ Fintype.card Q → ∀ (k : ℕ) (φ : Q → List Q), (∀ (x : Q), (φ x).length = k) → ∀ (h : Q → B), (∀ (d : ℕ), Least φ h d → HasBlocks (Fintype.card Q) d) → R φ h ^ m < 2 ^ Fintype.card Q', '∃ n₀, ∀ (Q B : Type) [inst : Fintype Q], n₀ ≤ Fintype.card Q → ∀ (k : ℕ) (φ : Q → List Q), (∀ (x : Q), (φ x).length = k) → ∀ (h : Q → B), R φ h ^ m < 2 ^ Fintype.card Q', ''), (24, 2, 'permuted_period φ u h d σ col P least', 'P ∣ orderOf σ ∧ weight P ≤ Fintype.card Q - 1', 'orderOf σ ∣ P ∧ weight P ≤ Fintype.card Q - 1', ''), (27, 25, 'permuted_bound φ u h d σ col', 'R φ h ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 + orderOf σ', 'R φ h ≤ orderOf σ', ''), (32, 40, 'permuted_subexponential m hm', '∃ n₀, ∀ (Q B : Type) [inst : Fintype Q], n₀ ≤ Fintype.card Q → ∀ (k : ℕ) (φ : Q → List Q) (u : ∀ (x : Q), (φ x).length = k) (h : Q → B) (d : Fin k) (σ : Equiv.Perm Q), IsColumn φ u d σ → R φ h ^ m < 2 ^ Fintype.card Q', '∃ n₀, ∀ (Q B : Type) [inst : Fintype Q], n₀ ≤ Fintype.card Q → ∀ (k : ℕ) (φ : Q → List Q), (∀ (x : Q), (φ x).length = k) → ∀ (h : Q → B), R φ h ^ m < 2 ^ Fintype.card Q', '')], origin='<stdin>'), 'signature changes rejected')
PY
