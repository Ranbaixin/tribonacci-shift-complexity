# Bounding a shift from the number of states

For a partial machine with `n` explicit states, how large can the shift `s` be? The two `cap` theorems invert existing lower bounds on the state count to bound `s` from above. Whether a machine attains that bound and what its minimum size might be are separate questions.

## Input and output

For order $d\ge 2$, substitute $0(i+1)$ for $i$ when $i+1<d$ and $0$ otherwise. Here $0(i+1)$ denotes the two letters $0$ and $i+1$. The fixed point begins in $0$. Write $U_j$ for the length of the $j$-th iterate on $0$ and $C_d(k)=\sum_{0\le j<k}U_j$. Binary words are read most significant digit first. Number positions from zero at the right. The value of a word is the sum of $U_j$ over positions $j$ occupied by a one.

Correctness requires `observe` and `shiftedBy` to agree on **every** binary word. A legal word contains no run of $d$ ones. Its output is the letter at the zero-based position $\mathrm{value}(w)+s$. This includes the empty word and words padded with leading zeros. Illegal words must have undefined output. The initial state counts toward $n$. The implicit undefined sink contributes no extra state. There is no reachability hypothesis on the explicit states.

[TribonacciSpec](TribonacciSpec.lean) uses the substitution $a\mapsto ab$, $b\mapsto ac$, $c\mapsto a$ and outputs of type `Tribonacci.Letter`. [MultinacciSpec](MultinacciSpec.lean) uses natural-number outputs for the order-$d$ word. The proofs retain the two original encodings. The finite list `Tribonacci.counts` comes with the imported specification. Verifying its entries is outside the nine targets here.

## Bounds

All arithmetic variables below are natural numbers. Subtraction truncates at zero and division rounds down. The shift may be zero.

| Target | Choice of $k$ | Conclusion |
|---|---|---|
| [Tribonacci.Growth.cap](TribonacciCap.lean#L5) | $k=\lfloor\max(n-3,0)/2\rfloor$ | $s\le C_3(k)$ and $s<2^k$ |
| [Multinacci.cap](MultinacciCap.lean#L5) | $d\ge 2$, $k=\lfloor\max(n-d,0)/(d-1)\rfloor$ | $s\le C_d(k)$ and $s<2^k$ |

If the shift exceeded the cut, the [Tribonacci lower bound](Growth.lean#L78) would give $2k+5\le n$, or the [general lower bound](MultiGrowth.lean#L90) would give $d+(d-1)(k+1)\le n$. The corresponding choice of $k$ rules this out. The strict exponential bound then follows from [ShiftCut](ShiftCut.lean#L42) or [MultiCut](MultiCut.lean#L39).

## Arithmetic behind the inversion

Write $P(a,b,c)$ for the assertion that

$$n < a\left\lfloor\frac{\max(n-b,0)}{a}\right\rfloor + c$$

holds for every natural $n$, with $a>0$.

| Target | Statement |
|---|---|
| [Tribonacci.Growth.step](TribonacciCap.lean#L3) | $P(2,3,5)$ |
| [Multinacci.step](MultinacciCap.lean#L3) | $\max(n-d,0)<q$ implies $n<d+q$ for every natural $d$. |
| [ceilOffset](Offset.lean#L1) | $P(2,b,c)$ holds exactly when $b+2\le c$. |
| [OffsetGeneral.step](OffsetGeneral.lean#L3) | If $a>0$ and $b+(a-1)<c$, then $b+a\le c$. |
| [OffsetGeneral.cap](OffsetGeneral.lean#L6) | For $a>0$, $P(a,b,c)$ holds exactly when $b+a\le c$. |
| [sharpSubtraction](Bridge.lean#L8) | For $d\ge 2$, $P(d-1,b,d+(d-1))$ holds exactly when $b\le d$. |
| [triThreshold](Bridge.lean#L13) | $P(2,b,5)$ holds exactly when $b\le 3$. |

The general necessity proof substitutes $n=b+(a-1)$. The converse uses the division remainder bound. For example, $b=4$ fails in the last row at $n=5$. Sharpness refers only to this arithmetic threshold.

## File origins

- [Tribonacci growth proof](https://github.com/Ranbaixin/tribonacci-shift-complexity/blob/3cdcf46ef85936dbde2d4cf5631a86abb9e47bef/GROWTH.md) supplies `TribonacciSpec.lean`, `ResidualLayers.lean`, `ShiftCut.lean` and `Growth.lean`.
- [General state lower bound](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/1d1e342657ac8c63e853f5c5dca45243c05b5412/results/multinacci) supplies `MultinacciSpec.lean`, `LayerBound.lean`, `MultiCut.lean` and `MultiGrowth.lean`.
- The five other proof files come from the project's earlier inversion argument. `TribonacciCap.lean` and `MultinacciCap.lean` derive the bounds, `Offset.lean` and `OffsetGeneral.lean` handle division, and `Bridge.lean` gives the two thresholds. [Solution](Solution.lean) imports `Bridge`.

Both parent libraries are reproduced under their MIT licenses. The [MIT license](LICENSE) also applies to the project additions supplied in this directory. Mathlib and its dependencies retain their own terms.

## Verification

Use a clean copy, Bash, GNU coreutils, Lean 4.35.0 and the bundled Lake manifest. Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. For offline use, have the toolchain and the locked dependencies available locally before starting. Lake may fetch missing packages on an unprepared system.

```bash
set -euo pipefail
sha256sum --strict --check SHA256SUMS
lake build Solution
lake env leanchecker --verbose TribonacciSpec ResidualLayers ShiftCut Growth \
  MultinacciSpec LayerBound MultiCut MultiGrowth TribonacciCap MultinacciCap \
  Offset OffsetGeneral Bridge Solution
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Solution
#print axioms Tribonacci.Growth.step
#print axioms Tribonacci.Growth.cap
#print axioms Multinacci.step
#print axioms Multinacci.cap
#print axioms ceilOffset
#print axioms OffsetGeneral.step
#print axioms OffsetGeneral.cap
#print axioms sharpSubtraction
#print axioms triThreshold
LEAN
lake build Challenge
sha256sum --strict --check SHA256SUMS
```

Inspect all nine axiom lists. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [Challenge](Challenge.lean) contains eight intentional holes and imports [OffsetGoal](OffsetGoal.lean), which states `ceilOffset` in the same Init-only environment as `Offset`. Build the two sides separately, since the declaration names coincide. Building the specification alone does not compare types.

[comparator.json](comparator.json) lists the comparison targets and external checker commands for a separately installed comparator. As a negative control, replace `b ≤ 3` by `b ≤ 4` only in a disposable copy of the `triThreshold` specification. A comparison against the original proof should reject that type.

## AI assistance

The parent projects credit OpenAI Codex and GPT-6 family models for development and checking. DeepSeek Flash, MiMo V2.6 Flash and MiMo V2.6 Pro assisted earlier project investigations and checks.

The original inversion notes attribute the statements, the reductions to the earlier lower bounds, the general division argument and the two threshold corollaries to the supervisor. This role label does not identify a human author for those steps. A local Qwen model selected `omega` for general arithmetic. For the three-letter case the supervisor translated a Presburger arithmetic suggestion into `omega` after an initial `rfl` attempt failed. A proposed counterexample at $n=6$ failed the arithmetic check. DeepSeek Flash supplied the tactic lines and the witness $b+1$ in `Offset.lean` under a restricted tactic grammar. Model responses supply no proof premises.
