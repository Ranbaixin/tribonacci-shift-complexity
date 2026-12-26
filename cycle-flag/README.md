# A periodic family of rational subspaces

[CycleFlag.lean](CycleFlag.lean) proves one conditional linear algebra statement, `NP13.cycle_flag`. The helper lemmas are in [ShiftFlag.lean](ShiftFlag.lean).

## Statement

Let $T$ be a linear endomorphism of a rational vector space $V$ of arbitrary dimension. Let $U_j$ and $F_i$ be subspaces indexed by natural numbers. Write $S=\sum_j U_j$ and $I=\bigcap_j U_j$. Let $D,a,b,r$ be natural numbers with $D>0$ and $b>0$. Assume all of the following.

* $U_{j+D}=U_j$ and $T(U_j)\subseteq U_{j+1}$ for every $j$.
* $F_0\subseteq I$ and $S\subseteq F_r$.
* $T(F_i)\subseteq F_i$ for every $i$.
* $(T^2-T)(F_{i+1})\subseteq F_i$ for every $i<r$.
* $T^{a+b}x=T^a x$ for **every** $x\in V$.

Then $T^a(S)\subseteq I$. The exponent $a$ may be zero. The theorem works for any such pair $a,b$, with no minimality hypothesis. The sequence $F_i$ need not be nested. The conditions on $F_i$ above give the exact meaning of the word “flag” here.

## How to use the lemmas

Import `CycleFlag` for the repeated-power statement. Import `ShiftFlag` for the version with a positive idempotent power. The latter is available in submodule form as `NP13.shift_flag` and pointwise as `NP13.shift_flag_apply`.

The proof chooses $p=(a+1)b$. Then $T^p$ is idempotent and fixes the image of $T^a$. In `NP13.ShiftFlag.periodic_fixed` the first difference of a periodic vector descends through the layers. The telescoping step uses division by the positive integer $p$ in the rational field. Periodicity of the family propagates membership to the common intersection. The proof applies the idempotent-power lemma to $T^a x$, which still belongs to $S$.

## Scope and background

[Nicolas and Pritykin, On uniformly recurrent morphic sequences](https://doi.org/10.1142/S0129054109006966), Section 4.1, Question 13, concerns the number and behaviour of equality relations of coded substitution blocks. This motivated the namespace. The present statement refers only to linear maps and subspaces. It gives no construction of numerical block certificates for arbitrary substitutions and no unrestricted estimate for that relation count. The [separate period-cost development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/752829cd9c26cd2d26ca797dbad7e5b0ee9ed19b/results/layer-checkpoints) treats block certificates and permutation columns. Its seven comparison targets are independent of this lemma. Use separate Lake directories for the two developments.

## Checking the files

Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned. Fetching dependencies and their cache on a fresh installation requires network access. Use Bash and GNU coreutils in this directory.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
lake exe cache get
lake build CycleFlag
lake env leanchecker --verbose ShiftFlag
lake env leanchecker --verbose CycleFlag
lake env lean FlagChallenge.lean
lake env lean --stdin <<'LEAN'
import CycleFlag
#print axioms NP13.cycle_flag
LEAN
if output=$(lake env lean --stdin < Negative.txt 2>&1)
then
  exit 1
fi
printf '%s\n' "$output"
grep -Fq 'Type mismatch' <<<"$output"
grep -Fq 'NP13.cycle_flag' <<<"$output"
grep -Fq 'but is expected to have type' <<<"$output"
sha256sum -c SHA256SUMS
```

The only intentional placeholder is in [FlagChallenge.lean](FlagChallenge.lean), independently of the solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The negative control requests $x\in I$ in place of $T^a x\in I$. It tests a type mismatch. The original verification of these proof inputs recorded replay of both modules and comparison by the Lean kernel, con-ron in verified mode and NanoDa. Independent comparison requires [comparator.json](comparator.json) and a separate [comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61). The commands above cover local checks only.

## Provenance and limits

The project source history credits Ranbaixin. OpenAI Codex contributed to the mathematics, Lean implementation, verification and documentation. Separate Codex sessions reviewed this supplement. DeepSeek Flash and MiMo V2.6 Flash and Pro assisted earlier work in the wider project. Model outputs supply no proof premises. This supplement makes no claim of priority, independent human peer review or registry acceptance. The [MIT license](LICENSE) covers the project files supplied in this directory. Dependencies and cited works retain their own terms.
