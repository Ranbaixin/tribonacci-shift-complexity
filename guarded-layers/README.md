# Counting states with suffixes that stay legal

This Lean library records an alternative proof for shifted d-bonacci words. Its reusable part is the state partition in [SafeLayers.lean](SafeLayers.lean). The four comparison targets in [Endpoint.lean](Endpoint.lean) illustrate the method. The later [same-budget construction](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/655e9385823f5ac940350f0828510bb4e4028d7c/results/positive-canonical) already gives state bounds at least as strong.

## What is tested

Fix $d\ge 2$. The substitution sends $i$ to $0(i+1)$ when $i+1<d$ and to $0$ otherwise. Let $U_i$ be the length of the $i$-th iterate on $0$, and put $C(k)=\sum_{i<k}U_i$. Positions and digit weights start at zero. A machine reads binary words most significant digit first. The rightmost digit has weight $U_0$. A word is legal when it contains no run of $d$ ones.

At shift $s\ge 0$, the machine must output the letter at position $\mathrm{value}(w)+s$ of the infinite fixed point for every legal word $w$ starting in 1. Its response is unconstrained on the empty word, words beginning in 0 and illegal words. We count the $n$ states of the machine, including its start state. An undefined transition contributes no extra state.

## The reusable argument

Import `Endpoint` for the applications or `SafeLayers` for the partition alone. Both use `Multinacci.CanonicalPoint`.

* `guardedLayer` records the distinct response functions of actual states on tests of length at least $k$ that are legal from every incoming run length. The empty word qualifies when $k=0$.
* `guarded_drop` considers $d$ states with defined, pairwise distinct responses to one such test and equal responses on all longer such tests. Retaining the shorter test increases the number of classes by at least $d-1$.
* `guarded_many` follows a legal word $u$ from a specified incoming run length. Its hypotheses include defined, pairwise distinct responses at $u$ and agreement on every longer word legal from that run length. Each zero of $u$ and the empty suffix give one refinement. A suffix starting in 1 need not be legal from every run length.
* `guarded_bound` uses run length zero and the initial state to get the baseline class. These lemmas concern responses of an arbitrary partial machine. The shift-specific reset and access words enter in `zero_bound`.

## Four statements checked against a separate specification

| Name | Hypothesis on the shift | Conclusion |
| --- | --- | --- |
| `zero_positions` | $C(j)<s\le C(j+1)$ | Some legal word $u$ of length $j$ satisfies $\mathrm{value}(u)+s=C(j+1)$ and $1+(d-1)(z(u)+1)\le n$, where $z(u)$ counts zeros. |
| `cut_bound` | $s=C(k)$ | $1+(d-1)k\le n$. |
| `zero_shift` | $s=0$ | $d\le n$. |
| `positive_endpoint` | $C(k)\le s$ | $d+(d-1)(k+1)\le dn$. |

The word $u$ can be padded and may be empty for $j=0$. For each machine satisfying the hypothesis, the first statement gives a witness. It makes no uniqueness or minimality claim. The strict case of `positive_endpoint` uses the earlier $dn$-state product construction in [CanonicalPoint.lean](CanonicalPoint.lean). At equality, the proof uses `cut_bound` for $k>0$ and `zero_shift` for $k=0$.

For comparison, the public [strict and inclusive bounds](https://github.com/Ranbaixin/tribonacci-shift-complexity/blob/655e9385823f5ac940350f0828510bb4e4028d7c/results/positive-canonical/Phase.lean#L254-L275) give $n\ge d+(d-1)(j+1)$ for $C(j)<s$ and $n\ge d+(d-1)k$ for $C(k)\le s$. The [digit representation lemma](MultiCut.lean#L76-L78) supplies the requisite word, and $z(u)\le j$. The contribution of this supplement is its direct proof using restricted tests. The [exact small-shift project](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/2fccc19a4596fc4ec72d0cefc23daa53bcc01ca3/results/shift-checkpoints) has its own targets. Keep these Lake projects in separate directories.

## Checking the files

Use Lean 4.35.0 and the bundled Lake manifest, with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Fetching dependencies and their compiled cache on a fresh installation requires network access. From this directory, use Bash and GNU coreutils.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
lake exe cache get
lake build PointSolution
for module in MultinacciSpec LayerBound MultiCut MultiGrowth CanonicalPoint SafeLayers Endpoint PointSolution
do
  lake env leanchecker --verbose "$module"
done
lake env lean PointChallenge.lean
lake env lean --stdin <<'LEAN'
import PointSolution
#print axioms Multinacci.CanonicalPoint.zero_positions
#print axioms Multinacci.CanonicalPoint.cut_bound
#print axioms Multinacci.CanonicalPoint.zero_shift
#print axioms Multinacci.CanonicalPoint.positive_endpoint
LEAN
if output=$(lake env lean --stdin < Negative.txt 2>&1)
then
  exit 1
fi
printf '%s\n' "$output"
grep -Fq 'Type mismatch' <<<"$output"
grep -Fq 'd ≤ n' <<<"$output"
grep -Fq 'd + 1 ≤ n' <<<"$output"
sha256sum -c SHA256SUMS
```

The four expected placeholder warnings are confined to [PointChallenge.lean](PointChallenge.lean). The solution never imports it. Check that each axiom list contains only `propext`, `Classical.choice` and `Quot.sound`. The single negative control checks direct application of `zero_shift` to a stronger type. Failure of the application has no bearing on whether some other proof could establish that type.

The original verification of these proof inputs recorded per-module replay, the four comparisons, the Lean kernel, con-ron in verified mode and NanoDa. The commands above cover local checks only. Independent comparison uses [comparator.json](comparator.json) with the [pinned comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61). This supplement makes no separate registry, priority or peer-review claim.

## Provenance

Ranbaixin is the project author and maintainer. The [all-input development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/1d1e342657ac8c63e853f5c5dca45243c05b5412/results/multinacci) supplies the shared model and lower-bound machinery. For the factor-window method, see [Zixuan He, Exact minimal automata for shifted Tribonacci words](https://worldresearchstate.com/research/papers/WRS-P006010/v/1/), Theorem 1 and Section 3. That model requires correct answers on padded legal words and undefined output on every illegal word.

OpenAI Codex proposed the zero-count argument during review of the product construction, developed the Lean proofs and helped with verification and documentation. Separate Codex sessions reviewed the work. DeepSeek Flash assisted earlier analysis of the input conventions and the positive-input argument. MiMo V2.6 Flash and Pro assisted with earlier project checks. Model outputs supply no proof premises. The [MIT license](LICENSE) covers the supplied project files. Dependencies and cited works retain their own terms.
