# The last distinguishing suffix length for equal phases of shifted d-bonacci words

For shift s > 0 and d ≥ 2, let j be the unique index with cut(j) < s ≤ cut(j+1), where cut sums the initial positional weights. Legal prefixes with the same trailing count of ones agree on every suffix longer than j. Some pair differs on a suffix of length j with both extensions legal. This measures a distinguishing length within one phase, without claiming a minimum machine size.

The second root strengthens the witness and gives uniqueness of the threshold.

## What to check

The file CutoffChallenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at CutoffSolution.lean proves the following declarations.

- Multinacci.Late.cutoff
- Multinacci.Late.precise

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/86d9616196833e4427de9f5799f702eee1896bb8). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

The public description by He (DOI 10.5281/zenodo.25035456) describes exact minimization for shifted Tribonacci words. The extent of overlap with the full work remains unresolved. No claim of priority is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.
