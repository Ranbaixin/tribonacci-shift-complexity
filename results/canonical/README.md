# A Tribonacci state lower bound using only canonical inputs

Let T_m be the length of the m-th iterate of the Tribonacci substitution on 0. For m ≥ 3, shift T_m - 1 needs at least 2m states even when outputs are constrained only on canonical inputs. Zero is the empty word. Positive numerals start with 1 and avoid 111 throughout. Other inputs are unrestricted.

The canonical-only hypothesis is weaker than requiring correctness on every padded input.

## What to check

The file Challenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at Canonical.lean proves the following declarations.

- Tribonacci.Canonical.lower

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/0536941d0d6141e8f60211ee21d0fbc1bf0c8af5). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

The public description by He (DOI 10.5281/zenodo.25035456) describes exact minimization for shifted Tribonacci words. The extent of overlap with the full work remains unresolved. No claim of priority is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.
