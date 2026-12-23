# Six exact live-state counts for shifted Tribonacci words

Tribonacci shifts 33, 34, 43, 45, 80 and 82 have minimum live-state counts 37, 44, 55, 55, 78 and 60 respectively. The forbidden run is 111. Numerals are binary, most significant digit first. The empty word and leading zeros are allowed. Inputs with a forbidden run of ones have undefined output. Counts exclude any rejecting sink.



## What to check

The file Challenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at Solution.lean proves the following declarations.

- Tribonacci.Shift33.exact_count
- Tribonacci.Shift34.exact_count
- Tribonacci.Shift43.exact_count
- Tribonacci.Shift45.exact_count
- Tribonacci.Shift80.exact_count
- Tribonacci.Shift82.exact_count

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/0259b677a5de57d6286339fb32ec231cca207656). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

The public description by He (DOI 10.5281/zenodo.25035456) describes exact minimization for shifted Tribonacci words. The extent of overlap with the full work remains unresolved. No claim of priority is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.
