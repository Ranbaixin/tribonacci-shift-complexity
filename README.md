# Shift bounds and the undefined residual

After a partial machine reads a prefix `u`, its response to a suffix `v` is the response to `u ++ v` from the initial state. The [Tribonacci](shift-bounds/Growth.lean#L21-L24) and [general](shift-bounds/MultiGrowth.lean#L21-L24) shift proofs use this observation to compare states. The second library isolates a counting question about the functions themselves.

| Library | What is counted | Result |
|---|---|---|
| [Shift bounds](shift-bounds/README.md) | The explicit states of a partial machine, including its initial state | A state budget bounds the shift. Nine comparison targets include the two bounds, their arithmetic steps and the exact thresholds for the subtraction in that argument. |
| [Reachable residuals](residuals/README.md) | Distinct functions of the suffix arising from prefixes | Under the stated hypotheses, the constantly undefined function is the only reachable residual undefined at the empty suffix. |

These are independent Lean projects. The shift bounds use earlier lower bounds. They do not depend on the separate counting lemma. Different states may have the same response function, and a machine may have unreachable states. No equality between the two counts is assumed.

## Checking the sources

From this directory run `sha256sum --strict --check SHA256SUMS`. Each library has a separate Lake configuration and its own checks. Run the instructions in one directory at a time. Both define modules called `Solution` and `Challenge`, so keep their build directories and import paths separate.

Both use Lean 4.35.0 and the nine dependency revisions in the [earlier supplement's lockfile](https://github.com/Ranbaixin/tribonacci-shift-complexity/blob/4178ef9eae0beb69f9e52476352e61e7fea92537/guarded-layers/lake-manifest.json). The comparison targets contain ten intentional proof holes, all in the two `Challenge.lean` files and in `shift-bounds/OffsetGoal.lean`. Neither `Solution` imports those modules. The commands in each directory replay the solution and list its axioms. An external comparison of the target types uses separate tools and the corresponding `comparator.json`.

## Attribution and scope

Ranbaixin maintains the project. OpenAI Codex helped prepare the comparison inputs, documentation and packaging. Each library describes the provenance of its proofs and the limits of the available attribution. The [MIT license](LICENSE) covers the project files supplied here. External dependencies retain their own licenses.

This supplement collects earlier arguments for reuse. It makes no claim of a new solution to an open problem, priority, registry acceptance or human peer review.
