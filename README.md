# Two Lean supplements on shifts and periodicity

These independent libraries collect arguments used while studying state bounds and periodic equivalence relations.

| Directory | Result and limits | Proof entry |
| --- | --- | --- |
| [guarded-layers](guarded-layers/README.md) | Count response classes using suffixes that remain legal across phases. Four applications concern partial machines on positive canonical d-bonacci inputs. Stronger numerical bounds are available in the [same-budget development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/655e9385823f5ac940350f0828510bb4e4028d7c/results/positive-canonical). | [PointSolution](guarded-layers/PointSolution.lean) |
| [cycle-flag](cycle-flag/README.md) | A repeated power of a rational linear operator carries the sum of a periodic family of subspaces into its intersection under explicit invariance and lowering conditions. Application to substitutions would require additional results. | [CycleFlag](cycle-flag/CycleFlag.lean) |

## Reproduction

Run `sha256sum -c SHA256SUMS` here, then follow the instructions in each directory separately. Each has its own Lake project, Lean 4.35.0 toolchain file, pinned Mathlib dependencies, solution, specification, comparison configuration and negative control. Only the two independent specifications have placeholders. The solutions compile without them.

The original checks on these proof sources used Lean module replay, axiom inspection and comparisons with the Lean kernel, con-ron in verified mode and NanoDa. For the five targets combined, the only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. Each directory supplies one deliberately mistyped example. The linked projects have their own separate verification and publication histories.

## Attribution

Ranbaixin maintains these project files under the [MIT license](LICENSE). Each supplement records its sources and AI assistance. External libraries retain their own licenses. This branch preserves earlier arguments for reuse and makes no claim of novelty, registry acceptance or peer review.
