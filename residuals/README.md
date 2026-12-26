# Counting the undefined residual once

For a partial response function `f : List A → Option B`, a prefix `u` determines a residual function `g` by the rule `g v = f (u ++ v)` for every suffix `v`. Here `++` denotes concatenation. Two prefixes with identical responses on every suffix determine one residual.

[DeadResidual.lean](DeadResidual.lean#L6-L17) uses `A B : Type`. Its definitions and theorem live in the namespace `PartialObservation`.

- `Reachable f g` means that some prefix `u` realizes `g` on every suffix.
- `Total f` consists of all these reachable functions.
- `Live f` consists of those reachable functions with `g [] ≠ none`.

## The statement

[PartialObservation.one_sink](DeadResidual.lean#L15-L17) assumes that an undefined value stays undefined under every right extension, at least one input has undefined value, and both `Total f` and `Live f` have `Fintype` instances. It concludes

```lean
Fintype.card (Total f) = Fintype.card (Live f) + 1
```

The [proof](DeadResidual.lean#L18-L45) constructs a bijection from `Option (Live f)` to `Total f`. It sends `none` to the constantly undefined function. The missing input and closure assumption make this function reachable. Evaluation at the empty suffix separates it from every live residual. Closure also forces any reachable residual that is undefined at the empty suffix to be constantly undefined.

The objects counted are distinct functions. The theorem does not construct a minimal machine or count the states of an arbitrary implementation. It takes no shift or digit-system parameters. Applying it to a particular function requires the stated hypotheses.

## Verification

Use a clean copy, Bash, GNU coreutils, Lean 4.35.0 and the bundled Lake manifest. Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. For offline use, have the toolchain and the locked dependencies available locally before starting. Lake may fetch missing packages on an unprepared system.

```bash
set -euo pipefail
sha256sum --strict --check SHA256SUMS
lake build Solution
lake env leanchecker --verbose DeadResidual Solution
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Solution
#print axioms PartialObservation.one_sink
LEAN
lake build Challenge
sha256sum --strict --check SHA256SUMS
```

Inspect the axiom list. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [Solution](Solution.lean) imports the proof. [Challenge](Challenge.lean) independently states the definitions and the theorem with one intentional proof hole. Build the two sides separately, since the declaration names coincide. Building the specification alone does not compare types.

[comparator.json](comparator.json) lists the target and external checker commands for a separately installed comparator. As a negative control, change only `+ 1` to `+ 2` in a disposable copy of the specification. A comparison against the original proof should reject that type.

## Source and attribution

[DeadResidual.lean](DeadResidual.lean) is the project's earlier standalone proof about partial observations. It imports only `Mathlib.Data.Fintype.Option`. The wider project used AI assistance. The surviving attribution does not identify the person or model responsible for individual proof steps in this file. OpenAI Codex helped prepare the independent specification, comparison configuration and documentation.

The [MIT license](LICENSE) covers the supplied project files. External dependencies retain their own licenses.
