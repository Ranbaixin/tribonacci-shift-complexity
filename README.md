# Counting a fourth output for invalid inputs

For any shift with certified live minimum n, the minimum over all finite complete Moore machines is n+1 when a distinct fourth output is required on every invalid input. For shifts 33, 34, 43, 45, 80, 82 this gives 38, 45, 56, 56, 79, 61. These are changes of convention for the six base instances. No new shift is claimed.

Complete the witness by one absorbing state. In the reverse direction keep all states with a defined output, including unreachable ones. Redirect transitions into the remaining states to undefined. The partial witness proves that undefined observations persist under extension, so this pruning preserves the behaviour on every input. The empty word has defined output and 111 reaches a discarded state. The live minimum thus bounds every total competitor from below after subtracting at least one state.

## Six further exact state counts for shifts of the Tribonacci word

The shifts 33, 34, 43, 45, 80 and 82 require respectively 37, 44, 55, 55, 78 and 60 live states. We use most significant digits first, allow empty words and leading zeroes, and require undefined output exactly on words containing 111. The sink is excluded. These finite cases do not establish an asymptotic law. They are distinct from the registered shifts 0 through 32 and from the supplementary release.

## Verification

Use the pinned Lean toolchain and Mathlib revision. Run the following commands at the repository root.

~~~sh
lake exe cache get
lake build
lake env leanchecker TribonacciSpec WindowCertificate Instances.Shift33 Instances.Shift34 Instances.Shift43 Instances.Shift45 Instances.Shift80 Instances.Shift82 Solution TotalShift
~~~

The separate Challenge module deliberately contains specification holes. It is never imported by the proofs. Compare the exported roots listed in comparator.json. The allowed axioms are propext, Classical.choice and Quot.sound. The work used AI-assisted proof development and local machine verification. No claim of priority or registry acceptance is made here.

The upstream notice in UPSTREAM-LICENSE applies to the original material from commit 5bd53a7a0236dd1152188a89e456fd9d1bf91b8f (TribonacciSpec.lean, WindowCertificate.lean). No additional license is granted here.
