# Pointwise lower bounds for shifts of d-bonacci words (Lean sources)

Fix d ≥ 2. In the d-bonacci substitution word (i maps to 0 followed by i+1 if i+1<d, and the last letter maps to 0), weights are lengths of iterates on 0. In the partial MSD convention with arbitrary leading zeroes and undefined exactly on words having d consecutive ones, any n-live-state machine correct on all inputs for shift s > sum of the first k weights must satisfy n ≥ d+(d−1)(k+1). In particular s ≥ 2^k suffices. For d=2 this is n ≥ k+3.

The proof uses the pinned Lean and Mathlib revisions. Build with `lake exe cache get` and `lake build`. The separate Challenge module has intentional specification holes and is excluded from the proof. For independent comparison see comparator.json. Only propext, Classical.choice and Quot.sound are permitted. AI-assisted development and verification. This research snapshot makes no priority claim. No new license is granted.
