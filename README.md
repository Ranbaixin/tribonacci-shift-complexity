# Exact state complexity of the first 33 shifts of the Tribonacci word

## Research extension for shift 33

The new theorem [Tribonacci.Shift33.exact_count](Instances/Shift33.lean) proves that 37 live states are necessary and sufficient, down from 41 at shift 32. The 69 reachable length-34 windows yield 38 states after including the undefined sink. Eight suffixes distinguish all 703 unordered pairs. This is a finite instance.

Use the pinned toolchain, `lake exe cache get`, then `python3 -B check_shift33.py`. The script regenerates the certificate in memory, builds the solution, replays four modules and checks the final axioms. The separate `lake comparator --config=shift-comparator.json` uses a challenge with a statement placeholder. Local targeted exports passed con-ron in verified mode (3,967 declarations), NanoDa and Lean. The audit found only propext, Classical.choice and Quot.sound. Wrong counts, a changed shift and a corrupted initial state were rejected. The original table, submission metadata and registration cover shifts 0 through 32.

Let $r$ be the fixed point beginning in 0 of the substitution $0\mapsto01$, $1\mapsto02$, $2\mapsto0$. Let $s(c)$ count the minimum number of live states in a partial deterministic finite automaton with output computing $r(n+c)$. Inputs are most-significant-digit-first Tribonacci numerals, with weights 1, 2, 4 and their three-term recurrence. Leading zeros are allowed, the empty word represents zero, and inputs containing 111 have undefined output. The initial state counts. The undefined sink is implicit.

The table gives every exact value for $0 \le c \le 32$. In particular, increasing the shift from 13 to 14 decreases the state count from 25 to 23. For each shift the theorem quantifies over input words of every length and every competing machine.

| Shift | State counts in increasing shift order |
|---|---|
| 0–7 | 3, 5, 7, 8, 10, 12, 14, 15 |
| 8–15 | 17, 19, 20, 21, 22, 25, 23, 26 |
| 16–23 | 26, 29, 28, 31, 31, 33, 35, 36 |
| 24–32 | 37, 35, 34, 29, 37, 35, 37, 37, 41 |

The upper bound keeps a length-$c+1$ factor window. Reading a digit substitutes the window and moves to the indicated child of its first letter. An induction on the remaining input relates the last output to a position in an iterate of the substitution. The certificate checks the quotient map from reachable windows to machine states. For the lower bound, each state of the completed machine has an access word and a distinct tuple of outputs on a finite list of suffixes. Any competing machine must distinguish the same access words. The Lean proof checks the finite data and both arguments. The Python generator is provided to reproduce the data.

## Replaying the proof

With the pinned Lean and Mathlib dependencies, run `lake exe cache get` followed by `lake build Solution`. The machine-independent proof is in [WindowCertificate.lean](WindowCertificate.lean). The exact values and the strict decrease are assembled in [Solution.lean](Solution.lean). The [Comparator statement](Challenge.lean) contains the three statement placeholders prescribed by the registry. The solution has proofs for all three declarations. Running `python3 generate.py` regenerates the individual certificates in [Instances](Instances/).

The underlying question about shifts is Problem 6 in §4.2 of Delaram Moradi’s thesis. The result here is a finite range in the specified input convention. The growth of $s(c)$ for unbounded $c$ remains outside the theorem. Mousavi and Shallit describe the Tribonacci numeration system and the word. [Moradi’s thesis](https://uwspace.uwaterloo.ca/items/a27e121a-60a5-4fb0-8eec-6181f51164f1) · [Mousavi and Shallit](https://arxiv.org/abs/1407.5841)

Ranbaixin maintains this project. OpenAI Codex developed the Lean argument, generated the finite certificates, and ran verification under the maintainer’s direction. The proof is available under the MIT license.
