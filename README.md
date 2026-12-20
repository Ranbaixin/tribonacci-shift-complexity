# State complexity of Tribonacci shifts and equality of factors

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

## Supplementary theorems

The six entries below correspond to successive weights in the Tribonacci numeration system. They use the input convention and the all-input minimality specification described above. The upper bounds come with substitution-window invariants and the lower bounds with reaching words and separating suffixes.

| Shift | 44 | 81 | 149 | 274 | 504 | 927 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum live states | 44 | 65 | 90 | 106 | 150 | 200 |

[AdditionalShifts.lean](AdditionalShifts.lean) collects these six exact counts. [WindowRows.lean](WindowRows.lean) lets the kernel check a table in intervals. The generated modules share repeated factors and use the same semantic correctness and minimality theorems as the first 33 entries. Running `python3 generate_weights.py` regenerates the supplementary tables and proofs.

[FactorEqualityLower.lean](FactorEqualityLower.lean) gives a separate lower bound for the three-track factor-equality language in binary, most-significant digit first, with common leading zeroes allowed. For each odd $p\ge 3$, the indicator of multiples of $p$ has a $p$-state residue machine. A partial recognizer for its factor-equality language needs at least $p^2$ live states. The empty-length factor makes all $p^2$ selected prefixes live. Single-symbol factor comparisons distinguish their two position residues. Consequently for input machines of at most $m$ states, every $m\ge3$ admits an example requiring at least $(m-1)^2$ live states. This is an elementary lower bound for Problem 4. The proof leaves a gap to the published general upper bound. The project makes no priority claim. [Moradi, §4.2](https://hdl.handle.net/10012/23044) · [Moradi and coauthors, integer-base version](https://arxiv.org/abs/2512.10017v5)

To build both supplementary modules and replay their local dependencies, restore the pinned Mathlib cache and run `python3 replay_supplement.py --jobs 4`. The command emits a JSON receipt containing the commit, kernel replays and axioms. The programs can run on CPUs. Ranbaixin maintains this supplement. OpenAI Codex implemented and checked its Lean proofs under the maintainer’s direction.
