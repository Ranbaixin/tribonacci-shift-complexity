# Transversal partitions force large factor-equality automata

A generator reads base-k digits from the most significant end. The empty
word denotes zero. Leading zeros are allowed. On the synchronized input
(A,B,N), a correct comparator accepts exactly when h(A+i) = h(B+i)
for every i < N, starting at i = 0. Equality for length zero is automatic.
An absent transition rejects.

Take pairwise coprime positive periods p(i), with 0 <= t(i) < p(i), n = sum t(i) positive and b >= max t(i). There exists a positive c such that c b! is at least the product of the falling factorials (b)_{t(i)}. A binary-output generator with 1 + sum p(i) states in base 1+n+nc forces at least c states in each partial deterministic comparator for equality of two length-specified factors. More generally one can use any family of c distinct transversal partitions. With l+1 rows of width t one can take c = (t!)^l. Digits are synchronized, padded and read most significant first.

## Why partitions occur

In `FactorBound.Many.partitions` the selected elements in each row
have distinct phases numbered from 0 through p(i)-2. Let n be the total
number selected, with n positive. Each supplied partition must meet each
row in at most one element per class. Distinctness refers to equivalence
relations and ignores label names.

Reserve the nonzero digits for one list of the n phases and c more
lists of n entries. For each partition P the entry at x in its list is
the phase of one fixed representative of the P-class containing x.
The first digit chooses a phase. Every subsequent digit advances cyclically,
independently of its value. The initial state loops on zero. The generator
reports whether the current phase is marked.

Compare the two lists starting at their first digits with length n.
Appending r zero columns expands each entry to a block of exactly k^r
identical outputs. Every element in one P-class can be marked simultaneously
and all other elements left unmarked. The Chinese remainder theorem chooses
r from the desired phases and the spare phase in every unused row.
This test accepts the prefix for P, so that prefix must reach a live state.
If two prefixes reach the same state, all these tests must accept both.
Every class of the second partition must then lie in a class of P.
Reversing the roles gives equality of partitions, proving the lower bound.

## Counting the tests

- `FactorBound.Many.rows` fixes one labeled row and independently permutes
  l further rows. Width t is positive and strictly below every period.
- `FactorBound.many_factorials` takes any natural l and positive a, width
  t = l! a and periods 1+l!(a+i) for 0 <= i <= l. A common divisor of
  two periods divides the difference in their indices, hence divides
  l!, while each period is coprime to l!.
- `FactorBound.Many.palette` chooses injections into b labels independently
  in each row. For two labelings with identical equality patterns,
  match the labels in use. This bijection extends to a permutation of all
  b labels even when some labels are unused. Thus at most b! labelings
  give the same partition. This explains the one global factorial cost.

The finite bounds concern a growing base. They do not settle
[Open Problem 3 for fixed base](https://arxiv.org/abs/2512.10017v5) or the
[construction time question](https://arxiv.org/abs/2507.19717). See the [common model](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/d2c9dfe7c0ddcf791a863e443396fc201974911c/results/factor-profile),
[previous lower bounds](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/a1b3b43518e3854410e6395f62e6b143078d0b93/results/factor-lower) and [background on simultaneous cycles](https://www.sciencedirect.com/science/article/pii/0304397586901428).
No claim of external priority is made.

## Reproduction

Run `bash reproduce.sh` with Git, Bash, elan, Python 3 and GNU coreutils.
The first build fetches the pinned dependencies. The script checks
hashes, builds both sides, replays all ten solution modules, audits
the four roots and checks the four altered signatures in `Negative.txt`.
Only the independent `PaletteChallenge.lean` has intentional proof holes.
The solution has no dependence on this module. See `VALIDATION.json` and
`comparator.json` for the local evidence and [comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

Four negative type tests increase two lower bounds by one, drop the strict spare-phase inequality or omit the common label-permutation factor. They check statement sensitivity only.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
