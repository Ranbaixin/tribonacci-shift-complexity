# Repeated relations and permutation periods of uniform substitutions

Write $E_r(x,y)$ for equality of the two coded words obtained from letters
$x,y$ after exactly $r$ simultaneous substitutions. Level zero is included.
The relation is labelled. We count the distinct relations $E_r$, keeping the
alphabet fixed. We never identify two partitions by permuting their letters.
The output code acts on individual letters.

## What the three comparison statements prove

* **NP13.classify.** On any finite alphabet of size $n$, take any constant
  substitution length and any output alphabet. There are integers $s\ge0$
  and $d>0$ such that for every $i\ge0$ and every $e>0$,
  $E_i=E_{i+e}$ if and only if $i\ge s$ and $d$ divides $e$.
  Thus $s,d$ are the least onset and the least positive eventual period.
  The number of distinct relations is exactly $s+d$. With $M=\binom n2$,
  $s\le\max(1,n-2)M$ and $d$ divides every common multiple of the
  integers from 1 through $M$. No reachability assumption is used.
* **NP13.exact_permutation.** For each permutation of $m>0$ symbols and
  each substitution length $k\ge2$, there is a substitution on $m+1$
  letters with least positive eventual period exactly the order of the
  permutation. It has a prolongable starting letter, every letter occurs
  in an iterate of that letter, and both binary output values occur.
* **NP13.Paper.original.** For $n,k\ge2$, the same conditions allow the
  maximum permutation order on $n-1$ symbols, $g(n-1)$, as the least
  positive eventual period. Consequently some input has at least $g(n-1)$
  distinct relations. The assertion concerns one witness for each pair
  of parameters. It gives neither equality for the relation count nor an
  upper bound of $g(n-1)$ for periods.

## Proof outline

Comparing complete substituted words is equivalent to comparing every
column word of the exact length. Take $n\ge2$. Any distinguishing word of length at
least $M$ visits a repeated unordered pair. Suppose its return segment
has length $q$. The tests at the pair, inspected at intervals of $q$,
can be recorded by partitions of the alphabet. Group letters together
when all binary assignments making the pair agree at that length give
those letters the same value. The sets of assignments shrink, so the
partitions coarsen. Losing an assignment forces the two images that
witness its loss to merge. The initial partition already groups the
endpoints together. Once a step loses no assignment, pulling assignments
back by a final column shows that equality persists. Thus at most $n-2$
returns are needed.
The prefix and the first return together cost at most $M$ steps. Binary
tests suffice for arbitrary outputs by composing with all binary
predicates. This gives the common onset bound. Determinism propagates
each equality of two levels, and division with remainder gives the
criterion for every repetition.

For the lower bound, decompose a permutation into cycles, including
fixed points. Column zero advances each cycle and fixes a new starting
letter. The other columns enter the next cycle at phase zero. Only
phase zero on each cycle has output true. Comparing adjacent phases
forces every cycle length at least three into the period. To detect
a two-cycle, compare it with the starting letter and give the two
the same destination on each positive column. A common power of column
zero fixes all letters. Prepending this many zeroes gives nested
relations along each residue class. Finiteness gives the converse
period divisibility. The construction needs no prime distribution
theorem.

## Related work and scope

[François Nicolas and Yuri Pritykin, Section 4.1, Question 13](https://doi.org/10.1142/S0129054109006966)
ask about the total count. Their Lemmas 11 and 12 give propagation and
eventual periodicity, and the proof of Theorem 19 uses unordered pairs.
Our quantitative onset bound and realizable orders address part of that
question. The Lean package does not decide the exponential growth question.
The [earlier edge development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/edad72c6d96748c20bcfbf9d4a62a8b392b51028/results/edge-periods)
supplies elementary counting arguments in PairTools. This proof imposes no
connected family of designated edges. Keep the two projects separate because
they share some declaration names.

## Reproduction

From this directory run `bash reproduce.sh` with Git, Bash, elan,
Python 3 and GNU coreutils. The initial build fetches pinned dependencies.
The script checks hashes, builds both sides, replays sixteen solution
modules and audits the three roots. Only the independent
`LayerChallenge.lean` uses intentional proof holes. No solution module
imports the challenge. The local comparison used Lean, con-ron and NanoDa.
See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

Three altered signatures add one to the relation count, add one to the prescribed permutation order and reverse period divisibility. Each original proof fails the corresponding type check. These are signature tests.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
