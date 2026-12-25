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

Words of $r$ columns index the positions in a block at level $r$.
Thus $E_r(x,y)$ means that every such word sends $x,y$ to letters with
equal outputs. For $n<2$ all the relations coincide. Assume $n\ge2$
and consider binary outputs first.

Suppose a word of length $q>0$ returns a pair of distinct letters $a,b$
to itself, possibly swapping them. Let $A_t$ be the set of binary
codings under which $a,b$ agree on every word of length $t$. Prepending
the return word gives $A_{t+q}\subseteq A_t$. Group two letters together
if every coding in $A_t$ assigns them equal values. At $t=0$ there are
at most $n-1$ classes since $a,b$ are together. Each strict inclusion
merges at least two classes. Indeed, a lost coding separates the images
of $a,b$ under some word of length $t+q$, while every coding in $A_{t+q}$
identifies those images.

There can therefore be at most $n-2$ strict steps along $0,q,2q,\ldots$.
A coding belongs to $A_{t+1}$ exactly when its pullback along each
possible final column belongs to $A_t$. Hence once $A_t=A_{t+q}$,
the equality persists at every later length. In particular it holds
for every $t\ge(n-2)q$.

Put $B=\max(1,n-2)M$ and let $D$ be any positive common multiple of
$1,\ldots,M$. Suppose that for a fixed binary coding and some $r\ge B$,
two letters agree at just one of the lengths $r,r+D$. Call that length
$L$ and the other $J$. Take a distinguishing word of length $J$.
Every prefix sends the two letters to distinct letters, since equal
letters would stay equal. There are only $M$ unordered pairs of distinct
letters. Among the $M+1$ prefixes of lengths $0,\ldots,M$, two reach
the same pair $\{a,b\}$ at lengths $i<i+q\le M$. Cut the word as $uv$
with $|u|=i$. The first $q$ columns of $v$ return this pair.

Since $i+(n-2)q\le\max(1,n-2)(i+q)\le B$, both $L-i$ and $J-i$
are at least $(n-2)q$. They differ by $D$, and $q\mid D$ since $1\le q\le M$.
Iterating the equality above from the shorter suffix length gives
$A_{L-i}=A_{J-i}$. Prefixing any word of length $L-i$ by $u$ shows
that our coding belongs to $A_{L-i}$ by agreement at length $L$.
It therefore belongs to $A_{J-i}$, so $a,b$ agree on $v$. This
contradicts the choice of $uv$, whichever of the two lengths was $J$.

Binary predicates separate any two distinct output values. Applying
the argument to every binary projection of the output code proves
$E_r=E_{r+D}$ for arbitrary outputs and all $r\ge B$. Taking $D=M!$
gives a positive period from $B$. Equal relations have equal successors,
so a repetition gives a period from its first level. Dividing any
eventual period by the least positive one must leave remainder zero,
since a positive remainder would itself be a smaller eventual period.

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

Both `NP13.exact_permutation` and `NP13.Paper.original` start with two
columns. For substitution length $k \ge 2$, we keep column zero and use
$k-1$ copies of column one. Coded words at the next level are equal
exactly when their corresponding equal-length subblocks are equal.
The repeated copies all give the same test. Induction from level zero
therefore preserves $E_r$ at every level. As both original columns are
available, every reachability witness survives at its original depth.
Column zero still fixes the starting letter, and the coding is unchanged.
Thus the least positive eventual period and the number of distinct
relations are preserved. A permutation of maximum order on $n-1$
symbols gives period $g(n-1)$ and at least $g(n-1)$ distinct relations.
See `widen_at` and `widen_reach` in `AllLengths.lean` and
`transport_exact` in `ExactLandau.lean`.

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
