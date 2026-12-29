# Period costs and permutation columns for coded uniform substitutions

## Relation counts

Let $Q$ be an alphabet of size $n$ and $\varphi$ a substitution whose
images all have length $k$. Fix any letter coding $h$ into an arbitrary
output alphabet. Define $E_t(x,y)$ by equality of the coded words
$\varphi^t(x)$ and $\varphi^t(y)$. At depth zero we compare $h(x)$ and
$h(y)$. Count the distinct **labelled relations** $E_t$ across all
depths. Write $R$ for this count and $P$ for the least positive
eventual period. The number of classes of any individual relation
is a different statistic.

[LayerChallenge.lean](LayerChallenge.lean) gives all seven declarations
under `NP13`. Use $M=\binom n2$ and $T=\max(1,n-2)M$. Natural-number
subtraction in the formal statements is truncated at zero.

### A permutation in one column

Choose a position at which the substitution images give a permutation
$\sigma$ of $Q$. This requires $k\ge1$. Any of the other columns may
also be permutations. Write $L$ for the order of this chosen $\sigma$.

* `permuted_period` proves $P\mid L$ and $w(P)\le n-1$ for the arithmetic
  weight defined below.
* `permuted_bound` gives $R\le T+L$.
* `permuted_subexponential` proves that for each fixed positive integer
  $m$ there exists a threshold depending only on $m$ above which every
  such system satisfies $R^m<2^n$.

We do not need a prolongable initial letter, reachability or an
injective coding. The finite statements cover the empty alphabet.
There $E_t$ is constant, $P=R=L=1$ and $w(1)=0$.

The earlier [repetition theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000204&version=1)
is included in this project. For some $s\le T$ it gives $R=s+P$ and
$E_i=E_{i+e}$ for $e>0$ exactly when $i\ge s$ and $P\mid e$.
It uses the equivalence between positions at depth $t$ and words of
exactly $t$ columns. Consider an unordered pair of distinct letters
that returns to itself in $q>0$ steps, possibly exchanging its endpoints.
For each length, take the set of binary codings that identify the pair
after **every** column word of that length. These sets decrease along
$0,q,2q,\ldots$ because we can prepend the return word. At zero the
endpoints already agree under all tests in the set. Each strict decrease
makes at least two previously separable letters indistinguishable.
Hence there are at most $n-2$ strict decreases. Equality of two consecutive
sets on this list propagates to all larger lengths a distance $q$ apart
by precomposing the tests with each possible last column.

For $n\ge2$ take any positive common multiple $D$ of $1,\ldots,M$.
A distinguishing word of length $t$ or $t+D$, with $t\ge T$, never
collapses the pair. Including the starting point gives $M+1$ unordered
pairs by step $M$, so a pair recurs at steps $i$ and $i+q\le M$.
As $t-i\ge(n-2)q$ and $q\mid D$, the available tests for that pair
coincide at lengths $t-i$ and $t+D-i$. Keeping the same prefix of
length $i$ gives a distinction at the other length, possibly with a
different continuation. Binary tests suffice for arbitrary codings
because distinct outputs can be separated by a binary map. The
deterministic update of relations gives the exact repetition criterion
and the count. See [PairUniform](PairUniform.lean).

[PermShift](PermShift.lean) uses one chosen column. Equality at depth
$t+1$ implies equality at depth $t$ for the pair of permuted letters.
Iterate $L$ times to get $E_{t+L}\subseteq E_t$. For $t\ge s$ the chain
at increments $L$ returns to $E_t$ after $P$ steps, since $PL$ is a
multiple of $P$. Every inclusion in that chain is an equality.
The repetition theorem now gives $P\mid L$. The count follows without
assuming $P=L$.

### Numerical certificates and growth

For $N>0$ write $w(N)$ for the sum of Euler totients of the maximal
prime powers in $N$, omitting a prime power equal to 2. In particular,
4 and higher powers of 2 still contribute. For positive integers $a\mid b$,
$w(a)\le w(b)$. The weight of an lcm is at most the sum of the
weights, by taking the larger exponent at each prime.

The positive summands are at least two. Their sum is bounded by their
product when there are at least two, using $u+v\le uv$ for $u,v\ge 2$.
The one-term and empty cases then give
$\max(1,w(N))\le\varphi_{\rm E}(N)$, where $\varphi_{\rm E}$ denotes
Euler's totient. For every nontrivial cycle of length $q$ the weight
is therefore at most $q-1$. The order of a permutation is the lcm of
these lengths. Their sum is at most $n$. With no nontrivial cycles the
order is one. This proves $w(L)\le n-1$ and hence the second conclusion
of `permuted_period`. See [PermWeight](PermWeight.lean).

The remaining four results explain both the growth argument and a
separate sufficient condition for systems without a specified column.

1. `weight_dilate` gives $\max(1,w(aN))\le a\max(1,w(N))$ for positive
   integers $a,N$. Multiply by one prime $p$ at a time. A new prime
   contributes at most $p-1$. Raising a charged prime power multiplies
   its summand by $p$. In the exceptional step from 2 to 4 the cost
   increases by two. The other summands then have total zero or at
   least two, so the factor two covers the new cost after taking the
   maximum with one. [CostMul](CostMul.lean) proves all three cases.
2. `weight_of_blocks` takes a numerical `HasBlocks` certificate. Take a
   finite indexed family of blocks, charging equal blocks separately.
   Each has a positive multiplier $a$, a finite set of positive orders,
   a positive rank allowance $r$ at least the sum of their ordinary
   totients, and a budget $b\ge ar$. Write $K$ for their lcm.
   The lcm estimate gives $\max(1,w(K))\le r$ even if the set is empty.
   Hence $w(aK)\le b$. The positive integer $P$ must divide the lcm of the
   numbers $aK$ over all blocks and the budgets must sum to at most
   $n-1$. This gives $w(P)\le n-1$. An empty lcm is one.
3. `subexponential` is numerical. For each positive integer $m$ and
   all sufficiently large $n$, if $s,N$ are natural numbers with $0<N$,
   $s\le T$ and $w(N)\le n-1$, then $(s+N)^m<2^n$.
   For fixed positive integer $r$ and $q\ge8r^2$, put
   $t=\lfloor q/(2r)\rfloor$. Then $4r\le t$ and
   $q<2r(t+1)\le t^2\le 2^t$, so $q^r\le 2^{rt}\le2^{\lfloor q/2\rfloor}$.
   For a prime power $q$ this exponent is at most its totient.
   The remaining smaller maximal prime powers have bounded product
   in terms of $r$ alone. Thus $N^r\le2^{w(N)+C_r}$ for a constant
   $C_r$. Take $r=2m$ and use $s\le n^3$.
   Both $(n^3)^r$ and $N^r$ are eventually at most $2^{n+C_r}$.
   The bound $s+N\le 2\max(n^3,N)$ gives
   $(s+N)^{2m}\le2^{r+n+C_r}<2^{2n}$ beyond that cutoff and $r+C_r$.
   Taking square roots proves the estimate.
4. `layer_subexp_of_blocks` applies this to $R=s+P$ under the hypothesis
   that every least positive eventual period has such a certificate.
   Uniform length zero is allowed in this implication. The code proves
   the existence of a least period. It does **not** produce certificates
   for all substitutions. With a permutation column the separate proof
   supplies the cost bound directly, so no certificate is assumed there.

## Comparison with the literature

This is a formalization supplement on Question 13 in Nicolas and
Pritykin. Their pair graph and the classical description of Boolean
matrix periods also imply the divisibility statement. Indeed, the
permutation column supplies a closed walk of length $L$ at every
off-diagonal pair. Each cyclic component therefore has cycle-length
gcd dividing $L$. The eventual period of the Boolean adjacency powers
is the lcm of these gcds. Applying the $t$-th power to the initial
disagreement vector gives exactly the disagreement vector at depth
$t$. Its least eventual period thus divides $L$ as well. An empty
pair graph yields just one relation.
The Lean argument uses inclusion of relations directly.

The totient weight is the function $\ell'$ studied by Jean-Louis
Nicolas. In *Short alphabets for prescribed periods*, v2, Section 2.2
uses the odd-input cost $F$. In v3 the cost $C_0$ agrees with our $w$
on every positive integer. A maximal prime power equal to 2 contributes
zero, while 4 contributes 2. Equation (3) in Section 2.2 of v3 is
equivalent to `weight_dilate`. Its right side $x\max(1,C_0(y))$ is at
least one, so taking the maximum with one on the left changes nothing.

The preprint uses $L$ for our least period $P$, not for the order of
the chosen column. For $n\ge 2$, the proof of Theorem 10 in Section 5.2
of v3 gives $C_0(P)\le n-1$ without assuming a permutation column.
The maximum $R_k(n)$ there ranges over systems of width $k\ge 2$ with
a fixed start $T_0(z)=z$ and no reachability requirement. It counts
the maximum of $b+P$, where $b$ is the onset of periodicity.
The paper proves $\log R_k(n)\sim\sqrt{n\log n}$ for fixed $k\ge 2$.

Our unconditional system bounds use a permutation column and allow
width one. They require no fixed start. They include divisibility
by the order of the chosen column. The separate implication from
`HasBlocks` is conditional. The general cost bound and the asymptotic
maximum of Theorem 10 are outside the scope of this formalization.
The related
[solver](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/f8373ce5d03797aa3504b903ff6aa6bb87b5d551/results/layer-solver)
computes exact repetition data using the same foundation.

## References

* François Nicolas, Yuri Pritykin. [On uniformly recurrent morphic sequences](https://doi.org/10.1142/S0129054109006966). Section 4.1, Lemmas 11 and 12, Question 13 and the proof of Theorem 19. We specialize the layer count problem to a bijective column and give an additional conditional estimate.
* Jean-Louis Nicolas. [Comparaison des ordres maximaux dans les groupes GL(n, Z) et Sₙ](https://doi.org/10.4064/aa96-2-6). The same totient weight occurs in the study of orders of integral matrices.
* Stefan Kiefer, Andrew Ryzhikov. [The complexity of computing the period and the exponent of a digraph](https://arxiv.org/abs/2408.05762v2). After Example 1.2, the description of the period by component cycle lengths gives another way to derive divisibility from the pair graph.
* Xiao Yichen. [Short alphabets for prescribed periods of coded substitutions and the cost of one-bit comparisons](https://aixiv.online/pdf/2612.10256v2). Section 2.2 gives the odd-input case of the dilation inequality. Section 5.1 gives a stronger asymptotic maximum at fixed widths at least two. This software does not formalize that asymptotic.
* Xiao Yichen. [Short alphabets for prescribed periods of coded substitutions and the cost of one-bit comparisons](https://aixiv.online/pdf/2612.10256v3). Section 2.2, equation (3), gives the same dilation bound on all positive integers. The proof of Theorem 10 in Section 5.2 bounds the cost of the least period for n at least two without a permutation column hypothesis. Its maximum counts labelled relations with a fixed start and width at least two.

## Related formalizations

* [Previous documentation](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/e8ee36a12724e906a16b9bc6aedd13f3cd6ce136/results/layer-checkpoints). The earlier documentation revision cites v2. This edition adds the comparison with v3. The seven statements and their proofs are identical.
* [Earlier project](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/752829cd9c26cd2d26ca797dbad7e5b0ee9ed19b/results/layer-checkpoints). This revision updates the citations, provenance and verification workflow. All seven statements and their Lean proofs are unchanged.
* [Lean Pool port](https://github.com/LeanPool/lean-pool/tree/7543caefc8a278ea40cdd9ba779141584cbcd1ee/LeanPool/LayerRelations). The Lean Pool port combines counterparts of these seven statements with earlier results on layer relations. The present Lake project does not import the port.
* [Software release](https://github.com/Ranbaixin/discrete-theory-proofs/tree/0ff426471a3b53d3d51711ce8bd4a38f14ac179f/components/T22). The factor-comparisons software collection distributes the earlier project with the same proof inputs.
* [tribonacci-shift-complexity / layer-cycles at 9d36bdc1b8](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/9d36bdc1b813ad7b08b1f2df49d51a4378a655d6/results/layer-cycles). Sixteen unchanged modules up to LayerOrbit. The challenge in the present, separate Lake project has seven different targets.
* [tribonacci-shift-complexity / layer-solver at f8373ce5d0](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/f8373ce5d03797aa3504b903ff6aa6bb87b5d551/results/layer-solver). The solver shares the sixteen input modules. No solver code is needed here.
* [tribonacci-shift-complexity / edge-periods at 176f0ee3dc](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/176f0ee3dc47337d934a1363215ab21042bfef7d/results/edge-periods). Revision with the same counting ingredients as the earlier edge result.
* [tribonacci-shift-complexity / edge-periods at edad72c6d9](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/edad72c6d96748c20bcfbf9d4a62a8b392b51028/results/edge-periods). PairTools adapts finite counting arguments from EdgeRows and Counting. No special edge hypothesis is required.
* [mathlib4 / Card.lean at 56a005855e](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Finset/Card.lean). Finset.card_image_iff bounds the number of strict coarsenings of the partitions of test profiles.
* [mathlib4 / Pigeonhole.lean at 56a005855e](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Fintype/Pigeonhole.lean). Finite.exists_ne_map_eq_of_infinite gives a repetition along multiples of a return length.
* [mathlib4 / Type.lean at 56a005855e](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/Perm/Cycle/Type.lean). Equiv.Perm.lcm_cycleType identifies the lcm of cycle lengths with the permutation order.

## Reproduction

Use a separate checkout for this Lake project. Files with the same module name in earlier projects can have different contents. From this directory run `bash reproduce.sh` with Git, Bash, elan, Python 3.10 or later and GNU coreutils. The initial dependency fetch requires network access. Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned.

The script checks SHA256, builds `LayerSolution`, replays all 28 solution modules with leanchecker, elaborates the independent challenge, checks the transitive axioms for 7 roots and verifies the seven wrong-signature diagnostics. Only `LayerChallenge.lean` contains intentional statement placeholders. The solution does not import it.

The seven controls omit the maxima in the dilation inequality, strengthen a cost bound, remove the weight, certificate or permutation hypotheses, reverse divisibility and remove the transient term. These are tests of proof types only.

Comparator checks the [listed targets](comparator.json) separately. The summary in [VALIDATION.json](VALIDATION.json) records the local comparison using the Lean kernel, con-ron in verified mode and NanoDa. The [pinned workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) is for a mechanical check. A successful check alone confers no registry entry.

## Credits and license

Ranbaixin directs and maintains the software project and selects results for release. OpenAI Codex developed the mathematical arguments and Lean proofs, checked sources and prepared the software and this documentation update. Separate Codex sessions reviewed the proofs and statements. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The software carries the MIT license. Dependencies and cited works retain their respective rights. No claim of priority or journal peer review is made.
