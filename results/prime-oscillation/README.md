# Dyadic oscillation of a sum of maximal prime powers

For a positive integer $x$ let
$$
 W(x)=\sum_{p\le x,\ p\ \mathrm{prime}} p^{\lfloor\log_p x\rfloor-1}.
$$
Thus a prime contributes only its largest power at most $x$, divided by that prime. Take $W(0)=0$. For example $W(8)=4+1+1+1=7$. The use of an inclusive bound at prime powers matters.

## Results

Put $A(n)=W(2^n)/2^n$. Five statements are compared with separate Lean declarations under the namespace `PrimePowerOsc`.

* **dyadic_mean**. For every integer $N\ge0$, $\sum_{0\le n<N} A(n)\le\frac{31}{16} N$.
* **density**. If $N>0$, more than $N/32$ of the first $N$ terms satisfy $A(n)<2$.
* **small**. For every integer $M\ge0$ there exists $M\le n\le 32M$ with $A(n)<2$.
* **plateaux**. For any nonnegative integers $B,r$ there exists an integer $D\ge0$ such that **every** integer interval $[M,M+D]$, $M\ge0$, contains an $n$ with
  $$ W(x)>B x\quad\text{for every integer }2^n\le x\le2^{n+r}.$$
  The same $D$ works for all $M$. Its existence gives no claim of a small or optimal gap.
* **no_escape**. On the natural numbers $W(x)/x$ does not tend to positive infinity. In particular there is no such ordinary limit over the positive reals for the real extension of the same formula.

The real-variable observation in the last sentence follows by restriction. The Lean declaration uses natural inputs and real quotients. The numerical mean and density bounds are explicit. We give no numerical bound on $D$. We make no optimality claim.

## Source and scope

The definition is the restriction of [J.-L. Nicolas, Acta Arithmetica 96 (2000), p. 194, (5.24)](https://www.impan.pl/shop/en/publication/transaction/download/product/82933#page=20) to natural numbers. The last sentence on that page displays an arrow to positive infinity under an additional independence hypothesis. Taken literally as ordinary divergence, that conclusion is excluded by the third and fifth statements. If unboundedness along a sequence was intended, the fourth statement supplies it unconditionally, with long intervals and a bound on the gaps between starting exponents. We do not attribute an intended reading to the author or draw any conclusion about independence of logarithms. This concerns only $W$. The sums $U,V$ in Lemma 10, and the comparison of the two maximal orders in Theorem 2 of that paper, are separate problems.

This question arose from the study of periodic state partitions of finite automata and their prime-power costs. The proof below is arithmetic and uses no theorem about automata.

## Proof of the mean bound

Let $l_p(n)=\lfloor\log_p(2^n)\rfloor$. The contribution $a_p(n)$ to $A(n)$ vanishes when $2^n<p$ and otherwise equals $p^{l_p(n)-1}/2^n\le1/p$. When $l_p$ does not increase, the contribution halves. At a jump the new contribution is at most $1/p$. Thus
$$
2a_p(n+1)\le a_p(n)+\frac2p(l_p(n+1)-l_p(n)).
$$
Induction gives
$$
\sum_{0\le n<N}a_p(n)+2a_p(N)\le\frac{2l_p(N)}p .
$$
For small primes we use a sharper version. Since $p\ge2$, the only possible jump in the exponent is by one. After the first jump, a later jump satisfies $p a_p(n)=2a_p(n+1)$. Its cost $2a_p(n+1)-a_p(n)$ is therefore at most
$c_p=2(p-1)/p^2.$
The first jump costs at most $2/p=c_p+2/p^2$. Once $p\le 2^N$, the terminal term $2a_p(N)>2/p^2$ absorbs this extra cost. If $p>2^N$, all the summands vanish. In either case
$\sum_{0\le n<N} a_p(n)\le c_p l_p(N).$

For $p\le128$ use $t_p=\lfloor\log_2(p^4)\rfloor$. Raising $2^{t_p}\le p^4$ to $l_p(N)$ shows $t_p l_p(N)\le4N$. Round the individual coefficients upwards, in units of $1/10000$. The all-integer identity
$$
\sum_{p\le128}\left(1+\left\lfloor\frac{80000(p-1)}{p^2 t_p}\right\rfloor\right)=13178
$$
is checked by Lean reduction in `Fees.lean`. This gives a cost of at most $13178N/10000$ for these primes.

For $k\ge7$ let $b_k$ count primes in $(2^k,2^{k+1}]$. Their product divides the central binomial coefficient $\binom{2^{k+1}}{2^k}$, bounded by $2^{2^{k+1}}$. Thus $k b_k\le2\cdot2^k$. Since $k l_p(N)\le N$, the first estimate bounds the cost of this block by
$$
\frac{2N b_k}{k2^k}\le\frac{4N}{k^2}
\le 8N\left(\frac1{2k-1}-\frac1{2k+1}\right).
$$
The last terms telescope to at most $8N/13$. Only finitely many blocks contribute. The resulting mean is at most $13178/10000+8/13<31/16$ when $N>0$.

If $a$ terms of this prefix are below two, the sum is at least $2(N-a)$. Hence $a>N/32$. For $M>0$ take $N=32M$. The first $M$ indices cannot contain every term below two. For $M=0$ use $W(1)=0$. This also excludes ordinary divergence.

## Proof of the interval result

Fix $B,r$ and choose $K$ such that
$$
\sum_{p<K}\frac1p>4B2^r
$$
by divergence of the reciprocal prime sum. Color each integer $n\ge0$ with the vector, over primes $p<K$, of integers
$$
b_p(n)=\left\lfloor 2^n/p^{l_p(n)}\right\rfloor\in[1,p-1].
$$
There are only finitely many colors. Choose one representative for each color that occurs, all at indices at most some $S$. For any $M$ the color of $M+S+K$ therefore occurs at some $a\le S$. Set $d=M+S+K-a$.

If $c=b_p(a+d)=b_p(a)$, the two corresponding quotients both belong to $[c,c+1)\subseteq[c,2c)$. Dividing one by the other, for $b=l_p(a+d)-l_p(a)$ we obtain
$$
p^b\le2^{d+1},\qquad 2^d\le2p^b .
$$
Since $p<K\le d$ the contribution at $n=d+1$ is at least $1/(4p)$. This gives $A(n)>B2^r$ with $M\le n\le M+S+K+1$. Monotonicity now gives $W(x)\ge W(2^n)>B2^{n+r}\ge Bx$ throughout the required interval.

## Formal dependencies

The definition uses `Nat.log` and `Nat.primesLE`. The principal number-theoretic inputs are Mathlib's `primorial_add_le`, `Nat.choose_le_two_pow` and `not_summable_one_div_on_primes`. Lean checks the finite integer identity using `decide +kernel` over `Nat.primesLE 128`. No external numerical certificates are assumed. The comparison challenge contains placeholders only for its five goals. No solution imports the challenge.

## Reproduction

Run `bash reproduce.sh` with Git, Bash, elan, Python 3 and GNU coreutils.
The first build fetches the pinned dependencies. The script checks hashes,
builds both sides, replays eight modules, audits the five roots and
checks five altered statements in `Negative.txt`. Only the independent
`OscillationChallenge.lean` uses intentional proof holes. The solution does
not import the challenge. See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

Five rejected changes set the mean bound to zero, force more than N small terms, require every late term to be small, require every gap bound to work or assert ordinary divergence.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
