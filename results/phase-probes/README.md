# All single-suffix phase tests for shifted d-bonacci words

Let $d\ge2$ and $s\ge0$ be integers. On letters $0,\ldots,d-1$ put
$\sigma(a)=0(a+1)$ for $a<d-1$ and $\sigma(d-1)=0$. Write $W$ for the
fixed point starting in 0. Positions start at zero. Write
$U_i=|\sigma^i(0)|$, $c_r=\sum_{i<r}U_i$ and $H=2^{d-2}$.
Read binary strings from most significant digit to least significant
digit with weights $U_i$ numbered from the right. A legal string has no
$d$ consecutive ones. Its phase is its number of trailing ones.

Consider either all legal prefixes (including zero padding and the empty
word) or just legal prefixes starting in 1. A probe is **one fixed suffix**
$w$ such that every allowed prefix $p$ keeps $pw$ legal and the one
response $W[\operatorname{val}(pw)+s]$ determines the phase of $p$.
Equivalently, equal responses imply equal phases for every pair of
prefixes. We allow an empty suffix. Illegal strings are never used to
distinguish phases.

## Classification

For either input convention, the following four theorems hold.

1. A word of length $r$ is a probe exactly when it is legal from every
   phase and its shifted value is either $c_r$ or, if $r\ge d-1$, $c_r+H$.
2. For $s<2H$ there is exactly one probe. At zero shift it is empty.
3. For $s\ge2H$ there are exactly two. Write $u,v$ for the probes
   corresponding to $c_r$ and $c_r+H$, respectively, each at its own
   length. Then $|v|\le |u|\le |v|+1$, with strict inequality precisely
   when $c_{|v|}<s$.
4. There exists a probe of length at most $l$ exactly when $c_l\ge s$
   for $s<2H$, or $c_l\ge s-H$ for $s\ge2H$.

These results concern one common suffix. Allowing several observations is
a separate optimization problem. They do not give an exact count of the
states of every shifted automaton.

## Proof

**Addresses.** The children of a prefix of phase $a$, in digit order,
have phases spelling $\sigma(a)$. Thus legal words of a fixed width
enumerate a substitution block in order. A prefix at position $|z|$
in $W$ has the output at suffix width $r$ and shifted value $j$ given
by the letter at $|\sigma^r(z)|+j$. Every position can be realized by
spelling its index at a sufficiently large width. The address lemmas
give the equality of the initial words $z$ by comparing equal-length
prefixes inside one larger block. For the positive convention, the
earlier positive-access construction gives a prefix beginning in 1
preserving every legal continuation and its shifted output. Its phase
must be zero since it admits $1^{d-1}0$. This transfers every collision
and also shows that common legality requires safety from every phase.

**Conjugacy.** Put $\tau(a)=(a+1)0$ for $a<d-1$ and $\tau(d-1)=0$.
Let $C_r=\sigma^{r-1}(0)\cdots\sigma^0(0)$, with $C_0$ empty. For any
finite word $X$ we have
$$
\sigma^r(X) C_r = C_r \tau^r(X).
$$
Induct on $r$ for one letter, then concatenate. The proof takes place in
a sufficiently long finite prefix of $W$ so adjoining $C_r$ at the end
never affects the tested letter. Every $j<c_r$ reads a fixed letter.
Write $j=c_r+k$ otherwise. The response now reads position $k$ in
the right substitution starting on the phase letter.

**Transport.** Let $\rho(a)=a+1\bmod d$. Every nonzero letter is
followed by zero. The pairs $P_0=01$ and $P_a=a0$ for $a>0$ all occur.
If a position separates all phases at level $r$, then at level $r+1$
adding $U_r$ to its address still separates them. Indeed, after one
left substitution the position just after the initial zero of
$\sigma(a)$ has letter $\rho(a)$, including the reset case.
The offset $k$ is unchanged. Conversely $P_{\rho(a)}$ is a prefix of
$\tau(P_a)$. A collision between two different rows $\tau^r(P_a)$
at $k$ therefore lifts to every larger height. These two facts imply
that separation forces noncollision of those rows at **every** height
where the compared entries exist.

**Exclusion.** Write $t=d-2$ and recursively define $R_0$ empty and
$R_{i+1}=R_i\,i\,R_i$. If $a+i<d$ then
$\tau^i(a)=(a+i)R_i$, of length $2^i$. If $a+i=d$ then
$\tau^i(a)=R_i$. These identities follow immediately by induction.

At height $d$, the first $2H$ letters of the rows for $d-1$ and $d-2$
are respectively
$$
(d-1)R_t\,tR_t,\qquad tR_t(d-1)R_t.
$$
Only $k=0,H$ survive below $2H$. For the remaining positions put
$R=R_{d-1}$. At height $d$ row 0 starts with $R(d-1)R$ and row
$d-1$ starts with $(d-1)RR$. The initial segments $R(d-1)$ and
$(d-1)R$ have equal lengths after applying any $\tau^i$, namely
$Q_i=U_{i+d-1}$. The following identical segment $\tau^i(R)$ has
length $Q_{i+1}-Q_i$. This produces collisions throughout
$[Q_i,Q_{i+1})$, covering $[2H,\infty)$. If $r\le t$, transport
to height $t$ and compare the actual factors 00 and 10. Their first
blocks both have length $H$, hence a collision at $H$.

**Sufficiency.** At offset zero the first letter of $\tau^r(a)$ is
$\rho^r(a)$. At offset $H$ and height $d-1$, the reply on 0 is $t$.
On $1\le a\le t$ the first piece $\tau^t(a+1)$ has length
$H-2^{a-1}$ by the recursion. The next piece $tR_t$ has letter $a-1$
at position $2^{a-1}$. This follows by splitting the ruler word in
halves. Phase $d-1$ reads the first letter of the next block, necessarily
the block of zero, and receives $d-1$. The replies are distinct.
Transport proves sufficiency at all greater heights.

**Counting.** A nonempty safe word begins in zero and its legal tail
of length $r-1$ takes every value in $[0,U_{r-1})$ exactly once, by
the two child intervals. The first solution has length
$\min\{r:c_r\ge s\}$. The second uses the same rule at $s-H$ with
length at least $d-1$. Since $c_{d-2}=H-1$, the second exists exactly
at $s\ge 2H$. The next increment then has size at least $H$.

## Scope and prior work

The proof extends the shift-independent existence result in
[the canonical-input development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/655e9385823f5ac940350f0828510bb4e4028d7c/results/positive-canonical).
He, *Exact minimal automata for shifted Tribonacci words*
[WRS-P006010-v1](https://worldresearchstate.com/research/papers/WRS-P006010/v/1/),
gives a window algorithm in the strict partial convention and separates
unequal phases using legality. The problem here requires one common legal
suffix. The conjugacy rule is classical, see
[Richomme, Lemma 2.2(4)](https://www.numdam.org/item/ITA_2003__37_1_85_0.pdf#page=5).
The nonempty $C_r$ occur in the bispecial classification of
[Emme, Proposition 5.1](https://arxiv.org/pdf/1602.08340#page=16).
The Lean development proves the finite block identities directly.

## Reproduction

Run `bash reproduce.sh` with Git, Bash, elan, Python 3 and GNU coreutils.
The first build fetches the pinned dependencies. The script checks hashes,
builds both sides, replays eighteen modules, audits the four roots and
checks five altered statements in `Negative.txt`. Only the independent
`ProbeChallenge.lean` uses intentional proof holes. The solution does
not import the challenge. See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

Five type errors check changes to the threshold, domain of d, minimum width of the second offset, the power of two and the positive-input formula. These are type checks against the original statements.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
