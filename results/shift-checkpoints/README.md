# Two exact shifts and a place-value bound for d-bonacci words

## What is counted

Fix an integer $d\ge 2$. On $\{0,\ldots,d-1\}$ the substitution
$\sigma$ sends $a$ to the word of two letters $0,(a+1)$ if $a+1<d$
and sends $d-1$ to the single letter $0$. Its iterates on $0$ form
increasing prefixes of the fixed point $r$, indexed from zero.
Put $U_i=|\sigma^i(0)|$ and $C(k)=\sum_{i<k}U_i$.

A deterministic partial output machine reads binary words, most
significant digit first. The rightmost digit has weight $U_0$. Moving
left gives $U_1,U_2,\ldots$. A legal word contains no run of $d$ ones.
At a nonnegative shift $s$ the output on a legal word of value $j$ is
$r_{j+s}$. Count all states including the start state. A transition
may be undefined. A failed run has no output and adds no extra state.

* In the full problem all legal words, including the empty word and
  arbitrarily padded words, must give the right answer. Every illegal
  word must have a failed run.
* In the positive problem the only constraints are on legal words
  starting in 1. There is no condition on any other word.

[BoundsChallenge.lean](BoundsChallenge.lean) is a separate specification.
In the namespace `Multinacci`, `Dyadic.exact_one` and `Dyadic.exact_two`
both prove attainment and minimality for **each** convention.

| Shift | Minimum | $d=2$ | $d=3$ |
| --- | --- | --- | --- |
| $1$ | $2d-1$ | 3 | 5 |
| $2$ | $3d-2$ | 4 | 7 |

For every integer $m\ge 1$, `CanonicalPoint.weight_bound` gives the
lower bound $d+(d-1)m$ at shift $U_m-1$ on the positive domain.
`CanonicalPoint.tribonacci_weight_bound` specializes it to $2m+3$.
Neither claims equality for every $m$. The identifier `Dyadic` does
not imply that this development settles every power-of-two shift.

## How the machines work

After a legal prefix of value $j$, write $(a,b,c)=(r_j,r_{j+1},r_{j+2})$.
The phase $a$ is the length of the final run of ones in that prefix.
Put $\rho(x)=(x+1)\bmod d$.
The empty prefix gives $(0,1,0)$. Appending 0 expands the three-letter
window under the substitution and starts at the first new letter.
Appending 1 skips the first zero in the expansion and is legal only
when $a+1<d$. The updated triples are

* $(0,\rho(a),[\,\rho(a)=0\,])$ for 0, where brackets denote an indicator,
* $(a+1,0,\rho(b))$ for a legal 1.

[Frame](Frame.lean) tracks the address after any additional suffix width,
so expanding the current window counts positions with their new weights.
[Triple](Triple.lean) proves the two updates and preserves three restrictions.
If $a\ne 0$, then $b=0$. If $a=0$, then $c=[b=0]$. If $a\ge2$, then $c=1$.

At shift 1 it suffices to retain $b$ at phase zero and just $a$ elsewhere.
This uses $d+(d-1)$ states. At shift 2 we retain $b$ at phase zero,
$c$ at phase one and just $a$ elsewhere. This uses $d+d+(d-2)$ states.
These descriptions determine the output and the data needed for each
transition. [Coding](Coding.lean) proves that the indices fit and decodes
them. [SmallShift](SmallShift.lean) proves the run invariant by appending
one bit at a time, including persistence of an undefined run.
[SmallExact](SmallExact.lean) pairs the witnesses with the lower bounds.

## Why fewer states cannot suffice

The [strict cut theorem](MultiGrowth.lean) gives at least
$d+(d-1)(k+1)$ states if $s>C(k)$. For the two shifts use $k=0,1$
respectively, since $C(0)=0$ and $C(1)=1$.

Here is the counting argument behind the cut theorem. Choose $j\ge k$
with $C(j)<s\le C(j+1)$. Since $0\le C(j+1)-s<U_j$, this
difference has a legal spelling $u$ of length $j$, padding on the left
if necessary. Appending $u$ distinguishes all $d$ prefixes $1^i0$
with $0\le i<d$.
All longer continuations give the same reply across those prefixes,
as proved in [MultiCut](MultiCut.lean). At each threshold for suffix
length, count distinct responses to all suffixes of at least that
length, including the everywhere undefined response. Raising the
threshold from $j$ to $j+1$ merges at least $d$ such responses into
one. Consuming successive bits of the distinguishing word gives
at least $d-1$ lost responses at each lower threshold. More precisely,
after reading the first $i$ digits of $u$ from each of those prefixes,
the remaining $j-i$ digits still distinguish all $d$ replies. Every
longer suffix then gives the same reply across those extensions.
The $d$ phases and the implicit failure response remain distinct at
threshold $j+1$. A run of ones can separate two phases by legality.
Zeros extend the distinguishing suffix to any larger length. From
each phase arbitrarily long strings of zeros give a defined output.
The extra response represents a failed run and costs no live state.
Thus at threshold zero there are at least $d+1+(d-1)(j+1)$ responses
and at most $n+1$ for a machine with $n$ states.

On positive inputs alone, an illegal suffix cannot certify separation.
For $s>0$ first read $10$ followed by $j+1$ zeros. From the resulting
state every legal word, even the empty word, gives its required output.
Indeed, the $j+1$ zeros with that word form a continuation longer than
$j$. The prefixes $10$ and $0$ therefore give the same reply, and
padding by zeros does not change the value. This is the reset in
[CanonicalPoint](CanonicalPoint.lean).

From this new start, [Phase](Phase.lean) detects the phase of every
legal prefix by reading $0u$, legal from every phase. Its value plus $s$
is $C(j+1)$. The letter seen after $0u$ is the terminal run length of
the prefix rotated by $j+1$ modulo $d$. Thus no two phases can reach
the same state. Delete the transition on 1 at every state where the
original probe gives $\rho^{j+1}(d-1)$. This removes exactly the illegal
next steps from legal prefixes, without changing the state budget.
Hence the strict bound also holds on the positive domain.

Finally, [Weight](Weight.lean) proves $C(k)+2\le U_{k+1}$.
For $k=0$ both sides are 2. At the next step, $C(k+1)-C(k)=U_k$,
whereas $U_{k+2}-U_{k+1}=|\sigma^{k+1}(1)|\ge U_k$
since the image of 1 starts with 0. Apply the strict bound with
$k=m-1$ to $s=U_m-1$. For $m=1$ this recovers the exact shift-1 value.

## Relationship to earlier work

The two numerical formulas follow also by combining existing results.
He gives a full-domain machine with one state per length-$(s+1)$
factor before minimization. Section 3 extends the construction to each
fixed order. The ordinary factor count of the same d-bonacci word is
$(d-1)\ell+1$ at length $\ell$ by Definition 2 and Example 3 of
Medková, Pelantová and Vandomme. This yields exactly the two upper
bounds above. The registered [cut theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000066&version=1)
and [input conversion](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000045&version=1)
supply the matching lower bounds. The contribution here is the explicit
indexed implementation and its proof for both input conventions,
together with the place-value corollaries. The Lean proofs do not
assume an external complexity formula.

The Fibonacci references overlap both small shifts. A state budget
that works with exact rejection also works if illegal inputs are
unconstrained, and hence for positive inputs. The conversion in the
opposite direction shows equality of these sets of budgets. For
$d=2$, $U_m=F_{m+2}$ with $F_0=0$ and $F_1=1$. The endpoint counts
in Xiao Yichen's Fibonacci preprint, Theorem 1, are $3$ at $m=1$ and
$2m$ for $m\ge2$. With the input conversion these give at least
$m+2$ states, with equality in this bound only for $m=1,2$.

The Tribonacci preprint on shifts one below a place value uses
exact rejection. Its asymptotic estimate alone does not certify a
lower bound at every index on the positive domain. The separate
[same-phase theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000206&version=1)
gives a sharp suffix cutoff over all legal prefixes of equal phase.
Here a selected family of prefixes yields a bound on states.

## References

* Zixuan He. [Exact minimal automata for shifted Tribonacci words](https://worldresearchstate.com/research/papers/WRS-P006010/v/1/paper.pdf). Sections 1 and 3. The full-domain factor windows give upper bounds. Here we implement indexed machines for the first two positive shifts and transfer the bounds to another input convention.
* Kateřina Medková, Edita Pelantová, Élise Vandomme. [On non-repetitive complexity of Arnoux–Rauzy words](https://arxiv.org/abs/2002.12593). Definition 2 and Example 3 give ordinary factor counts for the same word. Used to compare the mathematical results, not as a Lean assumption.
* Korea Superintelligence Labs. [Exact MSD-First State Complexity of Shifts of the Fibonacci Word](https://lean.up.railway.app/papers/fib-shift-msd-v1.pdf). See Definition 2.1 on valid padded inputs and Theorem 5.1 for the two Fibonacci values.
* Xiao Yichen. [State complexity of Fibonacci shifts and minimal linear representations](https://aixiv.online/pdf/2612.10195v2). Theorem 1 covers the Fibonacci endpoint counts. The registered conversion is needed to transfer the lower bound to positive inputs.
* Xiao Yichen. [State counts near Tribonacci place values – Minimal automata, common recurrences and Hankel determinants](https://aixiv.online/pdf/2612.10257v2). The strict-domain sequence at offsets one below a place value includes the order-three family. Its asymptotic estimates are not imported here.

## Related formalizations

* [tribonacci-shift-complexity / phase-probes at 9ea6455fc1](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/9ea6455fc12758402cbd674c97f15051b246ad48/results/phase-probes). Eight unchanged modules including Frame and Triple. The earlier phase probes are different from the two shift minima.
* [tribonacci-shift-complexity / late at a2ecd828ce](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/a2ecd828cee1056b0a303c5a78b7cdd9d0d0f26b/results/late). Shares MultiCut.lean. The earlier result gives sharp suffix thresholds for equal phases. Selected prefixes here give state bounds.
* [tribonacci-shift-complexity / positive-canonical at 655e938582](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/655e9385823f5ac940350f0828510bb4e4028d7c/results/positive-canonical). Same-budget conversion and strict cut bound on positive inputs.
* [tribonacci-shift-complexity / multinacci at 1d1e342657](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/1d1e342657ac8c63e853f5c5dca45243c05b5412/results/multinacci). Partial machines, d-bonacci numerals and all-input cut lower bound.
* [tribonacci-shift-complexity at 799bb94c8b](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/799bb94c8b328742e587af421b0512d4c7c12bcc). Earlier strict-domain development. The reused files come from the MIT versions above.
* [tribonacci-shift-complexity at 3cdcf46ef8](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/3cdcf46ef85936dbde2d4cf5631a86abb9e47bef). Earlier Tribonacci-only bound in growth-comparator.json. We use the general d-bonacci implementation.
* [tribonacci-shift-complexity / canonical at 135682b6be](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/135682b6be15213a688de9c9942d98e2bc820b4e/results/canonical). A different Tribonacci input convention also constrains the empty input.
* [tribonacci-shift-complexity at 5bd53a7a02](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/5bd53a7a0236dd1152188a89e456fd9d1bf91b8f). Exact strict-domain minima for Tribonacci shifts zero through 32.
* [tribonacci-shift-complexity / six-shifts at 5282d57149](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/5282d57149639e2db2e5039d5873de0f95c7e12f/results/six-shifts). Additional exact Tribonacci shifts, including 43 and 80.
* [tribonacci-shift-complexity / fibonacci-msd at 39effc94c7](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/39effc94c79cf8218fb2514ee0cf3827a934e4cc/results/fibonacci-msd). Fibonacci special case with all legal inputs and separate domain results.
* [tribonacci-shift-complexity / fib-distribution at 4519c5a357](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/4519c5a357499249b727accfb11424924063e07b/results/fib-distribution). Fibonacci endpoint formulas. No inter-library identification is assumed.

## Reproduction

Use a separate checkout for this Lake project. Files with the same module name in earlier projects can have different contents. From this directory run `bash reproduce.sh` with Git, Bash, elan, Python 3.10 or later and GNU coreutils. The initial dependency fetch requires network access. Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned.

The script checks SHA256, builds `BoundsSolution`, replays all 13 solution modules with leanchecker, elaborates the independent challenge, checks the transitive axioms for 4 roots and verifies the seven wrong-signature diagnostics. Only `BoundsChallenge.lean` contains intentional statement placeholders. The solution does not import it.

The seven controls change the two minima, the second shift, two lower bounds and the lower thresholds for d and m. A rejection concerns that particular application, not the truth of the alternative statement.

Comparator checks the [listed targets](comparator.json) separately. The summary in [VALIDATION.json](VALIDATION.json) records the local comparison using the Lean kernel, con-ron in verified mode and NanoDa. The [pinned workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) is for a mechanical check. A successful check alone confers no registry entry.

## Credits and license

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the mathematics and Lean proofs, check the sources and prepare the software. Separate Codex sessions reviewed the proofs and statements. DeepSeek Flash assisted earlier analysis of the input conventions and the canonical-input argument. MiMo helped check statements. No model output is a proof premise. The software carries the MIT license. Dependencies and cited works retain their respective rights. No claim of priority or journal peer review is made.
