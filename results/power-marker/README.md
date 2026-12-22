# Quartic state complexity of factor equality for periodic markers

In any integer base k >= 2, mark the multiples of k^s, where s >= 0. The minimal generator has s+1 states. Every partial deterministic factor comparator has at least s(s-1)^2(s-2)/6 states, and a total one exists with 8192(s+1)^4 states. Inputs are synchronous, padded and read most significant digit first. For every purely periodic word a correct partial comparator can be completed on the same states.

## Statements

Each word of digit triples represents two starting positions a, b and a
length n. Acceptance means h(a+i) = h(b+i) for every i < n. The empty
word represents three zeros. All input widths and leading zeros are legal.
A partial machine rejects permanently on a missing transition.

The namespace `FactorBound.PowerTests` contains the first three targets.

* `generator_minimum`. For h(i) = [k^s divides i], count trailing zeros
  up to s, starting at s. This also treats the empty input correctly.
  The words 1 followed by j zeros for 0 <= j <= s reach distinct states,
  distinguished by appending zeros.
* `quartic`. Every partial comparator with r states satisfies
  s(s-1)^2(s-2) <= 6r. Subtraction is on natural numbers. The bound is
  trivial for s below three.
* `upper`. A total deterministic comparator exists with 8192(s+1)^4 states.
* `FactorBound.Live.totalize`. For any output type and any sequence
  periodic from zero with positive period, every correct partial comparator
  extends to a total comparator on the same state set, preserving the start,
  all defined transitions and the output. Every prefix has an accepting
  extension, since a sufficiently wide suffix can align the two starts
  modulo the period.

## Proof outline for the two comparison bounds

Appending digits of width d replaces a,b,n by Qa+x,Qb+y,Qn+z, with
Q = k^d and offsets between 0 and Q-1. For d < s set l=s-d and L=k^l.
Alignment means x=y and congruent starts modulo L. Without alignment
the factors agree exactly when neither contains a marker.

For a lower bound choose 2 <= u < s, 0 <= g < u-1 and u <= A,B < s.
Use a=k^A, n=k^(u-1)+k^g and b=k^B-n. Also take the reversed starts.
At levels 0 <= l < s use z=0. In the stated orientation the test
(x,y)=(1,0) first succeeds at u and (0,1) fails through that level.
This recovers the orientation and u. The test (0,0) succeeds exactly
for l <= g or A < l. The test (1,1) succeeds exactly for l <= g or B < l.
Thus the states reached by all these prefixes are distinct. Counting
g,A,B and the two orientations, then summing over u, gives the claim.

For the upper bound, record whether n=0. This flag suffices for d >= s
because k^s divides Q. At d < s, alignment uses a single last level of
congruence. A second level records the last failure of the joint tests
(a mod L)+n <= L and (b mod L)+n <= L, taking zero if none fail.
These tests become true monotonically. When either fails only alignment
can work.

From the first jointly feasible level onward one needs just three
divisibilities on each track, by L of a, a+n and a+n+1, and similarly
for b. They locate the start and the two possible tight endpoints
of a marker-free interval. The zero-length flag handles the coincident
endpoints. At the first level record all three bits and do the same for
the next level. At that next level, divisible endpoints on one track
must coincide since their span is smaller than its modulus. Consequently
one last level of divisibility per track suffices. This gives at most
2 times (s+1)^2 times (64(s+1))^2 descriptions. Equal descriptions imply
equal answers on every suffix. The realizing machine may choose one
representative per description, since its steps need only preserve the
suffix language.

## Context

[Alexeev, Theorem 1](https://arxiv.org/abs/cs/0309052) gives the generator size as a special
case. [Moradi, Rampersad and Shallit, Section 6](https://arxiv.org/abs/2512.10017v5) motivate
the state complexity question for general automatic sequences.
The [previous lower bounds](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/a1b3b43518e3854410e6395f62e6b143078d0b93/results/factor-lower) supply one unchanged Lean
module, using the model of the [partition bound](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/d2c9dfe7c0ddcf791a863e443396fc201974911c/results/factor-profile).
The compared statements give quartic growth for this particular family. The single-track result is a special case of classical divisibility theory. No claim about an optimal leading coefficient is made here.

## Reproduction

Run `bash reproduce.sh` here with Bash, Git, elan, Python 3 and GNU
coreutils. Initial dependency setup needs network access. The script
checks digests, builds `Quartic`, replays all 15
solution modules with leanchecker and audits the roots.
`MarkerChallenge.lean` imports only Mathlib. Its four placeholders are
isolated from the solution. `Negative.txt` is a separate test input.

Four tests change the generator size, the lower and upper constants and the transition preservation clause. They reject use of the original proofs at altered types, without asserting that every altered conclusion is false.

`VALIDATION.json` lists the local checks. Use `comparator.json` with
the [pinned workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
for independent kernel comparisons.

## Assistance and licensing

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
