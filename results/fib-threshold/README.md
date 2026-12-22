# Linear dimensions of Fibonacci shift counts over commutative semirings

The series takes a legal shift to the minimum state count of its shifted Fibonacci generator. Over a nontrivial commutative semiring distinguishing successive natural numbers the minimum linear dimensions are six for unrestricted illegal shifts and nine for the zero extension. In general the former minimum is one exactly when 3 = 4 in the semiring. When 4 = 5 the zero extension needs exactly two coordinates, and the unrestricted minimum is two if 3 differs from 4.

The state count is taken as a natural number before it is mapped to the
coefficient semiring. Position and shift words have separate roles.
Both allow zero padding and the empty word. Legal words avoid 11.
Position words need only be answered when legal. Illegal shift words
are either left free or assigned zero. Lean stores units first and
the machine reads the most significant digit first.

## Results

All five statements are in `FibShift.Over`.

* `zero_separated` and `legal_separated` assume only that every pair
  of successive numerals is distinct. Their minima are 9 and 6.
* `one_iff` characterizes dimension one on legal words over every
  nontrivial commutative semiring.
* `legal_two` assumes both 4 = 5 and 3 != 4 in the semiring.
* `zero_low` requires only 4 = 5, besides nontriviality.

There is no assertion that these cases exhaust all semirings.
For instance, arithmetic capped at five is outside the two tabulated
ranges. The scalar criterion still applies.

## Method

[The ring version](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/3ecc8af29d8cb07049d3b1058da9cb42ffe9fbab/results/fibonacci-ring) supplies two Hankel blocks and integral
right inverses. It incorporates the [zero extension](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/ede20e6a9c08dd05a027da039ea859802c85f6d4/results/fibonacci-nine) and
[generator minimum](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/39effc94c79cf8218fb2514ee0cf3827a934e4cc/results/fibonacci-msd). A factoring through fewer coordinates
would equate the even and odd sums of products by an involution.
The inverse forces those natural sums to differ by one. This argument
needs no cancellation in the target. See [Akian, Gaubert and Guterman](https://arxiv.org/abs/0812.3496),
Theorem 3.3 and the Binet-Cauchy example. A related permutation argument
appears in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean) in the proof of determinant
multiplicativity. The new argument checks a separate parity identity.

Scalar transitions commute, yet 01 and 10 must score 3 and 4. If these
are equal, a scalar starting at two and doubling on digit one suffices.
When 4 = 5 use initial vector (1,0), updates (x+2y,0) and (0,x), and
output 2x+3y. The surviving coordinate doubles at each occurrence of
10 and any occurrence of 11 annihilates the vector. Permuting 101 to
110 rules out one coordinate for the zero extension in this range.

## Reproduction

Run `bash reproduce.sh` with Lean 4.35.0, Lake, Git and Python 3.
Dependency downloads may require network access. This checks the hashes,
builds the solution and challenge, replays 27 solution modules and
audits the five roots. Only the comparison file `ThresholdChallenge.lean`
has five intentional placeholders. Five changes of type are rejected. These change four minimum dimensions and replace 3 = 4 by 4 = 5 in the scalar criterion.
See `comparator.json` and `VALIDATION.json`. The separate mechanical
workflow runs the independent checkers.

## Credit and license

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
