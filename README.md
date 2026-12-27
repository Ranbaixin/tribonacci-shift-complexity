# Two finite checks for Fibonacci shifts

This is a reimplementation of two experiments described by Xiao Yichen in
[State complexity of Fibonacci shifts and minimal linear representations](https://aixiv.online/pdf/2612.10195v2),
sections 9 and 10. The [v2 source](https://aixiv.online/src/2612.10195v2) has SHA256
`42b46beee91f6c684bf6761d096842a7f97cc52c0c3054e8c6545c21c601f100`. The repository contains a fresh set of
witnesses. It does not purport to reproduce the exact choice of witnesses
or files in the article. The full paper is not distributed here.

Run the following locally from this directory, using Python 3.10 or later,
standard library only, on a system with LF line endings. No network,
external solver or Lean installation is required.

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py < certificate.ndjson
python3 -IB generate.py | cmp - certificate.ndjson
python3 -IB cap5.py
python3 -IB controls.py
```

The two JSON output lines from the verifier and the cap test should agree
with `result.json` and `cap.json`, respectively. The controls check that
thirteen deliberately incorrect inputs or witnesses are rejected.

## Common legal suffixes

Let F(0)=0, F(1)=1 and use Fibonacci weights starting with F(2) at the right.
Read binary digits most significant first. Initial zeros are allowed.
Consider deterministic automata with output that return letter i+s of
the infinite fixed point of
0 → 01, 1 → 0 at every input of value i without adjacent ones, indexed from
zero. Runs on these inputs must be defined. Illegal inputs are irrelevant.

Each of the 513 lines has three entries, a shift s from 0 through 512, a
list of distinct 14-bit prefixes and a list of suffixes. Suffixes follow
the order of pairs of prefix indices (i,j) with i<j, ordered by i and then
j. The empty string is valid. Both concatenations must be legal, and their
outputs must differ. Consequently each such pair reaches distinct states.
There are 53,372 pairs. The longest witness in this file has length 12.

The generator uses substitution and groups prefixes by exact strings of
outputs on all suffixes through length 14 legal after both possible final
bits (the empty suffix and the legal suffixes beginning with zero).
When a group contains prefixes ending in zero, it retains one prefix per
distinct signature on the remaining suffixes among those prefixes.
Otherwise one prefix suffices. At each fixed suffix length, the legal
suffixes in lexicographic order give consecutive offsets starting at zero.
Those beginning with zero form an initial segment for positive length.

The verifier does not need this selection procedure. It evaluates
concatenations by a recurrence on Fibonacci weights. At index n it
uses the difference of floors at (n+2)α and (n+1)α for α=(3−√5)/2,
with integer square roots. It checks the number of distinct prefixes
against the digit formula in section 1. This supplies finite lower
bounds only. For the general result see the [separate formal proof](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/39effc94c79cf8218fb2514ee0cf3827a934e4cc/results/fibonacci-msd).

## The cap-five block

Here words encode shifts, not positions. The program checks the two
representations by reachability in a finite product. It compares them
to the target 2, 3, 4, 5 for shifts 0, 1, 2, ≥3 respectively. On illegal
words only the three-coordinate representation must be zero. Arithmetic
in the examples is capped at five. The product has 16 reachable tuples.

For the 3 by 3 Hankel block with row labels empty, 1, 10 and column
labels empty, 1, 0, bit 3i+j specifies a required entry (indices start at
zero). For each of the 46,656 possible two-column left factors, the three
right columns can be chosen independently. We enumerate their combined
match masks and close downwards under deletion. Exactly 510 masks occur.
The two exceptions are 383 (all cells except the bottom middle) and 511
(all cells). We also verify the eight one-cell deletion witnesses from
section 9. The conversion between representations and these matrices is
a mathematical argument in the paper. This program is neither the local
Lean file mentioned there nor an additional formal comparison target.

## Attribution

Ranbaixin maintains this software. OpenAI Codex wrote the reimplementation,
tested it and prepared these notes. The paper describes separate historical
AI assistance, including earlier exploration in the wider project with
DeepSeek and MiMo. No human peer review is claimed. The MIT license covers
the new software and generated examples in this tree. The eight deletion
witnesses in `cap5.py` were transcribed from section 9 of the article
cited above, with one-based labels and pairs written as digit strings.
The article and its LaTeX source are licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Their contents
are not relicensed here. Cite the article for the underlying results.
