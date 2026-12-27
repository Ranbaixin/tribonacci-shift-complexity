# Finite checks for two factor-equality problems

These programs reproduce finite experiments from two papers by Xiao Yichen.
The input conventions are different. All files needed to repeat the checks
are in this directory. No sequence data, Lean installation or solver is
required. The generated summaries are not formal proofs of general bounds.

## Reproduce

Use a C++20 compiler with assertions enabled, Python 3.10 or later and LF
line endings. On Linux, from a clean copy of this directory:

```sh
set -eu
sha256sum -c SHA256SUMS
g++ -std=c++20 -O2 -Wall -Wextra -pedantic pair.cpp -o pair
g++ -std=c++20 -O2 -Wall -Wextra -pedantic aligned.cpp -o aligned
./pair > local.csv
./aligned > local.tsv
cmp local.csv pair.csv
cmp local.tsv aligned.tsv
python3 -IB verify.py
python3 -IB controls.py
```

The last two commands check coverage and summary integrity, including
seventeen rejection tests (seven for three tracks, ten for two segments).
Run the compiled programs for the calculations.

## Three tracks

[State complexity of factor equality in automatic sequences](https://aixiv.online/pdf/2612.10209v2),
section 2 and the finite checks.
[Source](https://aixiv.online/src/2612.10209v2) SHA256
`9fa9e429d5bb664ab053e5b3e77347d94f2fbeef5f776ee4bb1d771b22ff5746`.

Each column extends both positions and the length with a digit, most
significant first. We allow leading zeros and the empty word. Length
zero gives equality. `pair.cpp` considers every labelled generator table
with initial state zero fixed by zero in the five cases below. Rows of
`pair.csv` use table numbers starting at zero. For m ≥ 2, digit ik+j−1 from
the right in the base-m table number (numbered from zero) sets transition
(i,j) when ik+j>0.
There is a unique table when m=1. There is no reachability restriction on
these generators. We compare partitions before assigning output colours.

| Digit base k | Generator states m | Tables | Reachable pairs summed over tables |
| --- | --- | --- | --- |
| 2 | 1 | 1 | 3 |
| 2 | 2 | 8 | 1,866 |
| 2 | 3 | 243 | 1,944,549 |
| 3 | 1 | 1 | 3 |
| 3 | 2 | 32 | 20,728 |

For each generator the traversal starts at the empty three-track word.
One update tracks the three partitions and six endpoint labels. A second
update propagates the four exact bipartite edge sets and endpoint labels.
Both use the common transition table. Before inserting a successor we
check all four recovered partitions against the components of the edge
sets and compare the endpoints. A component is encoded by every cross
edge in its complete bipartite closure. Unmentioned vertices are isolated.
Once the checks pass, the two single-carry partitions follow from the
edge sets, so a visited key needs only four edge sets, the interior
partition and six labels. They fit in 4×9+9+6×2 = 57 bits.

There are 1,967,149 reachable pairs of these two representations summed
over the 285 tables, with 16,131,081 outgoing arcs. For the 283 tables
with m ≥ 2 a separate check evaluates the 39,392 two-column cases directly
from the integer addresses, comparing the edge sets, the interior and both
single-carry partitions, and the endpoints. The counts of pairs and arcs
describe this implementation. They are not minimum state counts. The
four recovered partitions alone need not determine the interior partition.
The full traversal retains that partition explicitly. Direct comparison
with its reconstruction from integer addresses is limited to the short
checks above.

## Two segments

[Input order and the state complexity of aligned factor equality](https://aixiv.online/pdf/2612.10244v3),
sections on right languages and finite checks.
[Source](https://aixiv.online/src/2612.10244v3) SHA256
`447e56cc230ccff87631b43cdc6eb76cf6aa7b9f87ec611aa273350c1af66c60`.

The queries now concern two aligned blocks of length k^t. The paired
addresses and the unary level t occur on opposite sides of a separator.
For block indices a and b the starting positions are a k^t and b k^t.
Digits are read most significant first, with leading zeros allowed. Either
segment can be empty. Each level corresponds to a block relation, and
different levels can give the same relation. The bound in the program is
on the number of distinct relations, s+d. Both orders reject malformed encodings. Their complete DFA counts include
the empty right language.

`aligned.cpp` iterates the exact-length equality relation to find its
onset s and period d. The two complete automata use this same orbit.
The code compares their minimized sizes with counts from address and
unary right languages, and checks the associated projection and bounds.
The unary masks are for these fixed tests with s+d ≤ 60. This is one
implementation, not a distribution of the historical programs.

The file `aligned.tsv` contains two tab-separated tables with separate
headers. The first lists ten cases. A means addresses first and B means
level first. C and H count distinct nonempty address languages at level
zero and over all levels respectively. V counts distinct nonempty unary
tails. Each row checks A=1+C+V and B=1+s+d+H.

The second table covers reachable generators with binary digits, binary
outputs and the specified initial state fixed by zero. Each output
labelling counts separately. There are 738 cases with at most three
states, with maxima 14 and 41 taken separately. For four states, 4,896
of the 16,384 transition tables are reachable. Among the resulting
78,336 labelled generators, the maxima 28 and 137 occur together in
48 cases. A dash means the joint count is not reported for that size.

## Credit and scope

Ranbaixin maintains this software. OpenAI Codex wrote and tested the
reimplementations and prepared the documentation. The papers describe
historical AI contributions, including DeepSeek and MiMo in the wider
project. No independent human peer review is claimed. The MIT license
applies to the new software and generated data. The two papers and their
LaTeX sources remain under their own terms. Please cite the papers for
the underlying results.
