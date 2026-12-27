# Finite checks for state counts near Tribonacci place values

This software recomputes selected finite calculations in Xiao Yichen,
[State counts near Tribonacci place values — Minimal automata, common
recurrences and Hankel determinants](https://aixiv.online/pdf/2612.10257v3),
aiXiv 2612.10257v3. It rebuilds the graphs, compares two implementations
of the middle rows, and checks the arithmetic with integers and rationals.
The results are computational evidence for this version of the paper.

## Run offline

Use Python 3.10 or later with its standard library. Obtain the
[exact v3 TeX source](https://aixiv.online/src/2612.10257v3) separately.
Supply its path as the only argument to each program. The example assumes
the file is one directory above the software.

```sh
python3 -IB verify.py ../2612.10257v3.src
python3 -IB controls.py ../2612.10257v3.src
```

Both programs check the byte count and SHA-256 before decoding the input.
They read the file as text and never execute TeX, follow links in the
article, download data, or run Lean. Preserve the original line endings.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `2612.10257v3.src` | 62059 | `d328facd597b54b810f1355b72fbb33d85945ed67f55eef54c03c73677e13f8e` |
| `summary.json` | 9061 | `aafda38a1b009c49f9f0f4325904c39c1de64695aebf60109c78af7ecf616feb` |

`verify.py` computes every result afresh, checks the output digest and
writes the matching JSON to standard output. `controls.py` reports rejected
mutations and checks a smaller graph. Either program exits nonzero if a
required check fails. The main run stores the factors and graph states
in memory. Allow several hundred MiB. On systems with `sha256sum` and
`cmp`, the following optional checks also compare the supplied files.

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py ../2612.10257v3.src | cmp - summary.json
```

## What is counted

The fixed point starts in 0 under `0 → 01`, `1 → 02` and `2 → 0`.
The weight `W_j` is the length of the j-fold image of 0. Read digits
most significant first. Leading zeros and the empty word are legal.
A word containing `111` must have undefined output. For a legal word of
value v and shift h, return the letter at zero-based position v + h.
The size `s(h)` includes the start state and excludes the implicit
rejecting sink. We use `a_j(t) = s(W_j + t)`.

Zixuan He, [Exact minimal automata for shifted Tribonacci words](https://worldresearchstate.com/research/papers/WRS-P006010/v/1/),
WRS-P006010-v1, 10 December 2026, Theorem 1, already gives the exact
quotient for every nonnegative shift in this model. The paper also cites
Ranbaixin's [earlier study of shifts 0 through 32](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000104&version=1).
This replay makes no priority claim for the quotient, the counts or the
results in the article.

## What the replay checks

- **Factors.** `factors.py` starts from the fixed-point prefix of length
  h + 1, independently of Appendix A. It stores reachable factors literally,
  then compares He's endpoint signatures at the sufficient cutoff with
  refinement by output and labelled successors until stable. This direct
  enumeration is intended for the listed shifts. It checks h = 0 through
  160 and six larger examples. For the first 161 shifts it also propagates
  sets of states by common digits. At h = 44 the comparison cutoff is 7
  and the shortest sufficient input history is 8. They answer different
  questions. The leaf counts at h = 43, 44, 45 use all legal eight-bit words.
- **Neighbouring columns.** `presentation.py` reads the 30 rows of
  Appendix A and checks 60 prefix inclusions, 180 seed equations, the
  legal fibres and 236 type-tagged pair cases. `graphs.py` takes the union
  of successors emitting the same label. Different labels retain separate
  edges even if their target agrees. The nine graphs for t = −1, 0, 1
  give the terminal maxima, their first depths and the whole-column
  identity at exponent 40. The sampled sums run from j = 6 through 96.
  At j = 6 there are 105 raw paths for each offset and 55, 44, 55 distinct
  profiles, respectively.
- **Endpoint pairing.** `endpoints.py` enumerates paths with literal
  image slices. Sixteen small cases overlap with the factor counts.
  For (j, b, t) = (13, 6, 0) and (15, 7, 2), keeping the endpoints
  paired gives 339 and 549. Mixing the two ends gives 342 and 555.
  Keeping only the lexicographically first low word gives 305 and 434.
- **Middle graphs.** Both implementations use the same public table.
  `graphs.py` compresses row symbols using literal depth-six slices,
  builds endpoint maps, and evaluates signed rows by Horner's rule.
  `direct_rows.py` parses the rows separately, pairs child labels,
  searches on the original alphabet, and adds the ordinary nonnegative
  powers with the signed coefficients from Appendix A. Both refine
  only the parent machines and retain all designated starts. The second
  route relabels after the arithmetic. The verifier compares all labelled
  adjacency lists and every nonzero coordinate and sign at step 53
  before hashing them.
- **Arithmetic.** The 19-letter extension computes the grid for offsets
  0 through 16 and j = 80 through 96. `arithmetic.py` compares fraction-free
  and rational elimination, including the two basis determinants, three
  neighbouring Hankel determinants, adjugate checks and the leading
  minors at 21. It checks the finite sign and envelope tests, the axis
  vectors at 21 and 22, the Smith factors at 21, the finite-field gcd
  degrees, six rational disc bounds, the power-72 congruence, the five
  valuation indices and the delay example.

### Why the left and central searches have three different sizes

Section 3 names a class by its first row (v3 source line 287).
At each depth 0 through 6, for each offset and type, the joint search
assigns the **smallest original index among all 30 rows** of the class
before restricting to the legal fibre. It then shares identical subsets
across the six starts. This reproduces the reported **1302** subsets
from the public description. We did not inspect or run the original
Lean code in this replay.

| Search | Subsets | Counting classes | Edges with multiplicity |
| --- | ---: | ---: | ---: |
| Shared, first original row | 1302 | 301 | 421 |
| Shared, dense consecutive ranks | 1383 | 301 | 421 |
| Six separate searches, disjoint union | 1474 | 301 | 421 |

Changing class names changes which arrays from different starts compare
equal. Both joint searches recover each separate graph's ordered target
lists and every terminal count. Refinement uses terminal counts and
multisets of successor classes. **The representation sizes alone
establish no lower bound on live states.** Live-state counts refer to
distinct residuals of a shift machine.

The six middle graphs in Section 4 are a separate calculation. Their
998 designated starts give 153869 vertices and 204166 labelled edges
in total. For each start e, both routes test the row
`sum_i p_i e M^(r-i)`. At r = 53, 93 rows have 372 nonzero entries,
all of magnitude one. At r = 54 every row vanishes. Omitting the degree-17
term spoils the identity at every start. A nonzero row at 53 may vanish
on a particular terminal column. The article's sufficient onset
`j ≥ 2b + 54` does not identify the earliest valid index for each offset.

## Reading the summary

For each middle graph, label the depth-six slices densely in order of
first occurrence among the legal rows of the final type, in increasing
row order. List the designated starts in the discovery order of the
stable graph for that type, before minimizing the parent machine.
Breadth-first searches visit outgoing labels in increasing order.
These local labels serve the middle calculation only. The joint search
above needs the original row convention to reproduce 1302.

All indices are zero-based. Internal SHA-256 values hash ASCII JSON arrays
in the orders below, with comma and colon separators, no spaces and no
final newline. The complete output uses two-space indentation, sorted
object keys and one final LF.

| Field | Order and interpretation |
| --- | --- |
| `presentation.pair_cases_by_type` | Types 0, 1, 2. Each row gives prefix pairs followed by the three tests in Section 4, in order. |
| `neighbours.offsets` | Each type gives vertices, maximum terminal count, first depth. Residuals are pairs of ending index j and signed value. The forward index for Q is j − 17. |
| `neighbours.left_centre_refinement` | For each search above, subsets, counting classes and edges with multiplicity. |
| `neighbours.j6_to_96_sha256` | Three arrays ordered by t = −1, 0, 1, each indexed by increasing j. |
| `factors.rows_sha256` | Increasing h. Each row gives shift, comparison cutoff, factors, live states, then history depth when h ≤ 160 and the two leaf counts when 43 ≤ h ≤ 45. `examples_43_to_45` lists output leaves, live states, residual leaves. |
| `paths` | Overlaps give j, t, raw paths, distinct profiles. Examples give j, b, t, raw paths, paired, mixed, first only. |
| `middle.by_type` | Each `counts` array gives starts, parent classes, vertices, labelled edges, nonzero rows at 53, nonzero entries at 53. |
| `graph_sha256` and `step_53_sha256` | Graph rows in breadth-first order contain label and target pairs in label order. Sparse failures give the start and its sorted coordinate and value pairs. |
| `extended` | Closure counts give unrestricted size, legal union, fibre sizes, pair intersections and triple intersection. Hashes cover rows of offset, stable depth and three sizes, and the grid with offsets as rows. |

## Scope, credits and licence

The paper describes unpublished Lean work including `R09.exact_paths`
for j ≥ 4 and arrays named `basisMap`, `extractBasis` and `liftBasis`.
Those sources and the original verification programs were unavailable
for this replay. The finite tests do not establish the quantified
path theorem, the individual or common least orders, the asymptotic
statements, the zero bounds or the limit laws. Their proofs require
the mathematical arguments in the paper.

In the article's AI disclosure, Xiao Yichen selected the problem,
directed the research, maintained the project and managed verification
and dissemination. Xiao Yichen personally checked only parts of the work.
OpenAI Codex developed the mathematics and manuscript and handled the
Lean work, computational checks, literature review and typesetting.
OpenAI Codex also wrote and tested this separate implementation for
Ranbaixin using the public article. The two computational routes share
a source and do not constitute independent peer review.

[MIT](LICENSE) covers the new software and its documentation,
© 2026 Ranbaixin. Xiao Yichen's article and matching TeX source retain
their [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) licence
and are excluded from this software distribution.
