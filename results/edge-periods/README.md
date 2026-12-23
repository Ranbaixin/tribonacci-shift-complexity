# A sharp onset bound for exact-length state equivalence

Let a deterministic machine have a finite state set $Q$ of size $m$, an
input alphabet $A$, a total transition $\delta$, and an output map $f$.
Write $x R_n y$ if $f(\delta_w x)=f(\delta_w y)$ for every input word $w$
of length **exactly** $n$, read from left to right. In particular $R_0$
compares the current outputs. We study equality of the entire partitions,
with the states kept labelled.

## Hypotheses

Take a nonempty finite family of edges $e=\{l_e,r_e\}$ connecting the
states. The ends must be distinct. Give each edge a letter $a_e$ and a
successor edge $\tau e$. Reading $a_e$ maps the two ends onto the two ends
of $\tau e$, in either order. Every other letter maps them to one state.
In Lean, `Spans` expresses connectivity by the constancy of every binary
coloring constant on the edges. `Follows` includes the successor condition.
Repeated edges are harmless. The input alphabet and output type need not
be finite.

## Results

The five comparison targets in `ExactWidth` have the following meanings.

* `uniform_shift`. Given any natural $s$, some $p>s$ satisfies
  $R_n=R_{n+p}$ for every $n\ge m-2$ simultaneously for every output
  assignment into the given type.
* `onset_bound`. Every eventual period $d$ of a particular output
  assignment works from $m-2$ onwards.
* `tight`. For every $m=k+3$ there is a reachable minimal binary machine
  with binary outputs, a zero loop at the start, and the required edge
  structure. For **every** positive $d$, $R_n=R_{n+d}$ holds exactly when
  $n\ge k+1$.
* `cyclic_test`. For binary outputs, suppose some positive power of $\tau$
  is the identity. Then $d$ is an eventual period exactly when moving
  every edge forward $d$ times preserves whether its ends have equal
  outputs. This criterion itself uses no finiteness assumption.
* `period_120`. There is a reachable minimal 14-state binary machine
  with a zero loop at the start whose eventual periods are precisely
  the multiples of 120. Minimality means every two states are distinguished
  by some word. The result gives an example and leaves open the least
  machine size for period 120.

The predicate `Period` allows zero. The least **positive** period in the
example is 120.

## Argument

1. Starting from the ends of an edge, at most one length-$n$ word can
   keep the states apart. It reads the labels on the first $n$ steps
   of the edge orbit. Call this the signal. The final pair for that
   word is $\tau^n e$. Every word that is no signal collapses all the
   states by connectivity.
2. For each distinct signal choose one witnessing edge and a final
   binary coloring that separates the resulting pair. Pull the coloring
   back along the signal. This gives tests with a private pair for each
   test, since every other signal merges that pair. Inserting one test at
   a time strictly increases the number of distinct response vectors.
   Hence at most $m-1$ different signals occur at each length. Signal
   partitions refine and their first stationary step persists by deleting
   the first letter. Thus they stabilize by $m-2$.
3. Consider all binary colorings constant on the edges in $\tau^n E$.
   Their sets increase with $n$. Membership at the next step is equivalent
   to membership at this step after pullback by every single letter.
   Equality at one step therefore persists. A strict increase separates
   two previously inseparable vertices, while at least one surviving edge
   keeps two vertices together. These sets also stabilize by $m-2$.
4. For binary outputs, one can realize the pattern of disagreement on
   the $d$th successors by a binary coloring of the original vertices.
   Take exclusive-or over pullbacks by the finitely many selected letters,
   iterating $d$ times. On each edge just one letter matters. Comparing
   this coloring to the original by exclusive-or, step 3 transports
   agreement of the two edge patterns back from the periodic tail.
   Step 2 identifies the same signal classes. For each class, the two
   corresponding binary tests have equal disagreement patterns on all
   edges, so their exclusive-or is constant on the connected graph.
   This recovers equality on all state pairs.
5. A repeated power of the finite successor map yields a common shift,
   as large as desired, for every binary output. Intersect over all binary
   projections of a general output map. Move both lengths by the common
   shift into the given periodic tail, then use the shift in reverse.
   This argument does not require individual projections to preserve
   the least period.
6. For sharpness, use states $0,\ldots,k+2$ with only the last state
   marked. Zero resets to 0. One advances to the right except at the last
   state, which moves back one. Adjacent pairs are the edges. Before
   length $k+1$ some edge is one step from the final edge and changes
   agreement for every positive extension. For the 14-state example,
   `Fourteen.lean` gives the full transition table, access words, separating
   columns and edge cycles of lengths 3, 5 and 8. The kernel checks the
   finite orbit data. The argument for every length uses `cyclic_test`.

## Scope and comparisons

For finite input letters $a_1,\ldots,a_k$ in a fixed order, put
$\varphi(q)=\delta(q,a_1)\cdots\delta(q,a_k)$ and extend $f$ letterwise.
Then $x R_n y$ means that $f(\varphi^n(x))=f(\varphi^n(y))$.
This comparison occurs in [Allouche and Shallit, proof of Lemma 6.9.1](https://doi.org/10.1017/CBO9780511546563.007)
and [Nicolas and Pritykin, Section 4.1, pp. 928–929](https://pritykinlab.github.io/files/2009-ijfcs-morphic.pdf#page=10).
The latter's Lemmas 11 and 12 already give eventual periodicity.
Their Question 13 concerns the total number of different relations.
Our $m-2$ bound concerns the time to enter the periodic part under
the edge hypotheses. It does not bound the number of distinct partitions
by $m-2$ or answer that question in general.

The [classical Moore refinement, Proposition 2.1](https://arxiv.org/pdf/0902.1048#page=3)
uses all lengths up to a cutoff. Its partitions are intersections of our
single-length partitions. The latter can cycle. The result here requires
the specified edge structure and does not bound general factor-comparison
automata.

A useful boundary example has states $0,1,2$, output vector $(0,0,1)$,
and transitions $(0,2,2)$ on zero and $(1,1,0)$ on one. On the edges
$\{0,1\}$ and $\{1,2\}$ exactly one letter keeps each pair apart, but
the first edge under zero gives the missing pair $\{0,2\}$. The first two
partitions merge respectively $0,1$ and $1,2$, and all later partitions
are discrete. This illustrates why successor closure matters.

The binary-output restriction in the cyclic test also has content.
On four vertices numbered modulo four let zero reset to 0 and one advance
one step. Use the four edges joining consecutive vertices, and outputs
$(A,B,A,C)$ where all three letters are different. Every edge has different
outputs at both ends at every iterate. Yet $R_0$ identifies 0 with 2 and
$R_1$ identifies 1 with 3. The two boundary examples in this section
are direct calculations, separate from the five formal statements.

## Reproduction

Run `bash reproduce.sh` with Git, Bash, elan, Python 3 and GNU coreutils.
The first build fetches the pinned dependencies. The script checks hashes,
builds both sides, replays ten modules, audits the five roots and
checks five altered statements in `Negative.txt`. Only the independent
`WidthChallenge.lean` uses intentional proof holes. The solution does
not import the challenge. See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

Five type checks change the shift threshold, the onset hypothesis, the sharp threshold, the edge iterate or the divisor 120. They check statement fidelity. Rejection alone does not refute an altered proposition.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
