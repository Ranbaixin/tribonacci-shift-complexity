# Longest row overlaps and factor equality at prescribed widths

## Finite statements

Let a table of width \(Q>0\) assign a word of length \(Q\) to each of \(m\) labels. The same table is used on both tracks. A record specifies a nonnegative integer \(n\) and lists of labels \(A,B\). Substitute the row words and concatenate on each side. A test chooses \(0\le x,y,z<Q\) and compares the factors of length \(nQ+z\) starting at \(x,y\), respectively. Coordinates start at zero.

**Response theorem.** For any \(R\) tables, possibly of different widths, the number of distinct functions giving all these test results for a record is at most
\[
                6m^{14}+m^{28}(2+4m^2)^R .
\]
There is no uniform bound on the lengths of the records. The Lean statement bounds any finite separated family. An excess number of responses, even if infinite, would have a finite subfamily exceeding the bound. Labels outside \(0,\ldots,n+1\) do not affect the answer and can be extended arbitrarily when the alphabet is nonempty.

**Overlap theorem.** Let \(X\) consist of \(N\ge1\) rows and \(Y\) of \(N+1\) rows, all of common length \(Q\). If \(X\) occurs in \(Y\) at a first or last possible position \(t\), one aligned pair of rows attains its longest suffix-prefix overlap. Specifically, for some \(i<N\), the longest overlap from \(Y_i\) to \(X_i\) has length \(Q-t\), or that from \(X_i\) to \(Y_{i+1}\) has length \(t\). This theorem does not require a fixed table.

**Shift theorem.** For a single table let \(X\) have \(N\ge1\) rows and \(Y\) have \(N+2\) rows. A signed offset \(d\) is isolated if for some such words the only match of \(X\) in \(Y\) at a start in \([1,2Q-1]\) is at \(Q+d\). The words and \(N\) may vary with \(d\). There are at most \(4m^2\) isolated offsets. If the marked positions in a set of single-pulse rows represent every residue modulo \(Q\) by a difference, adjoining a blank row realizes every signed offset \(-Q<d<Q\). For every positive integer \(b\), a binary table with \(2b+1\) labels and \(Q=2b^2+1\) realizes all \(4b^2+1\) such offsets. This proves the quadratic order for isolated offsets, with no assertion of an optimal multiplicative constant.

## Proof

**Extremal occurrence.** Align the two words. For \(t=0,Q\) some whole rows match. Otherwise the consecutive overlap lengths alternate between \(Q-t\) and \(t\). Suppose every overlap has a longer match for the same ordered pair of rows. If an overlap occupies \([a,a+s)\) and its length can be increased by \(p>0\), then the word on \([a-p,a+s+p)\) has period \(p\). Indeed at each \(i\in[a-p,a+s)\) the earlier row supplies the same letter as the later row at \(i+p\). On their original intersection the words are identical.

Two consecutive extended intervals with periods \(p,q\) share at least \(p+q\) letters. Each increment fits inside the other original overlap. If their common endpoint before extension was \(c\), both extended intervals contain \([c-q,c+p)\). Extend both periodic words to the integer line. The first agrees with its own translate by \(q\) for \(p\) consecutive positions, hence everywhere. Agreement with the second on a full period \(q\) now suffices for identity. Iterate along the chain. The common extension matches the full occurrence together with the extra letters on each end. Moving left by the first increment and right by the last increment gives two further occurrences in the allowed interval. This contradicts either extremality assumption.

**Isolated offsets.** For \(d\ge0\) use the last \(N+1\) rows of \(Y\) and the first occurrence there. For \(d<0\) use the first \(N+1\) rows and the last occurrence there. Thus \(d\) is one of \(s,Q-s,s-Q,-s\) for a longest overlap \(s\) of an ordered pair of labels. This gives the bound. For the construction choose marks \(a,b'\) with \(b'-a\equiv d\pmod Q\). Put a pulse at \(a\) in one row of \(X\) and use three rows for \(Y\), with just one pulse at \(Q+d+a\). That index lies in range and has row offset \(b'\). The pulse of \(X\) forces the unique match. For the explicit family choose marks
\[
                 0,1,\ldots,b-1,\qquad b,2b,\ldots,b^2 .
\]
Every positive integer through \(b^2\) is a difference, so their negatives and zero give the required covering.

**Several tables.** Records with \(n<6\) use at most \(6m^{14}\) descriptions. Otherwise save the first seven and last seven relevant labels on each side, ending at index \(n+1\). In one table let \(X\) consist of left rows \(1,\ldots,n-1\), \(Y\) of right rows \(0,\ldots,n\). Every full test covers all of \(X\), at signed offset \(d=y-x\). If no interior offset works, save one flag. If exactly one works, use the two labels and two bits of the shift theorem.

Otherwise save the second flag. In this case the first and last \(4Q\) letters of the interior suffice. Indeed two successful offsets give the interior word a period \(p<2Q\). Extend it periodically. A candidate matching the first \(4Q\) letters agrees with one successful copy on a consecutive segment of at least \(2Q\) letters. Consequently their periodic extensions agree. Any portion outside the known copy has length less than \(2Q\) at each end and has already been checked. For any full test, everything before left position \(5Q\) or at and after \(nQ-4Q\) can be checked from the saved labels. For the tail, translate both positions by \(-(n-5)Q\). The tail conditions then have no dependence on \(n\). This proves the coding bound.

## Lean map and scope

| Root in DiscreteTheory.Rows | Meaning |
|---|---|
| extremal_overlap | An extremal occurrence forces a maximal row overlap |
| isolated_bound | Quadratic upper bound for every finite family of different isolated offsets |
| cyclic_pulses | A modular difference cover gives every offset |
| all_shifts | Explicit two-color construction |
| response_bound | Uniform bound across all specified tables |

The functions representing finite words are read only on the indicated half-open intervals. The integer division in word is applied to nonnegative indices in every test. Widths are positive in the response and overlap theorems. The isolated-offset bound needs no positivity assumption, since the signed interval would otherwise be empty.

For an automatic sequence, one table can be formed from the generator states and the outputs on all suffixes of a fixed length \(r\) in increasing order, with \(Q=k^r\). For prefix values \(a,b,n\), take labels at \(a+i,b+i\). The test describes the corresponding factor comparison. This interpretation motivates the model. The verified results concern arbitrary tables. They do not determine the unrestricted state complexity over all suffix lengths or solve the fixed-base problem of [Moradi, Rampersad and Shallit, Section 6](https://arxiv.org/pdf/2512.10017v5#page=27).

The periodic extension step uses a sufficient length from [Fine and Wilf](https://www.ams.org/proc/1965-016-01/S0002-9939-1965-0174934-9/). It does not seek the optimal length. Modular difference covers are classical, see [Banakh and Gavrylkiv](https://arxiv.org/abs/1702.02631). The proof constructs its own elementary family. The [previous comparison project](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/834818f726cb638a1648ba3bae0c3016ae3e0ad4/results/factor-palette) concerns lower bounds from transversal partitions. Only the pinned build environment is shared. No application-specific code or numerical output is assumed.

## Reproduction

Run `bash reproduce.sh` with Git, Bash, elan, Python 3 and GNU coreutils.
The first build fetches the pinned dependencies. The script checks hashes,
builds both sides, replays twelve modules, audits the five roots and
checks five altered statements in `Negative.txt`. Only the independent
`ProfileChallenge.lean` uses intentional proof holes. The solution does
not import the challenge. See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

The checks alter the extremal offset, the counting constant, the pulse shift, an endpoint and the response bound. They check rejection of altered types and make no claim that every altered statement is false.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
