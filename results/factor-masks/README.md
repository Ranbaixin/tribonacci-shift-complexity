# Sharp position tests for a promised occurrence

Fix integers \(n,D,K\ge0\). A pattern \(X\) has length \(n\). Its host \(Y\) has length \(n+D\). A hit is a start \(0\le f\le D\) such that \(X_i=Y_{f+i}\) for \(0\le i<n\). Assume there are at least \(K\) hits without being told their positions. Only positions in \([0,n)\) count. The mask \(S\) accepts the candidate \(f\) when equality holds at every \(i\in S\cap[0,n)\). Reliability requires that this imply a hit for every allowed pair of words. The alphabet has at least two letters.

## The five conclusions

**Common masks.** Use the same mask at every start. For \(K\ge2\) let \(B=\max(0,D+1-K)\). A mask is reliable if and only if it includes both the first and the last \(B\) positions, intersected with the pattern. When \(K>D+1\) the promise is vacuous. With no hits promised, or with just one promised and \(D\ge1\), all \(n\) positions are necessary and sufficient. When \(K=1,D=0\) any mask works, even on an empty or singleton alphabet.

**A prescribed candidate.** Now the mask may depend on \(f\), fixed in advance. Assume \(2\le K\le D+1\). Put \(k=K-1\), so \(B=D-k\). If \(n\le B\), every position is mandatory. Otherwise write
\[
 E_f=\{0\le i<n : f+i<B\ \text{or}\ f+i\ge n+k\}.
\]
Its prefix and suffix lengths are \((B-f)_+\) and \((f-k)_+\).

* For \(K\ge3\) and \(n>B\), it suffices and is necessary to include \(E_f\), except when \(D=2k,\ f=k\) and \(k\) is odd. In that case \(E_f\) is empty and a mask works exactly when \(S\cap[0,n)\ne\varnothing\). One arbitrary pattern position suffices.
* For \(K=2\) and \(n>B\), include \(E_f\) and perform the following test for each \(0\le d<f<e\le D\). Write \(p=e-d,\ h=f-d\). On the \(p\) residues join \(i\bmod p\) to \((i+h)\bmod p\) for each tested position \(i\). Every residue \(v\) must be connected by an undirected path to \(v+h\bmod p\). The mandatory positions and this connectivity condition together are necessary and sufficient.

For example, at \(D=6,K=4,f=3,n>3\) any single position works. Two alternating words agreeing at the even starts show why the empty mask fails. For \(D=4,K=3,f=2,n>2\) no test is necessary.

## Proof of the common-mask theorem

A subwindow of \(B+2\) consecutive starts containing the candidate contains two hits \(d<e\), since at most \(B\) starts miss. We may assume \(K\le D+1\) and \(n>2B\). These two copies make \(Y[d,e+n)\) periodic with period \(p=e-d\).

Two translates of the same periodic word that agree in \(p-1\) consecutive positions agree everywhere. Translation permutes the residues. Each cycle has all but at most one of its equality edges, so the missing equality follows around the cycle. No minimality of \(p\) is needed.

If \(d\le f\le e\), the tested prefix contains \(p-1\) consecutive comparisons in the union of the two copies. If \(f<d\), the prefix checks the exterior \(d-f\) positions and at least \(p-1\) further ones. The suffix works when \(f>e\). The chosen subwindow ensures each length bound.

For necessity let \(X\) be constant and change one letter of the constant host at \(t<B\) inside candidate zero. Starts \(t+1,\ldots,t+K\) still fit and match. Reflection gives the opposite end. With one promised hit and \(D\ge1\), take \(X_i=x\) for \(i<t\) and \(X_i=y\) otherwise, with \(x\ne y\) and \(t\) the omitted position. Prepend \(x\) to \(X\) in the host and pad to length \(n+D\). There is a hit at 1 and exactly one difference at start zero, even when \(t=0\). With no hits promised a single defect anywhere works.

## Proof for a prescribed candidate

One different host letter at \(f+i\) can affect at most \(\min(n,D+1,f+i+1,D+n-f-i)\) starts. When this is at most \(B\), the defect forces the test at \(i\). This proves all mandatory tests. Suppose henceforth \(n>B\).

For two hits let their starts be \(d<e\). When \(f<d\) the mandatory prefix covers the exterior \(d-f\) positions and \(e-d-1\) more. Use the suffix on the other side. A candidate strictly between the hits compares two translates of a word periodic modulo \(p=e-d\). The graph test forces all equalities. Conversely, if \(v\) and \((v+h)\bmod p\) are in different components for some residue \(v\), color one component red and all others blue. Repeat these colors with period \(p\) in the pattern and in the host with its origin at \(d\). This gives two hits at \(d,e\) and passes all tests at \(f\). The mismatch at position \(v\) occurs in the pattern since \(n\ge D\ge p\).

For \(K=k+1\ge3\) choose \(k+1\) hits in order. Let \(a,b\) be the first and last, and \(p\) their smallest consecutive gap. For each gap \(q\), use a neighboring gap and the \(k-2\) remaining gaps to obtain \(p+q\le D-k+2\le n+1\). The copies at gap \(p\) supply a periodic extension of \(X\). Every gap \(q\) shifts that extension onto itself since \(n-q\ge p-1\) consecutive positions agree. Thus \(Y[a,b+n)\) is a single periodic segment.

When \(f<a\), the mandatory prefix covers \(a-f\) exterior positions and at least \(p-1\) further ones, since \(D-a\ge p+k-1\). The case \(f>b\) follows at the other end. For \(a\le f\le b\), either tested end of length at least \(p-1\) suffices. If both fall short then \(p\ge2\) and
\[
  2p+2(k-2)\le b-a\le D\le2k+2p-4.
\]
All inequalities are equalities. The left side uses the first two gaps and the lower bound 2 on all remaining gaps. If \(k=2\), the three hits must be \(0,p,2p\) with \(f=p\). Otherwise \(p=2\) and the hits are \(0,2,\ldots,2k\), with \(f=k\). Even \(k\) gives a known hit. For odd \(k\), one comparison suffices by periodicity, and alternation proves necessity.

## Scope and sources

All intervals are half open except where explicitly inclusive. The Lean functions are total on integer indices, but all tests read only the stated words. Reads outside the pattern are ignored. The formal roots use the lower bound on the number of hits, not an exact-count oracle. There is no preprocessing of the actual letters into a pattern-specific mask.

[Earlier row results](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/eb3285167bb381c688bb5c4668bd05e07d26c441/results/factor-tables) treat fixed substitution tables and give a sufficient end test. Their signed interval becomes \(D=2Q-2\) after changing the origin. The present common-mask theorem gives exactly \(2Q-3\) positions at each end when \(Q\ge2\) and two hits are promised, with overlaps counted once. Only RepeatBlock.lean is reused. [Fine and Wilf](https://www.ams.org/proc/1965-016-01/S0002-9939-1965-0174934-9/) discuss periodic agreement. [Kociumaka, Radoszewski, Rytter and Waleń, Fact 1.1](https://arxiv.org/pdf/1311.6235#page=2) give a progression property for short hosts. [Vishkin](https://epubs.siam.org/doi/10.1137/0220002) uses samples of a given pattern to exclude competing matches. These are related questions. No claim of historical priority is made.

## Reproduction

Run `bash reproduce.sh` with Git, Bash, elan, Python 3 and GNU coreutils.
The first build fetches the pinned dependencies. The script checks hashes,
builds both sides, replays thirteen modules, audits the five roots and
checks five altered statements in `Negative.txt`. Only the independent
`SharpChallenge.lean` uses intentional proof holes. The solution does
not import the challenge. See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

Five type checks change an endpoint count, the required length, the one-start case, the number of promised hits and the candidate index. These checks detect changed statements. They do not assert that no proof of any other statement exists.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
