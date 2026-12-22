# Canonical inputs suffice for a family of Tribonacci lower bounds

Let \(w\) be the fixed point beginning with 0 of \(0\mapsto01,1\mapsto02,2\mapsto0\), indexed from zero. Write \(T_0=1,T_1=2,T_2=4\), and \(T_{j+3}=T_{j+2}+T_{j+1}+T_j\). A positive canonical numeral starts with 1 and **the entire string** avoids 111. Its value uses positional weights \(T_j\) from the right. Zero is the empty word.

**Claim.** For \(m\ge3\), any deterministic output machine giving \(w_{n+T_m-1}\) on every canonical representation of \(n\), most significant digit first, needs at least \(2m\) reachable states. Its behavior elsewhere is unrestricted. Even a partial machine must have the required outputs on the indicated words.

**Numeration.** Padded valid strings of length \(r\) represent exactly \([0,T_r)\) in lexicographic order. Check \(r=0,1,2\) directly. For \(r\ge3\) split into the prefix blocks 0, 10, 110 with suffix lengths \(r-1,r-2,r-3\); their offsets are \(0,T_{r-1},T_{r-1}+T_{r-2}\). The trailing-one counts concatenate by the same three-block recurrence as the words obtained by \(r\) substitutions on 0. Both start with blocks 0, 01, 0102, so \(w_n\) equals the trailing-one count. When \(N>0\) has \(j\) trailing zeros, its predecessor clears that last one and fills the \(j\) lower digits with the greatest valid word, namely a length-\(j\) prefix of \(110110\ldots\). The cleared bit separates this suffix from the higher digits. Hence \(w_{N-1}=j\bmod3\).

**Responses.** Take \(P_j=10^j\), \(0\le j\le m\), and \(Q_j=110^j\), \(0\le j\le m-2\). For any appended \(0^\ell\) write \(b=j+\ell\). All concatenations remain canonical. With outputs taken modulo three, the responses are
\[
 P(b)=\min(b,m),\qquad
 Q(b)=\begin{cases}
 b & b\le m-3,\\
 m+1 & b=m-2,\\
 m & b\ge m-1 .
 \end{cases}
\]
For P, find the least occupied position in \(T_b+T_m\). The only collision is \(b=m\), where \(2T_m=T_{m+1}+T_{m-3}\) by subtracting consecutive recurrence identities. For Q use \(T_b+T_{b+1}+T_m\). Outside \(m-2\le b\le m+1\) these three distinct positions are valid. In that interval the four normalized sums in order are
\[
 T_{m+1},\quad T_{m+1}+T_{m-1}+T_{m-3},\quad
 T_{m+2}+T_{m-2}+T_{m-3},\quad T_{m+3}.
\]
Their least positions give exactly the displayed residues.

**Distinguishability.** Every response sequence indexed by \(\ell\) is eventually \(m\bmod3\). For \(P_m\) it is constant. For each other \(P_j\) its last exceptional index is \(m-1-j\), with output \(m-1\). For each \(Q_j\) that index is \(m-2-j\), with output \(m+1\). Distinct indices are distinguished at the later index. Equal indices in opposite families give distinct outputs there. This separates \((m+1)+(m-1)\) prefixes without ever requesting an illegal continuation. A machine in the same state after two of them would give the same output on all common continuations, a contradiction.

The all-input result for a machine required to reject illegal strings cannot simply be applied to this relaxed domain. No minimality, uniform bound for all shifts, or new priority claim is inferred here.

## Reproduction

Research snapshot. The theorem is Tribonacci.Canonical.lower. Any partial machine meeting the specified canonical-input contract has at least 2m available states. The proof constructs 2m distinct reached states. The Lean conclusion itself is a lower bound on the cardinality of the state type.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Canonical
lake env leanchecker Canonical
lake env lean Challenge.lean
~~~

Challenge is a separate specification with an intentional hole. The solution does not import it. The local check used the pinned Lean toolchain and Mathlib revision, leanchecker replay of the three solution modules, and comparison against the separate specification with Lean, con-ron and NanoDa. The wrong signature with bound 2m+1 was rejected. The transitive axioms are propext, Classical.choice and Quot.sound.

TribonacciSpec and ShiftCut are unchanged from revision 3cdcf46ef85936dbde2d4cf5631a86abb9e47bef of this repository. See COPYING.base for the upstream licence. This study used DeepSeek Flash for mathematical exploration and review and OpenAI Codex for reconstruction, formal development, testing and documentation. No model answer is an assumption. No claim of priority or external registration is made. For related work on exact automata under different input requirements see Z. He, Exact minimal automata for shifted Tribonacci words, DataCite metadata at https://doi.org/10.5281/zenodo.25035456. Full-text comparison remains pending.
