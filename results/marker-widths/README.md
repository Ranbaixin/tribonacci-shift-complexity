# When boundary layers determine the cost of factor equality for periodic markers

Take integers $p\ge3$, $k\ge2$, without any restriction on their common factors. At position $i\ge0$ output one if $p\mid i$, and zero otherwise. Read three equally padded base-$k$ inputs most significant digit first. Leading zeros are allowed. The decision is equality of the factors of length $n$ starting at $a,b$. The empty word denotes the three zeros. A residual at $(a,b,n)$ is the truth-valued function on all common suffixes, including the empty suffix. All triples are reachable. All prefixes have an accepting extension by aligning the enlarged starts. Hence each distinct residual needs its own state even in a partial deterministic recognizer.

Write $Q_r=k^r$, $g_r=\gcd(p,Q_r)$, $N_r=Q_r/g_r$, $M_r=p/g_r$ and $D_r=M_r-M_{r+1}$. Choose any $R$ with $Q_R\ge p$. For $V=(V_r)$ define
$$
F(V)=M_R+\sum_{r<R}\min(V_r,D_r).
$$

* Prefixes with $n=0$ give exactly $F(Z)^2$ residuals for $Z_r=\lceil (2Q_r-2)/g_r\rceil$.
* Prefixes with $n\ge p$ give exactly $F(A)$ residuals for $A_r=2N_r-1$.
* These two sets are disjoint. No prefix with $n>0$ has a zero-length residual. Saturated residuals can occur earlier among positive lengths.

Here $Z_0=0$ and $A_0=1$. For $\gcd(k,p)=1$ the counts are $p^2,p$. For $p=mk^s$ with $m\ge2$ coprime to $k$, saturation gives $m+s$. For $k^s\ge3$ the zero count reduces to $(m+2s-3)^2$ at $k=2$ and $(m+2s-2)^2$ otherwise. For $s=0$ and for $k^s=2$ the zero count is $m^2$. The formula also covers partial prime-power overlaps such as $k=6,p=18$.

## A sharp threshold for the whole automaton

Write $B=\lceil(p-1)/k\rceil$, $\epsilon=[\gcd(p,k)=1]$ and
$$
T=M_{R+1}+\sum_{1\le r\le R}\min(A_r,D_r).
$$
Thus $T$ counts alignment histories after dropping width zero. The last term uses $M_{R+1}$ deliberately. At width $R$ every residue is visible, so the last summand equals $D_R$ and cancels the change of terminal modulus. In particular $T=F(A)-1+\epsilon$.

Over **all** lengths $n\ge B$ taken together, there are exactly $2T-\epsilon$ residuals. Over all lengths $n\ge p$ the analogous union has size $F(A)$. The total state complexity $C$ of the factor equality language is bounded by
$$
 C\ \ge\ H+\max(0,5L-[k=2\ \mathrm{and}\ 2\mid p]),\qquad H=F(Z)^2+2T-\epsilon,
$$
where $L$ is any nonnegative integer with $k^L+2\le p$. Moreover $C=H$ if and only if $p\le k+1$. This resolves the large-base range for every period. We do not give a general formula for the gap when $p>k+1$. For $k=2,p=4$, the counts are $F(Z)^2=4$, $F(A)=3$, $2T-\epsilon=4$ and full minimization gives $12$. Indeed only $n=1$ is missing from the two boundary sets. At widths $r\ge2$ the answer depends only on suffix alignment since $4$ divides $Q_r$. At width one and with equal starting parities the answer is exactly $x=y$. For unequal digits one factor meets a marker in its first two positions and the other does not, for either common parity. Such a history, with either empty answer, already occurs for $n\ge2$. Opposite parities leave two orientations and one empty bit, hence at most four extra states. The lower bound below gives four, so its correction term is necessary.

## A count for nested interval observations

Consider an unknown $c$ modulo $p$. At each width $r$, observe which integers $t$ in an interval $I_r$ satisfy $t\equiv Q_r c\bmod p$. Assume $k I_r\subseteq I_{r+1}$ and the final observation at $R$ exposes every residue class of $c$ modulo $M_R$. Put $V_r=\#(g_r\mathbb Z\cap I_r)$. Then there are exactly $F(V)$ response histories. Earlier observations may be hidden by later ones, so the minimum inside the sum is essential.

Indeed $M_{r+1}\mid M_r$. At level $r$, an individual visible class of $c$ modulo $M_r$ determines its entire later history and already has a nonempty observation at $r+1$ if $r<R$. This nonempty observation identifies its parent modulo $M_{r+1}$. Children of any one parent have a common later history. Therefore every parent with a visible child is initially a separate class of later histories and can be refined independently. A parent with no visible children cannot cause any refinement. Starting at $R$, each parent with $u$ visible children out of $b=M_r/M_{r+1}$ increases the count by $\min(u,b-1)$. All the children mentioned here really occur, since all residues of $c$ are possible.

After division by $g_r$, visible coordinates are consecutive integers modulo $M_r$, up to repetitions. Multiplying $c$ by the unit $N_r$ modulo $M_r$ preserves the partition into parents. With $V_r<D_r=(b-1)M_{r+1}$ no parent has all $b$ children visible and there are $V_r$ singletons to add. With $V_r\ge D_r$, even the first $D_r$ consecutive values cover at least $b-1$ children per parent. The increase is exactly $D_r$. This proves the count, including ties and $b=1$. Observations after $R$ depend only on the class already known at $R$.

For ordinary one-track divisibility the interval $[0,Q_r-1]$ gives $V_r=N_r$. This case is [Boris Alexeev, Theorem 1](https://arxiv.org/pdf/cs/0309052#page=2). This note uses the same refinement principle for two different observation intervals. The separate argument below is needed for recovery from joint factor equality.

## Saturated lengths

Abbreviate $Q=Q_r$. Suffix digits give arbitrary $x,y,z$ in $[0,Q)$ and the new triple $(Qa+x,Qb+y,Qn+z)$. At saturated lengths equality holds exactly when $x-y\equiv Q(b-a)\bmod p$. Every integer in $[1-Q,Q-1]$ occurs as $x-y$, giving the stated $A_r$ and the nesting property. At width $R$ every class modulo $M_R$ is visible.

## Zero length

For one track take $c=-a\bmod p$. The offsets visible in some tested factor are exactly $0,\ldots,2Q-3$, with the interval empty at $Q=1$. These intervals are nested under scaling. The two separate offset histories determine the joint decisions. To recover them in the reverse direction, compare two prefixes giving the same decisions at every suffix.

For $Q\ge p$, the tests at $z=1$ recover both tracks modulo $M_r$. For instance, if the first shifted starts differ modulo $p$, choose $x$ that hits at the first start of just one query and $y$ missing both second starts. At least one such $y$ exists because $p\ge3$. For smaller $Q$ with $g_r=1$ and $r>0$, coprimality gives the same information from $R$. Width zero needs no test.

Suppose $2\le Q<p$ and $g_r\ge2$. With $z=1$ and $y=1$, the second track always misses a marker. This recovers the first track for all offsets below $Q$, and swapping tracks recovers the other. Fix $t\in[Q,2Q-3]$. For $t\ge p$ the answer on one track is already known by periodicity since $t-p<Q$. For $t<p$, we may assume that the first track has no marker below $Q$, as one marker there determines all later ones. Choose $x=Q-1$ and $z=t-Q+2$. If the second track has no marker below $Q$, take $y=0$. Otherwise its marker is at some $b_0\le Q-2$ since $g_r$ divides $Q$ and $b_0$. Take $y=b_0+1$. The next marker is at distance $p-1\ge z$. Both queries have identical second-track information below $Q$, so the choice works for both. Equality now tests absence of a first-track marker through $t$. Reading lengths $z-1$ and $z$ locates the first hit. Together with the one-letter tests this recovers every offset $0\le t<\min(p,2Q-2)$, since at most one marker can occur in that range. Offsets outside the observation interval need not be recoverable. The same construction with tracks reversed completes the recovery. The two histories range independently, giving the square.

Finally, at $Q\ge p$, choose $z=0$ and misalign the starts of the positive-length query. Its output is rejection while the zero-length query accepts. The assumption $p\ge3$ is essential for the recovery argument. For $p=2$ and odd $k$, simultaneously complementing both starting parities preserves every zero-length comparison.

## All sufficiently long queries

Two factors of length at least $p-1$ can agree only by alignment. Indeed if neither hits a marker then both must start at residue one. When $n\ge B$, every nonempty suffix is already in this regime. Thus each residual is specified by its tail alignment history and the single bit for the empty suffix. The tail histories are those of the interval argument starting at width one, giving $T$ choices.

Write $m=p/\gcd(p,k)$. Histories on the tail depend only on $b-a$ modulo $m$. Take a representative $j$ with $0\le j<m$. At length $B$ any $j>0$ admits the rejecting pair $(0,j)$. For $j=0$ in the noncoprime case use $(0,m)$. In the coprime case all differences are distinguished at large widths, and the zero difference forces acceptance. This gives exactly the stated exception.

To accept, use $(1,1+j)$ if $j+B<p$. This always works for $m<p$, since $2m\le p$ and $2B\le p$. Otherwise in the coprime case $2B<p$ (an even $p$ with $k=2$ would violate coprimality), so $(1+p-j,1)$ works. Both starts then avoid the marker and the difference has the desired residue. Every admissible bit and history is therefore realized already at $B$.

## Additional states at each width

For every $1\le r\le L$ write $Q=k^r$, $n=\lfloor (p-2)/Q\rfloor$, $t=p-Qn$. We have $n\ge1$, $2\le t\le Q+1$ and $kQn\ge p-1$, since $kQn\ge Qn+Q$. For each $r$, the union of all residuals with $Qn'\ge p-1$ expands to the corresponding union with $kQn'\ge p-1$. At this width a triple is called sensitive if changing the length suffix $z$ to $z+1<Q$ can change the answer without changing the two start suffixes $x,y$. A sensitive residual from this $n$ lies outside all previously counted positive layers. Those have $Qn'\ge p-1$ and are insensitive. Our examples become insensitive at every larger width. All have positive length and are separate from the zero-length set.

Describe a start pair by its residues $(u,v)=(Qa,Qb)\bmod p$. A residue is available exactly when it is divisible by $g=\gcd(p,Q)$. At suffix $(x,y,z)$ first reduce $u+x,v+y$ modulo $p$. Equality holds if the reduced values coincide or both lie in $[1,t-z]$.

1. Use $(u,v)=(0,t)$ from $(a,b)=(0,p-n)$ and its reverse. At $(1,0,0)$ the forward pair accepts and the reverse rejects. Changing the final digit to one makes the forward pair reject. Swap the start digits for reverse sensitivity. Both reject the empty suffix and the width-$r$ all-zero suffix.
2. If $g>1$, replace the zero start above by $p/g$ and use both orientations again. These retain their width-$r$ answers and now accept the empty suffix, because $p/g+n\le p$.
3. If $g=1$, the second pair instead uses $(u,v)=(t-1,t)$ and its reverse. Both accept at $(0,0,0)$ and reject at $(0,0,1)$. At $(1,0,0)$ only the forward orientation aligns, and the other reaches a marker in just one factor.
4. Take equal starts. When $g<Q$, set $u=v=t-g$ and choose $(x,y)=(g-1,g)$. Increasing $z$ from zero to one changes the answer. When $g=Q>2$, necessarily $t=Q$, so use $u=v=0$, $(x,y)=(1,Q-1)$ and increase $z$ from one to two. Equal starts accept at $(0,0,z)$ for all $z$, separating this example from the four above. This construction omits only $Q=g=2$.

This proves the extra term. If $p\le k+1$ then $B=1$, so the boundary counts exhaust the language. Otherwise $L=1$ already yields a strict improvement. The upper bound in the equality case uses the total residual automaton. For the converse even a partial machine must reach every residual because any prefix has an accepting continuation. Appending sufficiently many digits can align the two starts modulo $p$.

## Formal scope and provenance

The independent challenge states the three range cardinalities in terms of actual residual languages and the two machine statements in terms of all partial deterministic comparators. The proof of the lower bound uses truncated natural subtraction, including $L=0$. No finite experiment is a premise.

Six supporting modules and the input definitions come from the [power-period proof](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/e06be6d88465821465c95f816ecce19289cd8513/results/marker-exact). The padded digit and realization arguments here were adapted to arbitrary periods. The quartic formula there concerns $p=k^s$. The present results allow arbitrary gcd patterns and do not subsume that full count. For general motivation see [Moradi, Rampersad and Shallit, Section 6](https://arxiv.org/abs/2512.10017v5). We make no claim of priority.

## Reproduction

Run `bash reproduce.sh` with Git, Bash, elan, Python 3 and GNU coreutils.
The first build fetches the pinned dependencies. The script checks hashes,
builds both sides, replays twenty-nine modules, audits the five roots and
checks five altered statements in `Negative.txt`. Only the independent
`BoundaryChallenge.lean` uses intentional proof holes. The solution does
not import the challenge. See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

Five rejected signatures change the exponent, increase the two other counts, strengthen the lower bound or move the threshold.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
