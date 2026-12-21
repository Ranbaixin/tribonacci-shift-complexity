# Every positive shift requires logarithmically many states

Let $r$ be the fixed point of $\sigma(a)=ab,\sigma(b)=ac,\sigma(c)=a$. Set $U_j=|\sigma^j(a)|$, $L_k=\sum_{j<k}U_j$ and $S_k=\sigma^{k-1}(a)\cdots\sigma^0(a)$, with $S_0$ empty. For the partial most-significant-digit-first machine defined in `TribonacciSpec.lean` let $n$ count its live states. We show

$$L_k<s\quad\Longrightarrow\quad n\ge 2k+5.$$

This gives $n\ge 2k+5$ whenever $2^k\le s$, since every letter has at most two children. We require correct outputs on every binary word, including the empty word and all zero-padded representations, and undefined output precisely on words containing 111.

## A triple whose last distinction has prescribed depth

Suppose $L_j<s\le L_{j+1}$. Use prefixes $110,\varepsilon,10$, corresponding to positions $6,0,2$. Their labels are all $a$, and the two following letters are respectively $ab,ba,ca$. Upon appending $t$ digits of value $i$, each address becomes the length of $\sigma^t$ of the word strictly before the indicated position, plus $i$. For the three prefixes the lengths are $U_{t+2}+U_{t+1},0,U_{t+1}$ directly by the positional convention. Their legal continuations are identical. Legal suffix values at width $t$ cover precisely $0,\ldots,U_t-1$. To see this, from a label $x$ the first digit chooses the first child or the second if available. The first block has length $U_{t-1}$, exactly the offset of the second child. This argument includes $t=0$ with its single empty suffix.

Define $P_a=ab,P_b=ba,P_c=ca$ and let $\rho$ cycle $a,b,c$. Every $\sigma(P_x)$ starts with $aP_{\rho(x)}$. Thus $\sigma^t(P_x)$ starts with $S_t\rho^t(x)$ by induction, so each full block starting at an indicated position begins after expansion with $S_{t+1}\rho^t(x)$. For $t=j$ choose $i=L_{j+1}-s$ in the allowed interval. The output letters are exactly the three distinct $\rho^j(x)$. For $t>j$ every legal address satisfies $i+s\le U_t-1+L_t<L_{t+1}$, inside the common prefix. All illegal continuations are undefined. Hence the last distinguishing length is exactly $j$.

## Counting residuals

Adjoin one undefined sink. Let $D_t$ be the number of distinct state response functions restricted to suffixes of length at least $t$. Passing to $D_{t+1}$ merges at least three functions into one if a triple agrees on all longer suffixes and differs pairwise on some suffix of length $t$. Thus $D_t\ge D_{t+1}+2$. After taking the first digit of that suffix at all three states we have the same property at length $t-1$. This uses only determinism and includes the case of the empty remaining suffix. Therefore $D_0\ge D_{j+1}+2(j+1)$.

For every $t$, the four prefixes $\varepsilon,1,11,111$ have different domains even on long suffixes. Use $110$, $10$ and $0$, each padded on the right with $t$ zeros. They are legal on the first one, two and three prefixes respectively. So $D_{j+1}\ge4$. Since $n+1\ge D_0$, the lower bound is $2j+5$ live states. For any $k$ with $L_k<s$ we have $j\ge k$. This proves the claim. The proof gives neither a matching upper bound nor an exact state count.

## Evidence and related work

The formal proof uses no finite table or estimate of the roots of the Tribonacci recurrence. See `Growth.logarithmic`, `Growth.lower` and `Growth.last_split`. The earlier literature concerns [Fibonacci shifts](https://arxiv.org/abs/2603.18858), [a question on the Tribonacci word](https://arxiv.org/pdf/2603.21645#page=24), and [He's indexed construction for fixed Tribonacci shifts](https://doi.org/10.5281/zenodo.25035456). Only metadata for the last item has been checked. We make no claim of priority.

## Reproducing the proof

Use the pinned Lean 4.35.0 toolchain and Mathlib checkout in this repository.
With the dependencies available, run

```sh
python3 -IB replay_growth.py --sources-only
lake env python3 -IB replay_growth.py --compare
```

The second command uses a fresh directory and needs `leanchecker`, `leanexport`, `con-ron` with verified mode and `nanoda_bin` in the executable path.
Omit `--compare` for the clean Lean rebuild, replay, axiom audit and four negative tests only.
The targets are `Tribonacci.Growth.logarithmic` and `Tribonacci.Growth.lower`. The separate comparator input is `GrowthChallenge.lean`. It imports the public Tribonacci definitions and the same two standard Mathlib modules as the implementation, to match the natural-power instance. It imports no solution module. The original default configuration of the project concerns the initial finite family.

| File | Content |
|---|---|
| [ResidualLayers](ResidualLayers.lean) | State responses on all sufficiently long words and counting merges |
| [ShiftCut](ShiftCut.lean) | Width, addressing and the last distinguishing length |
| [Growth](Growth.lean) | Domains of continuations, partial output and both pointwise lower bounds |
| [Axiom report](growth-axioms.json) | Transitive dependencies for five roots |
| [Comparison](growth-comparator.json) | Both universal statements and the allowed axioms |
