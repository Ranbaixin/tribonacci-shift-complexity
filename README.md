# The last possible difference between prefixes in one input phase

For the d-bonacci word with d at least two, let U(t) be the length of the t-th substitution iterate of 0. Put L(j) equal to the sum of U(t) for 0 ≤ t < j. Take a positive shift s and the unique j with L(j) < s ≤ L(j+1). Numerals are most significant digit first. Leading zeros and empty input are accepted. Words containing d consecutive ones have undefined response. Phase means the number of trailing ones in a legal prefix.

**Theorem.** Given any two legal prefixes of the same phase, their responses agree after every common suffix of length greater than j. There exist two such prefixes and a suffix of length exactly j on which the responses differ.

The bound concerns the last possible difference. A partition algorithm can stabilize earlier. No bound on the earliest stabilization time is asserted here.

**Proof.** An address in the ordered substitution tree selects a letter equal to its phase. At each level, taking digit 1 skips exactly the entire 0-child block. For any continuation of length t, the new position lies in the t-fold expansion of the selected letter, at offset the value of the continuation. This follows by following each child in turn.

Any tail of t or more letters has t-fold expansion beginning with the same word, the concatenation of the iterates of 0 of orders t−1 down to 0. Indeed its first expansion starts with 0 and has at least t−1 remaining letters. Apply induction to that remainder. Thus the following context has at least L(t) prescribed letters. For t > j this covers the shift s even at the last position in the selected block. The legality of a suffix is the same from equal phases. For equality at j, the existing last_split lemma gives a suffix distinguishing the legal prefixes 0 and 10, both ending in phase zero. This proves both assertions.

**Scope and related work.** He describes a finite-window signature refinement for shifted Tribonacci words in [DataCite metadata](https://doi.org/10.5281/zenodo.25035456). For the partial machine convention above, retaining the phase and testing suffix responses through depth j suffices by the theorem. The rank or number of remaining classes requires further argument. Full-text overlap remains unresolved. No priority claim is made.

**Formal statement.** See Multinacci.Late.cutoff in Late.lean. The phase function is total, but both quantified prefixes must be legal. Challenge.lean intentionally leaves the proof open for comparison. Late.lean imports only the solution dependency MultiCut.lean, never the challenge.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Late
lake env leanchecker Late
lake env lean Challenge.lean
~~~

MultinacciSpec and MultiCut are unchanged from revision 799bb94c8b328742e587af421b0512d4c7c12bcc of this repository. Independent local verification included kernel replay of three modules, comparison with Lean, con-ron and NanoDa, an axiom audit and rejection of the stronger assertion allowing suffix length j in the universal bound. Only propext, Classical.choice and Quot.sound were permitted. The proof and writeup used OpenAI Codex. DeepSeek and MiMo assisted with analysis of related counting and specification questions. No model output is trusted as evidence of a proof.
