# A quadratic lower bound for factor equality in binary automatic sequences

For odd p at least three, marking the multiples of p uses p input states. Testing equality of factors on synchronized binary tracks for two starts and a length needs at least p^2 states, even with partial transitions. An input budget m at least three gives a worst-case lower bound (m-1)^2.

## Proof outline

Start with length zero so each residue pair must reach a live state. Append a length-one query after shifting the starts by a common binary width. The row and column singled out by divisibility determine both residues, since two is invertible and there are at least three choices. Choose the largest odd p at most m. The statement permits padding and the empty input.

## Formal scope

The independent statements are in Challenge.lean. Only the challenge contains placeholders. The solution imports no challenge. The compared roots are

- FactorEquality.p_state_input
- FactorEquality.quadratic_lower
- FactorEquality.worst_case_lower

## Verification

Run bash reproduce.sh here with elan, Git, GNU coreutils, Python 3 and network access for the pinned dependencies. This builds the proof, replays the solution, checks the challenge and audits all roots. It also requires the altered statement in Negative.txt to fail with a type mismatch.

For the external comparison, use comparator.json with the [full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61). VALIDATION.json records the local checks and the axiom dependencies. The standalone shell script does not invoke the external kernels.

[Related source development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/c6775483e5bb3b098081a65359f508db0311cdec). No priority claim is made.

## Assistance

OpenAI Codex assisted with mathematical analysis, Lean development, verification and editing. The wider project previously used DeepSeek Flash and MiMo V2.6 Flash and Pro for exploration and checks. Only proof terms and the stated axioms support the compared conclusions. No human peer review is claimed.

[Background](https://arxiv.org/abs/2512.10017v5).

This version supplies an independent challenge for the linked, previously disclosed source. The p-state input root verifies a generator, without a minimality assertion. The last root uses a generator with at most m states. The negative test checks the interface only.
