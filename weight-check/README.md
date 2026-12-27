# Checking six Tribonacci place values

This directory contains a standalone statement and instructions for comparing it with the [existing Lean theorem](https://github.com/Ranbaixin/tribonacci-shift-complexity/blob/c6775483e5bb3b098081a65359f508db0311cdec/AdditionalShifts.lean#L13-L17) in the [20 December 2026 supplement](https://github.com/Ranbaixin/tribonacci-shift-complexity/releases/tag/automata-supplement-v1). The sole target is `Tribonacci.six_additional_shifts`. Its six conjuncts give the following exact minima.

| Weight index | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|
| Shift `c` | 44 | 81 | 149 | 274 | 504 | 927 |
| Live states `k` | 44 | 65 | 90 | 106 | 150 | 200 |

The substitution sends `a → ab`, `b → ac` and `c → a`. Weight `U_j` is the length of the j-th iterate on `a`, with position zero at the right. Read bits most significant first. Leading zeros are allowed, and the empty word represents zero. A word containing `111` must give undefined output. Every other word `w` must return the letter at zero-based position `value(w) + c` of the fixed point starting in `a`.

[`Exact c k`](WeightChallenge.lean) asserts that a correct partial machine with `k` states exists and that every correct machine with `n` states satisfies `k ≤ n`. Correctness covers every finite binary word. Count the initial state and exclude the implicit undefined sink. The comparison checks these six shifts only.

## Lean checks

Use a clean copy of `c6775483e5bb3b098081a65359f508db0311cdec` with this directory at its root. Prepare Lean 4.35.0 and the pinned packages, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, with their build caches. Use Bash, GNU coreutils, grep and sed. Run the blocks in one Bash session from that root. The checksum list covers 63 local proof modules, the build pins, original license and comparison config, and the other files in this directory.

```bash
set -euo pipefail
sha256sum --strict --check weight-check/SHA256SUMS
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version | grep -F 'version 4.35.0,'
lake build +AdditionalShifts
lake env leanchecker --verbose --fresh AdditionalShifts
lake env lean -j1 -DwarningAsError=true weight-check/Audit.lean
```

Require replay of `AdditionalShifts` and successful elaboration of the seven examples in [Audit.lean](Audit.lean). Check all twelve axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The root `comparator.json` still names three earlier targets. The default Lake build selects `Solution`.

```bash
out=$(mktemp -d "$PWD/.lake/weight-check.XXXXXXXX")
rc=0
lake env lean -j1 -DwarningAsError=true weight-check/Wrong.lean >"$out/wrong.txt" 2>&1 || rc=$?
cat "$out/wrong.txt"
test "$rc" -eq 1
test "$(grep -c 'error:' "$out/wrong.txt")" -eq 12
for line in 7 9 11 13 15 17 19 21 23 25 27 29
do
  grep -Ei "Wrong[.]lean:$line:[0-9]+: error: type mismatch" "$out/wrong.txt"
done
```

Read the diagnostics in pairs. Each `Tribonacci.Shift<c>.exact_count` has type `Exact c k`. The first attempted use increases `k` by one, the second increases `c` by one. Require all twelve mismatches at the indicated terms. A timeout or an import error invalidates the test. Rejection shows a type mismatch only.

## Optional comparison of exported declarations

Run the negative checks first to set `$out`. Use Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and NDJSON format `3.1.0`. This step requires a compatible `leanexport`, the `lake comparator` command with export-file support, `con-ron --verified --jobs=1` and `nanoda_bin`. Install these separately for the pinned Lean version. The command below uses [local.json](local.json) and compares a standalone restatement of the original model with the original proof. An empty `definition_names` list leaves the referenced model definitions subject to comparison. The sole `sorry` in [WeightChallenge.lean](WeightChallenge.lean) is an intentional statement placeholder. Expect just that warning in each challenge build. The three challenges and the solution use separate export directories and module paths.

```bash
base=$PWD
deps=
for p in mathlib plausible LeanSearchClient importGraph proofwidgets aesop Qq batteries Cli
do
  deps="$deps:$base/.lake/packages/$p/.lake/build/lib/lean"
done
mkdir "$out"/{reference,bad-count,bad-model,solution,compare}
cp weight-check/WeightChallenge.lean "$out/reference/"
sed 's/Exact 927 200/Exact 927 201/' weight-check/WeightChallenge.lean >"$out/bad-count/WeightChallenge.lean"
sed 's/else none$/else some a/' weight-check/WeightChallenge.lean >"$out/bad-model/WeightChallenge.lean"
cp weight-check/local.json "$out/compare/"
roots=(Quot Quot.mk Quot.lift Quot.ind Tribonacci.six_additional_shifts propext Classical.choice Quot.sound
       Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
       Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
       optParam autoParam semiOutParam outParam)
for kind in reference bad-count bad-model
do
  (
    cd "$out/$kind"
    export LEAN_PATH="$PWD$deps"
    lean -j1 -o WeightChallenge.olean WeightChallenge.lean
    leanexport WeightChallenge -- "${roots[@]}" >challenge.ndjson
  )
done
(
  cd "$out/solution"
  export LEAN_PATH="$base/.lake/build/lib/lean$deps"
  leanexport AdditionalShifts -- "${roots[@]}" >solution.ndjson
)
(
  cd "$out/compare"
  unset LEAN_PATH
  for kind in reference bad-count bad-model
  do
    echo "$kind"
    rc=0
    lake comparator --config=local.json \
      --challenge-from-export="$out/$kind/challenge.ndjson" \
      --solution-from-export="$out/solution/solution.ndjson" || rc=$?
    if [[ $kind == reference ]]
    then test "$rc" -eq 0
    else test "$rc" -eq 1
    fi
  done
)
```

The extra export names support kernel replay. The controlled edits affect disposable copies only. Inspect the output for the exact target and the acceptance of the same solution by Lean, verified con-ron and NanoDa. Require the changed count to fail at `Tribonacci.six_additional_shifts` and the changed invalid-input output to fail at `Tribonacci.shiftedBy`. Exit codes alone cannot establish those outcomes. These are instructions for a fresh check.

## Scope and credit

Zixuan He, [*Exact minimal automata for shifted Tribonacci words*](https://worldresearchstate.com/research/papers/WRS-P006010/v/1/), WRS-P006010-v1, §1, equation (2) on p. 2 and Theorem 1 on p. 3, already determines all six values. It counts distinct depth-`h` signatures of factors of length `c + 1`, where `h` is the first index with `U_h ≥ c + 1`. Xiao Yichen’s later [aiXiv 2612.10257v3](https://aixiv.online/src/2612.10257v3) gives the count for shift 44 explicitly. Its 30-row appendix and backward-reading rule recover all six counts at displacement zero by counting distinct pairs of a type and a label word.

These shifts are disjoint from [0–32](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000104&version=1) and [33, 34, 43, 45, 80, 82](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000205&version=1). The factor-equality bound in the same release is separate. This supplement makes no priority or registration claim.

Ranbaixin maintains the original project. OpenAI Codex developed and checked the original Lean proofs and generated their finite certificates under the maintainer’s direction. Codex prepared this comparison, the controls and these instructions. The original model and this supplement carry the [MIT license](LICENSE). External tools and dependencies retain their respective licenses.
