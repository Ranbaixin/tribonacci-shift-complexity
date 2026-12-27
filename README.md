# Rebuild the Tribonacci shift certificates

Run `generate.py` with Python 3.10 or later and its standard library.
The default recreates the **39** `Shift*.lean` files in the original
[Lean Pool project](https://github.com/LeanPool/lean-pool/tree/133995f95f0997e8541e84d23fe17d6f5014495f/LeanPool/TribonacciWindows).
Use `--mode 41` to add the certificates for shifts **44 and 81**.
The original 39 files have identical names and bytes in both sets.
Both modes were tested with CPython 3.14.10.

The generator computes every window, transition, quotient, access word,
distinguishing suffix and recovery tag from the substitution. It needs no
existing Lean files, archived certificates, lookup tables or network access.

## Rebuild or check a directory

From the directory containing `generate.py`, choose one pair of commands.

```sh
python3 generate.py --output replay39
python3 generate.py --check replay39
```

```sh
python3 generate.py --mode 41 --output replay41
python3 generate.py --mode 41 --check replay41
```

To check an existing 41-file checkout directly from the repository root,
set `tool` to the path of this script and run

```sh
python3 "$tool" --mode 41 --check LeanPool/TribonacciWindows
```

For the original checkout, omit `--mode 41` or use `--mode 39`.
The selection is explicit. A 39-file check rejects the two extra modules
in the larger checkout, and a 41-file check rejects a 39-file checkout.

- `--output DIR` writes UTF-8 source with LF endings to a new or empty
  directory and reads back every file. It refuses to overwrite files or
  follow symbolic links in the destination path. If interrupted, choose a
  fresh directory for the next run.
- `--check DIR` compares the recomputed bytes with every direct
  `Shift*.lean` entry. It rejects missing, changed, extra or nonregular
  entries, including symbolic links. Other filenames are ignored. The
  check never repairs the directory or adds files.
- `--stats` prints one tab-separated row per shift in numeric order.
  Columns count windows, stored letters, live states, distinguishing
  tests, substitution depth, strict refinement rounds, source lines and
  UTF-8 bytes.
- `--manifest` prints standard `sha256sum` records in lexical filename
  order with two spaces between each digest and the relative filename.

Each action validates the finite data and the selected manifest before
writing output. Success returns 0, a mismatch or I/O error returns 1,
and an invalid command line returns 2.

## Reference digests

The original set covers 0 through 32 and 33, 34, 43, 45, 80 and 82.
The extended set includes those shifts plus 44 and 81. The SHA-256 values
below cover the entire output of `--manifest`, including the final LF.

| Mode | SHA-256 |
| --- | --- |
| 39 | `097fba053fb186100de1e941ae54efe2846585cf22ee9909dd286a2d44ed0f26` |
| 41 | `3dbb35ef1f1580a2f3a9ea1bfe34aca43ed2c8a801b71db454095e4e4003c2b5` |

Compare the two manifests or inspect the extended cost table with

```sh
python3 generate.py --manifest
python3 generate.py --mode 41 --manifest
python3 generate.py --mode 41 --stats
```

The program uses these digests only to check the final bytes. To verify
the tool bundle against its own file list, run `sha256sum --check SHA256SUMS`
from this directory on systems with GNU coreutils. Keep a trusted copy of
the reference digest or compare to a reviewed tree. A matching local list
alone cannot establish the origin of a modified bundle.

## What is computed

The substitution sends `a` to `ab`, `b` to `ac` and `c` to `a`. Iterating
from `a` defines the Tribonacci word. The digit at position *j* from the
right has weight equal to the length of the *j*-th iterate of `a`. The
automaton reads the most significant digit first. Leading zeroes are allowed.
The empty input represents zero. A word containing `111` has undefined
output. All other inputs return the letter at their value plus the shift.

1. For shift *k*, start with the first *k* + 1 letters of the word. Expand a
   window and take a child of length *k* + 1 at offset 0 or 1. Offset 1 is
   unavailable when the first letter is `c`. Enumerate reachable windows in
   discovery order, visiting 0 before 1. The last letter is the observation.
2. Complete missing edges with an absorbing undefined state. Group states
   by observation, then refine by observation and both successor classes.
   Class numbers follow first occurrence. The undefined class participates
   in refinement and is excluded from the reported live-state count.
3. Breadth-first search supplies a reaching input for every completed state.
   A pair with different outputs is already separated by the empty suffix.
   Resolve the remaining pairs one length at a time, trying bit 0 first.
   Greedily choose the test covering the most unresolved pairs, breaking ties
   by shorter length and then lexical order. This fixes a reproducible test
   list without assuming the list has minimum length.
4. Encode the observations on those tests as base-four digits, first test
   least significant. Undefined, `a`, `b` and `c` receive digits 0, 1, 2 and 3.
   The undefined state has tag zero. All tags must be distinct. Render the
   live-state recovery table, the other witnesses and a shared Lean template.

The output imports `LeanPool.TribonacciWindows.WindowCertificate`. Independent
Lean verification also needs that module, `TribonacciSpec` and the intended
Lean/Mathlib environment. The Python tool checks the finite witnesses and
source bytes. The general argument for unrestricted input lengths and the
kernel evaluation of the emitted terms belong to the Lean development.
This script never invokes Lean.

## Maintenance

| Mode | Windows | Letters | Live states | Test suffixes | Lines | Bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 39 | 1,807 | 65,708 | 1,147 | 261 | 7,141 | 427,855 |
| 41 | 2,063 | 83,333 | 1,256 | 280 | 8,160 | 504,997 |

Totals cover the generated files alone. Shift 44 contributes 91 windows
and 44 live states. Shift 81 contributes 165 windows and 65 live states.
Shift 82 uses two lists of 83 and 84 rows to compile at the default
Lean recursion depth. Shift 81 follows that layout with 82 and 83 rows.
Each second list starts at the first index after the first list, preserving
the original zero-based lookup.

Keep state numbering, layer order, test tie breaks, base-four encoding and
line wrapping stable for byte-identical output. To review an intentional
change, compare the recomputed data and source diff to the target files,
audit the Lean results separately, and obtain a new digest from reviewed
files. The companion tool can be distributed separately from a Lean-only
content change.

## Sources, credit and licenses

Ranbaixin is the original author and maintainer. The MIT-licensed Lean
sources used Lean 4.35.0. Both output sets follow the Lean 4.36.0 layout
of the [39-file source snapshot](https://github.com/Ranbaixin/lean-pool/tree/2877a05ab491dc61466bebbff7a8e7aa06017a34/LeanPool/TribonacciWindows).
This version extends the [original standalone replay](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/3e36d2293c903383fade5af7dccdca7a068bffc0).

- [First 33 shifts and original Python generator](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/5bd53a7a0236dd1152188a89e456fd9d1bf91b8f)
  ([Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000104&version=1))
  supplies the initial algorithm, common specification, checker and first
  33 source certificates. The SHA-256 of the original `generate.py` is
  `b6cf2eaa45fdc76778b24e3ca754f8852fa8d819aa009f7482e3973bdee5ea09`.
- [Six additional shifts](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/5282d57149639e2db2e5039d5873de0f95c7e12f/results/six-shifts)
  ([Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000205&version=1))
  supplies the six other certificates and credits an
  [earlier development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/0259b677a5de57d6286339fb32ec231cca207656).
  The original generator's command line covered only the first 33 shifts.
  The same construction also reproduces the archived six.
- The [place-value certificates](https://github.com/Ranbaixin/tribonacci-shift-complexity/blob/c6775483e5bb3b098081a65359f508db0311cdec/AdditionalShifts.lean)
  establish six exact counts. The extended mode ports only
  [shift 44](https://github.com/Ranbaixin/tribonacci-shift-complexity/blob/c6775483e5bb3b098081a65359f508db0311cdec/Instances/Shift44.lean)
  and [shift 81](https://github.com/Ranbaixin/tribonacci-shift-complexity/blob/c6775483e5bb3b098081a65359f508db0311cdec/Instances/Shift81.lean).
  Their [original generation script](https://github.com/Ranbaixin/tribonacci-shift-complexity/blob/c6775483e5bb3b098081a65359f508db0311cdec/generate_weights.py#L112-L117)
  uses the same window construction for both. The port changes the imports,
  documentation and formatting, removes local budget overrides and uses
  `decide +kernel` for the finite checks. Shift 81 also splits its lookup
  as described above. The 41-file digest covers these two adaptations and
  the unchanged 39 modules.
- The project's mathematical background includes Zixuan He's
  [Exact minimal automata for shifted Tribonacci words](https://worldresearchstate.com/research/papers/WRS-P006010/v/1/).
  The general formula gives these counts under the same input conventions.
  This tool uses the window construction directly and makes no priority claim.

Each registration covers its original source package. Neither registration
covers this tool or the combined Lean port.

OpenAI Codex (GPT-6 family) developed the Lean proofs, the finite certificate
workflow and the Lean Pool adaptation at the maintainer’s request. Codex also
prepared the standalone replay and its two additional certificates.
The six-shift source credits DeepSeek Flash, MiMo V2.6 Flash and MiMo V2.6 Pro
for earlier project investigations and checks. No model response is a proof
premise. This replay does not certify human peer review or upstream acceptance of the two additions.

The Python adaptation retains the original [MIT notice](LICENSE-MIT) in the
script as well as this bundle. The target project retains that notice in its
entry module. Generated files preserve the contribution header referring to
the [Apache License 2.0](LICENSE). Both license texts accompany this replay.
