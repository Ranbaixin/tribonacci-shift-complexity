# Rebuild the 39 Tribonacci shift certificates

A single Python command recreates the 39 `Shift*.lean` modules of the pinned
`TribonacciWindows` snapshot. It computes every window, transition, quotient,
access word, distinguishing suffix and recovery tag from the substitution.
The calculation needs no existing Lean files, archived certificates, lookup
tables or network access. The check and output commands read files only to
compare them with the recomputed bytes.

Use Python 3.10 or later with its standard library. The replay was tested with
CPython 3.14.10. Run this command from the directory containing `generate.py`.

```sh
python3 generate.py --output replay
```

The destination may be absent or empty. The script creates it when necessary,
writes exactly 39 UTF-8 files with LF endings, and reads them back. It refuses
to overwrite files or use a symbolic link in the destination path. If a write
is interrupted, choose another empty directory for the next run.

## Verify a checkout or inspect the cost

```sh
python3 generate.py --check replay
python3 generate.py --stats
python3 generate.py --manifest
```

- `--check DIR` recomputes the files and compares their bytes in place. It
  rejects missing, changed, extra or nonregular `Shift*.lean` entries, including
  symbolic links. Other filenames are ignored so the check also works on a
  checkout's `LeanPool/TribonacciWindows` directory. It never repairs files.
- `--stats` prints one tab-separated row per shift. Columns count windows,
  stored letters, live states, distinguishing tests, substitution depth,
  strict refinement rounds, source lines and UTF-8 bytes.
- `--manifest` prints one SHA-256 digest and filename per line, in lexical
  filename order. These are standard `sha256sum` records with two spaces
  between the digest and the relative filename.

All modes validate the finite data and the expected manifest before writing
any files. A successful invocation exits with code 0. A mismatch or I/O error
returns 1. An invalid command line returns 2. The shift set is fixed at 0
through 32 and 33, 34, 43, 45, 80 and 82.

The target is the [TribonacciWindows source tree](https://github.com/Ranbaixin/lean-pool/tree/2877a05ab491dc61466bebbff7a8e7aa06017a34/LeanPool/TribonacciWindows)
at Git revision `2877a05ab491dc61466bebbff7a8e7aa06017a34`.
The SHA-256 of the sorted 39-line manifest, including the final LF, is

```text
097fba053fb186100de1e941ae54efe2846585cf22ee9909dd286a2d44ed0f26
```

That digest is the only expected output checksum in the program.
It serves as a regression check after computation. To check the tool bundle
itself against the supplied list, run `sha256sum --check SHA256SUMS` from this
directory on systems with GNU coreutils. A checksum alone cannot establish
the origin of a modified tool and checksum list. Keep a trusted copy of the
reference digest or compare directly to the reviewed Git tree.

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

The 39 generated files contain 7,141 lines and 427,855 bytes. Their data
comprise 1,807 window rows, 65,708 letters, 1,147 live states and 261 test
suffixes, summed across shifts. The three other implementation files have
429 lines together. Editing one template and rerunning this tool keeps the
7,141 generated lines consistent. For example, shifts 13 and 14 have 25 and
23 live states. Shift 82 supplies 167 windows and 60 live states.
The shift-82 window lookup uses two consecutive lists of 83 and 84 rows
to compile at the default Lean recursion depth. The second list starts at
index 83. Both lists preserve the original window order.

Keep state numbering, layer order, test tie breaks, base-four encoding and
line wrapping stable for a byte-identical replay. When reviewing an intentional
change, compare the recomputed data and source diff to the reference tree,
audit the Lean results separately, and establish a new digest from reviewed
files. A mismatch on the pinned revision warrants investigation. The fixed
digest is never read as mathematical input. The companion generator can be
distributed separately from a Lean-only content change.

## Sources, credit and licenses

Ranbaixin is the original author and maintainer. The two MIT source packages
used Lean 4.35.0. The output layout follows the combined Lean 4.36.0 snapshot.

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
- The project's mathematical background includes Zixuan He's
  [Exact minimal automata for shifted Tribonacci words](https://worldresearchstate.com/research/papers/WRS-P006010/v/1/).
  The general formula gives these counts under the same input conventions.
  This tool uses the window construction directly and makes no priority claim.

Each registration covers its original source package. Neither registration
covers this tool or the combined Lean port.

OpenAI Codex (GPT-6 family) developed the Lean proofs, the finite certificate
workflow and the Lean Pool adaptation at the maintainer’s request. Codex also
prepared this standalone replay.
The six-shift source credits DeepSeek Flash, MiMo V2.6 Flash and MiMo V2.6 Pro
for earlier project investigations and checks. No model response is a proof
premise. This package makes no claim of human peer review or upstream acceptance.

The Python adaptation retains the original [MIT notice](LICENSE-MIT) in the
script as well as this bundle. The target project retains that notice in its
entry module. Generated files preserve the contribution header referring to
the [Apache License 2.0](LICENSE). Both license texts accompany this replay.
