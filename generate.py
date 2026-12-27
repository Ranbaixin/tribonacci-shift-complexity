#!/usr/bin/env python3
"""Replay either of two fixed Tribonacci certificate sets using Python's standard library.

Adapted from Ranbaixin's MIT-licensed generate.py at
https://github.com/Ranbaixin/tribonacci-shift-complexity/blob/5bd53a7a0236dd1152188a89e456fd9d1bf91b8f/generate.py
The two additional shifts come from the MIT-licensed sources at
https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/c6775483e5bb3b098081a65359f508db0311cdec
The Lean output preserves its Apache-2.0 contribution header. See README.md for scope.
"""
# MIT License
#
# Copyright (c) 2026 Ranbaixin
#
# Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
# associated documentation files (the "Software"), to deal in the Software without restriction, including
# without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
# following conditions:
#
# The above copyright notice and this permission notice shall be included in all copies or substantial
# portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
# LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
# EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
# IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
# USE OR OTHER DEALINGS IN THE SOFTWARE.

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys


SHIFTS = tuple(range(33)) + (33, 34, 43, 45, 80, 82)
SHIFTS_41 = tuple(sorted((*SHIFTS, 44, 81)))
SUBST = {"a": "ab", "b": "ac", "c": "a"}
DIGIT = {None: 0, "a": 1, "b": 2, "c": 3}

# SHA-256 of the sorted sha256sum lines for the selected Git blobs at
# 2877a05ab491dc61466bebbff7a8e7aa06017a34. This value never feeds the algorithm.
EXPECTED = "097fba053fb186100de1e941ae54efe2846585cf22ee9909dd286a2d44ed0f26"
# The extended target adds the documented ports for shifts 44 and 81 to those same files.
EXPECTED_41 = "3dbb35ef1f1580a2f3a9ea1bfe34aca43ed2c8a801b71db454095e4e4003c2b5"


class ReplayError(Exception):
    """An internal obligation or a comparison with the pinned snapshot failed."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ReplayError(message)


@dataclass
class Certificate:
    shift: int
    depth: int
    windows: list[str]
    raw: list[tuple[int, int | None]]
    project: list[int]
    labels: list[str | None]
    edges: list[tuple[int, int]]
    access: list[str]
    tests: list[str]
    tags: list[int]
    rounds: int

    @property
    def live(self) -> int:
        # The last quotient state has no output and is absorbing.
        return len(self.labels) - 1


def expand(word: str) -> str:
    return "".join(SUBST[x] for x in word)


def windows_for(shift: int):
    """Enumerate reachable windows in discovery order, reading 0 before 1."""
    require(shift in SHIFTS_41, "Shift outside the two fixed certificate sets.")
    width = shift + 1
    prefix = "a"
    depth = 0
    while len(prefix) < width:
        prefix = expand(prefix)
        depth += 1

    windows = [prefix[:width]]
    ids = {windows[0]: 0}
    raw = []
    for word in windows:  # Appending to this list implements a FIFO work queue.
        image = expand(word)
        row = []
        for offset in range(len(SUBST[word[0]])):
            child = image[offset:offset + width]
            require(len(child) == width, "A child window is too short.")
            if child not in ids:
                ids[child] = len(windows)
                windows.append(child)
            row.append(ids[child])
        raw.append((row[0], row[1] if len(row) == 2 else None))
    return depth, windows, raw


def classes(keys) -> list[int]:
    """Number equal keys by first occurrence, starting at zero."""
    ids = {}
    return [ids.setdefault(key, len(ids)) for key in keys]


def minimize(windows, raw):
    """Refine the completed graph until the output and both successors agree."""
    sink = len(windows)
    labels = [word[-1] for word in windows] + [None]
    edges = [(i, sink if j is None else j) for i, j in raw] + [(sink, sink)]
    groups = classes(labels)
    rounds = 0
    while True:
        refined = classes((label, groups[i], groups[j])
                          for label, (i, j) in zip(labels, edges))
        if refined == groups:
            break
        require(max(refined) > max(groups), "Partition refinement did not progress.")
        groups = refined
        rounds += 1

    reps = [groups.index(i) for i in range(max(groups) + 1)]
    require(reps[-1] == sink, "The undefined state must be a separate final class.")
    outputs = [labels[i] for i in reps]
    rows = [(groups[edges[i][0]], groups[edges[i][1]]) for i in reps]
    return groups[:-1], outputs, rows, rounds


def walk(edges, state, word):
    for bit in word:
        state = edges[state][int(bit)]
    return state


def prefixes(edges):
    """Give a shortest word from the initial state to every completed state."""
    access = {0: ""}
    queue = deque([0])
    while queue:
        q = queue.popleft()
        for bit, child in enumerate(edges[q]):
            if child not in access:
                access[child] = access[q] + str(bit)
                queue.append(child)
    require(len(access) == len(edges), "A quotient state is unreachable.")
    return [access[q] for q in range(len(edges))]


def suffixes(labels, edges):
    """Resolve pairs by increasing distinguishing length, then cover them greedily."""
    pairs = set(combinations(range(len(labels)), 2))
    words = {(i, j): "" for i, j in pairs if labels[i] != labels[j]}
    while len(words) < len(pairs):
        layer = {}
        for i, j in sorted(pairs.difference(words)):
            for bit in (0, 1):
                target = tuple(sorted((edges[i][bit], edges[j][bit])))
                if target in words:
                    layer[i, j] = str(bit) + words[target]
                    break
        require(bool(layer), "Two completed states cannot be distinguished.")
        words.update(layer)

    # Candidate tests are shortest witnesses. The cover need not have minimum size.
    covers = {}
    for word in sorted(set(words.values())):
        column = [labels[walk(edges, i, word)] for i in range(len(edges))]
        covers[word] = {(i, j) for i, j in pairs if column[i] != column[j]}
    tests = []
    while pairs:
        best = min(covers, key=lambda w: (-len(covers[w] & pairs), len(w), w))
        require(bool(covers[best] & pairs), "A state pair has no test.")
        pairs.difference_update(covers.pop(best))
        tests.append(best)
    return tests


def verify(c: Certificate) -> None:
    """Check finite obligations separately from the file digest."""
    first = "a"
    for _ in range(c.depth):
        first = expand(first)
    require(c.windows[0] == first[:c.shift + 1] and c.project[0] == 0, "Wrong start.")
    require(len(c.raw) == len(c.project) == len(c.windows), "Window table size.")
    require(set(c.project) == set(range(c.live)), "Projection does not cover the live states.")
    require(c.labels[-1] is None and c.edges[-1] == (c.live, c.live), "Sink mismatch.")
    for q, word in enumerate(c.windows):
        state = c.project[q]
        image = expand(word)
        require(word[c.shift] == c.labels[state], "Wrong projected output.")
        for bit, r in enumerate(c.raw[q]):
            require((r is None) == (bit == 1 and word[0] == "c"), "Wrong missing edge.")
            if r is not None:
                require(c.windows[r] == image[bit:bit + c.shift + 1], "Window mismatch.")
                require(c.windows[r][0] == SUBST[word[0]][bit], "Wrong first letter.")
            target = c.live if r is None else c.project[r]
            require(target == c.edges[state][bit], "Projection does not respect an edge.")

    require(len(c.access) == len(c.tags) == len(c.edges) == c.live + 1, "State table size.")
    require(c.tags[-1] == 0 and len(set(c.tags)) == len(c.tags), "Nonunique signature.")
    for q, word in enumerate(c.access):
        require(walk(c.edges, 0, word) == q, "Invalid access word.")
        code = 0
        for test in reversed(c.tests):
            code = 4 * code + DIGIT[c.labels[walk(c.edges, q, test)]]
        require(code == c.tags[q], "Invalid recovery tag.")


def certificate(shift: int) -> Certificate:
    depth, windows, raw = windows_for(shift)
    project, labels, edges, rounds = minimize(windows, raw)
    access = prefixes(edges)
    tests = suffixes(labels, edges)
    tags = [sum(DIGIT[labels[walk(edges, q, word)]] * 4 ** j
                for j, word in enumerate(tests)) for q in range(len(edges))]
    c = Certificate(shift, depth, windows, raw, project, labels, edges, access, tests, tags, rounds)
    verify(c)
    return c


def lean_list(items) -> str:
    return "[" + ", ".join(items) + "]"


def bits(word: str) -> str:
    return lean_list("true" if x == "1" else "false" for x in word)


def rows(table, sink=None) -> str:
    def option(q):
        return "none" if q == sink else f"some {q}"

    return lean_list(f"({option(i)}, {option(j)})" for i, j in table)


def wrap(line: str) -> str:
    """Keep the historical 98-column layout, preferring complete pairs and lists."""
    chunks = []
    while len(line) > 98:
        end = max(line.rfind("), ", 0, 98), line.rfind("], ", 0, 98))
        cut = end + 2 if end >= 12 else line.rfind(", ", 0, 98) + 1
        if cut < 11:
            cut = line.rfind(" : List", 0, 98)
        require(cut >= 10 and line[cut] == " ", "No safe line break.")
        chunks.append(line[:cut])
        line = "      " + line[cut + 1:]
    return "\n".join(chunks + [line])


def render(c: Certificate) -> bytes:
    """The same Lean proof template is instantiated exactly once per selected shift."""
    k, w, n = c.shift, len(c.windows), c.live
    require(k in SHIFTS_41, "Unexpected shift.")
    def words(rows):
        return ",\n    ".join(lean_list(word) for word in rows)

    # Lean 4.36's compiler reaches the default recursion limit on the
    # 167-row literal for shift 82. The port of shift 81 uses the same split.
    if k in (81, 82):
        mid = w // 2
        lookup = f"""private def earlyWindows : List (List Letter) :=
  [{words(c.windows[:mid])}]

private def lateWindows : List (List Letter) :=
  [{words(c.windows[mid:])}]

private def windows (q : Fin {w}) : List Letter :=
  if q.val < {mid} then earlyWindows.getD q.val []
  else lateWindows.getD (q.val - {mid}) []"""
    else:
        lookup = f"""private def windows (q : Fin {w}) : List Letter :=
  ([{words(c.windows)}] : List (List Letter)).getD q.val []"""
    recovery = lean_list(f"({tag}, {q})" for q, tag in enumerate(c.tags[:-1]))
    text = f"""/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift {k}

This generated certificate maps {w} windows of length {k+1} to {n} live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift{k}
open Letter

{lookup}

private def rawRow (q : Fin {w}) : Option (Fin {w}) × Option (Fin {w}) :=
  {rows(c.raw)}.getD q.val (none, none)

private def row (q : Fin {n}) : Option (Fin {n}) × Option (Fin {n}) :=
  {rows(c.edges[:-1], n)}.getD q.val (none, none)

private def machine : Machine {n} where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := {lean_list(c.labels[:-1])}.getD q.val a

private def data : Windows {w} {n} where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := {lean_list(map(str, c.project))}.getD q.val 0
  depth := {c.depth}

private theorem consistent : Consistent data {k} where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin {n}) → List Bool
  | none => {bits(c.access[-1])}
  | some q => {lean_list(map(bits, c.access[:-1]))}.getD q.val []

private def tests : List (List Bool) := {lean_list(map(bits, c.tests))}

private def recover (tag : Nat) : Option (Fin {n}) :=
  (({recovery} : List (Nat × Fin {n})).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift {k} needs exactly {n} live states, with the undefined state excluded. -/
public theorem exact_count : Exact {k} {n} := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift{k}
"""
    return "\n".join(map(wrap, text.split("\n"))).encode("utf-8")


def generate(mode: int = 39):
    require(mode in (39, 41), "Choose mode 39 or 41.")
    shifts = SHIFTS if mode == 39 else SHIFTS_41
    expected = EXPECTED if mode == 39 else EXPECTED_41
    files, stats = {}, []
    for shift in shifts:
        c = certificate(shift)
        body = render(c)
        files[f"Shift{shift}.lean"] = body
        stats.append((shift, len(c.windows), sum(map(len, c.windows)), c.live,
                      len(c.tests), c.depth, c.rounds, body.count(b"\n"), len(body)))
    manifest = "".join(f"{sha256(files[name]).hexdigest()}  {name}\n"
                       for name in sorted(files)).encode("ascii")
    actual = sha256(manifest).hexdigest()
    require(len(files) == mode and actual == expected,
            f"Recomputed manifest {actual} differs from baseline {expected}.")
    return files, stats, manifest


def check_path(directory: Path) -> None:
    for p in (directory, *directory.parents):
        require(not p.is_symlink(), f"Refusing a symbolic link in the directory path: {p}")


def check(directory: Path, expected: dict[str, bytes]) -> None:
    check_path(directory)
    require(directory.is_dir(), f"Directory not found: {directory}")
    names = {p.name for p in directory.iterdir()
             if p.name.startswith("Shift") and p.name.endswith(".lean")}
    errors = [f"unexpected {n}" for n in sorted(names - expected.keys())]
    for name, body in expected.items():
        p = directory / name
        if name not in names:
            errors.append(f"missing {name}")
        elif p.is_symlink() or not p.is_file():
            errors.append(f"not a regular file: {name}")
        elif p.stat().st_size != len(body) or p.read_bytes() != body:
            errors.append(f"changed {name} (expected SHA-256 {sha256(body).hexdigest()})")
    require(not errors, "\n".join(errors))


def write(directory: Path, expected: dict[str, bytes]) -> None:
    check_path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    require(not any(directory.iterdir()), f"Output directory must be empty: {directory}")
    for name, body in expected.items():
        with (directory / name).open("xb") as out:
            out.write(body)
    check(directory, expected)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Rebuild or check a fixed set of Tribonacci shift certificates.",
        allow_abbrev=False,
    )
    parser.add_argument("--mode", choices=("39", "41"), default="39",
                        help="use the original 39 files (default) or add shifts 44 and 81")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output", type=Path, metavar="DIR",
                        help="write the selected files to a new or empty directory")
    action.add_argument("--check", type=Path, metavar="DIR",
                        help="compare Shift*.lean in place without writing")
    action.add_argument("--manifest", action="store_true",
                        help="print the sorted SHA-256 list")
    action.add_argument("--stats", action="store_true",
                        help="print the cost table as tab-separated values")
    args = parser.parse_args()
    try:
        files, stats, manifest = generate(int(args.mode))
        if args.manifest:
            sys.stdout.buffer.write(manifest)
        elif args.stats:
            print("shift\twindows\tletters\tlive\ttests\tdepth\trounds\tlines\tbytes")
            for record in stats:
                print(*record, sep="\t")
        else:
            if args.output is not None:
                write(args.output, files)
            else:
                check(args.check, files)
            print(f"Verified {len(files)} files. Manifest SHA-256 {sha256(manifest).hexdigest()}")
        return 0
    except (ReplayError, OSError) as error:
        print(f"Replay failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
