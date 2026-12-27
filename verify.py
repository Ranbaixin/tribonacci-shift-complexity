"""Structural and coverage checks for the two *finite* reports.

These checks catch damaged or mislabelled summaries. Run the C++ experiments
as well to regenerate every number in the reports.
"""
import csv
import hashlib
import io
from pathlib import Path


ROOT = Path(__file__).resolve().parent
PAIR = "2784cc552c84c13c1576793b24dd1a822e8a4f506361c1c594a316f673309c96"
ALIGNED = "8cc499ad142320982d766c83d75c5dcc4f6dde5b48d20b957bc2549aeee4578c"


def check(ok, label):
    if not ok:
        raise ValueError(label)


def pairs(raw):
    lines = list(csv.reader(io.StringIO(raw.decode("ascii"))))
    check(lines[0] == "base states table short_checks reachable arcs".split(), "pair header")
    cases = [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]
    keys = [(k, m, i) for k, m in cases for i in range(m ** (k*m - 1))]
    check(len(keys) == 285 and len(lines) == len(keys)+1, "table count")
    reached = arcs = short = 0
    for expected, row in zip(keys, lines[1:]):
        k, m, table, n, count, out = map(int, row)
        check((k, m, table) == expected, "wrong table")
        check(n == (0 if m == 1 else k**6), "short coverage")
        check(count > 0 and out == count * k**3, "arc count")
        reached += count
        arcs += out
        short += n
    check((short, reached, arcs) == (39392, 1967149, 16131081), "pair totals")
    check(hashlib.sha256(raw).hexdigest() == PAIR, "pair checksum")


def aligned(raw):
    lines = list(csv.reader(io.StringIO(raw.decode("ascii")), delimiter="\t"))
    check(len(lines) == 16, "section sizes")
    check(lines[0] == "sample k m s d A B C H V".split(), "sample header")
    seen = set()
    for key, *row in lines[1:11]:
        k, m, s, d, a, b, c, h, v = map(int, row)
        check((key, k) not in seen, "duplicate sample")
        seen.add((key, k))
        check(0 < d and 0 <= s < s+d <= 60, "orbit parameters")
        check(1 <= c <= m*m and c <= h <= (s+d)*c and 1 <= v <= h, "projection")
        check((a, b) == (1+c+v, 1+s+d+h), "state counts")
    check(lines[11] == "m zero_loop_tables reachable_tables labelled maxA maxB simultaneous_at_4".split(),
          "enumeration header")
    for m, line in enumerate(lines[12:], 1):
        n, tables, reach, count, a, b = map(int, line[:-1])
        check(n == m and tables == n**(2*n-1), "generators")
        check(0 < reach <= tables and count == reach * 2**m, "labellings")
        if n == 4:
            check((a, b, line[-1]) == (28, 137, "48"), "four states")
        else:
            check(line[-1] == "-", "unused joint count")
    check(hashlib.sha256(raw).hexdigest() == ALIGNED, "aligned checksum")


if __name__ == "__main__":
    pairs((ROOT/"pair.csv").read_bytes())
    aligned((ROOT/"aligned.tsv").read_bytes())
    print("Both reports match their fixed dimensions, totals and checksums.")
