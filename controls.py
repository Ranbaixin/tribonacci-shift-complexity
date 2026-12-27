"""Reject corrupted reports with a specific reason for each case."""
import sys
from pathlib import Path

if not sys.flags.isolated:
    raise SystemExit("Use python3 -IB controls.py")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify


def reject(test, before, after, reason, data):
    changed = data.replace(before, after, 1)
    verify.check(data != changed, "control did not change input")
    try:
        test(changed)
    except ValueError as error:
        if str(error) == reason:
            return
        raise
    raise RuntimeError("undetected corruption: " + reason)


if __name__ == "__main__":
    pairs = (verify.ROOT/"pair.csv").read_bytes()
    orders = (verify.ROOT/"aligned.tsv").read_bytes()
    verify.pairs(pairs)
    verify.aligned(orders)
    for old, new, message in (
        (b"base,", b"size,", "pair header"),
        (b"2,1,0,0,3,24\n", b"", "table count"),
        (b"2,2,1,64", b"2,2,0,64", "wrong table"),
        (b"2,2,0,64", b"2,2,0,63", "short coverage"),
        (b"3,24\n", b"3,23\n", "arc count"),
        (b"3,24\n", b"2,16\n", "pair totals"),
        (b"2,2,1,64", b"2,2,01,64", "pair checksum"),
    ):
        reject(verify.pairs, old, new, message, pairs)
    for old, new, message in (
        (b"sample", b"test", "sample header"),
        (b"10\t3\t23", b"10\t2\t23", "duplicate sample"),
        (b"4\t30\t613", b"4\t0\t613", "orbit parameters"),
        (b"529\t17986", b"530\t17986", "projection"),
        (b"613\t18021", b"614\t18021", "state counts"),
        (b"zero_loop", b"zero", "enumeration header"),
        (b"16384\t", b"16383\t", "generators"),
        (b"78336\t", b"78335\t", "labellings"),
        (b"137\t48", b"137\t47", "four states"),
        (b"3\t-\n", b"3\t1\n", "unused joint count"),
    ):
        reject(verify.aligned, old, new, message, orders)
    print("Seven pair and ten aligned table corruption checks passed.")
