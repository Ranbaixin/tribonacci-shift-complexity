"""Run in-memory rejection controls for the finite computations."""
from copy import deepcopy
from io import BytesIO
import json
from pathlib import Path
import sys

if not sys.flags.isolated:
    raise SystemExit("Use python3 -IB controls.py")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify
import cap5


def rejects(check, why):
    try:
        check()
    except ValueError as e:
        if str(e) == why:
            return
        raise
    raise RuntimeError("expected rejection: " + why)


def control():
    raw = (Path(__file__).with_name("certificate.ndjson")).read_bytes()
    info = verify.verify(BytesIO(raw))
    if info["max_length"] != 12:
        raise RuntimeError("unexpected witness bound")
    first, rest = raw.split(b"\n", 1)

    def edit(col, new, why):
        row = json.loads(first)
        row[col] = new
        corrupt = json.dumps(row).encode() + b"\n" + rest
        rejects(lambda: verify.verify(BytesIO(corrupt)), why)

    a, b = "0" * 14, "0" * 13 + "1"
    edit(0, 1, "shift order")
    edit(1, [a], "wrong number of states")
    edit(1, [a, a], "duplicate prefix")
    edit(1, [a, "1"], "bad prefix")
    edit(1, [a, "0" * 12 + "11"], "illegal concatenation")
    edit(1, [a, "0" * 12 + "10"], "failed separation")
    edit(2, [], "incomplete pair table")
    edit(2, ["z"], "bad suffix")
    if json.loads(first)[1] != [a, b]:
        raise RuntimeError("unexpected zero-shift selection")
    edit(2, ["1"], "illegal concatenation")
    rejects(lambda: verify.verify(BytesIO(raw[:-1])), "short or missing row")
    rejects(lambda: verify.verify(BytesIO(raw + b"X")), "extra data")
    bad = ((0, 0, 0),) * 3
    rejects(lambda: cap5.factors(bad), "wrong obstructions")
    rows = deepcopy(cap5.DELETIONS)
    try:
        cap5.DELETIONS[(1, 1)] = "00 00 00 00 00 00"
        rejects(cap5.factors, "incorrect deletion witness")
    finally:
        cap5.DELETIONS = rows
    print("Rejected eleven certificate corruptions and two block corruptions.")


if __name__ == "__main__":
    control()
