"""Read a finite common-suffix certificate stream. Independent of its generator."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt
import sys


def require(ok, claim):
    if not ok:
        raise ValueError(claim)


def prediction(n):
    if n <= 1:
        return n + 2
    weights = [1, 2]
    while weights[-1] <= n:
        weights.append(weights[-2] + weights[-1])
    k = len(weights) - 1
    gap = weights[-1] - 1 - n
    low = k
    for i in range(k - 1, -1, -1):
        if weights[i] <= gap:
            gap -= weights[i]
            low = i + 2
    require(gap == 0, "unrepresented gap")
    return k + low


def value(word):
    # Track the current value and the value after appending zero.
    require("11" not in word, "illegal concatenation")
    a, b = 0, 0
    for bit in word:
        d = int(bit)
        a, b = b + d, a + b + 2 * d
    return a


def floor_alpha(m):
    # m > 0, so m*sqrt(5) lies strictly between consecutive integers.
    return (3 * m - isqrt(5 * m * m) - 1) // 2


def output(shift, word):
    i = value(word) + shift
    return floor_alpha(i + 2) - floor_alpha(i + 1)


def verify(data):
    hist = Counter()
    h = sha256()
    for shift in range(513):
        raw = data.readline(16384)
        require(raw and raw.endswith(b"\n"), "short or missing row")
        h.update(raw)
        s, prefixes, tests = json.loads(raw)
        require(type(s) is int and s == shift, "shift order")
        require(type(prefixes) is list and len(prefixes) == prediction(s), "wrong number of states")
        require(type(tests) is list and 2 * len(tests) == len(prefixes) * (len(prefixes) - 1),
                "incomplete pair table")
        for u in prefixes:
            require(type(u) is str and len(u) == 14 and set(u) <= {"0", "1"}, "bad prefix")
        require(len(set(prefixes)) == len(prefixes), "duplicate prefix")
        for (u, v), w in zip(combinations(prefixes, 2), tests):
            require(type(w) is str and len(w) <= 14 and set(w) <= {"0", "1"}, "bad suffix")
            require(output(s, u + w) != output(s, v + w), "failed separation")
            hist[len(w)] += 1
    require(not data.read(1), "extra data")
    require(sum(hist.values()) == 53372, "pair total")
    return dict(shifts=513, pairs=sum(hist.values()), max_length=max(hist),
                by_length=dict(sorted(hist.items())), sha256=h.hexdigest())


if __name__ == "__main__":
    print(json.dumps(verify(sys.stdin.buffer), separators=(",", ":")))
