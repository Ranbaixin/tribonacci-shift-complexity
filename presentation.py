"""Appendix A, the legal fibres, and the depth comparisons in Sections 3–5."""

from dataclasses import dataclass
from functools import cache
from itertools import combinations
import re

from shared import CheckError, classes, require

TYPES = range(3)
STARTS = (0, 1, 3)
# For each child type, list the legal (parent type, digit) pairs.
INCOMING = (((0, 0), (1, 0), (2, 0)), ((0, 1),), ((1, 1),))
SUBSTITUTION = str.maketrans({"0": "01", "1": "02", "2": "0"})


@dataclass(frozen=True)
class Row:
    word: str
    seeds: tuple
    children: tuple
    skips: tuple

    def position(self, depth):
        a, b, c = self.seeds
        for _ in range(depth):
            a, b, c = b, c, a + b + c
        return a


def parse(text):
    pattern = (r"^ *(\d+) & ([012]{5}) & (\d), (\d), (\d) & "
               r"(\d+) & (\d+) & ([012]+|-) & ([012]+|-) \\\\$")
    rows = []
    for entry in re.findall(pattern, text, re.MULTILINE):
        require(int(entry[0]) == len(rows), "wrong appendix row number")
        skips = tuple("" if s == "-" else s for s in entry[7:])
        rows.append(Row(entry[1], tuple(map(int, entry[2:5])),
                        tuple(map(int, entry[5:7])), skips))
    require(len(rows) == 30, "expected 30 appendix rows")
    return rows


@cache
def expand(word, depth):
    for _ in range(depth):
        word = word.translate(SUBSTITUTION)
    return word


def weight(k):
    return len(expand("0", k))


def partial_sum(k):
    return sum(map(weight, range(k)))


def check_rows(rows, starts):
    for x, q in enumerate(starts):
        require(rows[q].word[0] == str(x), "wrong start type")
        require(rows[q].seeds == (1, 2, 4), "wrong start seeds")
    for q, row in enumerate(rows):
        for digit, (target, skip) in enumerate(zip(row.children, row.skips, strict=True)):
            require(0 <= target < len(rows), "out-of-range successor")
            prefix = skip + rows[target].word
            require(expand(row.word, 1).startswith(prefix), f"prefix at {q}/{digit}")
            for k in range(3):
                left = row.position(k + 1) + digit * weight(k)
                right = len(expand(skip, k)) + rows[target].position(k)
                require(left == right, f"seed identity at {q}/{digit}/{k}")


def closure(rows, starts):
    fibres = [{q} for q in starts]
    while True:
        before = sum(map(len, fibres))
        for child, parents in enumerate(INCOMING):
            for parent, digit in parents:
                fibres[child].update({rows[q].children[digit] for q in fibres[parent]})
        if sum(map(len, fibres)) == before:
            return tuple(tuple(sorted(group)) for group in fibres)


def observe(row, x, k, t):
    word = expand(row.word, k)
    start = row.position(k) + t
    stop = start + len(expand(str(x), k))
    require(0 <= start < stop <= len(word), "slice exceeds its word")
    return word[start:stop]


def partitions(rows, t):
    """Return levels 0 through the first stable level, inclusive."""
    first = classes(observe(row, 0, 0, t) for row in rows)
    levels = [(first,) * 3]
    for k in range(1, 16):
        previous = levels[-1]

        def label(row, x):
            a, b = row.children
            return (previous[0][a], previous[x + 1][b] if x < 2 else -1)

        current = tuple(classes(label(row, x) for row in rows) for x in TYPES)
        if len(rows) == 30:
            for x in TYPES:
                literal = classes(observe(row, x, k, t) for row in rows)
                require(current[x] == literal, "paired and literal labels disagree")
        if current == previous:
            return levels
        levels.append(current)
    raise CheckError("no stable depth within the replay bound")


def stability(rows, fibres):
    """Check the seeds of the four pair cases, without extrapolation."""
    tails, suffixes = [], []
    for row in rows:
        word = expand(row.word, 3)
        cut = row.position(3)
        left, right = word[:cut], word[cut:]
        suffix = left[-2:] if left.endswith("2") else left[-1]
        require(suffix in ("0", "1", "02"), "unexpected left suffix")
        for k in range(3):
            require(len(expand(left, k)) == row.position(k + 3), "left cut")
        tails.append(right)
        suffixes.append(suffix)
        for m in (3, 4, 5):
            require(len(expand(suffix, m)) >= partial_sum(m - 1) + 3, "left coverage")
            needed = weight(m + 3) + partial_sum(m) + 2
            require(len(expand(right, m)) >= needed, "right coverage")
            require(weight(m + 1) >= partial_sum(m) + 3, "minimum length")

    counts = []
    for x in TYPES:
        tally = [0] * 4
        for i, j in combinations(fibres[x], 2):
            u, v = tails[i], tails[j]
            if u.startswith(v) or v.startswith(u):
                tally[0] += 1
                continue
            common = u[:next(k for k, pair in enumerate(zip(u, v)) if pair[0] != pair[1])]
            gaps = {m: len(expand(common, m)) + partial_sum(m) - len(expand(str(x), m + 3))
                    for m in (3, 4, 5)}
            if all(g >= partial_sum(m) for m, g in gaps.items()):
                tally[1] += 1
            elif suffixes[i] != suffixes[j] and max(gaps.values()) <= -2:
                tally[2] += 1
            elif all(g <= -partial_sum(m - 1) - 3 for m, g in gaps.items()):
                tally[3] += 1
            else:
                raise CheckError(f"unclassified pair {x}/{i}/{j}")
        counts.append(tally)
    require(list(map(sum, zip(*counts))) == [13, 59, 96, 68], "pair counts")
    return counts


def extended(rows):
    """Retain (original row, 19-letter prefix) even for unrestricted digits."""
    keys = [(q, rows[q].word.ljust(19, "0")) for q in STARTS]
    index = {key: i for i, key in enumerate(keys)}
    longer = []
    for q, word in keys:
        row = rows[q]
        require(word.startswith(row.word), "lost a five-letter prefix")
        image = expand(word, 1)
        children = []
        for child, skip in zip(row.children, row.skips, strict=True):
            segment = image[len(skip):len(skip) + 19]
            require(len(segment) == 19, "short extension")
            key = (child, segment)
            if key not in index:
                index[key] = len(keys)
                keys.append(key)
            children.append(index[key])
        longer.append(Row(word, row.seeds, tuple(children), row.skips))

    starts = (0, 1, 2)  # indices of the three padded pairs
    check_rows(longer, starts)
    require(max(row.seeds[0] for row in longer) == 2, "extension coordinate")
    fibres = closure(longer, starts)
    sets = list(map(set, fibres))
    sizes = [len(keys), len(set.union(*sets)), list(map(len, sets)),
             [len(a & b) for a, b in combinations(sets, 2)], len(set.intersection(*sets))]
    require(sizes == [84, 81, [49, 31, 22], [9, 8, 7], 3], "extension sizes")
    return longer, starts, fibres, sizes
