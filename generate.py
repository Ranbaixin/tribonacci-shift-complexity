"""Regenerate finite common-suffix witnesses for the Fibonacci word."""
from itertools import combinations
from json import dumps
from sys import stdout

WIDTH = 14
LAST_SHIFT = 512


def words_by_length():
    rows = [[""]]
    for _ in range(WIDTH):
        rows.append([v + b for v in rows[-1] for b in "01" if not (v.endswith("1") and b == "1")])
    return rows


def cuts(prefixes, width):
    # Lexicographic order on all legal words of a fixed width is numerical order.
    # For each prefix rank record the rank that appending width zeros gives.
    counts = [1, 2]
    for _ in range(2 * WIDTH):
        counts.append(sum(counts[-2:]))
    assert len(prefixes) == counts[WIDTH]
    return [sum(counts[index + width] for index, bit in enumerate(reversed(word)) if bit == "1")
            for word in prefixes]


def sample(last):
    a, b = b"0", b"01"
    while len(b) <= last:
        a, b = b, b + a
    return b


def select(text, shift, words, offsets):
    # Every suffix in the first signature works after either last digit.
    # Zero-final prefixes admit the second signature as well.
    groups = {}
    for rank, word in enumerate(words[-1]):
        common = []
        extra = []
        for d, row in enumerate(words):
            start = shift + offsets[d][rank]
            split = start + len(words[d - 1]) if d else start + 1
            common.append(text[start:split])
            if word.endswith("0") and d:
                extra.append(text[split:start + len(row)])
        same = groups.setdefault(b"".join(common), {})
        if word.endswith("0"):
            same.setdefault(b"".join(extra), rank)
        else:
            same.setdefault(None, rank)
    chosen = []
    for group in groups.values():
        if len(group) > 1:
            group.pop(None, None)
        chosen.extend(group.values())
    return sorted(chosen)


def separator(text, shift, words, offsets, a, b):
    zero_only = any(words[-1][x].endswith("1") for x in (a, b))
    for d, row in enumerate(words):
        n = len(words[d - 1]) if d and zero_only else len(row)
        u, v = shift + offsets[d][a], shift + offsets[d][b]
        if text[u:u+n] != text[v:v+n]:
            return row[next(i for i in range(n) if text[u+i] != text[v+i])]
    raise RuntimeError("no common legal separator")


def certificates():
    levels = words_by_length()
    offsets = [cuts(levels[-1], d) for d in range(WIDTH + 1)]
    text = sample(LAST_SHIFT + offsets[-1][-1] + len(levels[-1]))
    for s in range(LAST_SHIFT + 1):
        ids = select(text, s, levels, offsets)
        tails = [separator(text, s, levels, offsets, a, b) for a, b in combinations(ids, 2)]
        yield [s, [levels[-1][i] for i in ids], tails]


if __name__ == "__main__":
    for item in certificates():
        stdout.write(dumps(item, separators=(",", ":")) + "\n")
