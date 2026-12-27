"""Literal path enumeration, with the endpoint counterexamples in Section 4."""

from itertools import product

from shared import require


def literal_labels(entries, j, t):
    labels = {}
    words = [word for word, _, _ in entries]
    tiles = ["0", "1", "2"]
    offsets = [seeds for _, seeds, _ in entries]
    replacement = str.maketrans({"0": "01", "1": "02", "2": "0"})
    for k in range(j):
        for x, tile in enumerate(tiles):
            names = {}
            for q, word in enumerate(words):
                start = offsets[q][0] + t
                stop = start + len(tile)
                require(0 <= start < stop <= len(word), "literal slice out of range")
                labels[k, x, q] = names.setdefault(word[start:stop], q)
        offsets = [(b, c, a + b + c) for a, b, c in offsets]
        tiles = [tile.translate(replacement) for tile in tiles]
        words = [word.translate(replacement) for word in words]
    return labels


def enumerate_paths(entries, j, b, t):
    """Follow each digit path and all its suffixes, preserving endpoint pairs."""
    require(j >= 2 * b > 0, "invalid split")
    labels = literal_labels(entries, j, t)
    starts = (0, 1, 3)

    def extend(x, rows):
        # The new suffix starts in the type before the added digit.
        for digit in range(2 if x < 2 else 1):
            targets = tuple(entries[q][2][digit] for q in rows + (starts[x],))
            yield digit, x + 1 if digit else 0, targets

    def profile(x, rows):
        return tuple(labels[j - 1 - i, x, q] for i, q in enumerate(reversed(rows)))

    def parent_paths(x, rows=()):
        if len(rows) == j - b:
            yield from endings(x, rows, (), profile(x, rows), x)
        else:
            for _, child, targets in extend(x, rows):
                yield from parent_paths(child, targets)

    def endings(x, rows, low, parent_word, y):
        if len(low) == b:
            word = profile(x, rows)
            key = (parent_word, y, x, word[:b])
            yield key, low, (word[b:j - b], word[j - b:])
        else:
            for digit, child, targets in extend(x, rows):
                yield from endings(child, targets, low + (digit,), parent_word, y)

    groups = {}
    total = 0
    for start_type in range(3):
        for key, low, pair in parent_paths(start_type):
            choices = groups.setdefault(key, {})
            require(choices.setdefault(low, pair) == pair, "inconsistent low word")
            total += 1
    exact, mixed, first = set(), set(), set()
    for (_, _, x, prefix), choices in groups.items():
        pairs = set(choices.values())
        exact.update((x, prefix, w, z) for w, z in pairs)
        crosses = product({w for w, _ in pairs}, {z for _, z in pairs})
        mixed.update((x, prefix, w, z) for w, z in crosses)
        first.add((x, prefix, *choices[min(choices)]))
    require(first <= exact <= mixed, "endpoint sets out of order")
    return [len(exact), len(mixed), len(first)], total


def compare_count(actual, expected):
    require(actual == expected, "wrong live count")


def check(entries, weights, live, series):
    # With b=1 the split is just an enumeration aid. No stability bound is used.
    overlap = []
    for j in range(4, 12):
        for t in ((-1, 0, 1) if j <= 7 else (0,)):
            values, total = enumerate_paths(entries, j, 1, t)
            compare_count(values[0], live[weights[j] + t])
            if j >= 6:
                compare_count(values[0], series[t][j - 6])
            if j == 6:
                require(total == 105, "raw path count")
            overlap.append([j, t, total, values[0]])

    examples = []
    for j, b, t, expected in [(13, 6, 0, [339, 342, 305]), (15, 7, 2, [549, 555, 434])]:
        values, total = enumerate_paths(entries, j, b, t)
        require(values == expected, f"endpoint example at j={j}")
        compare_count(values[0], live[weights[j] + t])
        examples.append([j, b, t, total, *values])
    return overlap, examples
