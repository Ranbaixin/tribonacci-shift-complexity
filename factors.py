"""Direct reachable-factor control, independent of the appendix table."""

from itertools import product

from shared import classes, require

RENAME = str.maketrans("012", "abc")
EXTRA = (274, 504, 927, 1705, 3136, 10611)


def expand(word):
    # Rename the input first so that the three substitutions are simultaneous.
    return word.translate(RENAME).replace("a", "01").replace("b", "02").replace("c", "0")


def factor_graph(prefix):
    """Store literal length-(h+1) factors. Missing arrows are marked -1."""
    words = [prefix]
    index = {prefix: 0}
    edges, endpoints = [], []
    for word in words:
        image = expand(word)
        children = [-1, -1]
        for digit in range(1 if word[0] == "2" else 2):
            target = image[digit:digit + len(word)]
            require(len(target) == len(prefix), "short successor factor")
            if target not in index:
                index[target] = len(words)
                words.append(target)
            children[digit] = index[target]
        edges.append(tuple(children))
        endpoints.append((word[0], word[-1]))
    return edges, endpoints


def minimize(edges, endpoints, cutoff):
    """Compare He's endpoint signatures with output-only Moore refinement."""
    def refine(output, partition):
        return classes((value, partition[a], partition[b] if b >= 0 else -1)
                       for value, (a, b) in zip(output, edges, strict=True))

    signatures = classes(endpoints)
    for _ in range(cutoff):
        signatures = refine(endpoints, signatures)
    require(refine(endpoints, signatures) == signatures, "signature cutoff")

    outputs = [last for _, last in endpoints]
    partition = classes(outputs)
    while True:
        updated = refine(outputs, partition)
        if updated == partition:
            break
        partition = updated
    require(signatures == partition, "factor partitions disagree")
    model = [None] * (1 + max(partition))
    for group, (a, b), value in zip(partition, edges, outputs, strict=True):
        row = (partition[a], partition[b] if b >= 0 else -1, value)
        require(model[group] in (None, row), "unstable quotient row")
        model[group] = row
    return model


def history_depth(model, h, weights):
    expected = 2 + next(k for k in range(len(weights)) if sum(weights[:k]) >= h)
    current = {frozenset(range(len(model)))}
    depth = 0
    while any(len(group) > 1 for group in current):
        current = {frozenset(model[q][b] for q in group if model[q][b] >= 0)
                   for b in range(2) for group in current if len(group) > 1}
        depth += 1
        require(depth <= expected, f"history too long at h={h}")
    require(depth == expected, f"history too short at h={h}")
    return depth


def run(model, word):
    state = 0
    for digit in word:
        state = model[state][int(digit)]
        require(state >= 0, "undefined test word")
    return state


def leaf_counts(model):
    words = map("".join, product("01", repeat=8))
    records = {w[::-1]: run(model, w) for w in words if "111" not in w}
    require(len(set(records.values())) == len(model), "short words miss quotient states")

    def leaves(prefix, colour):
        values = {colour(q) for word, q in records.items() if word.startswith(prefix)}
        if len(values) <= 1:
            return len(values)
        return leaves(prefix + "0", colour) + leaves(prefix + "1", colour)

    return [leaves("", lambda q: model[q][2]), leaves("", lambda q: q)]


def compute():
    prefix = "0"
    weights = [1]
    while len(prefix) <= max(EXTRA):
        prefix = expand(prefix)
        weights.append(len(prefix))
    rows, live = [], {}
    for h in [*range(161), *EXTRA]:
        cutoff = next(k for k, w in enumerate(weights) if w >= h + 1)
        edges, endpoints = factor_graph(prefix[:h + 1])
        model = minimize(edges, endpoints, cutoff)
        live[h] = len(model)
        result = [h, cutoff, len(edges), len(model)]
        if h <= 160:
            result.append(history_depth(model, h, weights))
        if h in (43, 44, 45):
            result.extend(leaf_counts(model))
        if h == 8:
            letters = [model[run(model, word)][2] for word in ("10110", "110110")]
            require(letters == ["2", "0"], "shift-eight outputs")
        rows.append(result)
    examples = [[row[5], row[3], row[6]] for row in rows[43:46]]
    require(examples == [[51, 55, 66], [51, 44, 65], [52, 55, 68]], "leaf table")
    require([rows[44][1], rows[44][4]] == [7, 8], "two depths at shift 44")
    require([live[h] for h in (13, 14)] == [25, 23], "earlier small shifts")
    require([live[h] for h in EXTRA[-3:]] == [243, 339, 549], "large factor examples")
    return weights, live, rows, examples
