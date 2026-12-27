"""Second implementation of the six middle graphs and their signed rows.

Begin with the original row alphabet. Name classes by the first original
row, split parent buckets, and sum ordinary nonnegative powers of M.
"""

from collections import defaultdict
import re

from shared import require

# Each forward entry is a list of (child type, input digit).
FORWARD = (((0, 0), (1, 1)), ((0, 0), (2, 1)), ((0, 0),))
INITIAL = (0, 1, 3)
UNDEFINED = 255  # distinct from every row name 0 through 29


def parse(text):
    entries = []
    for line in text.splitlines()[1130:1160]:
        fields = [field.strip() for field in line.split("&")]
        require(len(fields) == 7 and int(fields[0]) == len(entries), "appendix fields")
        entries.append((fields[1], tuple(map(int, fields[2].split(","))),
                        tuple(map(int, fields[3:5]))))
    require(len(entries) == 30, "incomplete row alphabet")
    return entries


def printed_polynomial(text):
    indices, values = text.splitlines()[1176].split("=")
    powers = list(map(int, re.findall(r"\d+", indices)))
    coefficients = list(map(int, re.findall(r"-?\d+", values)))
    polynomial = dict(zip(powers, coefficients, strict=True))
    require(len(polynomial) == 8 and polynomial.get(17) == -1, "printed coefficients")
    return polynomial


def labels(entries, epsilon):
    parts = [[word[seed[0] + epsilon] for word, seed, _ in entries] for _ in range(3)]
    for _ in range(7):
        previous = parts
        parts = []
        for choices in FORWARD:
            names, row_labels = {}, []
            for q, (_, _, children) in enumerate(entries):
                signature = tuple(previous[y][children[d]] for y, d in choices)
                row_labels.append(names.setdefault(signature, q))
            parts.append(row_labels)
    require(parts == previous, "depths six and seven disagree")
    return parts


def legal_rows(entries):
    queue = list(enumerate(INITIAL))
    for x, q in queue:
        for y, digit in FORWARD[x]:
            item = (y, entries[q][2][digit])
            if item not in queue:
                queue.append(item)
    fibres = [sorted(q for y, q in queue if y == x) for x in range(3)]
    require(list(map(len, fibres)) == [18, 11, 8], "raw legal fibres")
    return fibres


def subsets(roots, step):
    """Represent subsets by sorted tuples. Union successors of one label."""
    queue = list(roots)
    number = {item: i for i, item in enumerate(queue)}
    require(len(number) == len(queue), "duplicate raw starts")
    rows = []
    for state in queue:
        targets = {}
        for item in state:
            for name, successor in step(item):
                targets.setdefault(name, set()).add(successor)
        row = []
        for name in sorted(targets):
            key = tuple(sorted(targets[name]))
            if key not in number:
                number[key] = len(queue)
                queue.append(key)
            row.append((name, number[key]))
        require(row, "missing raw successor")
        rows.append(row)
    return queue, rows


def quotient(rows):
    blocks = [list(range(len(rows)))]
    ids = [0] * len(rows)
    while True:
        splits = []
        for block in blocks:
            buckets = {}
            for state in block:
                trace = tuple((name, ids[child]) for name, child in rows[state])
                buckets.setdefault(trace, []).append(state)
            splits.extend(buckets.values())
        if len(splits) == len(blocks):
            break
        blocks = splits
        for i, block in enumerate(blocks):
            for state in block:
                ids[state] = i
    require(ids[0] == 0, "lost initial parent class")
    return [[(name, ids[child]) for name, child in rows[group[0]]] for group in blocks]


def raw_parents(entries, fibres, epsilon):
    observations = labels(entries, epsilon)
    incoming = [[], [], []]
    for x, choices in enumerate(FORWARD):
        for y, digit in choices:
            indices = [fibres[y].index(entries[q][2][digit]) for q in fibres[x]]
            incoming[y].append((x, indices))

    def reverse(item):
        y, mapping = item
        for p, route in incoming[y]:
            composed = tuple(mapping[j] for j in route)
            yield composed[fibres[p].index(INITIAL[p])], (p, composed)

    roots, parents = [], []
    for x in range(3):
        start = (x, tuple(observations[x][q] for q in fibres[x]))
        states, edges = subsets([(start,)], reverse)
        parents.append(quotient(edges))
        starts = []
        for state in states:
            triples = []
            for y, mapping in state:
                # A partial map on all 30 row names. Populate it only here,
                # after the search on the original alphabet is complete.
                phi = [UNDEFINED] * len(entries)
                for value, q in zip(mapping, fibres[y], strict=True):
                    key = observations[y][q]
                    require(phi[key] in (UNDEFINED, value), "ambiguous endpoint")
                    phi[key] = value
                triples.append((y, bytes(phi), 0))
            starts.append(tuple(sorted(triples)))
        roots.append(starts)
    return roots, parents, observations


def raw_graph(parents, roots):
    def advance(item):
        y, phi, index = item
        for name, target in parents[y][index]:
            require(phi[name] != UNDEFINED, "undefined endpoint")
            yield phi[name], (y, phi, target)

    _, edges = subsets(roots, advance)
    return edges


def powers(edges, count, polynomial):
    """Add the contributions of e M^k for k=0,...,54 at two exponents."""
    graph = [[q for _, q in row] for row in edges]
    failures = []
    rejected = 0
    for origin in range(count):
        mass = {origin: 1}
        sums = {53: defaultdict(int), 54: defaultdict(int)}
        omitted = defaultdict(int)
        for k in range(55):
            for step in sums:
                degree = step - k
                if degree in polynomial:
                    for q, value in mass.items():
                        term = polynomial[degree] * value
                        sums[step][q] += term
                        if step == 54 and degree != 17:
                            omitted[q] += term
            if k < 54:
                out = defaultdict(int)
                for q, value in mass.items():
                    for target in graph[q]:
                        out[target] += value
                mass = out
        require(not any(sums[54].values()), f"direct step 54 for start {origin}")
        require(any(omitted.values()), f"lost p17 control for start {origin}")
        rejected += 1
        row = sorted((q, v) for q, v in sums[53].items() if v)
        if row:
            require(len(row) == 4 and all(abs(v) == 1 for _, v in row), "step 53 support")
            failures.append([origin, row])
    return failures, rejected


def relabel(edges, fibre, observations):
    """Only after arithmetic, use the first occurrence within the final fibre."""
    rank = {}
    for q in fibre:
        rank.setdefault(observations[q], len(rank))
    return [tuple((rank[name], target) for name, target in row) for row in edges]
