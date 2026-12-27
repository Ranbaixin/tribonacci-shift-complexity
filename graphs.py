"""Reverse graphs for columns and the compressed implementation of Section 4."""

from collections import defaultdict
from functools import lru_cache

from presentation import INCOMING, STARTS, TYPES, extended, observe, partitions
from shared import classes, require


def coefficients():
    """P(z) = (1-z^3)^2 (1-2z^3-z^8-z^11), in ascending powers."""
    result = [1, 0, 0, -2, 0, 0, 0, 0, -1, 0, 0, -1]
    for _ in range(2):
        result = [a - b for a, b in zip(result + [0] * 3, [0] * 3 + result)]
    return result


def explore(starts, outgoing):
    """Number distinct subsets in BFS order, visiting labels in ascending order."""
    states, depths, edges = [], [], []
    index = {}

    def intern(item, depth):
        if item not in index:
            index[item] = len(states)
            states.append(item)
            depths.append(depth)
        return index[item]

    for i, start in enumerate(starts):
        require(intern(start, 0) == i, "merged two designated starts")
    for i, state in enumerate(states):
        row = tuple((key, intern(frozenset(target), depths[i] + 1))
                    for key, target in sorted(outgoing(state).items()))
        require(row, "empty outgoing row")
        edges.append(row)
    return states, edges, depths


def column(rows, starts, fibres, levels, x, *, neighbour):
    """Compute one type's contribution up to j=96.

    An array entry is the code of a tuple of labels at all depths.
    A stable step reads the last label. Terminal steps read earlier labels.
    """
    labels = list(zip(*(level[x] for level in levels)))
    codes = classes(labels)
    legend = dict(zip(codes, labels))
    routes = []
    for y in TYPES:
        incoming = []
        for p, digit in INCOMING[y]:
            route = tuple(fibres[y].index(rows[q].children[digit]) for q in fibres[p])
            incoming.append((p, route, fibres[p].index(starts[p])))
        routes.append(incoming)

    # Intern single (type, array) pairs first. Their predecessors are the
    # same at every depth, only the output component changes. Subsets can
    # then store integer indices and share the labelled predecessor lists.
    maps = [(x, bytes(codes[q] for q in fibres[x]))]
    number = {maps[0]: 0}
    transitions = []
    for y, mapping in maps:
        arcs = []
        for p, route, start in routes[y]:
            composed = bytes(map(mapping.__getitem__, route))
            pair = (p, composed)
            if pair not in number:
                number[pair] = len(maps)
                maps.append(pair)
            arcs.append((legend[composed[start]], number[pair]))
        transitions.append(arcs)

    def step(state, depth=-1):
        groups = defaultdict(set)
        for index in state:
            for output, target in transitions[index]:
                groups[output[depth]].add(target)
        return groups

    @lru_cache(maxsize=18000)
    def finish(state, depth):
        if depth < 0:
            return 1
        return sum(finish(frozenset(target), depth - 1)
                   for target in step(state, depth).values())

    root = frozenset([0])
    states, edges, depths = explore([root], step)
    graph = [tuple(j for _, j in row) for row in edges]  # preserve repeated targets
    stable = len(levels) - 1
    terminal = [finish(state, stable - 1) for state in states]
    finish.cache_clear()
    require(min(terminal) > 0, "empty terminal contribution")

    def multiply(values):
        return [sum(values[j] for j in row) for row in graph]

    # For neighbours all labels above the stable depth repeat. Use six
    # terminal steps even for offsets where stability occurs before six.
    keep = 6 if neighbour else stable
    require(stable <= keep <= 80, "invalid terminal depth")
    for _ in range(keep - stable):
        terminal = multiply(terminal)
    peak = max(terminal)
    metrics = (len(states), peak, depths[terminal.index(peak)])

    current = terminal
    terms, columns = [], []
    for k in range(97 - keep):
        terms.append(current[0])
        if neighbour and k <= 40:
            columns.append(current)
        current = multiply(current)
    if neighbour:
        nonzero = [(i, c) for i, c in enumerate(coefficients()) if c]
        for j in range(len(states)):
            require(sum(c * columns[40 - i][j] for i, c in nonzero) == 0,
                    f"column identity at type {x}, coordinate {j}")
    return terms, metrics, graph, terminal


def counting_classes(blocks):
    """Refine one or more blocks by terminal count and successor multiset."""
    edges, terminal = [], []
    for graph, values in blocks:
        shift = len(edges)
        edges.extend(tuple(shift + j for j in row) for row in graph)
        terminal.extend(values)
    labels = classes(terminal)
    while True:
        keys = [(labels[i], tuple(sorted(labels[j] for j in row)))
                for i, row in enumerate(edges)]
        updated = classes(keys)
        if updated == labels:
            break
        labels = updated
    result = [len(edges), len(set(labels)), sum(len(row) for _, row in set(keys))]
    return result


def shared_search(rows, fibres, blocks, *, dense):
    """Joint search using seven literal labels, shared across all six starts.

    Choose a class name on all thirty rows before restriction to the legal
    fibre. A class keeps the smallest original row number, or its dense rank
    in the comparison run. No root index is added to a subset's identity.
    """
    roots = []
    for t in (-1, 0):
        for x in TYPES:
            labels = []
            for k in range(7):
                names = {}
                level = []
                for q, row in enumerate(rows):
                    word = observe(row, x, k, t)
                    level.append(names.setdefault(word, len(names) if dense else q))
                labels.append(level)
            array = tuple(tuple(level[q] for level in labels) for q in fibres[x])
            roots.append(frozenset([(x, array)]))

    incoming = [[] for _ in TYPES]
    for y in TYPES:
        for p, digit in INCOMING[y]:
            route = tuple(fibres[y].index(rows[q].children[digit]) for q in fibres[p])
            incoming[y].append((p, route, fibres[p].index(STARTS[p])))

    def step(state, k=6):
        groups = defaultdict(set)
        for y, array in state:
            for p, route, start in incoming[y]:
                composed = tuple(array[i] for i in route)
                groups[composed[start][k]].add((p, composed))
        return groups

    @lru_cache(maxsize=18000)
    def finish(state, k):
        if k < 0:
            return 1
        return sum(finish(frozenset(target), k - 1) for target in step(state, k).values())

    states, labels, _ = explore(roots, step)
    terminal = [finish(state, 5) for state in states]
    finish.cache_clear()
    edges = [tuple(q for _, q in row) for row in labels]

    # Re-number each root's reachable graph on its own. Both naming rules
    # order classes by first appearance, so the ordered target lists and
    # every terminal value must agree with the six separate searches.
    for root, (expected, values) in enumerate(blocks):
        queue = [root]
        ids = {root: 0}
        local = []
        for index in queue:
            for child in edges[index]:
                if child not in ids:
                    ids[child] = len(queue)
                    queue.append(child)
            local.append(tuple(ids[child] for child in edges[index]))
        require(local == expected, f"joint transitions at root {root}")
        require([terminal[i] for i in queue] == values, f"joint terminal counts at root {root}")
    return counting_classes([(edges, terminal)])


def check_sharing(counts):
    require(counts["first_row"] == [1302, 301, 421], "first-row joint counts")
    require(counts["dense"] == [1383, 301, 421], "dense joint counts")
    require(counts["disjoint"] == [1474, 301, 421], "disjoint counts")


def neighbours(rows, fibres):
    expected = {
        -1: (3, (11, 10, 8), [(391, 32, 0), (161, 18, 1), (163, 16, 17)]),
        0: (5, (9, 8, 6), [(315, 23, 0), (267, 21, 1), (177, 15, 2)]),
        1: (6, (9, 8, 6), [(584, 30, 0), (302, 18, 1), (257, 12, 2)]),
    }
    details, series, blocks = [], {}, []
    for t in (-1, 0, 1):
        levels = partitions(rows, t)
        stable = len(levels) - 1
        sizes = tuple(len(set(part)) for part in levels[-1])
        metrics, contributions = [], []
        for x in TYPES:
            terms, triple, graph, terminal = column(rows, STARTS, fibres, levels,
                                                     x, neighbour=True)
            metrics.append(triple)
            contributions.append(terms)
            if t != 1:
                blocks.append((graph, terminal))
        require((stable, sizes, metrics) == expected[t], f"neighbour graph at {t}")
        values = list(map(sum, zip(*contributions, strict=True)))
        residuals = [(j, sum(c * values[j - 6 - i] for i, c in enumerate(coefficients())))
                     for j in range(23, 97)]
        last = max(pair for pair in residuals if pair[1])
        require(last == {-1: (23, -1), 0: (43, 2), 1: (45, 1)}[t], "last residual")
        details.append(dict(t=t, stable_depth=stable, classes=sizes, by_type=metrics,
                            last_nonzero_residual=last))
        series[t] = values
    require([values[0] for values in series.values()] == [55, 44, 55], "j=6 counts")
    counts = {
        "first_row": shared_search(rows, fibres, blocks, dense=False),
        "dense": shared_search(rows, fibres, blocks, dense=True),
        "disjoint": counting_classes(blocks),
    }
    check_sharing(counts)
    return details, counts, series


def basis(rows, series):
    longer, starts, fibres, sizes = extended(rows)
    grid, depths = [], []
    for t in range(17):
        levels = partitions(longer, t)
        k = len(levels) - 1
        blocks, counts = [], []
        for x in TYPES:
            terms, metrics, _, _ = column(longer, starts, fibres, levels, x, neighbour=False)
            blocks.append(terms[80 - k:])
            counts.append(metrics[0])
        grid.append(list(map(sum, zip(*blocks, strict=True))))
        depths.append([t, k, counts])
    require(grid[:2] == [series[t][80 - 6:] for t in (0, 1)], "basis overlap")
    return sizes, depths, grid


def minimize(edges):
    """Refine parent machines, retaining edge labels. All states accept."""
    labels = (0,) * len(edges)
    while True:
        profiles = [tuple((key, labels[target]) for key, target in row) for row in edges]
        updated = classes(profiles)
        if labels == updated:
            return list(dict.fromkeys(profiles))
        labels = updated


def compressed_parents(rows, fibres, epsilon):
    """Form and check the quotient maps induced by the literal depth-six words."""
    outputs = [classes(observe(rows[q], y, 6, epsilon) for q in fibres[y]) for y in TYPES]
    first = [outputs[y][fibres[y].index(STARTS[y])] for y in TYPES]
    maps = [[] for _ in TYPES]
    for y in TYPES:
        for p, digit in INCOMING[y]:
            table = [None] * (max(outputs[p]) + 1)
            for q, key in zip(fibres[p], outputs[p], strict=True):
                child = rows[q].children[digit]
                value = outputs[y][fibres[y].index(child)]
                require(table[key] in (None, value), "inconsistent compressed edge")
                table[key] = value
            require(None not in table, "missing compressed edge")
            maps[y].append((p, tuple(table)))

    def step(state):
        groups = defaultdict(set)
        for y, phi in state:
            for p, table in maps[y]:
                composed = tuple(phi[c] for c in table)
                groups[composed[first[p]]].add((p, composed))
        return groups

    starts, parents = [], []
    for x in TYPES:
        root = frozenset([(x, tuple(range(max(outputs[x]) + 1)))])
        states, edges, _ = explore([root], step)
        starts.append(states)
        parents.append(minimize(edges))
    return starts, parents


def middle_graph(parents, starts):
    def advance(state):
        groups = defaultdict(set)
        for y, phi, index in state:
            for key, target in parents[y][index]:
                groups[phi[key]].add((y, phi, target))
        return groups

    roots = [frozenset((y, phi, 0) for y, phi in state) for state in starts]
    _, edges, _ = explore(roots, advance)
    return edges


def check_zero(vector, origin):
    require(not vector, f"Horner identity at step 54 for start {origin}")


def horner(edges, count, polynomial):
    """Compute z_i = z_(i-1) M + p_i e separately for every designated start."""
    graph = [tuple(target for _, target in row) for row in edges]
    failures = []
    for origin in range(count):
        vector = {origin: polynomial[0]}
        for i in range(1, 55):
            out = defaultdict(int)
            for index, mass in vector.items():
                for target in graph[index]:
                    out[target] += mass
            if i < len(polynomial):
                out[origin] += polynomial[i]
            vector = {q: v for q, v in out.items() if v}
            if i == 53 and vector:
                require(all(abs(v) == 1 for v in vector.values()), "step 53 magnitudes")
                failures.append([origin, sorted(vector.items())])
        check_zero(vector, origin)
    return failures
