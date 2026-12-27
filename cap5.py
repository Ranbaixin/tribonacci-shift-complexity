"""Check the cap-five examples using finite reachability and factor enumeration."""
from itertools import product
import json


def cap(n):
    return min(n, 5)


def check_maps():
    # Reference data: value 0, 1, 2, >=3, or invalid, paired with prior bit.
    initial = (0, 0, 1, 0, 1, 0, 0)
    stack = [initial]
    visited = set()
    while stack:
        current = stack.pop()
        if current in visited:
            continue
        visited.add(current)
        age, last, x, y, z, l, m = current
        ref = (2, 3, 4, 5, 0)[age]
        if (age != 4 and cap(2*x + y) != ref) or cap(2*z + 3*l + 4*m) != ref:
            raise ValueError("unexpected output")
        for b in range(2):
            if age == 4 or last == b == 1:
                nxt = 4
            elif age:
                nxt = min(age + 1, 3)
            else:
                nxt = b
            if b == 0:
                stack.append((nxt, b, x, cap(2*y), z, 0, cap(l + 2*m)))
            else:
                stack.append((nxt, b, x, cap(x + y), 0, cap(z + 2*m), 0))
    return len(visited)


BLOCK = ((2, 3, 2), (3, 0, 4), (4, 5, 5))
DELETIONS = {
    (1, 1): "01 10 04 31 03 42",
    (1, 2): "02 10 11 31 05 41",
    (1, 3): "01 10 02 32 03 43",
    (2, 1): "01 10 12 02 03 42",
    (2, 2): "01 11 21 12 13 22",
    (2, 3): "11 03 31 11 30 20",
    (3, 1): "01 10 03 32 03 42",
    (3, 3): "01 10 02 32 03 42",
}


def dot(a, b):
    return cap(a[0] * b[0] + a[1] * b[1])


def factors(block=BLOCK):
    vectors = list(product(range(6), repeat=2))
    dots = [[dot(a, b) for b in vectors] for a in vectors]
    full = (1 << 9) - 1
    covered = set()
    left_count = 0
    for ia, ib, ic in product(range(36), repeat=3):
        left_count += 1
        a, b, c = dots[ia], dots[ib], dots[ic]
        masks = []
        for j in range(3):
            col = set()
            for k in range(36):
                hit = (a[k] == block[0][j]) + 8 * (b[k] == block[1][j]) + 64 * (c[k] == block[2][j])
                col.add(hit << j)
            masks.append(col)
        # Independent choices of the three right columns for this fixed left factor.
        covered.update(a | b | c for a, b, c in product(*masks))
    for i in range(9):
        covered.update(m & ~(1 << i) for m in tuple(covered))
    missing = sorted(set(range(full + 1)) - covered)
    if missing != [full ^ (1 << 7), full]:
        raise ValueError("wrong obstructions")
    expected = {(i, j) for i, j in product(range(1, 4), repeat=2)} - {(3, 2)}
    if set(DELETIONS) != expected:
        raise ValueError("wrong deleted cells")
    for cell, row in DELETIONS.items():
        vec = [tuple(map(int, word)) for word in row.split()]
        if len(vec) != 6 or not all(v in vectors for v in vec):
            raise ValueError("invalid deletion witness")
        bad = {(i+1, j+1) for i, j in product(range(3), repeat=2)
               if dot(vec[i], vec[j+3]) != block[i][j]}
        if bad != {cell}:
            raise ValueError("incorrect deletion witness")
    return dict(left_factors=left_count, covered=len(covered), missing=missing,
                deletion_witnesses=len(DELETIONS))


if __name__ == "__main__":
    print(json.dumps(dict(reachable=check_maps(), **factors()), separators=(",", ":")))
