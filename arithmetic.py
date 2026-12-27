"""Finite rational and integer checks in Sections 5–8 and Appendix B."""

from fractions import Fraction
from math import comb
import re

from shared import require

# H in ascending order.
H = (-1, 0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 1)


def window(values, start, size):
    rows = [values[i:i + size] for i in range(start, start + size)]
    require(all(len(row) == size for row in rows), "incomplete Hankel window")
    return rows


def bareiss(matrix):
    """Integer elimination with the preceding pivot as exact divisor."""
    rows = [list(row) for row in matrix]
    size = len(rows)
    sign, previous = 1, 1
    for j in range(size - 1):
        if rows[j][j] == 0:
            pivot = next((k for k in range(j + 1, size) if rows[k][j]), None)
            if pivot is None:
                return 0
            rows[j], rows[pivot] = rows[pivot], rows[j]
            sign = -sign
        current = rows[j][j]
        for r in range(j + 1, size):
            for c in range(j + 1, size):
                numerator = current * rows[r][c] - rows[r][j] * rows[j][c]
                rows[r][c], remainder = divmod(numerator, previous)
                require(remainder == 0, "inexact Bareiss division")
        previous = current
    return sign * rows[-1][-1]


def rational(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    product = Fraction(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[pivot], rows[j] = rows[j], rows[pivot]
            product = -product
        product *= rows[j][j]
        for i in range(j + 1, len(rows)):
            if rows[i][j]:
                ratio = rows[i][j] / rows[j][j]
                for k in range(j + 1, len(rows)):
                    rows[i][k] -= ratio * rows[j][k]
    require(product.denominator == 1, "nonintegral determinant")
    return int(product)


def det(matrix):
    n = len(matrix)
    require(n and all(len(row) == n for row in matrix), "expected a square matrix")
    value = bareiss(matrix)
    require(value == rational(matrix), "determinants disagree")
    return value


def difference(a):
    return [x - y for x, y in zip(a[3:], a)]


def second(a):
    return difference(difference(a))


def residual(a):
    return [x - 2 * y - v - u for x, y, v, u in zip(a[11:], a[8:], a[3:], a)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def determinants(series, grid):
    sizes = {-1: 15, 0: 17, 1: 17}
    shifts = [det(window(series[t], 29 - 6, size)) for t, size in sizes.items()]
    require(shifts == [-51585749458992, 5262968931736608, 60945181183210932], "J at 29")
    basis = [det(grid), det([second(row) for row in grid[:11]])]
    require(basis == [-382811100124964805306, 165801665640], "basis determinants")
    mod = [n % 101 for n in basis]
    require(mod == [3, 91], "basis residues")
    return dict(J_at_29=shifts, basis=basis, basis_mod_101=mod)


def adjugate(values, k, divisor, m):
    matrix = window(values, 21, k)
    determinant = det(matrix)
    require(determinant == divisor * m, "adjugate determinant")
    row = []
    for i in range(k):
        minor = [line[1:] for j, line in enumerate(matrix) if i != j]
        entry, remainder = divmod((-1) ** i * det(minor), divisor)
        require(not remainder, "adjugate divisibility")
        row.append(entry)
    image = [dot(row, column) for column in zip(*matrix)]
    require(image == [m] + [0] * (k - 1), "adjugate row combination")
    return determinant


def envelopes(columns):
    def evaluate(x):
        return x ** 11 - 2 * x ** 8 - x ** 3 - 1

    lo = Fraction(13285045732, 10 ** 10)
    hi = Fraction(13285045733, 10 ** 10)
    require(evaluate(lo) < 0 < evaluate(hi), "bracket for the positive root")
    bounds = [((0, 55), (17, 9043)), ((24, 37686), (2, 90)), ((1, 13), (29, 115167))]
    for column, pair in zip(columns, bounds, strict=True):
        tests = [(column, range(30)), (difference(column), range(27, 30)),
                 (second(column), range(27, 38))]
        for upper, (k, value) in enumerate(pair):
            require(column[k] == value, "envelope reference")
            for order, (values, indices) in enumerate(tests):
                for j in indices:
                    require(values[j] > 0, "envelope sign")
                    if order == 0 and j == k:
                        continue
                    if upper:
                        success = value * lo**j * (lo**3 - 1)**order > values[j] * hi**k
                    else:
                        success = values[j] * lo**k > value * hi**j * (hi**3 - 1)**order
                    require(success, "envelope comparison")
    return bounds


def signs(series, live, weights):
    # Graph indices start at j=6. Use the factor control for j=0,...,5.
    columns = {}
    for t in (-1, 0, 1):
        early = [live[w + t] for w in weights[:6]]
        columns[t] = early + series[t]
        for j, w in enumerate(weights):
            if w + t in live:
                require(live[w + t] == columns[t][j], f"factor/column overlap at {j}/{t}")
        require(not any(residual(second(columns[t]))[29:]), "sampled Q residuals")
    early = list(zip(columns[-1][:6], columns[0][:6]))
    require(early == [(3, 5), (5, 7), (8, 10), (14, 15), (22, 25), (36, 37)], "early pairs")
    g = residual(columns[-1])
    require(g[7:13] == [52, 52, 56, 54, 54, 58] and set(difference(g)[7:]) == {2},
            "left H residuals")

    left, centre = series[-1], series[0]
    drop = [a - b for a, b in zip(left, centre, strict=True)]
    curvature = second(drop)
    last = max((i, v) for i, v in enumerate(residual(curvature)) if v)
    require(last == (20, -2), "curvature boundary")
    tests = [([5 * a - 6 * b for a, b in zip(left, centre)], 1),
             ([1492109 * b - 859676 * a for a, b in zip(left, centre)], 35),
             ([11 * y - 13 * x for x, y in zip(drop, drop[1:])], 0)]
    for values, zero in tests:
        require([i for i, z in enumerate(values[:44]) if z <= 0] == [zero]
                and values[zero] == 0, "comparison equality")
        require(min(difference(values)[35:38]) > 0 and min(second(values)[27:38]) > 0,
                "comparison differences")
    require(curvature[:2] == [51, 65], "initial curvature")
    require(all(51 * curvature[i + 1] > 65 * curvature[i] for i in range(1, 34)),
            "curvature comparison")

    diff = [a - b for a, b in zip(columns[0][:50], columns[1][:50])]
    right_larger = [i for i, v in enumerate(diff) if v < 0]
    require(right_larger == [0, 1, 2, 3, 6, 8, 9, 12], "right comparison")
    require([i for i, v in enumerate(diff) if v == 0] == [11], "right tie")
    require(min(second(diff)[-11:]) > 0 and min(difference(diff)[-3:]) > 0,
            "right comparison differences")

    adjugates = [adjugate(left, 15, -216, 238822914162),
                 adjugate(centre, 17, 11664, 451214757522)]
    small = det([second(columns[t])[29:32] for t in (-1, 0, 1)])
    require(small == 18584974007, "three filtered rows")
    return dict(envelopes=envelopes([left, centre, drop]), last_curvature_failure=last,
                adjugate_determinants=adjugates, three_filtered_rows_det=small,
                positive_right=right_larger, tie=11), curvature


def lattice(text, curvature):
    lines = text.splitlines()

    def integers(first, last):
        values = list(map(int, re.findall(r"-?\d+", "\n".join(lines[first - 1:last]))))
        require(len(values) == 11, f"eleven integers at line {first}")
        return values

    r, s, w = integers(712, 712), integers(713, 713), integers(741, 742)
    require(curvature[21:32] == integers(734, 734), "printed curvature seeds")
    m = 48918063
    matrix = window(curvature, 21, 11)
    require([dot(v, w) for v in matrix] == [m] + [0] * 10, "K21 axis")
    shifted = window(curvature, 22, 11)
    require([dot(v, w) for v in shifted] == [0] * 10 + [m], "K22 shifted axis")
    require(34500242 * w[0] - 102052521 * m == 1, "axis coprimality")
    require(9 * m == 440262567 and m % 3 == 0 and m % 9 != 0, "index factors")
    require(all(dot(vector, row) % 3 == 0 for vector in (r, s) for row in matrix),
            "modulo-three rows")

    unit_rows = [[int(i == j) for j in range(11)] for i in range(3, 11)]
    transform = unit_rows + [r, s, [34500242 * x % m for x in w]]
    require(abs(det(transform)) == 1, "left basis change")
    product = [[dot(vector, row) for row in matrix] for vector in transform]
    diag = [1] * 8 + [3, 3, m]
    require(all(v % d == 0 for d, row in zip(diag, product) for v in row), "Smith divisibility")
    quotient = [[v // d for v in row] for d, row in zip(diag, product)]
    require(abs(det(quotient)) == 1, "right basis change")

    minors = [det(window(curvature, 21, k)) for k in range(1, 12)]
    for line in lines[1222:1228]:
        fields = list(map(int, re.findall(r"-?\d+", line)))
        for i in range(0, len(fields), 3):
            size, order, value = fields[i:i + 3]
            require(order == comb(11, size) and minors[size - 1] == value, "minor table")
    first = next(n for n in range(21, 26) if det(window(curvature, n, 5)) < 0)
    require(first == 25, "first negative size-five minor")
    delay = det([[curvature[20 + i + j] for j in (0, 3, 8, 11)] for i in range(4)])
    require(delay == -19931929520, "delay example")
    return dict(axis=m, Smith=diag, minors=minors, first_negative_5=first,
                index_20_delay_determinant=delay)


def reduce_coefficients(poly, p):
    values = [x % p for x in poly]
    while values and values[-1] == 0:
        values.pop()
    return values


def remainder(a, b, p):
    a = reduce_coefficients(a, p)
    b = reduce_coefficients(b, p)
    require(b, "zero polynomial divisor")
    while len(a) >= len(b):
        factor = a[-1] * pow(b[-1], -1, p)
        for i, coefficient in enumerate(b):
            a[len(a) - len(b) + i] -= coefficient * factor
        a = reduce_coefficients(a, p)
    return a


def gcd_degree(poly, p):
    a, b = reduce_coefficients(H, p), reduce_coefficients(poly, p)
    while b:
        a, b = b, remainder(a, b, p)
    return len(a) - 1


def power(poly, exponent, p):
    result = [1]
    for _ in range(exponent):
        values = [0] * (len(result) + len(poly) - 1)
        for i, x in enumerate(result):
            for j, y in enumerate(poly):
                values[i + j] += x * y
        result = remainder(values, H, p)
    return result


def valuation(i):
    value = i
    while i:
        i //= 3
        value -= i
    return value


def check_discs(text):
    radius = Fraction(1, 10**5)
    lines = text.splitlines()[832:838]
    require(len(lines) == 6, "disc count")
    for line in lines:
        _, real, imag, interval = line.split("&")
        x = Fraction(int(real), 10**6)
        y = Fraction(int(imag), 10**6)
        lo, hi = map(Fraction, re.findall(r"\d*\.\d+", interval))
        require((lo + radius)**2 < x*x + y*y < (hi - radius)**2, "modulus interval")
        # Build real and imaginary parts of (x + iy)^k over the rationals.
        reals, imags = [Fraction(1)], [Fraction(0)]
        for _ in range(11):
            a, b = reals[-1], imags[-1]
            reals.append(a*x - b*y)
            imags.append(a*y + b*x)
        bounds = []
        for j in range(12):
            def coefficient(values):
                return sum(H[k] * comb(k, j) * values[k - j] for k in range(j, 12))
            bounds.append((abs(coefficient(reals)), abs(coefficient(imags))))
        rest = sum(radius**i * sum(pair) for i, pair in enumerate(bounds) if i != 1)
        require(radius * max(bounds[1]) > rest, "disc dominance")
    return len(lines)


def algebra(text):
    require(power([0, 1], 72, 3) == [1], "power 72 modulo 3 and H")
    degrees = {}
    derivative = [i * H[i] for i in range(1, len(H))]
    for p in (5, 13):
        require(gcd_degree(derivative, p) == 0, "derivative gcd")
        value = [0, 1]
        degrees[p] = []
        for _ in range(5):
            value = power(value, p, p)
            minus_x = value + [0, 0]
            minus_x[1] -= 1
            degrees[p].append(gcd_degree(minus_x, p))
    require(degrees == {5: [0, 0, 0, 0, 0], 13: [0, 2, 0, 2, 0]}, "field gcds")
    indices = []
    for k in range(1, 6):
        d = comb(11, k)
        bound = max(map(valuation, range(d)))
        indices.append(max(j for j in range(2 * d - 2) if valuation(j) <= bound))
    require(indices == [10, 57, 166, 330, 462], "valuation indices")
    return dict(degrees={str(k): v for k, v in degrees.items()}, power_72_mod_3=True,
                U=indices, discs_checked=check_discs(text))
