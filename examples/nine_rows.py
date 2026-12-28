"""How many consecutive derivatives at zero suffice for nine launch rows?

Run python3 examples/nine_rows.py. Only the standard library is needed.
The arithmetic certifies two finite matrix tests. See nine_rows.md for
why the tests concern *pairs of launches*, and what is checked in Lean.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial

from contact import readings, recover


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def unit(n, index):
    return [int(j == index) for j in range(n)]


def kernel(matrix, first_free):
    """Columns of the full inverse, starting at the first withheld reading."""
    transpose = list(zip(*matrix))
    return [recover(transpose, unit(len(matrix), n)) for n in range(first_free, len(matrix))]


def det_mod(rows, p):
    a = [[x % p for x in row] for row in rows]
    det = 1
    for i in range(len(a)):
        k = next((k for k in range(i, len(a)) if a[k][i]), None)
        if k is None:
            return 0
        if k != i:
            det = -det
            a[k], a[i] = a[i], a[k]
        det = det * a[i][i] % p
        inverse = pow(a[i][i], -1, p)
        for row in a[i+1:]:
            scale = row[i] * inverse % p
            for j in range(i+1, len(a)):
                row[j] = (row[j] - scale*a[i][j]) % p
    return det


def certify_thirty(matrix, basis, table):
    # Each minor is a homogeneous quintic in the five missing readings.
    # Invertible evaluation means their span includes all five pure powers.
    p = 101
    assert det_mod(matrix, p) == 95
    rows = [[q.numerator * pow(q.denominator, -1, p) % p for q in row] for row in basis]
    values = []
    for point in product(range(6), repeat=5):
        if sum(point) == 5:
            g = table([dot(v, point) % p for v in zip(*rows)])
            values.append([det_mod([[r[j] for j in columns] for r in g], p)
                           for columns in combinations(range(9), 5)])
    assert len(values) == len(values[0]) == 126
    assert det_mod(values, p) == 16
    print('30 readings: every nonzero invisible table has rank 5.')


def orthogonal(basis):
    # The inverse columns are almost parallel. Keep everything rational.
    result = []
    for row in basis:
        for u in result:
            scale = dot(row, u) / dot(u, u)
            row = [x-scale*y for x, y in zip(row, u)]
        size = max(map(abs, row))
        result.append([x / size for x in row])
    return result


def determinant(rows):
    n = len(rows)
    total = 0
    for p in permutations(range(n)):
        term = (-1)**sum(a > b for a, b in combinations(p, 2))
        for row, j in zip(rows, p):
            term *= row[j]
        total += term
    return total


def certify_twenty_nine(basis, table):
    # Fix the first coefficient of the orthogonal basis and the first
    # component of the left null vector to one. The seed came from a
    # floating-point Newton search. No floating-point test follows.
    pencil = [table(row) for row in orthogonal(basis)]
    x = list(map(Q, ['1', '.8776947351926112', '.30527014544787046',
                     '-.22677523744816025', '-.31943866657115383', '.10515255450438718']))
    y = list(map(Q, ['1', '.5525098714757943', '.08499978101508697',
                     '.026590531302951047', '-.13887213068818194']))
    g = [[dot(x, entries) for entries in zip(*rows)] for rows in zip(*pencil)]

    def multiply(a):
        return [dot(y, col) for col in zip(*a)]

    # F(x,y) = yᵀG(x). Bound the constant and bilinear terms of the
    # fixed point map z ↦ z - J⁻¹F(z), J frozen at the seed.
    residual = multiply(g)
    columns = [multiply(a) for a in pencil[1:]] + g[1:]
    inverse = [recover(list(zip(*columns)), unit(9, i)) for i in range(9)]
    radius = Q(1, 10**8)
    correction = max(abs(dot(row, residual)) for row in inverse)
    bound = 5 * 4 * max(sum(map(abs, row)) for row in inverse)
    assert correction + bound*radius**2 < radius
    assert 2*bound*radius < 1

    # Entrywise error at this root is at most 5*radius. Check a changed
    # centre square and the signs of the leading minors on indices 1..4.
    error = 5*radius
    assert g[0][0] < -error
    cap = max(abs(t) for row in g for t in row) + error
    for n, sign in enumerate([-1, 1, 1, 1], start=1):
        minor = [row[1:1+n] for row in g[1:1+n]]
        assert sign * determinant(minor) > factorial(n)*n*error*cap**(n-1)
    print('29 readings: an invisible difference of two launches changes the centre square.')


def table(v):
    return [[v[PRODUCTS.index((min(i, j), max(i, j)))] for j in range(9)] for i in range(5)]


PRODUCTS, MATRIX = readings(4)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rows = kernel(MATRIX, 29)
    certify_thirty(MATRIX, rows[1:], table)
    certify_twenty_nine(rows, table)
