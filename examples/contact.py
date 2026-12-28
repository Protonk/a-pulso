"""Which launch products can one marked effect recover? See §1.19.

Use r_j = (-i)^|j| c_j. The complex launch variables are the centre,
the sums r_{-j}+r_j, then the left entries r_{-j}, for 1 <= j <= m.
All later linear combinations in these coordinates have real coefficients.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb


def rotated_rows(m):
    size = 2 * m + 1

    @lru_cache(None)
    def row(n, j, decay=0):
        """Coefficient vector of derivative n of exp(-decay*t) r_j at zero."""
        if abs(j) > m + n:
            return (0,) * size
        if n == 0:
            v = [0] * size
            if j >= 0:
                v[j] = 1
            if j != 0:
                v[m + abs(j)] = 1 if j < 0 else -1
            return tuple(v)

        stay = row(n - 1, j, decay)
        left = row(n - 1, j - 1, decay + 1)
        right = row(n - 1, j + 1, decay + 1)
        return tuple(
            -(1 + j*j + decay) * x + (y if j <= 0 else -y) + (z if j >= 0 else -z)
            for x, y, z in zip(stay, left, right)
        )

    return row


def readings(m):
    row = rotated_rows(m)
    size = 2 * m + 1
    # A product of two left entries cannot occur. The centre only sees sums.
    products = [(i, j) for i in range(m + 1) for j in range(i, size)]

    def derivative(n):
        # D = [exp(-t) r_0, r_{-1}]. Match Contact.terms and collect real products.
        terms = [(comb(n, k), row(k, 0, 1), row(n - k, -1)) for k in range(n + 1)]
        return [
            sum(b * (x[i]*y[j] + (x[j]*y[i] if i != j else 0)) for b, x, y in terms)
            for i, j in products
        ]

    return products, [derivative(n) for n in range(len(products))]


def recover(matrix, target):
    """Solve for weights on the observations, or stop at a missing pivot."""
    system = [list(map(Fraction, column)) + [Fraction(t)]
              for column, t in zip(zip(*matrix), target)]
    for i in range(len(system)):
        pivot = next((k for k in range(i, len(system)) if system[k][i]), None)
        if pivot is None:
            raise ValueError(f'Singular matrix at pivot {i}')
        system[pivot], system[i] = system[i], system[pivot]
        system[i] = [a / system[i][i] for a in system[i]]
        for k, equation in enumerate(system):
            if k != i and equation[i]:
                system[k] = [a - equation[i] * b for a, b in zip(equation, system[i])]
    weights = [line[-1] for line in system]
    assert [sum(w*x for w, x in zip(weights, col)) for col in zip(*matrix)] == target
    return weights


if __name__ == '__main__':
    for width in range(1, 6):
        products, matrix = readings(width)
        # Sum of squares of the initial centre and all reflected sums.
        weights = recover(matrix, [int(i == j) for i, j in products])
        if width == 1:
            assert [26*w for w in weights] == [6648, 4780, 1276, 150, 7]
            assert [sum(a*b for a, b in zip(line, [9, -6, 0, 5, 9])) for line in matrix] == [
                0, 0, 0, 0, 52
            ]
        signs = ''.join('+' if w > 0 else '-' if w < 0 else '0' for w in weights)
        print(f'width {width}: {len(matrix)} products recovered, weights {signs}')
