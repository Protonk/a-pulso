"""Recover a nine-row product table using only the first thirty readings.

The input must come from a launch. A candidate is returned only after
checking every supplied measurement and the rank bound over the rationals.
The short elimination can also report that it did not find a candidate.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, lcm

from contact import recover
from nine_rows import MATRIX, PRODUCTS, determinant, dot, kernel, table


def minors(g, size):
    for rows in combinations(g, size):
        for cols in combinations(range(len(g[0])), size):
            yield [[row[j] for j in cols] for row in rows]


def equations(pencil, size):
    # Index 0 stands for 1. A monomial is a sorted list of indices,
    # padded out with zeros. Put the five variables and the constant last.
    powers = list(combinations_with_replacement(range(6), size))[::-1]
    indices = [(factors, powers.index(tuple(sorted(factors))))
               for factors in product(range(6), repeat=size)]
    signs = [(cols, (-1)**sum(i > j for i, j in combinations(cols, 2)))
             for cols in permutations(range(size))]
    for minor in minors(pencil, size):
        row = [0]*len(powers)
        for cols, sign in signs:
            factors = [r[j] for r, j in zip(minor, cols)]
            for choices, k in indices:
                term = sign
                for linear, i in zip(factors, choices):
                    term *= linear[i]
                row[k] += term
        yield row


def primitive(row):
    factor = gcd(*row)
    return [x // factor for x in row] if factor > 1 else row


def missing(pencil, size):
    # Treat every monomial as a separate unknown during elimination.
    # Stop once the last five pivots give linear equations alone.
    pivots = {}
    for row in equations(pencil, size):
        row = primitive(row)
        last = len(row)-1
        for i, _ in enumerate(row):
            if not row[i]:
                continue
            if i == last:
                return None
            if i not in pivots:
                pivots[i] = row
                break
            other = pivots[i]
            common = gcd(row[i], other[i])
            a, b = other[i] // common, row[i] // common
            row = primitive([a*x - b*y for x, y in zip(row, other)])
        if all(last-j in pivots for j in range(1, 6)):
            solution = [Fraction(1)]
            for j in range(1, 6):
                equation = pivots[last-j]
                solution.append(-dot(reversed(equation), solution) / equation[last-j])
            return solution
    return None


def decode(data):
    if len(data) != 30:
        raise ValueError('Supply orders 0 through 29')
    if not any(data):
        return [Fraction(0)]*len(PRODUCTS)
    fixed = recover(list(zip(*MATRIX)), list(data) + [0]*5)
    directions = [fixed] + kernel(MATRIX, 30)
    scale = lcm(*(q.denominator for row in directions for q in row))
    pencil = table([[int(q*scale) for q in row] for row in zip(*directions)])
    for size in (2, 3):
        solution = missing(pencil, size)
        if solution is None:
            continue
        candidate = [dot(coeffs, solution) for coeffs in zip(*directions)]
        if all(dot(row, candidate) == y for row, y in zip(MATRIX, data)) and all(
                determinant(minor) == 0 for minor in minors(table(candidate), size)):
            return candidate
    raise ValueError('The short elimination was inconclusive')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    launch = [(1, 2), (3, 1), (-1, 2), (0, 1), (3, -2), (-1, 4), (0, -1), (3, 3), (-3, 1)]
    # Only the producer sees the launch. The decoder receives 30 rationals.
    for label, vectors in [
        ('silent centre', [(0, 0)]*5 + launch[5:]),
        ('one line', [(a, 0) for a, b in launch]),
        ('two directions', launch),
    ]:
        expected = [dot(vectors[i], vectors[j]) for i, j in PRODUCTS]
        readings = [dot(row, expected) for row in MATRIX[:30]]
        result = decode(readings)
        assert result == expected
        assert [dot(row, result) for row in MATRIX[30:]] == [
            dot(row, expected) for row in MATRIX[30:]]
        print(f'{label}: all 35 products match, centre square {result[0]}', flush=True)
