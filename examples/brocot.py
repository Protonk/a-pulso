"""Exact opening derivatives for the two coasts in docs/brocot.md.

Write the vertical wave as Re(exp(ix) sum_j i^j b_j(t) exp(ijy)).
The b_j are real. The horizontal wave is A exp(-t) cos(y).
"""

from fractions import Fraction
from math import comb


def derivatives(m, sign, a=2, b=1):
    """All needed rows through order m. Each differentiation moves at most one row."""
    jets = [{0: b, m: sign * b}]
    for n in range(m):
        order = {}
        for j in range(-n - 1, m + n + 2):
            transport = sum(
                comb(n, k) * (-1)**(n - k) * (rows.get(j + 1, 0) - rows.get(j - 1, 0))
                for k, rows in enumerate(jets)
            )
            order[j] = -(1 + j * j) * jets[n].get(j, 0) + Fraction(a, 2) * transport
        jets.append(order)

    def square(n, j):
        return sum(
            comb(n, k) * jets[k].get(j, 0) * jets[n - k].get(j, 0)
            for k in range(n + 1)
        )

    for n in range(m + 1):
        center = Fraction(square(n, 0), 4)
        # Q₁ in units of 4/π². Both conjugate rows contribute.
        vertical = sum((1 + j % 2) * square(n, j) for j in jets[n])
        root = Fraction(a * a * (-2)**n + vertical, 2)
        yield center, root


def first_closed(m):
    """Shortest zero-sum product with an odd number of oblique factors."""
    keys = [(0, 1, 0), (1, 0, 0), (1, m, 1)]
    possible = {(0, 0, 0)}
    for length in range(1, m + 3):
        possible = {
            (x + sign * dx, y + sign * dy, parity ^ oblique)
            for x, y, parity in possible
            for dx, dy, oblique in keys
            for sign in (-1, 1)
        }
        if (0, 0, 1) in possible:
            return length
    raise ArithmeticError("The expected closing product was missing")


def main():
    slopes = []
    for sign in (1, -1):
        (_, initial), (_, slope) = derivatives(1, sign, 32, 16)
        slopes.append((initial, slope))
        print(f"sign {sign:+d}    scaled Q₁ = {initial}    slope = {slope}")
    if slopes != [(896, -6400), (896, 1792)]:
        raise ArithmeticError("First refinement disagrees with the triad calculation")

    print("\n  m   first closed   central gap   scaled Q₁ gap   (order m derivatives)")
    for m in range(1, 13):
        length = first_closed(m)
        gaps = [
            (x - y, u - v)
            for (x, u), (y, v) in zip(derivatives(m, 1), derivatives(m, -1))
        ]
        if length != m + 2 or gaps != [(0, 0)] * m + [(1, -2**m)]:
            raise ArithmeticError(f"Unexpected order or sign at m = {m}")
        center, root = gaps[m]
        print(f"{m:3d} {length:14d} {str(center):>13} {str(root):>15}")


if __name__ == "__main__":
    main()
