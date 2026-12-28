"""Six launches, two placements of the same three differences. See one_record.md."""
from fractions import Fraction as Q
from itertools import combinations

from contact import readings, recover, rotated_rows
from nine_rows import determinant, dot, unit


def silent(row, k):
    # S_0,...,S_{k-1} vanish, S_k = 1. Suppress the first 10-k
    # derivatives of the other factor r_{-1} in the marked product.
    equations = [unit(11, i) for i in range(k+1)]
    equations.extend(row(i, -1) for i in range(10-k))
    return recover(list(zip(*equations)), unit(11, k))


def certify():
    pairs, h = readings(5)
    row = rotated_rows(5)
    p, q, r, s = (silent(row, k) for k in range(4))
    axes = [p, q, r, s, unit(11, 5)]
    assert determinant([[u[j] for j in (0, 1, 2, 3, 5)] for u in axes]) == 1

    def table(x, y, imag):
        real = [x*a + y*b for a, b in zip(p, q)]
        return [real[i]*real[j] + imag[i]*imag[j] for i, j in pairs]

    def difference(a, b):
        return [x-y for x, y in zip(a, b)]

    points = [(0, 1), (Q(3, 4), Q(5, 4)), (Q(4, 3), Q(5, 3))]
    assert all(y*y - x*x == 1 for x, y in points)
    assert determinant([[x*x, x*y, y*y] for x, y in points])
    first = [table(x, y, u) for (x, y), u in zip(points, axes[2:])]
    second = [table(y, x, u) for (x, y), u in zip(points, axes[2:])]
    shift = difference(second[0], first[0])
    assert shift[pairs.index((0, 0))] == 1
    assert first[0][pairs.index((0, 0))] == 0
    for i, j in combinations(range(3), 2):
        assert difference(first[i], first[j]) == difference(second[i], second[j])

    all_six = first + second
    assert all(dot(g, l) == 0 for g in all_six for l in h[:9])
    tenth = [dot(g, h[9]) for g in first]
    assert len(set(tenth)) == 3 and dot(shift, h[9]) == 0
    assert dot(shift, h[10]) != 0
    print('Six launches agree through reading nine.')
    print('Reading ten has three values. Corresponding members still agree.')
    print('Reading eleven detects the common shift. Initial centre squares differ by one.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    certify()
