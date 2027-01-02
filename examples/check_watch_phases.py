"""Rational checks for four pairs of modes and independently placed peaks.

Use the watch from check_water_clock. Each listed length is per sign, in
units d = α/(128 N²). A cell lasts 1/(m N²) and its local coordinate is z.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, floor

from check_water_clock import tick


KEYS = ((1, 2, 0), (1, -2, 0), (2, 1, 0), (2, -1, 0))
EARLY, LATE = F(1, 4), F(3, 4)


def rows(q, x):
    """Return the lengths and their derivatives with respect to x."""
    dv = F(77, 16 * q - 38)
    v = 1 + dv * x
    den = 16 * v**2 + 16 * v + 12
    r = 77 * (1 - x) / den
    dr = -(77 + r * (32 * v + 16) * dv) / den
    a = 2 * q + F(1, 16) + v * r
    b = q + F(39, 16) - (1 + v) * r
    da = dv * r + v * dr
    return (a, b, r / 2, r / 2), (da, -da - dr, dr / 2, dr / 2)


def frame(n, m, center, z):
    """A squared positive part with zero derivative at both edges."""
    y = 8 * (z - center)
    h = max(F(0), 1 - y**2)
    speed = -32 * y * h * m * n**2
    lengths, slope = rows(8 * n**3, h**2)
    force = tuple(5 * a + speed * b for a, b in zip(lengths, slope))
    return lengths, force


def check_rounding(n):
    q = 8 * n**3
    for x, target in [(0, n), (1, 2 * n)]:
        lengths, _ = rows(q, x)
        # The corrected sum is monotone in each report. At a zero row
        # both admissible reports give zero after correction.
        totals = []
        for edge in [lambda a: max(0, ceil(a - 1)), lambda a: floor(a + 1)]:
            reports = {
                tuple(sign * j for j in key): edge(a)
                for key, a in zip(KEYS, lengths)
                for sign in (-1, 1)
            }
            totals.append(sum(max(0, j - 1) for j in reports.values()))
            assert tick(n, reports)[0] == target
        assert totals == ([6 * q, 6 * q + 4] if x else [6 * q - 6, 6 * q - 2])
    # At 2N the unit is four times smaller. No phase can ring again.
    assert 4 * (6 * q + 5) < 48 * (2 * n)**3


def check_bills(n):
    q = 8 * n**3
    m = n**3 // 4096
    # Uniform bounds. v' ≤ 1/8, v ≤ 9/8, den ≥ 44, den' ≤ 13/2.
    assert F(77, 16 * q - 38) <= F(1, 8)
    dr = F(7, 4) * (1 + F(13, 88))
    assert (2 + 2 * F(9, 8)) * dr + 2 * F(7, 4) / 8 < 10
    # |x'| ≤ 16 m N² and |key|³ = 5√5 < 12. Divide the budget by d.
    assert 5**3 < 12**2
    change = 2 * 10 * 16 * m * n**2
    assert 12 * (5 * (6 * q + 5) + change) < 128 * n**5 // 16

    squares = (2 * q + F(1, 16))**2 + (q + F(39, 16))**2
    # On this mesh the translation permutes the active samples. Power is
    # constant, whereas the squared force itself changes inside the pulse.
    early, late = Counter(), Counter()
    for j in range(65):
        z = F(j, 64)
        # Translate the moving part, stretching only the stationary parts.
        moved = min(5 * z, z + F(1, 2), 1 - (1 - z) / 5)
        state = frame(n, m, EARLY, z)
        assert state == frame(n, m, LATE, moved)
        early[state] += 1
        late[frame(n, m, LATE, z)] += 1
        lengths, force = state
        assert min(lengths) >= 0 and 2 * sum(lengths) == 6 * q + 5
        assert sum(a * a for a in lengths) == squares
        assert sum(a * g for a, g in zip(lengths, force)) == 5 * squares
        if j == 12:
            assert sum(g * g for g in force) > 25 * squares
    assert early == late


def check_histories(n, m):
    baseline = rows(8 * n**3, 0)[0]
    peak = rows(8 * n**3, 1)[0]
    for centers in product((EARLY, LATE), repeat=m):
        # Peer i starts one N-wait before (i + 1/4)/m in wait units.
        for i, center in enumerate(centers):
            first_tick = (i + EARLY) / m
            assert -1 < first_tick - 1 < 0
            lengths, _ = frame(n, m, center, m * first_tick - i)
            assert lengths == (peak if center == EARLY else baseline)
        assert frame(n, m, centers[-1], 1)[0] == baseline
    print(f'N = {n}, {2**m} choices of {m} phases, same reference frame')


if __name__ == '__main__':
    for size in (128, 256, 4096):
        check_rounding(size)
        check_bills(size)
        check_histories(size, 5)
