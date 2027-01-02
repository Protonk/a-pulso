"""Check the constants and the two pulses in docs/announce.md.

Only integer reports and rational inequalities enter these tests.
No simulated motion or rounded exponential is used.
"""

from fractions import Fraction as Q
from math import factorial

from check_water_clock import cosine, tick


def announce(n, frame, announced):
    """The flag belongs to the current setting and resets on a ring."""
    first = not announced and sum(frame.values()) >= 41 * n**3
    next_n = tick(n, frame)[0]
    return first, (first or announced) and next_n == n


def check_limits():
    alpha = Q(1, 64)
    force = Q(1, 16 * 128**3)
    top = Q(3, 8)
    # Enclose unit cubes in a ball. Use pi < 22/7, sqrt(3) < 2.
    assert Q(4, 3) * Q(22, 7) * Q(129, 128)**3 < Q(9, 2)
    rounding = Q(9, 2 * 128)
    assert sum(Q(4**k, factorial(k)) for k in range(11)) > 54
    high = top / 54 + 2 * alpha * top**2 + force
    assert high < Q(3, 256)
    assert Q(41, 128) - rounding > Q(9, 32)
    assert Q(41, 128) + rounding + high < Q(94, 256)
    growth = alpha**2 * top**3 / 4 + force
    assert growth < Q(1, 300000)
    assert Q(94, 256) + growth < Q(377, 1024)
    assert Q(94, 256) + 2049 * growth < top
    assert Q(32, 9) * (1 - Q(377, 384)) > Q(1, 16)
    # Normalize the opening discount to one.
    assert Q(61, 64) * Q(509, 513) > Q(16, 17)
    assert Q(61, 64) * Q(257, 256) < Q(509, 512) * Q(31, 32)


def check_flag():
    n = 256
    first = cosine(41 * n**3 // 2)
    assert announce(n, cosine(41 * n**3 // 2 - 1), False) == (False, False)
    assert announce(n, first, False) == (True, True)
    assert announce(n, first, True) == (False, True)
    assert announce(n, cosine(24 * n**3 + 1), True) == (False, False)


def extra_action(width, base, height):
    """Width is the half-width of a raised cosine in units of one wait."""
    return width * (2 * base * height + Q(3, 4) * height**2)


def check_pulses(k):
    n0 = 2
    while n0**2 < 32 * k:
        n0 *= 2
    n = k * n0
    # Amplitudes in units of delta at N. The ring level is 48 N^3.
    base = 48 * n**3 - 4
    plateau = 44 * n**3
    for error in [-1, 0, 1]:
        assert tick(n, cosine(plateau // 2 + error))[0] == n
        assert tick(n, cosine(base // 2 + error))[0] == n
        assert tick(n, cosine((base + 8) // 2 + error))[0] == 2 * n
    # The second watch's phase sqrt(2)/4 lies strictly between 1/4 and 3/8.
    assert Q(1, 4)**2 < Q(1, 8) < Q(3, 8)**2
    # At the heights bracketing equal action the wide pulse stays below b.
    target = extra_action(Q(1, 8), base, 8)
    assert extra_action(Q(3, 8), base, 2) < target
    assert extra_action(Q(3, 8), base, 3) > target
    # A below-threshold height of at most three cannot cause a ring.
    assert tick(n, cosine((base + 3) // 2 + 1))[0] == n
    assert Q(n0**3, 16) >= 2 * n
    print(f'N = {n}, equal action with wide peak between 2 and 3 units above base')


if __name__ == '__main__':
    check_limits()
    check_flag()
    for ratio in [128, 256, 1024, 2**16]:
        check_pulses(ratio)
