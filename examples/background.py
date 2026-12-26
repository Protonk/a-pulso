"""Compute the new signed row after the same transverse kick on two shears.

Run python3 -B examples/background.py. Fourier arithmetic is exact.
We use floating point to display discounts and switch-off readings.
"""

from fractions import Fraction
from math import exp


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cosine(k, amplitude):
    row = tuple(Fraction(x, 2) for x in amplitude)
    return {k: row, tuple(-x for x in k): row}


def mixed_imaginary(u, w, k):
    """Imaginary part of the projected mixed advection for real input rows."""
    out = [Fraction(0)] * 3
    for first, second in ((u, w), (w, u)):
        for p, a in first.items():
            q = tuple(x-y for x, y in zip(k, p))
            if q in second:
                for i, b in enumerate(second[q]):
                    out[i] -= dot(a, q)*b
    normal = dot(out, k) / dot(k, k)
    return tuple(x-normal*y for x, y in zip(out, k))


def main():
    y = Fraction(1, 9)
    kick = cosine((0, 1, 0), (0, 0, y))
    row = (1, 1, 0)
    print("One unit of sustained flow after the kick")
    print("sign    action         G        discount    Im w'(1,1,0) along e3")
    for sign in (1, -1):
        u = cosine((1, 0, 0), (0, sign, 0))
        # The new row is absent from the kick and its self-advection.
        assert row not in u and row not in kick
        slope = mixed_imaginary(u, kick, row)
        assert slope == (0, 0, -sign*y/4)
        mass = sum(abs(v[1]) for v in u.values())
        action = mass*mass
        assert 3*y < exp(-action)
        print(f"{sign:+d}        {action}        {exp(-action/2):.6f}   "
              f"{exp(-action):.6f}    {slope[2]}")

    print("\nThe same final unit after eleven earlier units")
    print(f"Full raw force cost {3*12}, initial G {exp(-0.5):.6f}")
    print(f"Kick cost {float(3*y):.6f}, suffix discount {exp(-1):.6f}")
    assert exp(-12) < 3*y < exp(-1)


if __name__ == "__main__":
    main()
