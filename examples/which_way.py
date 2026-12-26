"""Numerical rehearsal of the two-cap experiment, Python 3.8+.

Angular quadrature estimates the inputs to the Lean inequalities.
The frequency cutoff and floating point errors are not certified.
No finite Fourier truncation preserves exact silence to every order.
"""

from math import cos, exp, expm1, fsum, isclose, pi

AMPLITUDE = 2.0**-14
ERROR = 1.0e-27
BUDGET = 1.0
TIMES = (0.125, 0.25, 1, 10, 27, 28, 29, 30, 34, 35, 40)


def cap(angle):
    h = cos(angle) - 0.5
    return exp(-1 / h) if h > 0 else 0.0


def estimate(points, modes):
    # phi is even, and psi(y) = phi(y + pi).
    grid = [(2 * pi * j / points, cap(2 * pi * j / points)) for j in range(points)]
    a = [fsum(v * cos(p * y) for y, v in grid) / points for p in range(modes + 1)]
    mass = 2 * fsum(p * abs(v) for p, v in enumerate(a))
    feedback = 2 * (AMPLITUDE * mass) ** 3
    assert AMPLITUDE * mass < 0.5

    def row(t):
        overlap = a[0] ** 2 + 2 * fsum(
            (-1) ** p * exp(-2 * p * p * t) * a[p] ** 2 for p in range(1, len(a))
        )
        first = AMPLITUDE**2 * overlap / 2
        low = exp(-t) * (first - feedback)
        high = exp(-t) * (abs(first) + feedback)
        peg = 2 * BUDGET / expm1(2 * t)
        return overlap, low, high, peg

    return a[1], mass, [row(t) for t in TIMES]


def verdict(low, high, peg):
    # For the positive branch, the worst meter reading is S - ERROR.
    # Test it against peg + ERROR. Reflect for the negative branch.
    if low > peg + 2 * ERROR:
        return "sign recorded"
    if high < ERROR:
        return "zero compatible"
    return "undecided"


def main():
    coarse, mass0, rows0 = estimate(1024, 160)
    first, mass, rows = estimate(2048, 320)
    assert isclose(coarse, first, rel_tol=1e-10)
    assert isclose(mass0, mass, rel_tol=1e-6)
    print("Two smooth caps, numerical estimates only")
    print(f"amplitude = {AMPLITUDE:g}, A = B_grad = {mass:.8f}")
    print(f"probe d = 1/8, absolute initial slope = {AMPLITUDE * first / 8:.8g}")
    print(f"action bound = {BUDGET:g}, absolute meter error = {ERROR:g}")
    print("   time    overlap    lower S+    upper |S|         peg    fresh reading")
    seen = set()
    for t, (overlap, low, high, peg), check in zip(TIMES, rows, rows0):
        outcome = verdict(low, high, peg)
        assert outcome == verdict(*check[1:])
        seen.add(outcome)
        print(f"{t:7.3f}  {overlap:9.2e}  {low:10.3e}   {high:10.3e}  {peg:10.3e}    {outcome}")
    assert seen == {"undecided", "sign recorded", "zero compatible"}


if __name__ == "__main__":
    main()
