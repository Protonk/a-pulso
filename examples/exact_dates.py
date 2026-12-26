"""Numerical check of a fixed wind, two exact dates and three odd modes.

Iterate the Duhamel equation by number of wind interactions. Each finite
iterate has rational coefficients in the basis t^d exp(-k t). Solve at
one order and test at a higher order. This illustrates the calibration
in docs/exact-dates.md. Lean proves the theorem for the full evolution.
"""

from collections import defaultdict
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q

WIND = Q(1, 16)
MODES = (1, 3, 5)


def propagate(out, a, k, d, c):
    """Add the solution of u' + a u = c t^d exp(-k t) with u(0) = 0."""
    if a == k:
        out[k, d + 1] += c / (d + 1)
        return
    value = c / (a - k)
    out[k, d] += value
    for j in range(d, 0, -1):
        value = -j * value / (a - k)
        out[k, j - 1] += value
    out[a, 0] -= value


def column(p, order):
    """C(t) for b_p = 1. The evolved rows are exp(t) Im z_j(t)."""
    rows = {p: {(p * p, 0): Q(p)}}
    signal = defaultdict(Q)
    for step in range(1, order + 1):
        new = defaultdict(lambda: defaultdict(Q))
        for j, terms in rows.items():
            for i, sign in ((j + 1, 1), (j - 1, -1)):
                # A row cannot reach the meter in fewer than i more steps.
                if i < 0 or i > order - step:
                    continue
                factor = sign * WIND * (2 if i == 0 else 1)
                for (k, d), c in terms.items():
                    if c:
                        propagate(new[i], i * i, k + 1, d, factor * c)
        rows = new
        for key, c in rows.get(0, {}).items():
            signal[key] -= c
    assert sum(c for (k, d), c in signal.items() if d == 0) == 0
    return {key: D(c.numerator) / D(c.denominator) for key, c in signal.items() if c}


def table(columns, dates):
    # L is the surviving constant. No finite stopping time stands in for it.
    result = [[col[0, 0] for col in columns]]
    for t in dates:
        result.append([sum(c * t**d * (-k * t).exp() for (k, d), c in col.items())
                       for col in columns])
    return result


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return [a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3)]


def experiment(low, high, dates):
    limit, first, last = table(low, dates)
    # Columns of the inverse for (0,1,0) and (0,0,1).
    u, v = cross(last, limit), cross(limit, first)
    det = dot(first, u)
    scale = abs(det) / (64 * sum(abs(x) for x in u + v))
    check = table(high, dates)
    print(f"dates {dates[0]}, {dates[1]}    common scale {scale:.6e}")
    for y, z in ((1, 1), (1, -1), (D('0.5'), 0)):
        b = [scale * (y * s + z * t) / det for s, t in zip(u, v)]
        # 3 W_{-1} is bounded by 6|r| + 12 sum |b_i|. B = 1.
        assert 6 * D(WIND.numerator) / WIND.denominator + 12 * sum(map(abs, b)) < 1 - D(-1).exp()
        readings = [dot(row, b) / scale for row in check]
        error = max(abs(s - t) for s, t in zip(readings, (0, y, z)))
        assert error < D("1e-14")
        profile = " ".join(f"{x:+.6e}" for x in b)
        print(f"  ({y:>3},{z:2})   b = {profile}   max error / scale {error:.1e}")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 50
        print(f"r = {WIND}, modes {MODES}, L = 0. Fit at order 15, check at order 19.")
        fit = [column(p, 15) for p in MODES]
        test = [column(p, 19) for p in MODES]
        for gap in ("0.8", "0.08", "0.008", "0.0008"):
            experiment(fit, test, (D("0.4"), D("0.4") + D(gap)))
