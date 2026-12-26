"""Numerical check of a fixed wind, two exact dates and three odd modes.

Iterate the Duhamel equation by number of wind interactions. Each finite
iterate has rational coefficients in the basis t^d exp(-k t). Solve at
one order and test at a higher order. This illustrates the calibration
in docs/exact-dates.md and docs/coalescing.md. Lean proves the theorems
for the full evolution.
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


def inverse(matrix):
    """Gauss-Jordan elimination on a small Decimal matrix."""
    size = len(matrix)
    rows = [row + [D(int(i == j)) for j in range(size)] for i, row in enumerate(matrix)]
    for k in range(size):
        pivot = max(range(k, size), key=lambda i: abs(rows[i][k]))
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [x / rows[k][k] for x in rows[k]]
        for i in range(size):
            if i != k:
                rows[i] = [x - rows[i][k] * y for x, y in zip(rows[i], rows[k])]
    return [row[size:] for row in rows]


def derivative(col):
    """Differentiate a finite iterate exactly up to Decimal rounding."""
    result = defaultdict(D)
    for (k, d), c in col.items():
        result[k, d] -= k * c
        if d:
            result[k, d - 1] += d * c
    return result


def collapse(t):
    """Three dates with offsets -1, 0, 1. Only curvature survives."""
    modes = (1, 3, 5, 7)
    columns = [column(p, 23) for p in modes]
    check = [column(p, 27) for p in modes]
    jet = table(check, [t])
    first = [derivative(col) for col in check]
    second = [derivative(col) for col in first]
    jet += [table(first, [t])[1], [x / 2 for x in table(second, [t])[1]]]
    # The top interpolation coefficient is (y_left - 2 y_middle + y_right)/2.
    last = [row[-1] for row in inverse(jet)]
    reference = [[x / 2, -x, x / 2] for x in last]

    def norm(a):
        return sum(abs(x) for row in a for x in row)

    print(f"\nT = {t}, modes {modes}, dates T-h, T, T+h. Fit at 23, check at 27.")
    print("       h             scale       scale / h^2     relative matrix error")
    for power in range(1, 8):
        h = D(10) ** -power
        dates = [t - h, t, t + h]
        # h^2 times the three columns solving for unit dated targets with L = 0.
        response = [[h*h*x for x in row[1:]] for row in inverse(table(columns, dates))]
        size = norm(response)
        scale = h*h / (64 * size)
        error = norm([[x - y for x, y in zip(u, v)] for u, v in zip(response, reference)])
        relative = error / norm(reference)
        print(f"{h:8.1e}     {scale:.6e}     {scale/(h*h):.6e}      {relative:.3e}")
        # Sum the column errors to check the entire target cube.
        for i, row in enumerate(table(check, dates)):
            errors = [dot(row, col) / (h*h) - int(i == j + 1)
                      for j, col in enumerate(zip(*response))]
            assert sum(map(abs, errors)) < D("1e-13")
    assert relative < D("1e-6")
    print(f"The predicted limit of scale / h^2 for this calibration is {1/(64*norm(reference)):.6e}")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 50
        print(f"r = {WIND}, modes {MODES}, L = 0. Fit at order 15, check at order 19.")
        fit = [column(p, 15) for p in MODES]
        test = [column(p, 19) for p in MODES]
        for gap in ("0.8", "0.08", "0.008", "0.0008"):
            experiment(fit, test, (D("0.4"), D("0.4") + D(gap)))
        collapse(D("0.4"))
