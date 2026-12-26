"""Exact flatness at the switch and a certified later sine signal.

The horizontal wind is 2r sum_p cos(p y). At x-frequency one the
initial vertical rows are z_p, with z_1 = r. The negative x rows
are supplied by reality. No discretization in space or time.
"""

from fractions import Fraction as F
from math import comb

D = 64
R = F(1, D)
L = 2**20
ZERO = (0, 0)


def derivatives(tones, initial, order):
    """Return D^n times the n-th time derivatives of the mean at zero.

    v[n] holds *all* reachable transverse frequencies of that derivative.
    The first pass uses Gaussian integers and the final pass rational pairs.
    """
    v = [initial]
    for n in range(order):
        w = {j: (-D*(1+j*j)*x, -D*(1+j*j)*y) for j, (x, y) in v[n].items()}
        # Differentiate exp(-p² t) z_{j±p}(t) by the product rule.
        # The remaining factor -i swaps the parts and negates the real input.
        for ell, layer in enumerate(v):
            for p in tones:
                weight = comb(n, ell) * (-D*p*p)**(n-ell)
                for j, (x, y) in layer.items():
                    for k in (j-p, j+p):
                        a, b = w.get(k, ZERO)
                        w[k] = (a + weight*y, b - weight*x)
        v.append({j: z for j, z in w.items() if z != ZERO})
    return [layer.get(0, ZERO) for layer in v]


def solve(system):
    """Rational elimination on a real augmented matrix."""
    rows = [list(map(F, row)) for row in system]
    for i in range(len(rows)):
        pivot = next(k for k in range(i, len(rows)) if rows[k][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for k, row in enumerate(rows):
            if i != k and row[i]:
                rows[k] = [x - row[i]*y for x, y in zip(row, rows[i])]
    return [row[-1] for row in rows]


def experiment(m):
    tones = [1] + [i*L for i in range(1, m+1)]
    cols = [derivatives(tones, {p: (1, 0)}, m) for p in tones]
    system = []
    for n in range(1, m+1):
        a, b = cols[0][n]
        u, v = zip(*(col[n] for col in cols[1:]))
        system.append([*u, *(-y for y in v), -a*R])
        system.append([*v, *u, -b*R])
    x = solve(system)
    extra = list(zip(x[:m], x[m:]))
    field = dict(zip(tones, [(R, 0), *extra]))
    jets = derivatives(tones, field, m+1)
    assert jets[:-1] == [ZERO]*(m+1) and jets[-1] != ZERO

    # The single low oblique wave alone has nonzero initial slope.
    assert derivatives([1], {1: (R, 0)}, 1)[1] == (0, -R)
    # A norm upper bound avoids even taking an irrational square root.
    cap = max(abs(a)+abs(b) for a, b in extra)
    gap = m*(2*R + 2*cap)/L                 # Slice.launch_distance
    assert gap < R**2 * F(1, 8) / 16 and gap < R
    assert 3*(4*R + gap) < 15*R             # one kick from rest
    lower = R**2 * F(1, 8) / 4 - 2*gap      # reference_signal and follow
    assert lower >= F(1, 262144)
    return field, gap, lower


if __name__ == "__main__":
    print(f"r = {R}, L = {L}, release at 1, read throughout [9/8, 5/4]")
    print("zero orders   first nonzero   W_-1 gap at most   sine at least")
    for depth in range(1, 8):
        field, gap, lower = experiment(depth)
        print(f"    0..{depth}            {depth+1}           {float(gap):.5e}       {float(lower):.5e}")
    print("Signed vertical coefficients for depth two")
    for p, (a, b) in experiment(2)[0].items():
        print(f"  (1, {p}, 0)    real {a}    imaginary {b}")
