"""The late oblique kick, inserted just after the second scheduled kick.

Replay the original shear exactly. For the nonlinear edit, evaluate the
analytic error certificate with rational bounds. No PDE time stepping.
Run with python3 -B examples/terminal.py.
"""
from fractions import Fraction as F


R = F(1, 24)
GAMMA = R / 2
HALF_LIVES = 40
DELTA = F(1, 2**HALF_LIVES)
Y, SHIFT, W = (0, 1, 0), (1, 1, 0), (-1, 1, 0)


def replay():
    """The scalar calculation is identical in every hidden direction."""
    kicks = (-F(1, 16), (1 + DELTA)/16, -DELTA/16)
    a = kicks[0]
    b = DELTA*a + kicks[1]
    end = DELTA*b + kicks[2]
    action = (a*a + b*b)*(1 - DELTA**2)/2
    if (a, b, end) != (-F(1, 16), F(1, 16), 0) or sum(kicks) != 0:
        raise ArithmeticError("The original loop must return to rest with zero impulse")
    if action != (1 - DELTA**2)/256 or 3*(sum(map(abs, kicks)) + R) > F(7, 8):
        raise ArithmeticError("Unexpected action or insufficient budget for the probe")
    return b


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def shell(n, M):
    """Dilate n rational unit vectors on the circle by the same radius."""
    D = 2
    for t in range(1, n+1):
        D *= 1 + t*t
    N = M*D
    modes = []
    for t in range(1, n+1):
        scale = N // (1 + t*t)
        modes.append((2*t*scale, 0, (t*t - 1)*scale))
    if len(set(modes)) != n:
        raise ArithmeticError("Two hidden directions coincide")
    return D, N, modes


def check_pair(p, column, N, D, M):
    q = tuple(x + y for x, y in zip(column, SHIFT))
    v = (-F(1, q[0]), 1, 0)
    if p[0] < M or dot(p, p) != N*N or dot(Y, p) or dot(v, q):
        raise ArithmeticError("Invalid shell or nontransverse velocity")
    if not 0 <= dot(q, q) - N*N <= 4*N or dot(v, v) > 4 or abs(dot(v, p)) > D:
        raise ArithmeticError("Probe exceeds the length, size or tilt bound")

    # Both advection orders, with the common amplitude N² b γ / 2 factored out.
    for sign in (-1, 1):
        k = tuple(x + sign*y for x, y in zip(q, p))
        raw = tuple(dot(Y, q)*x + sign*dot(v, p)*y for x, y in zip(v, Y))
        pressure = F(dot(raw, k), dot(k, k))
        projected = tuple(x - pressure*y for x, y in zip(raw, k))
        if dot(projected, k) or dot(projected, projected) > (2 + D)**2:
            raise ArithmeticError("Invalid pressure projection")
        if sign == -1 and p == column:
            if k != SHIFT or raw == W or projected != W:
                raise ArithmeticError("The matching low wave must survive pressure")
        elif dot(k, k) < M*M:
            raise ArithmeticError("Unexpected low frequency")


def enclosure(lo, hi):
    """Round outwards in units of 10⁻¹²."""
    return f"[{lo*10**12 // 1}, {-(-hi*10**12 // 1)}]"


def check(n):
    b = replay()
    M = 2**70
    D, N, modes = shell(n, M)
    for p in modes:
        for column in modes:
            check_pair(p, column, N, D, M)

    # Each coast has h = log(1/δ)/N² = 40 log(2)/N². Use log(2) ≤ 1.
    h_upper = F(HALF_LIVES, N*N)
    rate = 7*N + F(N*N*(2 + D), M)
    error = 48*h_upper*rate + 9*DELTA
    # The matching target is (b γ / 4) W sin(ℓ·x). Away from it the target is zero.
    x = (b*GAMMA/4)**2 / 2
    # x/(1+x) ≤ 1-exp(-x) ≤ x. At rest G = 1.
    matched = (x/(1 + x) - error, x + error)
    other = (0, error)
    tolerance = F(1, 10**8)
    if n < 2 or matched[0] - other[1] <= 2*tolerance:
        raise ArithmeticError("The certified intervals do not separate two rows")
    # For every s in [0, 1], exp(-2s) ≥ exp(-1/3)^6 ≥ (2/3)^6 ≥ 1/12.
    later_x = x / 12**2
    later = (later_x/(1 + later_x) - error, x + error)
    if later[0] - other[1] <= 2*F(1, 10**10):
        raise ArithmeticError("The gap must survive one further time unit")

    print(f"{n} hidden directions, D = {D}, M = 2^70, N = D M.")
    print(f"Each coast lasts {HALF_LIVES} log(2)/N², giving δ = 2^−{HALF_LIVES}.")
    print("Original amplitudes −1/16, 1/16, 0. Zero impulse, one public record.")
    print(f"After kick two insert the probe with γ = {GAMMA}, radius r = {R}.")
    print("Certified intervals for 1 − G in units of 10⁻¹²")
    print(f"  matching probe  {enclosure(*matched)}")
    print(f"  other probes    {enclosure(*other)}")
    print(f"At tolerance 10⁻⁸ these {n} rows require {(n-1).bit_length()} bits.")
    print(f"For every wait in [0, 1] the matching interval fits in {enclosure(*later)}.")
    print("The other interval is unchanged. Tolerance 10⁻¹⁰ still separates the rows.")


if __name__ == "__main__":
    check(5)
