"""A phase-dependent low mode from opposite kicks. See docs/phase.md.

Numerical check of a tridiagonal system, truncated to |m| <= M.
Time is tau = N² t. We evolve a_m = exp(t) c_m and integrate W₀² dt.
"""

from math import ceil, exp, log

BASE, ALPHA, GAMMA = 1/2, 1/16, 1/16
C = 1 - exp(-1)


def coast(a, n, start, stop, initial_s, step):
    """Advance through one smooth piece, using its own s at BOTH ends."""
    m = len(a) // 2
    rates = [j*j for j in range(-m, m + 1)]

    def rhs(tau, rows):
        s = initial_s * exp(start - tau)
        k = -0.5j * ALPHA * s / n
        padded = [0j] + rows + [0j]
        deriv = [-r * z + k * (padded[j] + padded[j + 2])
                 for j, (r, z) in enumerate(zip(rates, rows))]
        w = ALPHA * abs(s) + exp(-tau / n**2) * sum(map(abs, rows)) / n
        return deriv, w**2

    def advance(rows, deriv, dt):
        return [z + dt * dz for z, dz in zip(rows, deriv)]

    count = ceil((stop - start) / step)
    h = (stop - start) / count
    action = 0.0
    for i in range(count):
        t = start + i * h
        k1, p1 = rhs(t, a)
        k2, p2 = rhs(t + h/2, advance(a, k1, h/2))
        k3, p3 = rhs(t + h/2, advance(a, k2, h/2))
        k4, p4 = rhs(t + h, advance(a, k3, h))
        a = [z + h/6 * (u + 2*v + 2*w + x)
             for z, u, v, w, x in zip(a, k1, k2, k3, k4)]
        action += h/6 * (p1 + 2*p2 + 2*p3 + p4)
    return a, action


def run(n, sign, m=5, step=0.01):
    """Return the sine amplitude with slow heat decay removed, and fast action."""
    a = [0j] * (2*m + 1)
    a[m] = -1j * BASE
    kick = sign * GAMMA * n
    a[m + 1] += kick
    a, first = coast(a, n, 0, 1, 1, step)
    a[m + 1] -= exp(1 / n**2) * kick
    a, second = coast(a, n, 1, 2 * log(n), -C, step)
    return -a[m].imag, first + second


def check_resolution(sign):
    base = run(64, sign)
    for refined in (run(64, sign, step=0.005), run(64, sign, m=8)):
        if max(abs(x - y) for x, y in zip(base, refined)) > 1e-9:
            raise ArithmeticError("Refining the step or band changed the result")


if __name__ == "__main__":
    for sign in (1, -1):
        check_resolution(sign)
        print(f"phase sign {sign:+d}")
        print("     N    sine amplitude     fast action")
        for n in (8, 32, 128, 512, 2048):
            b, d = run(n, sign)
            print(f"{n:6}    {b:14.10f}    {d:12.8f}")
        target = BASE + sign * ALPHA * GAMMA * C / 2
        defect = (ALPHA + GAMMA)**2 * C
        print(f" limit    {target:14.10f}    {defect:12.8f}")
        if abs(b - target) > 1e-8 or abs(d - defect) > 1e-4:
            raise ArithmeticError("Largest frequency missed the predicted limits")
