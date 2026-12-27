"""Can a measured signal return exactly to zero after moving another row?

Numerical illustration of docs/signal-return.md. The Lean theorem has
no Fourier cutoff. We choose the background on a coarse mesh, then test
the same coefficients on a finer mesh with more Fourier rows.
"""

from math import exp

S, H = 0.5, 1.0
SIZE = 1/32


def direct(t, p, q):
    """The exact first-order response for p A + q A', A = 4(P''+P')."""
    r, d = (t-S)*(H-t), S+H-2*t
    dp = 5*r**4*d
    ddp = 20*r**3*d**2 - 10*r**4
    return exp(S-t) * (p*dp + q*ddp)


def evolution(eps, response, z, start, stop, steps):
    """Yield time and all feedback rows, carrying the initial state through."""
    # For m >= 0, vertical excess at (1,m,0) is eps*(-i)**m*y_m.
    # Evolve y_1 - R and supply R analytically. This avoids subtracting
    # two numerically integrated lobes to find the small terminal feedback.
    cutoff = len(z) - 1
    rates = [1 + m*m for m in range(cutoff+1)]
    h = (stop-start)/steps

    def rhs(t, z):
        c = eps * exp(S-t)
        y = z + [0.]
        y[1] += response(t)
        return [-z[0] - c*y[1]] + [
            -rates[m]*z[m] + c*(y[m-1]-y[m+1])/2
            for m in range(1, cutoff+1)]

    def shift(dz, step):
        return [a + step*b for a, b in zip(z, dz)]

    for j in range(steps):
        t = start + j*h
        yield t, z
        k1 = rhs(t, z)
        k2 = rhs(t+h/2, shift(k1, h/2))
        k3 = rhs(t+h/2, shift(k2, h/2))
        k4 = rhs(t+h, shift(k3, h))
        z = [a + h*(b+2*c+2*d+e)/6 for a, b, c, d, e in zip(z, k1, k2, k3, k4)]
    yield stop, z


def solve(eps, p, q, cutoff, steps):
    peak = 0.
    for t, z in evolution(eps, lambda t: direct(t, p, q), [0.] * (cutoff+1), S, H, steps):
        peak = max(peak, abs(eps * (z[1]+direct(t, p, q))))
    assert direct(S, p, q) == direct(H, p, q) == 0.
    return peak, eps*z[1], eps*z[0], -eps*z[2]


def experiment(eps):
    first = solve(eps, 1., 0., 5, 512)
    second = solve(eps, 0., 1., 5, 512)
    assert first[2] < 0 and second[2] < 0
    assert first[3] > 0 and second[3] < 0
    x, y = first[1], second[1]
    scale = SIZE/(abs(x)+abs(y))
    p, q = scale*y, -scale*x
    assert abs(abs(p)+abs(q)-SIZE) < 1e-15
    coarse = solve(eps, p, q, 5, 512)
    peak, end, row0, row2 = solve(eps, p, q, 10, 2048)
    remaining = max(abs(row0), abs(row2))
    assert peak > remaining > 0.
    assert abs(end) < 1e-6*remaining
    assert max(abs(coarse[2]-row0), abs(coarse[3]-row2)) < 1e-6*remaining
    print(f"{eps:+.6f}  {p:+.7f}  {q:+.7f}   {peak:.3e}  "
          f"{end:+.3e}  {row0:+.3e}  {row2:+.3e}")


if __name__ == "__main__":
    print("Numerical check. The exact direct response at H is zero.")
    print("kick            p           q        peak |T|     T(H)        Re row 0    Re row 2")
    for kick in (1/16, 1/32, 1/64, -1/16):
        experiment(kick)
