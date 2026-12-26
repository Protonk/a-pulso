# /// script
# requires-python = ">=3.11,<3.15"
# dependencies = ["numpy==2.3.5", "scipy==1.16.3"]
# ///
"""Can a signed velocity profile leave almost no vertical field at one kick?

    uv run --script examples/two_threads/signed.py

The construction closes a finite system exactly. The independent forward
solve includes further rows. Its small residual is numerical evidence only.
See docs/signed-profile.md. Time here is elapsed since the push.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F

import numpy as np
from numpy.polynomial import Chebyshev, Polynomial as P
from scipy.integrate import solve_ivp


def construct(n):
    """Return polynomials p[k] giving a(x) = 2 exp(-x) Σ exp(-2kx) p[k](x)."""
    # Use the rational coefficients directly. Polynomial.deriv and
    # evaluation normally rescale the variable in floating point.
    def derivative(p):
        return P([i*c for i, c in enumerate(p.coef) if i] or [F(0)])

    def vanishes(p):
        return p.coef[0] == sum(c*F(1, 2)**i for i, c in enumerate(p.coef)) == 0

    # An antiderivative of exp(-2kx) p has the form exp(-2kx) q.
    def primitive(p, k):
        q = P([F(0)])
        for _ in range(p.degree()+1):
            q = (derivative(q) - p) * F(1, 2*k)
        assert not (derivative(q) - 2*k*q - p).coef.any()
        assert vanishes(q)
        return q

    # Kill all the finitely many moments used by the mean equation.
    count = (n+1)//2
    seed = P([F(0), F(1, 2), F(-1)]) ** (n+count+3)
    for k in range(1, count+1):
        seed = derivative(seed) - 2*k*seed

    # The list index k means the coefficient of exp(-2kx).
    zero = P([F(0)])
    u, upper = [seed], []
    for m in range(n, 1, -1):
        out = [p + (derivative(p)-2*k*p)*F(1, m*(m-1)) for k, p in enumerate(u)]
        for k, p in enumerate(upper, start=1):
            if k == len(out):
                out.append(zero)
            out[k] = out[k] + F(4, m*m*(m*m-1))*p
        upper, u = u, out

    # Y0 = U1' + q² U2/8. Add the integral of q² U1/2.
    coeff = [derivative(p)-2*k*p for k, p in enumerate(u)] + [zero]
    for k, p in enumerate(upper, start=1):
        coeff[k] = coeff[k] + 2*p
    for k, p in enumerate(u, start=1):
        coeff[k] = coeff[k] + 8*primitive(p, k)
    for p in coeff:
        assert vanishes(p) and vanishes(derivative(p))
    return coeff


def profile(n):
    """Evaluate with guard digits before switching to a floating-point solve."""
    with localcontext() as ctx:
        ctx.prec = 75
        coeff = [[D(c.numerator)/D(c.denominator) for c in p.coef] for p in construct(n)]

        def value(x):
            x = D.from_float(float(x))
            total = D(0)
            for k, p in enumerate(coeff):
                y = D(0)
                for c in reversed(p):
                    y = x*y+c
                total += y*(-(2*k+1)*x).exp()
            return float(2*total)

        a = Chebyshev.interpolate(lambda xs: [value(x) for x in xs], 96, domain=[0, .5])
        grid = np.linspace(0, .5, 201)
        top = max(abs(a(np.linspace(0, .5, 2001))))
        assert top > 0
        np.testing.assert_allclose(a(grid)/top, np.array([value(x) for x in grid])/top,
                                   atol=2e-12, rtol=0)
    return a / top


def replay(a, kick, cutoff):
    """Forward evolution of the excess coefficients at (1,m,0)."""
    m = np.arange(-cutoff, cutoff+1)
    source = abs(m) == 1

    def rhs(t, w):
        q = kick*np.exp(-t)
        neighbors = np.convolve(w, [1, 0, 1], mode="same")
        return -(1+m*m)*w - 1j*q*(neighbors/2 + a(t)*source/4)

    sol = solve_ivp(rhs, (0, .5), np.zeros(len(m), dtype=complex), method="DOP853",
                    max_step=1/400, rtol=2e-13, atol=1e-16, t_eval=np.linspace(0, .5, 1001))
    if not sol.success:
        raise RuntimeError(sol.message)
    return np.max(abs(sol.y)), np.max(abs(sol.y[:, -1]))


if __name__ == "__main__":
    for n in (3, 5, 7):
        a = profile(n)
        print(f"Constructed through row {n}. Largest sampled absolute excess coefficient")
        assert replay(a, 4, n)[1] < 1e-13
        for kick in (4, -4, 3.9):
            peak, end = replay(a, kick, 20)
            assert abs(end-replay(a, kick, 24)[1]) < 1e-13
            print(f"  kick {kick:+4g}  during {peak:.4e}  at H {end:.4e}")
