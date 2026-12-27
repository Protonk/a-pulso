"""Fit three profiles, then let the same state coast. No new kick or reset.

Numerical illustration of docs/return-rate.md. The Lean proof takes no
Fourier cutoff and does not depend on the scale chosen here.
"""

from functools import lru_cache
from math import comb, exp, fsum, isclose

from signal_return import H, S, evolution

AMPLITUDE = 1e-11


@lru_cache(maxsize=32768)
def derivatives(t):
    """First five derivatives of the smooth seed, rescaled to peak at 1."""
    q = (t - 5/8) * (7/8 - t)
    if q <= 0:
        return (0.,) * 6
    # Differentiate q² φ' = q' φ. The entries below are derivatives of q².
    d = 1.5 - 2*t
    square = (q*q, 2*q*d, 2*d*d - 4*q, -12*d, 24)
    v = [exp(64 - 1/q)]
    for n in range(5):
        terms = (comb(n, j)*square[j]*v[n+1-j] for j in range(1, n+1))
        v.append((d*v[n] - 2*n*v[n-1] - fsum(terms)) / square[0])
    return tuple(v)


def dot(a, b):
    return fsum(x*y for x, y in zip(a, b))


def fit(eps):
    # First fit on a coarser grid. Every column has zero direct return.
    columns = []
    for j in (1, 2, 3):
        def response(t):
            return exp(S-t)*derivatives(t)[j]

        for _, z in evolution(eps, response, [0.] * 7, S, H, 1024):
            pass
        columns.append((-z[1]/eps**2, -z[0]/eps, z[2]/eps))

    f, k, j2 = zip(*columns)
    cross = (f[1]*k[2] - f[2]*k[1], f[2]*k[0] - f[0]*k[2], f[0]*k[1] - f[1]*k[0])
    # Target B = AMPLITUDE |ε|³. The minus sign converts scaled J to the row.
    scale = -AMPLITUDE * abs(eps) / dot(cross, j2)
    return tuple(scale*x for x in cross)


def experiment(eps):
    weights = fit(eps)

    def response(t):
        return exp(S-t)*dot(weights, derivatives(t)[1:4])

    # Reintegrate on a finer grid, keeping twice as many positive rows.
    steps = 4096
    masses, forces = [], []
    for t, z in evolution(eps, response, [0.] * 13, S, H, steps):
        jet = derivatives(t)
        u, du, ddu = (dot(weights, jet[i:i+3]) for i in (1, 2, 3))
        a = 4*(du + u)
        forces.append(abs(4*(ddu + 2*du + u)))
        # Two conjugate keys at row zero, four keys per positive row.
        mass = abs(eps)*exp(S-t) + 2*abs(a/2 + eps*z[0])
        mass += 4*abs(eps)*(abs(z[1] + response(t)) + fsum(map(abs, z[2:])))
        masses.append(mass**2)

    h = (H-S)/steps
    action = h * (fsum(masses) - (masses[0] + masses[-1])/2)
    price = 3 * (abs(eps) + h*fsum(forces))
    center, test, stored = eps*z[0], eps*z[1], -eps*z[2]
    predicted = eps * exp(S-H) * stored / 2

    # Hand off every computed row, including both cancellation residuals.
    delay = 1e-5
    for _, after in evolution(eps, lambda _: 0., z, H, H+delay, 4):
        pass
    measured = eps*(after[1]-z[1])/delay
    print(f"{eps:+.5f}  {price:.3f}  {action:.3e}  {center:+.2e}  {test:+.2e}  "
          f"{stored:.4e}  {predicted:+.5e}  {measured:+.5e}")
    assert price < 1
    assert isclose(stored, AMPLITUDE * abs(eps)**3, rel_tol=1e-5)
    assert max(abs(center), abs(test)) < 1e-5 * stored
    assert isclose(predicted, measured, rel_tol=1e-4)


if __name__ == "__main__":
    print("Numerical replay followed by an unforced coast")
    print("kick      price  action     row 0      test       row 2       slope formula  coast secant")
    for kick in (1/8, 1/16, 1/32, -1/16):
        experiment(kick)
