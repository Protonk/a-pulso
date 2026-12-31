"""The eight rows of §1.16.1 and the finite cancellation of §1.28.10.

Run with Python 3. Only the standard library is needed. The chosen fields
have dyadic coefficients. The pressure correction in the second example
is computed at every nonzero output before checking cancellation."""

from itertools import product


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3))


def determinant(a, b, c):
    return dot(a, cross(b, c))


def minus(x):
    return tuple(-a for a in x)


def circulation(alpha):
    # Sections 1.14.2, 1.16.1 with h = 2, one column per signed key.
    u = {(0, 1, 0): (16, 0, 0), (1, 0, 0): (0, 0, 2),
         (1, 1, 0): (0, 0, -4j), (1, 2, 0): (0, 0, -2)}
    u.update({minus(p): tuple(a.conjugate() for a in v) for p, v in u.items()})
    omega = {p: tuple(1j*a for a in cross(p, v)) for p, v in u.items()}
    incoming = dict.fromkeys(u, 0)
    positive = dict.fromkeys(u, 0)
    edges = {}
    for p, q in product(u, repeat=2):
        k = minus(q)
        h = tuple(x-y for x, y in zip(q, p))
        if h not in u:
            continue
        # Plunian, Stepanov and Verma (3.11), (3.15), k + p + h = 0.
        base = (dot(p, u[h])*dot(u[p], u[k])).imag
        correction = (determinant(u[k], u[p], omega[h])
                      + determinant(u[k], omega[p], u[h])
                      + determinant(omega[k], u[p], u[h])).real
        value = base + alpha*correction
        edges[p, q] = value
        incoming[q] += value
        positive[p] += max(0, value)
    assert all(edges[p, q] == -edges[q, p] for p, q in edges)
    gross = sum(positive.values())
    losses = sum(max(0, -a) for a in incoming.values())
    partial = 2*edges[(1, 2, 0), (1, 1, 0)]
    print(f"alpha={alpha}  gross={gross:g}  net losses={losses:g}  "
          f"Theta={gross-losses:g}  J(2 to 1)={partial:g}")
    # At each output compare the two orders taken together.
    combined = {}
    for (p, q), value in edges.items():
        h = tuple(x-y for x, y in zip(q, p))
        combined[p, q] = value + edges[h, q]
    return (incoming, combined), (gross, losses, gross-losses, partial)


# Section 1.28.10. Compute the full quadratic convolution, both orders
# and the Fourier projection at all outputs of a finite initial field.
psi = {(1, 0, 0): 0.5, (-1, 0, 0): 0.5, (0, 1, 0): 0.5, (0, -1, 0): 0.5}
velocity = {p: [-1j*p[1]*z, 1j*p[0]*z, 0] for p, z in psi.items()}
for p, q in product(psi, repeat=2):
    k = tuple(a+b for a, b in zip(p, q))
    if any(k):
        velocity.setdefault(k, [0, 0, 0])[2] += psi[p]*psi[q]


def ordered_inputs():
    for p, q in product(velocity, repeat=2):
        k = tuple(a+b for a, b in zip(p, q))
        if any(k):
            yield k, p, q, dot(p, p)+dot(q, q), -1j * dot(velocity[p], q)


def project(k, row):
    part = dot(k, row)/dot(k, k)
    return tuple(x-part*y for x, y in zip(row, k))


def nonlinear(order):
    out = {}
    for k, _, q, rate, factor in ordered_inputs():
        row = out.setdefault(k, [0j, 0j, 0j])
        scale = factor * (-rate)**order
        for j in range(3):
            row[j] += scale * velocity[q][j]
    return {k: project(k, row) for k, row in out.items()}


def check_empty_edges(derivative):
    # At each k = 2p+q, index by the transported key, as in Brocot.incoming.
    for p, q in product(psi, repeat=2):
        if dot(p, q):
            continue
        k = tuple(2*a+b for a, b in zip(p, q))
        assert k not in velocity
        inputs = {}
        for output, _, j, rate, factor in ordered_inputs():
            if output == k:
                term = project(k, tuple(factor*v for v in velocity[j]))
                if any(term):
                    inputs[j] = rate, term
        first = tuple(a+b for a, b in zip(p, q))
        second = tuple(2*a for a in p)
        z = cross(p, q)[2] / 4
        assert inputs == {first: (3, (0, 0, z)), second: (5, (0, 0, -z))}
        assert derivative[k] == (0, 0, (5-3)*z)


def check():
    initial, first = circulation(0)
    changed, second = circulation(-0.5)
    assert initial == changed
    assert first == (512, 256, 256, -256)
    assert second == (2048, 256, 1792, -512)

    assert not any(any(v) for v in nonlinear(0).values())
    # With B zero, only the heat rates enter its first derivative.
    derivative = nonlinear(1)
    check_empty_edges(derivative)
    assert derivative[2, 1, 0] == (0, 0, 0.5)
    print("Every nonlinear output vanishes. B'(2,1,0) = (0,0,1/2).")


if __name__ == "__main__":
    check()
