"""Check the moving annulus in docs/annulus.md using only the standard library.

Sample the work balance and the scaled rate after division by the positive
factor θ. These are prescribed inputs satisfying bounds on size.
"""

from collections import Counter
from math import ceil, exp, fsum, pi, sqrt


def bump(z, dilation):
    width = 0.6 * dilation
    w = (z - dilation) / width
    if abs(w) >= 1:
        return 0.0, 0.0
    a = 1 - w * w
    chi = exp(-1 / a)
    return chi, -2 * w * chi / (width * a * a)


def integral(f, dilation):
    step = 1.2 * dilation / 60000
    points = (0.4 * dilation + (i + 0.5) * step for i in range(60000))
    return 4 * pi * step * fsum(z*z*f(z, *bump(z, dilation)) for z in points)


def check_rates(rho, scale, reference):
    # Count lattice points by squared radius, retaining both signs.
    end = ceil(1.6 * scale / rho)
    one = Counter(i*i for i in range(-end, end + 1))
    three = Counter({0: 1})
    for _ in range(3):
        new = Counter()
        for p, a in three.items():
            for q, b in one.items():
                new[p+q] += a*b
        three = new
    rows = []
    for k, count in three.items():
        z = rho * sqrt(k)
        v, d = bump(z, scale)
        if v:
            # At the earlier date with mesh 0.1 this row was empty.
            assert bump(0.1 * sqrt(k), scale)[0] == 0
            rows.append((count * rho**3, z, v, d))
    mass = fsum(n*v*v for n, z, v, d in rows)
    moment = fsum(n*z*z*v*v for n, z, v, d in rows)
    derivative = fsum(n*(3*v*v + 2*z*v*d) for n, z, v, d in rows)
    # β = ρ θ′(ρ)/θ(ρ) from the exact heat payment.
    beta = (4*moment - mass - derivative)/mass
    signed, marks = [], []
    for n, z, v, d in rows:
        b = (z*z - 1 - beta/4)*v - z*d/2
        work = 2*v*b
        energy_deriv = -(2 + beta/2)*v*v - z*v*d
        assert abs(work - energy_deriv - 2*z*z*v*v) < 1e-12
        signed.append(n*work)
        marks.append(n*max(0, min(-work, -energy_deriv)))
    assert abs(fsum(signed)) < 1e-12
    assert abs(fsum(marks) - fsum(map(abs, signed))/2) < 1e-12
    print(f"{rho:8g}  {fsum(signed): .3e}  {fsum(marks):.9f}")
    assert abs(fsum(marks)/reference - 1) < 0.01


def sample_convolution(rho, scale):
    # Sample both annulus boundaries in three directions. The uniform
    # estimate in the note uses compactness, independently of these samples.
    values = []
    end = ceil(1.6 * scale / rho)
    shell = [bump(rho * sqrt(k), scale)[0] for k in range(end**2 + 1)]
    axis = range(-end, end + 1)
    active = [(i, j, k, shell[i*i + j*j + k*k])
              for i in axis for j in axis for k in axis
              if i*i + j*j + k*k <= end**2 and shell[i*i + j*j + k*k]]
    for count in [1, 2, 3]:
        for magnitude in [ceil(0.4 * scale / (rho * sqrt(count))),
                          int(1.6 * scale / (rho * sqrt(count)))]:
            a, b, c = [magnitude] * count + [0] * (3-count)
            conv = rho**3 * fsum(chi * shell[sq] for i, j, k, chi in active
                if (sq := (a-i)**2 + (b-j)**2 + (c-k)**2) <= end**2)
            values.append(conv)
    assert min(values) > 0
    print(f"Smallest of six sampled convolutions at mesh {rho} = {min(values):.7f}")


def main():
    # Choose the dilation using the mass and second moment of the bump.
    scale = sqrt(integral(lambda z, v, d: v*v, 1) /
                 (4 * integral(lambda z, v, d: z*z*v*v, 1)))
    reference = integral(lambda z, v, d: abs((z*z - 1)*v*v - z*v*d/2), scale)
    print(f"Radial integral of |L|/2 = {reference:.9f}")
    print("    mesh     ρΣw/θ        ρΣm/θ")
    for rho in [0.02, 0.0125, 0.01, 0.0075]:
        check_rates(rho, scale, reference)
    for rho in [0.02, 0.0125]:
        sample_convolution(rho, scale)


if __name__ == "__main__":
    main()
