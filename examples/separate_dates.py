"""Compare a single cut with the two dates in §1.42.6.

Run python3 -B examples/separate_dates.py. Both signs of each row are kept.
For the work, sum ordered products directly before comparing with the
primitive in the paper.
"""

from cmath import exp
from math import cos, isclose, pi, sin

from triads import dot, minus, project


def velocity(t):
    c = 2 - cos(4*pi*t)
    shear = 2*pi*sin(4*pi*t)
    z = c * exp(2j*pi*t)
    rows = {(0, 1, 0): (shear, 0, 0)}
    for a in (1, 2):
        rows[a, 0, 0] = (0, 0, 1j*z)
        rows[a, 1, 0] = (0, 0, z)
    rows.update({minus(p): tuple(x.conjugate() for x in v) for p, v in rows.items()})
    return rows


def work(rows, p):
    total = [0j]*3
    for q, v in rows.items():
        k = tuple(x-y for x, y in zip(p, q))
        if k in rows:
            for j in range(3):
                total[j] -= 1j * dot(p, v) * rows[k][j]
    return 2 * dot(tuple(x.conjugate() for x in rows[p]), project(p, total)).real


def readings(rows, p, t):
    a = abs(p[0])
    c = 2 - cos(4*pi*t)
    dc = 4*pi*sin(4*pi*t)
    energy = sum(abs(x)**2 for x in rows[p])
    if a:
        sign = 1 if p[1] else -1
        prefix = sign * a * (c**3-1)/3
        expected = sign * a * dc * c**2
        slope = 2*c*dc
    else:
        prefix = expected = 0
        slope = dc * 8*pi**2*cos(4*pi*t)
    rate = work(rows, p)
    assert isclose(rate, expected, abs_tol=1e-11)
    # The two endpoint energies agree and the full work is zero.
    rise = energy - (1 if a else 0)
    return prefix, -prefix, energy, rate, slope, max(0, min(prefix, rise))


def main():
    early, late = 3/8, 7/8
    original = velocity(early)
    other = velocity(late)
    dates = {p: late if abs(p[0]) == 2 else early for p in original}
    mixed = {p: other[p] if dates[p] == late else original[p] for p in original}
    for p in original:
        cut = readings(original, p, early)
        chosen = readings(other if dates[p] == late else original, p, dates[p])
        assert all(isclose(x, y, abs_tol=1e-11) for x, y in zip(cut, chosen))
        assert isclose(work(mixed, p), cut[3], abs_tol=1e-11)
    for a in (1, 2):
        p = (a, 1, 0)
        _, _, _, w, slope, peak = readings(mixed, p, dates[p])
        assert isclose(peak, min(7*a/3, 3))
        assert isclose(min(-w, -slope), 16*pi)
        print(f"Strip {a}   P = {peak:.6f}   m = {min(-w, -slope):.6f}")
    # Every true velocity has the same nonzero Z in both positions.
    z1, z2 = (mixed[a, 1, 0][2] for a in (1, 2))
    assert abs(z1 + z2) < 1e-12 and abs(z1 - z2) > 3
    print("All scalar readings agree. The assembled coefficients have opposite phases.")

    # Change the work as well as the phase. Each strip still balances.
    new = velocity(5/12)
    changed = {p: readings(new, p, 5/12) if abs(p[0]) == 2
               else readings(original, p, early) for p in original}
    assert isclose(changed[2, 1, 0][2], 1.5**2)
    assert not isclose(changed[2, 1, 0][0], readings(original, (2, 1, 0), early)[0])
    assert abs(sum(values[1] for values in changed.values())) < 1e-12
    print("With the second cut at 5/12 the works change and the signed sum is still zero.")


if __name__ == "__main__":
    main()
