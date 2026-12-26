"""Exact rational bounds for a three-tone release at T = k log 2.

The third input is specified by the actual limiting amplitudes. This
checks margins valid over their entire enclosures, without simulating
the PDE or substituting the leading-order value for that coefficient.
"""

from fractions import Fraction as Q


def certify(k):
    """Return strict powers-of-two lower bounds for S(T) and -S(2T)."""
    assert k >= 1
    q = Q(1, 2**k)                   # exp(-T)
    r = q**10 / 65536
    h = q**6 / 2
    wind_mass = sum(2 * p for p in (1, 2, 3))
    assert r * wind_mass <= Q(1, 2)

    # Late.column_error after dividing by r^2. It holds also at t=0,
    # where the normalized remaining response equals L_p / r^2.
    error = [4 * r * wind_mass**2 * (2 * p) for p in (1, 2, 3)]
    e1, e2, e3 = error
    low = (1 - e2 - h * (1 + e1)) / (1 + e3)
    high = (1 + e2 - h * (1 - e1)) / (1 - e3)
    assert 0 < low <= high < 2
    # Each horizontal pair costs 2r in W_{-1}. Each vertical group
    # costs at most 4r times the absolute coefficient.
    assert 3 * r * (6 + 4 * (h + 1 + high)) < Q(1, 64)

    # The coefficient (L_2 - h L_1) / L_3 enforces L = 0 exactly.
    # D = (L - exp(t) S(t)) / r^2 is now -exp(t) S(t) / r^2.
    err = h * e1 + e2 + high * e3
    upper_first = h * q**2 - q**8 + high * q**18 + err
    lower_second = h * q**4 - q**16 + low * q**36 - err
    assert -q * r**2 * upper_first > r**2 * q**9 / 4
    assert q**2 * r**2 * lower_second > r**2 * q**12 / 8
    return 29 * k + 34, 32 * k + 35


if __name__ == "__main__":
    print("T = k log 2,  L = 0,  price < 1/64")
    print("   k       wind r          S(T)        S(2T)")
    for delay in (1, 4, 10, 30, 100):
        first, second = certify(delay)
        print(f"{delay:4}      2^-{10 * delay + 16:<5}     > 2^-{first:<5}    < -2^-{second}")
