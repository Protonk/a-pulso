"""The integer reader in docs/water-clock.md, given rounded mode lengths.

A frame maps triples to nonnegative integer reports. Omitted reports are zero.
The experiment starts after measurement. It uses no floating-point arithmetic.
"""

from fractions import Fraction
from math import isqrt


def tick(n, frame):
    """Return the new setting, marked band, and certified lengths in units of δ."""
    assert n >= 2 and n & (n - 1) == 0
    bands = {}
    for key, q in frame.items():
        square = sum(x * x for x in key)
        assert len(key) == 3 and 0 < square < n * n
        assert isinstance(q, int) and q >= 0
        if q > 1:
            k = 1 << (isqrt(square).bit_length() - 1)
            bands.setdefault(k, {})[key] = q - 1

    sums = {k: sum(rows.values()) for k, rows in bands.items()}
    if sum(sums.values()) < 48 * n**3:
        return n, None, {}
    k = max(k for k in sums if sums[k] >= 32 * k * n**2)
    assert sum(amount for j, amount in sums.items() if j <= k) >= 16 * n**3
    # c = α²/1024, δ = α/(128 n²). Check K ∑ b² ≥ c in integer units.
    assert k * sum(r * r for r in bands[k].values()) >= 16 * n**4
    return 2 * n, k, bands[k]


def cosine(q, frequency=1):
    return {(sign * frequency, 0, 0): q for sign in (-1, 1)}


def check_shear():
    # At t = 1/4 the two lengths in δ units are exactly 192.5.
    # Amplitude in units of α at time zero is ≤ (385/512)/(1-1/4) < 2.
    amplitude = Fraction(385, 512)
    assert amplitude / (1 - Fraction(1, 4)) < 2
    exact = amplitude * 128 * 2**2 / 2
    assert exact == Fraction(385, 2)
    for report, expected in [(192, 2), (193, 4)]:
        assert abs(report - exact) <= 1
        n, k, _ = tick(2, cosine(report))
        assert n == expected
        assert k == (1 if n == 4 else None)
        # exp(-h) ≤ 1/(1+h). Even the true sum at the next tick
        # lies below the threshold, and it keeps falling forever.
        h = Fraction(1, n**2)
        assert amplitude / (1 + h) < Fraction(3 * n, 8)
        print(f"Report {report} twice at 1/4. Next wait {h}. No more rings.")


def check_bands():
    assert tick(2, {}) == (2, None, {})
    for n in [2, 4, 8, 16, 32]:
        # Just below and just at the ring threshold.
        assert tick(n, cosine(24 * n**3))[0] == n
        assert tick(n, cosine(24 * n**3 + 1))[:2] == (2 * n, 1)
    n = 8
    # Each of the two highest reports falls one unit short of half
    # the band threshold. The off-axis pair qualifies exactly.
    frame = cosine(24 * n**3 + 1)
    frame.update({(0, 2 * sign, sign): 1 + 32 * n**2 for sign in (-1, 1)})
    frame.update(cosine(64 * n**2, 4))
    assert tick(n, frame)[1] == 2
    frame.update(cosine(64 * n**2 + 1, 4))
    assert tick(n, frame)[1] == 4


if __name__ == "__main__":
    check_shear()
    check_bands()
