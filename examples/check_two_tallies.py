"""Test what the two columns alone can tell us about simultaneous rows.

There is one row per point of the q by q grid. The rows represent distinct
conjugate classes. Both intervals have length one and q² equal slots. At
each slot every point on its curve contributes 1/q. These are abstract
rates, independent of any differential equation.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product


def slots(q, curvature):
    """Use all lines for receipts, then all monic parabolas for gifts."""
    return [
        {(x, (curvature * x * x + m * x + c) % q) for x in range(q)}
        for m, c in product(range(q), repeat=2)
    ]


def entries(column):
    return Counter(pair for group in column for pair in permutations(group, 2))


def common_rows(early, late):
    return Counter(len(left & right) for left in early for right in late)


def check(q):
    early, late = slots(q, 0), slots(q, 1)
    first, second = entries(early), entries(late)
    assert first == second
    assert all(p[0] != k[0] and n == 1 for (p, k), n in first.items())
    rate = Fraction(1, q)
    duration = Fraction(1, q**2)
    entry = duration * rate**2
    credit = entry * sum((first & second).values())
    assert credit == Fraction(q - 1, q)

    # Each row is active in q slots on either side. Take the weight to be one.
    for column in (early, late):
        visits = Counter(p for group in column for p in group)
        assert len(visits) == q**2 and set(visits.values()) == {q}
    diagonal = entry * sum(map(len, late))
    assert diagonal == Fraction(1, q)
    normalizer_sq = 2 * q * entry

    # Every slot has total rate one. Under any threshold below one the
    # only further test for j = 1 is that more than two keys occur twice.
    unit = duration**2 * rate**4 / normalizer_sq

    def readings(overlaps):
        mass = unit * sum(n**2 * count for n, count in overlaps.items())
        joint = unit * sum(n * (n - 1) * count for n, count in overlaps.items() if n > 2)
        return max(overlaps), mass, joint

    shared, mass, joint = readings(common_rows(early, late))
    assert (shared, mass, joint) == (2, Fraction(2 * q - 1, 2 * q**2), 0)

    # Repeating the line schedule preserves both pair tables and the mass.
    repeat, same_mass, repeated_joint = readings(common_rows(early, early))
    assert repeat == q and same_mass == mass
    assert repeated_joint == (Fraction(q - 1, 2 * q**2) if q > 2 else 0)
    print(
        f"{q:2d}  {len(first):6d}  {str(credit):>7}  {str(diagonal):>8}"
        f"  {str(mass):>7}  {shared:>2} {repeat:>2}    {joint} {str(repeated_joint):>6}"
    )


if __name__ == "__main__":
    print("Shared counts and joint credit show parabolas first, repeated lines second.")
    print(" q   pairs   credit  diagonal     mass  shared    joint")
    for prime in (2, 3, 5, 7, 11, 13, 17, 19):
        check(prime)
