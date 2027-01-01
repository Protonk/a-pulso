"""Check how little a simultaneous company can carry in an abstract tally.

A row lives in one cell of a q by q square. Its first slot is the
horizontal coordinate and its second slot the vertical coordinate. Each
cell has m rows, all in different conjugate classes. We take q square
so even the unsquared readings can be compared with exact fractions.
"""

from fractions import Fraction
from itertools import product


def check(root, m):
    q = root**2
    early, late = [set() for _ in range(q)], [set() for _ in range(q)]
    for x, y, i in product(range(q), range(q), range(m)):
        early[x].add((x, y, i))
        late[y].add((x, y, i))

    slot = Fraction(1, q)
    rate = Fraction(1, m * root)
    entry = slot * rate**2
    normalizer_sq = 2 * entry
    diagonal = sum(len(group) * entry for group in early)
    assert diagonal == Fraction(1, m)
    assert all(len(group) * rate == root for group in early + late)

    # Each ordered pair has just one possible slot on either side.
    # Only members of a single cell can share both slots.
    square = restricted = credit = 0
    for first, second in product(early, late):
        common = len(first & second)
        assert common == m
        assert common * rate == Fraction(1, root)
        unit = slot**2 * rate**4 / normalizer_sq
        square += common**2 * unit
        restricted += common * (common - 1) * unit
        credit += common * (common - 1) * entry

    assert square == Fraction(1, 2)
    assert restricted == Fraction(m - 1, 2 * m)
    assert credit == Fraction(m - 1, m)
    print(
        f"{q:3d} slots, {m:3d} common rows, whole {root}, common {m * rate}, "
        f"restricted square {restricted}, pair credit {credit}"
    )


if __name__ == "__main__":
    check(2, 1)
    for root in (2, 3, 4, 6):
        check(root, root**2)
