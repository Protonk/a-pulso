"""One rational passed between readers of docs/ordered-frames.md.

The inputs below are arithmetic examples, not fluid trajectories.
"""

from fractions import Fraction

KAPPA = Fraction(1, 2**28)


def read(previous, size, lower, upper):
    """Return a ring and the next threshold. The sender certifies the readings."""
    assert size >= 1 and 0 <= upper - lower <= KAPPA / (4 * size)
    candidate = lower - KAPPA / (4 * size)
    if previous is None:
        return False, candidate
    if upper < previous:
        return True, candidate
    return False, max(previous, candidate)


def reports(rows):
    # Alternate the extreme choices of error, including both size bounds.
    for i, (energy, slope) in enumerate(rows):
        size = (1 + i % 2) * (1 + slope)
        width = KAPPA / (4 * size)
        low = energy - width if i % 3 else energy
        yield size, low, low + width


def count(rows):
    threshold = None
    rings = 0
    for report in reports(rows):
        ring, threshold = read(threshold, *report)
        rings += ring
    return rings


def check():
    # E = 1 + κ/j and Y = j. On retaining every index the charges
    # are κ/(j+1). Quadrupling j always pays, even with these errors.
    full = list(range(1, 4097))
    sparse = [4**k for k in range(7)]
    repeated = [j for j in sparse for _ in range(3)]
    for indices in (full, sparse, repeated):
        rows = [(1 + KAPPA / j, j) for j in indices]
        rings = count(rows)
        print(f"{len(rows):4} frames, {rings:2} rings")
        assert rings >= len(sparse) - 1
        if indices != full:
            assert rings == len(sparse) - 1
    assert count([(Fraction(1), j) for j in full]) == 0
    # A hopeless opening threshold must give way to a better one.
    assert count([(Fraction(0), 0), (Fraction(1), 1), (Fraction(0), 1)]) == 1


if __name__ == "__main__":
    check()
