"""Withhold thirteen readings and test a subtable. See eleven_rows.md.

Run python3 -B examples/vanishing_minors.py [width ...] with NumPy.
Rows encode polynomials or combinations of surviving monomials modulo P.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import sys

import numpy as np

from contact import readings
from nine_rows import det_mod

P = 101
N = 13
# Only these multiplication maps will be used in the reductions.
ACTIVE = (0, 1, 2, 10, 11, 12)


def multiply(a, b):
    """Modular product. Dense dot products are exact integers in binary64."""
    assert a.dtype == b.dtype == np.int16
    assert a.shape[1] * (P-1)**2 < 2**31
    right = b.astype(np.float64)
    out = np.empty((len(a), b.shape[1]), dtype=np.int16)
    for i in range(0, len(a), 256):
        block = a[i:i+256].astype(np.float64) @ right
        out[i:i+256] = block.astype(np.int32) % P
    return out


def pivots(a):
    """Clear the rightmost possible column in each row, in place."""
    if len(a) <= 24:
        panel = a.astype(np.int32)
        indices = []
        for row in panel:
            top = panel[:len(indices)]
            if indices:
                row[:] = (row - row[indices] @ top) % P
            nz = np.flatnonzero(row)
            if len(nz):
                j = nz[-1]
                unit = row * pow(int(row[j]), -1, P) % P
                top[:] = (top - top[:, j, None] * unit) % P
                panel[len(indices)] = unit
                indices.append(j)
        a[:len(indices)] = panel[:len(indices)]
        return indices, a[:len(indices)]

    # Clear the two panels against each other by matrix multiplication.
    mid = len(a) // 2
    p, top = pivots(a[:mid])
    bottom = a[mid:]
    if p:
        bottom[:] = (bottom - multiply(bottom[:, p], top)) % P
    q, extra = pivots(bottom)
    if q:
        top[:] = (top - multiply(top[:, q], extra)) % P
    a[len(p):len(p)+len(q)] = extra.copy()
    return p + q, a[:len(p)+len(q)]


def eliminate(a):
    """Given relations a, express all columns using the free columns."""
    piv, rows = pivots(a)
    assert np.array_equal(rows[:, piv], np.eye(len(piv), dtype=np.int16))
    free = np.setdiff1d(np.arange(a.shape[1]), piv)
    lift = np.zeros((a.shape[1], len(free)), dtype=np.int16)
    lift[free, np.arange(len(free))] = 1
    lift[piv] = -rows[:, free] % P
    return free, lift


def pencil(m):
    pairs, h = readings(m)
    record = np.array([[x % P for x in row] for row in h[:-N]], dtype=np.int16)
    free, kernel = eliminate(record.copy())
    assert len(free) == N and not multiply(record, kernel).any()
    # Keep the centre, first five sums and first five left entries.
    # Only the minor test is projected. The record uses all launch rows.
    cols = list(range(6)) + list(range(m+1, m+6))
    indices = [[pairs.index((min(i, j), max(i, j))) for j in cols] for i in range(6)]
    return len(record), kernel[indices]


@lru_cache(None)
def monomials(d):
    return list(combinations_with_replacement(range(N), d))


def prepend(d):
    index = {x: i for i, x in enumerate(monomials(d))}
    for j in range(N):
        yield [index[tuple(sorted((j,) + x))] for x in monomials(d-1)]


def quintics(g):
    # Laplace expansion on the first row. Keep all minors of one size.
    previous = {(): np.ones((1, 1), dtype=np.int16)}
    for d in range(1, 6):
        cols = list(combinations(range(11), d))
        old = {c: i for i, c in enumerate(combinations(range(11), d-1))}
        terms = [(i, old[c[:k]+c[k+1:]], j, (-1)**k)
                 for i, c in enumerate(cols) for k, j in enumerate(c)]
        dst, src, entry, sign = map(list, zip(*terms))
        rows = list(combinations(range(6), d))
        minors = np.zeros((len(rows), len(cols), len(monomials(d))), dtype=np.int16)
        weights = np.zeros((N, len(cols), len(old)), dtype=np.int16)
        for r, indices in enumerate(rows):
            factors = g[indices[0], entry] * np.array(sign, dtype=np.int16)[:, None]
            weights[:, dst, src] = factors.T % P
            for w, targets in zip(weights, prepend(d)):
                minors[r][:, targets] += multiply(w, previous[indices[1:]])
        minors %= P
        previous = dict(zip(rows, minors))
    return minors.reshape(-1, len(monomials(5)))


def check_expansion(g, minors):
    # A direct determinant check on substitutions, independent of the span test.
    for seed in (33, 34, 35):
        x = np.random.default_rng(seed).integers(P, size=N, dtype=np.int64)
        values = np.prod(x[np.array(monomials(5))], axis=1) % P
        matrix = (g @ x) % P
        expected = [det_mod([[int(matrix[i, j]) for j in c] for i in r], P)
                    for r in combinations(range(6), 5) for c in combinations(range(11), 5)]
        assert np.array_equal((minors @ values) % P, expected)


def advance(d, previous, current, maps, pairs):
    # Write b = x_j w. Use x_i b as a temporary generator for i <= j.
    # Otherwise reduce x_i w first, then multiply by x_j using an earlier map.
    first = np.array([b[0] for b in current])
    assert first.max() <= 2
    index = {b: k for k, b in enumerate(previous)}
    tail = np.array([index[b[1:]] for b in current])
    generators = [(i,) + b for i in range(N) for b in current if i <= b[0]]
    temp = {}
    for i in ACTIVE:
        out = np.zeros((len(current), len(generators)), dtype=np.int16)
        direct = np.flatnonzero(i <= first)
        offset = sum(np.count_nonzero(k <= first) for k in range(i))
        out[direct, offset + np.arange(len(direct))] = 1
        for j in range(min(i, first.max()+1)):
            rows = np.flatnonzero(first == j)
            out[rows] = multiply(maps[i][tail[rows]], temp[j])
        temp[i] = out

    # Either order of multiplying x_i and x_j gives the same polynomial.
    survivors = np.arange(len(generators))
    reduction = None
    for i, j in pairs:
        relations = (multiply(maps[i], temp[j]) - multiply(maps[j], temp[i])) % P
        relations = relations[relations.any(axis=1)]
        if reduction is not None:
            relations = multiply(relations, reduction)
        free, step = eliminate(relations)
        survivors = survivors[free]
        reduction = step if reduction is None else multiply(reduction, step)
    print(f'Degree {d}: {len(generators)} generators, {len(survivors)} left.', flush=True)
    new = [generators[k] for k in survivors]
    return new, {i: multiply(temp[i], reduction) for i in ACTIVE} if new else {}


def certify(m):
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    if not 5 <= m <= 8:
        raise ValueError('Use widths 5 through 8')
    count, g = pencil(m)
    print(f'Width {m}: {count} readings, {N} free coordinates.', flush=True)
    minors = quintics(g)
    check_expansion(g, minors)
    free, reduction = eliminate(minors)
    assert len(free) == 3746
    print(f'Degree 5: {minors.shape[1]} monomials, {len(free)} left.', flush=True)
    previous = monomials(4)
    current = [monomials(5)[i] for i in free]
    maps = {i: reduction[targets] for i, targets in enumerate(prepend(5)) if i in ACTIVE}
    for d, survivors in enumerate((4837, 4018, 1764, 0), 6):
        pairs = [(12, 11), (12, 10)] if d <= 7 else [(12, 11)]
        new, maps = advance(d, previous, current, maps, pairs)
        assert len(new) == survivors
        previous, current = current, new
    assert not current
    print(f'{count} readings: no nonzero invisible table of rank at most four.', flush=True)


if __name__ == '__main__':
    for width in sys.argv[1:] or ['5']:
        certify(int(width))
