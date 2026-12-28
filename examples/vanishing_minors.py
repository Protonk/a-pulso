"""Withhold thirteen readings and test a subtable. See eleven_rows.md.

Run python3 -B examples/vanishing_minors.py [width ...] with NumPy.
At width five, --centre replaces reading 38 by the centre square.
Use --quartic to test rank at most three on the first 37 readings alone.
Use --rank-three for the same test on just the first 31 readings.
Use --cubic 28 to test rank at most two on the first 28 readings.
Rows encode polynomials or combinations of surviving monomials modulo P.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

import numpy as np

from contact import readings
from nine_rows import det_mod

P = 101
N = 13
# Only these multiplication maps will be used in the reductions.
ACTIVE = (0, 1, 2, 10, 11, 12)


def multiply(a, b):
    """Modular product. Dense dot products are exact integers in binary64."""
    assert a.dtype in (np.int8, np.int16) and b.dtype in (np.int8, np.int16)
    assert a.shape[1] * (P-1)**2 < 2**31
    out = np.empty((len(a), b.shape[1]), dtype=np.int16)
    for j in range(0, b.shape[1], 3072):
        right = b[:, j:j+3072].astype(np.float64)
        for i in range(0, len(a), 256):
            block = a[i:i+256].astype(np.float64) @ right
            out[i:i+256, j:j+3072] = block.astype(np.int32) % P
        del right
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


def pencil(m, *, centre=False, n=None):
    if n is None:
        n = N
    pairs, h = readings(m)
    record = np.array([[x % P for x in row] for row in h[:-n]], dtype=np.int16)
    if centre:
        record[-1] = [int(pair == (0, 0)) for pair in pairs]
    free, kernel = eliminate(record.copy())
    assert len(free) == n and not multiply(record, kernel).any()
    if n == 14 and m == 5 and not centre:
        assert pairs[0] == (0, 0) and free[0] == 0
    # Keep the centre, first five sums and first five left entries.
    # Only the minor test is projected. The record uses all launch rows.
    cols = list(range(6)) + list(range(m+1, m+6))
    indices = [[pairs.index((min(i, j), max(i, j))) for j in cols] for i in range(6)]
    return len(record), kernel[indices]


@lru_cache(None)
def _monomials(d, n):
    return list(combinations_with_replacement(range(n), d))


def monomials(d, n=None):
    return _monomials(d, N if n is None else n)


def prepend(d, n=None):
    if n is None:
        n = N
    index = {x: i for i, x in enumerate(monomials(d, n))}
    for j in range(n):
        yield [index[tuple(sorted((j,) + x))] for x in monomials(d-1, n)]


def minors_of_order(g, degree):
    # Laplace expansion on the first row. Keep all minors of one size.
    n = g.shape[2]
    previous = {(): np.ones((1, 1), dtype=np.int16)}
    for d in range(1, degree+1):
        cols = list(combinations(range(11), d))
        old = {c: i for i, c in enumerate(combinations(range(11), d-1))}
        terms = [(i, old[c[:k]+c[k+1:]], j, (-1)**k)
                 for i, c in enumerate(cols) for k, j in enumerate(c)]
        dst, src, entry, sign = map(list, zip(*terms))
        rows = list(combinations(range(6), d))
        minors = np.zeros((len(rows), len(cols), len(monomials(d, n))), dtype=np.int16)
        weights = np.zeros((n, len(cols), len(old)), dtype=np.int16)
        for r, indices in enumerate(rows):
            factors = g[indices[0], entry] * np.array(sign, dtype=np.int16)[:, None]
            weights[:, dst, src] = factors.T % P
            for w, targets in zip(weights, prepend(d, n)):
                minors[r][:, targets] += multiply(w, previous[indices[1:]])
        minors %= P
        previous = dict(zip(rows, minors))
    return minors.reshape(-1, len(monomials(degree, n)))


def quintics(g):
    return minors_of_order(g, 5)


def check_expansion(g, minors, degree=5):
    # A direct determinant check on substitutions, independent of the span test.
    n = g.shape[2]
    for seed in (33, 34, 35):
        x = np.random.default_rng(seed).integers(P, size=n, dtype=np.int64)
        values = np.prod(x[np.array(monomials(degree, n))], axis=1) % P
        matrix = (g @ x) % P
        expected = [det_mod([[int(matrix[i, j]) for j in c] for i in r], P)
                    for r in combinations(range(6), degree)
                    for c in combinations(range(11), degree)]
        assert np.array_equal((minors @ values) % P, expected)


def advance(d, previous, current, maps, pairs, next_active=ACTIVE):
    # Write b = x_j w. Use x_i b as a temporary generator for i <= j.
    # Otherwise reduce x_i w first, then multiply by x_j using an earlier map.
    first = np.array([b[0] for b in current])
    assert all(i in maps for i in range(first.max()+1))
    index = {b: k for k, b in enumerate(previous)}
    tail = np.array([index[b[1:]] for b in current])
    generators = [(i,) + b for i in range(first.max()+1) for b in current if i <= b[0]]
    # Store only reduced entries in the maps. Subtract in int16 below.
    assert P <= 127
    temp = {}
    for i in maps:
        out = np.zeros((len(current), len(generators)), dtype=np.int8)
        direct = np.flatnonzero(i <= first)
        offset = sum(np.count_nonzero(k <= first) for k in range(i))
        out[direct, offset + np.arange(len(direct))] = 1
        for j in range(min(i, first.max()+1)):
            rows = np.flatnonzero(first == j)
            out[rows] = multiply(maps[i][tail[rows]], temp[j])
        temp[i] = out
    del out

    # Either order of multiplying x_i and x_j gives the same polynomial.
    survivors = np.arange(len(generators))
    reduction = None
    for i, j in pairs:
        relations = multiply(maps[i], temp[j])
        relations -= multiply(maps[j], temp[i])
        relations %= P
        relations = relations[relations.any(axis=1)]
        if reduction is not None:
            relations = multiply(relations, reduction)
        free, step = eliminate(relations)
        survivors = survivors[free]
        reduction = step if reduction is None else multiply(reduction, step)
        del relations, step
    print(f'Degree {d}: {len(generators)} generators, {len(survivors)} left.', flush=True)
    new = [generators[k] for k in survivors]
    return new, {i: multiply(temp.pop(i), reduction).astype(np.int8)
                 for i in next_active} if new else {}


def rank_three():
    """At width five the 31-reading kernel misses all nonzero ranks below four."""
    n = 20
    count, g = pencil(5, n=n)
    assert count == 31
    print(f'Width 5: {count} readings, {n} free coordinates.', flush=True)
    minors = minors_of_order(g, 4)
    check_expansion(g, minors, 4)
    free, reduction = eliminate(minors)
    assert len(free) == 4895
    print(f'Degree 4: {minors.shape[1]} monomials, {len(free)} left.', flush=True)
    previous = monomials(3, n)
    current = [monomials(4, n)[i] for i in free]
    active = (0, 1, 2, 3, 4, 14, 15, 16, 17, 18, 19)
    maps = {i: reduction[targets].astype(np.int8)
            for i, targets in enumerate(prepend(4, n)) if i in active}
    del minors, reduction
    # Keep maps for just the leading indices and commuting pairs of the next degree.
    steps = [(14, 7776, (0, 1, 16, 17, 18, 19)), (16, 4220, (0, 18, 19)), (18, 0, ())]
    for d, (last, survivors, keep) in enumerate(steps, 5):
        pairs = [(19, j) for j in range(18, last-1, -1)]
        new, maps = advance(d, previous, current, maps, pairs, keep)
        assert len(new) == survivors
        previous, current = current, new
    print(f'{count} readings: no nonzero invisible table of rank at most three.', flush=True)


def cubic(count):
    """Test whether the three-row minors span all cubics in the free coordinates."""
    n = 51 - count
    length, g = pencil(5, n=n)
    assert length == count
    print(f'Width 5: {count} readings, {n} free coordinates.', flush=True)
    minors = minors_of_order(g, 3)
    check_expansion(g, minors, 3)
    free, _ = eliminate(minors)
    print(f'Degree 3: {minors.shape[1]} monomials, {len(free)} left.', flush=True)
    assert not len(free)
    print(f'{count} readings: no nonzero invisible table of rank at most two.', flush=True)


def certify(m, *, centre=False, quartic=False):
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    if not 5 <= m <= 8:
        raise ValueError('Use widths 5 through 8')
    if (centre or quartic) and m != 5:
        raise ValueError('The two extra tests require width five')
    n = 14 if quartic else N
    count, g = pencil(m, centre=centre, n=n)
    record = f'{count-1} readings and the centre square' if centre else f'{count} readings'
    print(f'Width {m}: {record}, {n} free coordinates.', flush=True)
    if quartic:
        minors = minors_of_order(g, 4)
        check_expansion(g, minors, 4)
        free, _ = eliminate(minors)
        assert minors.shape == (4950, 2380) and not len(free)
        print(f'Degree 4: {minors.shape[1]} monomials, {len(free)} left.', flush=True)
        print(f'{record}: no nonzero invisible table of rank at most three.', flush=True)
        return
    minors = quintics(g)
    check_expansion(g, minors)
    free, reduction = eliminate(minors)
    assert len(free) == 3746
    print(f'Degree 5: {minors.shape[1]} monomials, {len(free)} left.', flush=True)
    previous = monomials(4)
    current = [monomials(5)[i] for i in free]
    maps = {i: reduction[targets] for i, targets in enumerate(prepend(5)) if i in ACTIVE}
    del minors, reduction
    for d, survivors in enumerate((4837, 4018, 1764, 0), 6):
        pairs = [(12, 11), (12, 10)] if d <= 7 else [(12, 11)]
        new, maps = advance(d, previous, current, maps, pairs)
        assert len(new) == survivors
        previous, current = current, new
    assert not current
    print(f'{record}: no nonzero invisible table of rank at most four.', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--centre', action='store_true')
    mode.add_argument('--quartic', action='store_true')
    mode.add_argument('--rank-three', action='store_true')
    mode.add_argument('--cubic', type=int, metavar='N')
    parser.add_argument('widths', type=int, nargs='*', default=[5])
    args = parser.parse_args()
    if args.rank_three or args.cubic is not None:
        if not __debug__:
            raise RuntimeError('Run with assertions enabled')
        if args.widths != [5]:
            parser.error('these tests require width five')
        if args.rank_three:
            rank_three()
        elif 28 <= args.cubic <= 50:
            cubic(args.cubic)
        else:
            parser.error('--cubic expects a reading count from 28 to 50')
    else:
        for width in args.widths:
            certify(width, centre=args.centre, quartic=args.quartic)
