"""Can a third table share a record of 37 derivatives at width five?

Build factor_degrees.c against FLINT, then run this with its executable's
path as the sole argument. See one_record.md for the lifting argument.
"""
import argparse
from itertools import combinations
from pathlib import Path
import subprocess

import numpy as np

from characteristic import center, characteristic, dot
from nine_rows import det_mod
import vanishing_minors as minors

N = 14
ORDER = 16745
ACTIVE = (1, 2, 3, 11, 12, 13)
CYCLES = {
    43: (2, 43, 51, 54, 55, 297, 793, 1034, 1828, 2375, 3320, 6893),
    53: (1, 11, 38, 49, 482, 1252, 3152, 3598, 3728, 4434),
    59: (1, 1, 5, 6, 13, 98, 170, 412, 1665, 3791, 10583),
    61: (1, 1, 5, 7, 18, 39, 154, 735, 1080, 5131, 9574),
}


def multiply(a, b, p):
    """Take the product in batches to limit temporary storage."""
    assert a.dtype == b.dtype == np.int8
    right = np.ascontiguousarray(b, dtype=np.float32)
    out = np.empty((len(a), b.shape[1]), dtype=np.int8)
    for i in range(0, len(a), 1024):
        out[i:i+1024] = center(dot(a[i:i+1024], right, p), p)
    return out


def reduce_by(a, step, p):
    free, pivots, lift = step
    return center(a[:, free] + multiply(a[:, pivots], lift, p), p)


def subsystem(a, keep, p):
    """Use only independent relations on the columns after x0 times B."""
    # This selects rows of a. Even if there are further relations over
    # the rationals we need only the square surviving reduction mod p.
    selected, _ = minors.pivots(a[:, keep:].T.astype(np.int16) % p)
    pivots, rows = minors.pivots(a[selected].astype(np.int16) % p)
    assert len(pivots) == len(selected) and min(pivots) >= keep
    assert np.array_equal(rows[:, pivots], np.eye(len(pivots), dtype=np.int16))
    free = np.setdiff1d(np.arange(a.shape[1]), pivots)
    return free, pivots, center(-rows[:, free], p)


def advance(d, previous, current, maps, p):
    """Keep x0 times B first. As in vanishing_minors, use commuting pairs."""
    first = np.array([b[0] for b in current])
    assert first.max() <= 3
    index = {b: k for k, b in enumerate(previous)}
    tail = np.array([index[b[1:]] for b in current])
    n = len(previous)
    assert current[:n] == [(0,) + b for b in previous]
    generators = [(i,) + b for i in range(N) for b in current if i <= b[0]]
    temp = {}
    for i in ACTIVE:
        if d == 9 and i == 11:
            continue
        out = np.zeros((len(current), len(generators)), dtype=np.int8)
        direct = np.flatnonzero(i <= first)
        offset = sum(np.count_nonzero(k <= first) for k in range(i))
        out[direct, offset + np.arange(len(direct))] = 1
        # Multiplication by x0 is the inclusion of the first columns.
        out[:n, :len(current)] = maps[i]
        for j in range(1, min(i, first.max()+1)):
            rows = np.flatnonzero(first == j)
            out[rows] = multiply(maps[i][tail[rows]], temp[j], p)
        temp[i] = out

    survivors = np.arange(len(generators))
    steps = []
    for j in ((12, 11) if d <= 7 else (12,)):
        a = multiply(maps[13], temp[j], p)
        a -= multiply(maps[j], temp[13], p)
        a = center(a, p)
        a = a[a.any(axis=1)]
        for step in steps:
            a = reduce_by(a, step, p)
        step = subsystem(a, len(current), p)
        del a
        steps.append(step)
        survivors = survivors[step[0]]

    maps.clear()
    if d == 9:
        temp = {1: temp[1]}
    for i in temp:
        for step in steps:
            temp[i] = reduce_by(temp[i], step, p)
    print(f'Degree {d}: {len(generators)} generators, {len(survivors)} left.', flush=True)
    assert np.array_equal(survivors[:len(current)], np.arange(len(current)))
    return [generators[k] for k in survivors], temp


def multiplication_matrix(p):
    count, g = minors.pencil(5, n=N)
    assert count == 37 and np.array_equal(g[0, 0], np.eye(N)[0])
    # An invertible triangular substitution keeps K00 = x0.
    change = np.tril(np.ones((N, N), dtype=np.int16))
    g = minors.multiply(g.reshape(-1, N), change).reshape(6, 11, N)
    relations = minors.quintics(g)
    minors.check_expansion(g, relations)
    free, lift = minors.eliminate(relations)
    assert len(free) == 6126
    previous = minors.monomials(4, N)
    current = [minors.monomials(5, N)[i] for i in free]
    maps = {i: center(lift[j], p) for i, j in enumerate(minors.prepend(5, N)) if i in ACTIVE}
    del lift, relations
    for d, expected in enumerate((10963, 14981, ORDER, ORDER), 6):
        new, maps = advance(d, previous, current, maps, p)
        assert len(new) == expected
        previous, current = current, new
    assert current == [(0,) + b for b in previous]
    quartics = minors.monomials(4, N)
    assert previous[:len(quartics)] == [(0,)*4 + b for b in quartics]
    return maps[1]


def factor_degrees(executable, p, polynomial):
    data = f'{p} {ORDER} ' + ' '.join(map(str, polynomial))
    output = subprocess.check_output([executable], input=data, text=True)
    if output.strip() == 'repeated':
        raise ArithmeticError('characteristic polynomial has a repeated root')
    return tuple(sorted(map(int, output.split())))


def check(executable, p):
    print(f'Prime {p}', flush=True)
    old = minors.P
    try:
        minors.P = p
        matrix = multiplication_matrix(p)
    finally:
        minors.P = old
    polynomial = characteristic(matrix, p)
    degrees = factor_degrees(executable, p, polynomial)
    print('Factor degrees:', *degrees, flush=True)
    assert degrees == CYCLES[p] and sum(degrees) == ORDER


def sums(degrees):
    possible = {0}
    for d in degrees:
        possible |= {x+d for x in possible}
    return possible


def additional_readings():
    """Compare restrictions of 51 proposed measurements to ker H37."""
    p = 43
    pairs, h = minors.readings(5)
    rows = np.array([[x % p for x in line] for line in h[:38]], dtype=np.int16)
    assert h[0] == [int(pair == (0, 6)) for pair in pairs]
    old = minors.P
    try:
        minors.P = p
        free, kernel = minors.eliminate(rows[:37].copy())
        assert len(free) == N and not minors.multiply(rows[:37], kernel).any()
        last = minors.multiply(rows[37:], kernel)
    finally:
        minors.P = old
    zero = pairs.index((0, 6))
    assert not kernel[zero].any()
    tests = np.vstack([np.delete(kernel, zero, axis=0), last])
    normalized = set()
    for test in tests:
        assert test.any()
        scale = pow(int(test[np.flatnonzero(test)[0]]), -1, p)
        normalized.add(tuple((test * scale) % p))
    assert len(normalized) == len(tests) == 51
    print('The 50 other entries and reading 38 give 51 distinct nonzero directions.')

    # Witness that each minor is a nonzero polynomial on the kernel.
    # Each one needs just one substitution, which can depend on the minor.
    indices = [[pairs.index((min(i, j), max(i, j))) for j in range(11)] for i in range(6)]
    base = np.arange(1, N+1)
    tests = [(kernel[indices] @ (base**t)) % p for t in (1, 2, 3)]
    for k in (2, 3, 4):
        for r in combinations(range(6), k):
            for c in combinations(range(11), k):
                assert any(det_mod([[int(g[i, j]) for j in c] for i in r], p) for g in tests)
    print('Every minor of order 2, 3 or 4 is nontrivial on the kernel.')


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable', type=Path, help='compiled factor_degrees.c')
    args = parser.parse_args()
    program = args.executable.resolve(strict=True)
    additional_readings()
    common = set(range(ORDER+1))
    for p, degrees in CYCLES.items():
        check(program, p)
        common &= sums(degrees)
        print(f'{len(common)} possible invariant subset sizes.', flush=True)
    assert common == {0, ORDER}

    other = [d for d in CYCLES[43] if d != 43]
    assert sum(other) == ORDER - 43 and all(d % 43 for d in other)
    assert ORDER % 43 and {43+s for s in sums(other) if ORDER % (43+s) == 0} == {ORDER}
    print('Only the full set can be a block containing the 43-cycle.')


if __name__ == '__main__':
    main()
