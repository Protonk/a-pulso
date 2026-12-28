"""One reading short. See eleven_rows.md for the real launch argument.

Run python3 -B examples/empty_centre.py [width ...]. Decimal arithmetic
helps locate a box and choose a matrix. Fractions check both afterwards.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
import json
from math import factorial
from pathlib import Path
import sys

from contact import readings
from nine_rows import det_mod, determinant, dot, kernel, unit


def pivot(rows, i, j):
    row = rows[i]
    row[:] = [x / row[j] for x in row]
    for k, other in enumerate(rows):
        if i != k and other[j]:
            other[:] = [y - other[j]*x for x, y in zip(row, other)]


def invisible(m):
    """Rational kernel basis with every entry bounded by one."""
    names, h = readings(m)
    record = h[:8*m-3]
    rows = [list(map(Q, row)) for row in record]
    pivots = []
    for i, row in enumerate(rows):
        j = max(range(len(names)), key=lambda k: abs(row[k]))
        assert row[j] and j not in pivots
        pivot(rows, i, j)
        pivots.append(j)

    basis = []
    for j in range(len(names)):
        if j not in pivots:
            vector = list(map(Q, unit(len(names), j)))
            for k, col in enumerate(pivots):
                vector[col] = -rows[k][j]
            basis.append(vector)
    while True:
        size, i, j = max((abs(x), i, j) for i, b in enumerate(basis) for j, x in enumerate(b))
        if size <= 1:
            break
        pivot(basis, i, j)
    assert all(dot(row, b) == 0 for row in record for b in basis)
    return names, basis, h[len(record)]


def pencil(m, fixed, leading):
    # Put the identity part of the left null vectors first.
    names, basis, next_row = invisible(m)
    order = leading + [j for j in range(m+1) if j not in leading]
    assert len(leading) == m-3 and sorted(order) == list(range(m+1))
    cols = order + list(range(m+1, 2*m+1))
    indices = [[names.index((min(i, j), max(i, j))) for j in cols] for i in order]
    basis.insert(0, basis.pop(fixed))
    # Restrict the next derivative to the exact kernel before using the box.
    following = [dot(next_row, b) for b in basis]
    return order.index(0), [[[b[k] for k in row] for row in indices] for b in basis], following


def system(tables, z):
    # G = K_0 + sum x_i K_i. Solve YG = 0 with Y = [I | y].
    n = len(tables)-1
    r = len(tables[0])-4
    x = [Q(1)] + z[:n]
    y = [unit(r, i) + z[n+4*i:n+4*i+4] for i in range(r)]
    g = [[dot(x, col) for col in zip(*rows)] for rows in zip(*tables)]
    # Omit the strict lower triangle of the first r columns.
    places = [(i, j) for i in range(r) for j in range(i, len(g[0]))]
    assert len(places) == len(z) == n+4*r

    def product(a):
        return [dot(y[i], [row[j] for row in a]) for i, j in places]

    columns = [product(a) for a in tables[1:]]
    columns += [[g[k][j] if i == l else Q(0) for i, j in places]
                for l in range(r) for k in range(r, r+4)]
    return g, product(g), columns


def precondition(columns):
    """Choose an approximate inverse R and bound ‖I - RJ‖ by integer arithmetic."""
    scale = 10**60
    n = len(columns)
    rounded = [[round(scale*x) for x in col] for col in columns]
    with localcontext() as context:
        context.prec = 100
        rows = [[Decimal(x) / scale for x in row] + list(map(Decimal, unit(n, i)))
                for i, row in enumerate(zip(*rounded))]
        for i in range(n):
            j = max(range(i, n), key=lambda k: abs(rows[k][i]))
            rows[i], rows[j] = rows[j], rows[i]
            pivot(rows, i, i)
        matrix = [[round(x*scale) for x in row[n:]] for row in rows]

    norm = max(sum(map(abs, row)) for row in matrix)
    defect = max(sum(abs(dot(row, col) - scale**2 * (i == j)) for j, col in enumerate(rounded))
                 for i, row in enumerate(matrix))
    # Each entry of scale*J differs from its rounded value by at most one.
    return matrix, scale, Q(norm, scale), Q(defect + n*norm, scale**2)


def short_kernel(m):
    # At widths 1, 2 and 3 the square matrix loses a single row.
    names, h = readings(m)
    vector = kernel(h, len(h)-1)[0]
    g = [[vector[names.index((min(i, j), max(i, j)))] for j in range(m+1)]
         for i in range(m+1)]
    signs = [1]
    for k in range(1, m+2):
        minor = determinant([row[:k] for row in g[:k]])
        assert minor
        signs.append(1 if minor > 0 else -1)
    negative = sum(s != t for s, t in zip(signs, signs[1:]))
    assert negative <= 2 and m+1-negative <= 2
    print(f'Width {m}, {len(h)-1} readings: a unit centre can agree with an empty one.')


def upper(m):
    names, h = readings(m)
    assert det_mod(h, 101)
    print(f'Width {m}, {len(names)} readings: the full linear system is invertible.', flush=True)


def certify(m, seed):
    center, tables, following = pencil(m, seed['fixed'], seed['leading'])
    z = list(map(Q, seed['variables']))
    radius = Q(1, 10**25)
    for _ in range(10):
        g, f, jac = system(tables, z)
        matrix, scale, norm, residual = precondition(jac)
        drift = norm * max(map(abs, f))
        bound = 4 * (len(tables)-1) * norm
        if drift + residual*radius + bound*radius**2 < radius:
            break
        # Only the final box needs to pass. Round between Newton steps.
        rhs = [round(x*scale) for x in f]
        z = [round(x - Q(dot(row, rhs), scale**2), 60) for x, row in zip(z, matrix)]
    assert drift + residual*radius + bound*radius**2 < radius
    assert residual + 2*bound*radius < 1

    error = (len(tables)-1) * radius
    assert abs(g[center][center]) > error
    cap = max(abs(x) for row in g for x in row) + error
    r = m-3
    signs = [1]
    for k in range(1, 5):
        det = determinant([row[r:r+k] for row in g[r:r+k]])
        assert abs(det) > factorial(k)*k*error*cap**(k-1)
        signs.append(1 if det > 0 else -1)
    assert sum(s != t for s, t in zip(signs, signs[1:])) == 2
    next_value = dot(following, [Q(1)] + z[:len(tables)-1])
    next_error = radius * sum(map(abs, following[1:]))
    assert abs(next_value) > next_error
    # Normalizing divides the table by its original centre entry.
    # Both intervals exclude zero. Orient each comparison unit minus empty.
    sign = '+' if next_value * g[center][center] > 0 else '-'
    print(f'Width {m}: equal first {8*m-3} readings. '
          f'Unit minus empty on reading {8*m-2}: {sign}', flush=True)
    return sign


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    seeds = json.loads(Path(__file__).with_name('launch_seeds.json').read_text())
    for width in map(int, sys.argv[1:] or range(1, 9)):
        if not 1 <= width <= 8:
            raise ValueError('Use widths 1 through 8')
        upper(width)
        if width <= 3:
            short_kernel(width)
        elif width == 4:
            print('See nine_rows.py for the 29 and 30 reading tests.')
        else:
            signs = {certify(width, seed) for seed in seeds[str(width)]}
            if width == 5:
                assert signs == {'+', '-'}
