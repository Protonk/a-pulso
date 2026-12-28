"""Three physical launch tables with one 22-reading record at width five.

Run python3 -B examples/three_tables.py. All checks use rational arithmetic.
"""
from fractions import Fraction

from contact import readings


def solve(matrix, rhs):
    """Solve a square system with several right hand sides."""
    n = len(matrix)
    rows = [list(map(Fraction, [*a, *b])) for a, b in zip(matrix, rhs)]
    for i in range(n):
        k = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                rows[j] = [x - rows[j][i]*y for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def left(u, table):
    return [dot(u, col) for col in zip(*table)]


def cross(u, v):
    return [u[1]*v[2] - u[2]*v[1], u[2]*v[0] - u[0]*v[2], u[0]*v[1] - u[1]*v[0]]


def check_physical(table, kernel, u, v):
    # The front is positive definite on span(u,v). Its one null direction
    # kills all eight columns, so the five left products are realizable too.
    front = [row[:3] for row in table]
    assert front == [list(col) for col in zip(*front)]
    assert not any(left(kernel, table))
    a, b = left(u, front), left(v, front)
    assert dot(a, u) > 0 and dot(a, u)*dot(b, v) > dot(a, v)**2


def main():
    # Set S0 = S1 = S2 = 0. Keep the three remaining sums and all of W.
    products, h = readings(5)
    keep = [k for k, (i, j) in enumerate(products) if i >= 3]
    pairs = [products[k] for k in keep]
    record = [[row[k] for k in keep] for row in h[:23]]
    assert len(keep) == 21 and not any(any(row) for row in record[:3])

    # Normalize two kernel directions by their (3,5) and (4,4) entries.
    pins = [[int(pair == p) for pair in pairs] for p in [(3, 5), (4, 4)]]
    columns = solve(record[3:22] + pins, [[0, 0]]*19 + [[1, 0], [0, 1]])

    def unpack(values):
        entries = dict(zip(pairs, values))
        return [[entries[min(i, j), max(i, j)] for j in range(3, 11)] for i in range(3, 6)]

    d, e = map(unpack, zip(*columns))
    r = [0, 1, -1]
    s = cross(left(r, d)[:3], [1, 0, 0])
    delta = [x - y for x, y in zip(left(s, e), left(s, d))]
    t = cross(left(r, e)[:3], delta[:3])
    basis = [r, s, t]
    assert dot(r, cross(s, t))

    # Choose the common offset so A, A+D and A+E each lose one direction.
    a = solve(basis, [[0]*8, [-x for x in left(s, d)], [-x for x in left(t, e)]])
    histories = []
    for i, offset in enumerate(([[0]*8]*3, d, e)):
        table = [[x + y for x, y in zip(row, step)] for row, step in zip(a, offset)]
        check_physical(table, basis[i], *[v for j, v in enumerate(basis) if j != i])
        values = [table[j-3][k-3] for j, k in pairs]
        histories.append([dot(row, values) for row in record])
    assert len({tuple(history[:22]) for history in histories}) == 1
    assert len({history[22] for history in histories}) == 3
    print('Three empty-centre tables agree for 22 readings and separate on reading 23.')


if __name__ == '__main__':
    main()
