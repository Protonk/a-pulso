"""Three width-five launches with a common record. See one_record.md.

Run python3 -B examples/three_at_31.py for 31 readings or add --empty
for 30 readings and an empty first centre. Only the standard library is needed.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from math import factorial
from pathlib import Path

from contact import readings
from empty_centre import pivot, precondition
from nine_rows import determinant, dot, unit


def system(z, pairs, rows, pins):
    # For each launch take 11 real parts followed by 11 imaginary parts.
    # Each observation is a quadratic form in these 22 coordinates.
    jacobian = []
    for row in rows:
        gradients = []
        for start in (0, 22, 44):
            g = [Q(0)] * 66
            for k in (start, start+11):
                for (i, j), a in zip(pairs, row):
                    if a:
                        g[k+i] += a * z[k+j]
                        g[k+j] += a * z[k+i]
            gradients.append(g)
        for g in gradients[1:]:
            jacobian.append([x-y for x, y in zip(g, gradients[0])])
    residual = [dot(row, z)/2 for row in jacobian]
    for i, value in pins.items():
        jacobian.append(unit(66, i))
        residual.append(z[i] - value)
    assert len(residual) == 66
    return residual, list(zip(*jacobian))


def certify(empty):
    # Fix each phase by a real centre, or by a real S1 for the empty launch.
    # Use the first occupied centre to fix the one common scale.
    pins = {11: 0, 33: 0, 55: 0}
    if empty:
        pins.update({0: 0, 12: 0, 22: 1})
    else:
        pins[0] = 1
    n = 30 if empty else 31
    seeds = json.loads(Path(__file__).with_name('three_seeds.json').read_text())
    seed = seeds[str(n)]
    assert len(seed) == 6 and all(len(row) == 11 for row in seed)
    z = [Q(x, 10**13) for row in seed for x in row]
    assert all(z[i] == value for i, value in pins.items())

    pairs, h = readings(5)
    # Late derivative rows have large, nearly proportional coefficients.
    # Invertible rational row operations keep exactly the same equalities.
    rows = [list(map(Q, row)) for row in h[:n]]
    for i, row in enumerate(rows):
        pivot(rows, i, max(range(len(pairs)), key=lambda j: abs(row[j])))

    # Each comparison subtracts two tables, each entry a sum of two products.
    # This bounds the quadratic remainder per squared sup norm of a step.
    quadratic = 4 * max(sum(map(abs, row)) for row in rows)
    radius = Q(1, 10**24)
    for _ in range(10):
        f, jac = system(z, pairs, rows, pins)
        matrix, scale, norm, defect = precondition(jac)
        drift = norm * max(map(abs, f))
        bound = norm * quadratic
        if drift + defect*radius + bound*radius**2 < radius:
            break
        rhs = [round(x*scale) for x in f]
        z = [round(x - Q(dot(row, rhs), scale**2), 60) for x, row in zip(z, matrix)]
    # The final box maps into itself by a strict contraction.
    assert drift + defect*radius + bound*radius**2 < radius
    assert defect + 2*bound*radius < 1
    if empty:
        assert 1 < z[44] - radius
    else:
        assert 0 < z[44] - radius and z[44] + radius < 1 < z[22] - radius

    # The six real front rows remain independent throughout the box.
    cap = max(map(abs, z)) + radius
    det = determinant([z[i:i+6] for i in range(0, 66, 11)])
    assert abs(det) > factorial(6)*6*radius*cap**5

    # Use the unmodified next derivative to preserve its sign.
    values = [
        sum(a*(z[k+i]*z[k+j] + z[k+11+i]*z[k+11+j]) for (i, j), a in zip(pairs, h[n]))
        for k in (0, 22, 44)
    ]
    error = 4 * cap * radius * sum(map(abs, h[n]))
    assert values[1] + 2*error < values[0] < values[2] - 2*error
    first = 'empty' if empty else 'unit'
    print(f'Three distinct centres agree for {n} readings. '
          f'The {first} centre gives the middle value on reading {n+1}.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--empty', action='store_true', help='check the empty-centre example')
    certify(parser.parse_args().empty)
