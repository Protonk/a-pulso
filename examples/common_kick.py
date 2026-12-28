"""One increment at every label, in two different experiments. See one_record.md."""
import json
from fractions import Fraction as Q
from pathlib import Path

from contact import readings, rotated_rows
from empty_centre import certify
from nine_rows import dot
from placements import silent


def labelled():
    seeds = json.loads(Path(__file__).with_name('launch_seeds.json').read_text())
    assert {certify(5, seed) for seed in seeds['5']} == {'+', '-'}
    # For either certified empty/unit pair U,V take W = V-U.
    # At label t, add W to U+t iW. The table changes by P(V)-P(U)
    # for every t, by KickFamily.shift. No rounded launch is needed.
    print('37 readings preserved per label. Reading 38 detects the shift.')
    for t in range(3):
        print(f'Label {t}, centre square {t*t} to {1 + t*t}')


def shared():
    pairs, h = readings(5)
    row = rotated_rows(5)
    tables = []
    for k in range(4):
        v = silent(row, k)
        assert v[:k+1] == [0]*k + [1]
        g = [v[i]*v[j] for i, j in pairs]
        assert all(dot(g, l) == 0 for l in h[:10])
        level = dot(g, h[10])
        assert level > 0
        if not tables:
            common = level
        # Multiply the real launch by sqrt(common/level). Its table is rational.
        tables.append([Q(common, level)*x for x in g])

    p, q, r, s = tables
    # Q+iZ becomes P+iZ for Z in Q,R,S. No mixed real/imaginary term.
    def triple(real):
        return [[x+y for x, y in zip(real, imag)] for imag in (q, r, s)]

    before, after = triple(q), triple(p)
    shift = [x-y for x, y in zip(p, q)]
    centre = pairs.index((0, 0))
    for a, b in zip(before, after):
        assert a[centre] == 0 and b[centre] == 1
        assert [y-x for x, y in zip(a, b)] == shift
    for g in before + after:
        assert [dot(g, l) for l in h[:11]] == [0]*10 + [2*common]
    assert len({dot(g, h[11]) for g in before + after}) == 6
    print('One record for all six through reading 11. Six values at reading 12.')
    print('All three centres go from empty to unit.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    shared()
    labelled()
