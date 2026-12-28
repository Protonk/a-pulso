"""Opening derivatives in the live equations and two altered recurrences.

Run python3 -B examples/relay.py. Each step uses every output of the
preceding steps. The two deletions are experiments on the equations.
"""

from fractions import Fraction as Q
from math import comb

ZERO = (0, 0)
ONE = (1, 0)
I = (0, 1)
REST = (ZERO, ZERO, ZERO)
H, P, CENTRE = (0, 1), (1, -1), (1, 0)
WAVE = {(2, 0), (-2, 0)}


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


def scale(a, z):
    return a*z[0], a*z[1]


def mul(z, w):
    x, y = z
    a, b = w
    return x*a-y*b, x*b+y*a


def conj(z):
    return z[0], -z[1]


def dot(k, v):
    return add(scale(k[0], v[0]), scale(k[1], v[1]))


def square(k):
    return k[0]**2 + k[1]**2


def project(k, v):
    # k has zero vertical component.
    normal = scale(Q(-1, square(k)), dot(k, v))
    return tuple(add(a, scale(x, normal)) for a, x in zip(v, (*k, 0)))


def initial(alpha, b):
    u = {H: (ONE, ZERO, ZERO), (2, 1): (scale(-1, b), scale(2, b), ZERO),
         CENTRE: (ZERO, ZERO, alpha), (1, 1): (ZERO, ZERO, mul(I, alpha))}
    u.update({(-x, -y): tuple(map(conj, v)) for (x, y), v in u.items()})
    return {k: v for k, v in u.items() if v != REST}


def advance(rates, intervention):
    """Differentiate once more. Entries are derivatives, not Taylor coefficients."""
    n = len(rates) - 1
    result = {k: tuple(scale(-square(k), a) for a in v) for k, v in rates[n].items()}
    for j in range(n+1):
        for p, u in rates[j].items():
            for q, v in rates[n-j].items():
                k = p[0]+q[0], p[1]+q[1]
                if k == ZERO:
                    # The velocity at p is perpendicular to q = -p.
                    continue
                # -i times the transporting velocity paired with the transported key.
                factor = scale(comb(n, j), mul(conj(I), dot(q, u)))
                if factor == ZERO:
                    continue
                term = tuple(mul(factor, a) for a in v)
                if intervention == 'omit from vertical transport' and p in WAVE:
                    term = term[0], term[1], ZERO
                result[k] = tuple(map(add, result.get(k, REST), term))
    for k, v in result.items():
        x, y, z = project(k, v)
        if intervention == 'suppress in planar motion' and k in WAVE:
            x, y = ZERO, ZERO
        result[k] = x, y, z
    return {k: v for k, v in result.items() if v != REST}


def reading(alpha, b, intervention, order):
    rates = [initial(alpha, b)]
    for _ in range(order):
        rates.append(advance(rates, intervention))

    def at(k, n, axis):
        return rates[n].get(k, REST)[axis]

    def effect(n):
        return sum(comb(n, j)*comb(n-j, l) *
                   mul(conj(at(CENTRE, j, 2)), mul(at(H, l, 0), at(P, n-j-l, 2)))[1]
                   for j in range(n+1) for l in range(n-j+1))

    return [effect(n) for n in range(order+1)]


def difference(b, intervention, order=3):
    runs = [reading(a, b, intervention, order) for a in ((1, 1), ONE, I, ZERO)]
    return [x-y-z+w for x, y, z, w in zip(*runs)]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    expected = {
        'live': [0, 0, -8, Q(716, 5)],
        'suppress in planar motion': [0, 0, 0, -20],
        'omit from vertical transport': [0, 0, 0, Q(-124, 5)],
    }
    print('Change of comparison for b = i, r = 1, s = 0')
    print('experiment, orders 0 through 3')
    first = advance([initial(ONE, I)], 'live')
    assert first[(2, 0)][:2] == (ZERO, (4, 0))
    for experiment, values in expected.items():
        result = difference(I, experiment)
        assert result == values
        assert difference(ONE, experiment) == [0]*4
        # Compare b = 3+4i with two launches at the same absolute amplitude 5.
        real = reading(ONE, (5, 0), experiment, 3)
        imag = reading(I, (5, 0), experiment, 3)
        assert difference((3, 4), experiment) == [Q(4, 5)*(x-y) for x, y in zip(real, imag)]
        print(experiment, *(str(d) for d in result))
