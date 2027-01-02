"""Compare three translated pulse sums with their word formulas.

Both sides use the same symmetric midpoint rule. This checks shifts,
signs and reversal of the indices, not the quadrature error or the PDE.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product

from check_watch_phases import rows


def decimal(x):
    return D(x.numerator) / x.denominator


def check(n, m, nodes=32):
    end = D(1) / n**2
    h = end / m
    assert 4096 * m <= n**3 and 5 * h * 2**(m + 1) < 1
    d = end / 8192
    root = D(3).sqrt()
    base, _ = rows(8 * n**3, 0)
    pulse = []
    for j in range(nodes):
        y = F(2 * j + 1, nodes) - 1
        now, _ = rows(8 * n**3, (1 - y**2)**2)
        # Dips in cosine c and half of cosine a, including the step size.
        g = 2 * d * decimal(base[3] - now[3])
        a = d * decimal(base[0] - now[0])
        pulse.append((decimal(y) * h / 8, g * h / (4 * nodes), a * h / (4 * nodes)))

    def direct(center):
        bill = height = mode = D(0)
        for s, g, a in pulse:
            t = center + s
            bill += 4 * g * (-5 * t).exp()
            # Integrated heat response and motion of the observation point.
            heat = ((-t).exp() - (t - 2 * end).exp()) / 2
            motion = 1 - (-t).exp()
            height += root * g * (heat - motion) / 2
            mode -= a * (t - 2 * end).exp() / 2
        return bill, height, mode

    shifts = []
    for i in range(m):
        early, late = direct((i + D('0.25')) * h), direct((i + D('0.75')) * h)
        shifts.append(tuple(x - y for x, y in zip(early, late)))

    j5 = sum(g * (-5 * s).exp() for s, g, _ in pulse)
    j1 = sum(g * (-s).exp() for s, g, _ in pulse)
    ja = sum(a * (-s).exp() for s, _, a in pulse)
    front = (-h / 4).exp() * (1 - (-h / 2).exp())
    gamma = d * h**2 / 100 * (h / 2)**(m - 1)
    readings = []
    for bits in product((0, 1), repeat=m):
        def word(q, digits):
            return sum(b * q**i for i, b in enumerate(digits))

        forward = word((-h).exp(), bits)
        back = (-end).exp() * word((-h).exp(), reversed(bits))
        predicted = (
            4 * j5 * (-5 * h / 4).exp() * (1 - (-5 * h / 2).exp()) * word((-5 * h).exp(), bits),
            root * j1 * front * (3 * forward + back) / 4,
            ja * front * back / 2,
        )
        actual = tuple(sum(b * v for b, v in zip(bits, column)) for column in zip(*shifts))
        assert all(abs(x - y) < gamma / 100 for x, y in zip(actual, predicted))
        readings.append(actual)

    for values, gap in zip(zip(*readings), (gamma, gamma, D('0.72') * gamma)):
        ordered = sorted(values)
        assert all(b - a > gap for a, b in zip(ordered, ordered[1:]))
    print(f'{m} watches, {len(readings)} rosters, all three sums separate')


if __name__ == '__main__':
    with localcontext() as context:
        context.prec = 100
        for size in (1, 5, 8):
            check(128, size)
