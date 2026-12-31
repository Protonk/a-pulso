"""First touch in the sealed strip. Run python3 examples/freeboard/rim.py.

All interval comparisons use rationals. Sample the same degree-128
polynomial at each date. Bound the variation between those dates, the
omitted exponential series and the effect of every longer depth list.
"""

from fractions import Fraction as Q
from math import factorial

H, g, r = Q(28, 25), Q(981, 100), Q(9, 100)
scale, rim = Q(11, 5), Q(17, 50)
odd = range(1, 16, 2)
kb = [Q(2 * (-1)**i, 5 * j) for i, j in enumerate(odd)]


def generator(state):
    height, *speeds = state
    return [-H * sum(w*u for w, u in zip(kb, speeds))] + [
        2*g*w*height - r*j*j*u for j, u, w in zip(odd, speeds, kb)
    ]


def launch(a, b, c):
    return [Q(0), scale*a, scale*b, scale*c] + [Q(0)] * 5


def readings(state):
    # Remove the common factors 2/π and 2√2/π in the mean and upper
    # averages. All modes after the fifth are initially at rest.
    _, a, b, c, *rest = state
    assert not any(rest)
    return a - b/3 + c/5, a + b/3 - c/5, H*(a*a + b*b + c*c)/4, a


first = launch(Q(1, 2), -1, 0)
second = launch(Q(1, 2), -Q(8, 17), Q(15, 17))
assert readings(first) == readings(second)
assert H*sum(map(abs, kb)) < 21
assert all(2*g*abs(w) + r*j*j < 21 for w, j in zip(kb, odd))
remainder = scale * Q(21**129, factorial(129)) / (1 - Q(21, 130))
assert remainder < Q(1, 10**30)

# Energy and Cauchy-Schwarz bound |A'| for the eight-mode solution.
# Water.StripSpeed.retained_error then controls |A_long - A_eight|.
energy = readings(first)[2]
slope = Q(5, 4)
assert 4*H*energy*sum(w*w for w in kb) < slope**2
assert 2*energy/g < Q(3, 5)**2
extension = Q(3, 5) * 8*H*g / (25*r * 6*16**3)
assert extension < Q(1, 1000)


def polynomial(initial):
    assert max(map(abs, initial)) <= scale
    state = initial
    coefficients = [state[0]]
    for i in range(1, 129):
        state = [v/i for v in generator(state)]
        coefficients.append(state[0])

    def value(t):
        acc = 0
        for v in reversed(coefficients):
            acc = acc*t + v
        return acc

    return value


def upper(value, last, steps):
    peak = max(abs(value(last * i / steps)) for i in range(steps + 1))
    return peak + slope*last/(2*steps) + remainder + extension*last


a, b = polynomial(first), polynomial(second)
assert upper(a, Q(59, 100), 590) < rim
assert a(Q(61, 100)) + remainder + extension < -rim
assert a(Q(73, 100)) + remainder + extension < -Q(351, 1000)
assert upper(b, Q(1), 100) < Q(334, 1000)
assert max(abs(a(Q(1))), abs(b(Q(1)))) + remainder + extension < Q(301, 1000)
print("All lists from eight modes on, with the added modes initially still")
print("First launch reaches 34 cm between 0.59 and 0.61 s.")
print("Second stays below 33.4 cm until 1 s. Both end below 30.1 cm.")

# Now keep the surface speed too. The common impulse is 1.56 m/s in
# the first mode. The difference before and after that impulse is 2v.
v = [Q(i, 10) for i in (0, 6, 10, -7, -9, 0, 0, 0)]
assert sum(v) == 0 and v[0] == 0
assert sum(w*u for w, u in zip(kb, v)) == 0
assert sum(u*Q(s, j) for u, s, j in zip(v, (1, 1, -1, -1, 1), odd)) == 0
difference = [Q(0)] + [2*u for u in v]
for _ in range(3):
    assert difference[0] == 0
    difference = generator(difference)
assert difference[0] == Q(222953472, 10**8)

kick = Q(39, 25)
assert H*(sum(u*u for u in v) + kick**2)/4 < energy
p, q = [polynomial([Q(0), kick] + [s*u for u in v[1:]]) for s in (1, -1)]
assert upper(p, Q(1), 100) < Q(333, 1000)
assert upper(q, Q(66, 100), 660) < rim
assert q(Q(68, 100)) + remainder + extension*Q(68, 100) < -rim
assert max(abs(p(Q(1))), abs(q(Q(1)))) + remainder + extension < Q(322, 1000)
print("Same surface speed too. Plus stays below 33.3 cm. Minus reaches")
print("34 cm between 0.66 and 0.68 s. Both end below 32.2 cm.")
