"""Enclose continuous discharge per unit width for the §2.10 minus launch.

Run python3 examples/freeboard/wall-volume.py. The interior has at least
64 odd modes, with the added speeds initially zero. S is the right head
with the wall sealed. The open wall obeys q≥0, q² = (218/75)[S−h−a q−ρ*q]₊³
before the first reflection, with a=1/c and ρ the positive local memory.
The full drop measure, including reflections, is positive. All bounds
below use rational or directed integer arithmetic.
"""

from fractions import Fraction as Q
from math import factorial, isqrt

g, H, r, rim = Q(981, 100), Q(28, 25), Q(9, 100), Q(17, 50)
n, ticks, order, unit = 64, 2048, 16, 10**18
last = ticks * 5 // 4
rows = [(2*i + 1, (-1)**i) for i in range(n)]
weights = [Q(2*s, 5*j) for j, s in rows]
initial = [Q(i, 100) for i in (156, -60, -100, 70, 90)] + [Q(0)]*(n-5)
assert unit % 100 == 0 and n < 500*ticks
assert H*Q(2, 5) == Q(224, 500) and 2*g*Q(2, 5) == Q(3924, 500)
assert r == Q(45, 500) and Q(8, 27)*g == Q(218, 75)


def energy(a, u):
    return g*a*a/2 + H*sum(x*x for x in u)/4


# Bound the generator in the maximum norm and use a Taylor expansion
# over 1/ticks. Each of the order terms adds at most 2/unit of rounding.
# Its effect j terms later is at most (2/unit) rate^j/j!, so summing
# its contributions costs at most (2/unit) exp(3/4) < 6/unit.
norm = max([H*sum(map(abs, weights))] +
           [2*g*abs(w) + r*j*j for (j, _), w in zip(rows, weights)])
rate = norm/ticks
assert rate < Q(3, 4)
tail = 3 * rate**(order+1) / factorial(order+1) / (1-rate/(order+2))
local = tail + Q(6*order, unit)
# The exact flow contracts sqrt(energy). Accumulate the local bounds
# there, converting from the maximum norm by a factor less than five.
# At every date the computed energy norm is then <6/5+error, keeping
# the maximum norm below 3 as used for the next Taylor tail.
assert g/2 + n*H/4 < 5**2
error = Q(1, 10**10)
assert last * 5 * local < error
assert energy(0, initial) < Q(6, 5)**2
assert (Q(6, 5)+error)**2 < 9*min(g/2, H/4)


def advance(a, u):
    height, speeds = a, u.copy()
    for k in range(1, order+1):
        den = 500*ticks*k
        # Dividing the summed terms by den adds <n/den to the error
        # from the final floor. The other coordinates each floor once.
        a, u = (sum((-224*s*x)//j for (j, s), x in zip(rows, u))//den,
                [(3924*s*a - 45*j**3*x)//(den*j) for (j, s), x in zip(rows, u)])
        height += a
        speeds = [x+y for x, y in zip(speeds, u)]
    return height, speeds


state = (0, [int(unit*x) for x in initial])
sealed = [0]
for _ in range(last):
    state = advance(*state)
    sealed.append(-state[0])

# Water.StripSpeed.elevation_error, retained_error and omitted_speeds.
# Use Amax=.54, which bounds the elevation by energy at all dates.
cap = Q(54, 100)
assert energy(0, initial) < g*cap**2/2
extra = 8*H*g*cap / (25*r * 6*(2*n)**3)
omitted = g*cap / (5*r*(2*n)**2)
# The error of the first 64 modes costs ≤sqrt(g/2) extra·t in
# sqrt(energy). The rest cost ≤sqrt(H/4) Σ|Uⱼ| by ℓ² ≤ ℓ¹.
# Add these to the numerical bound by the triangle inequality.
# By 1.25 s even sealed energy is too small to reach the rim again.
assert 1 < g/2 < 3**2 and H/4 < 1
assert energy(*state) < (Q(149, 200)*unit)**2
assert (Q(149, 200)+error+3*extra*Q(5, 4)+omitted)**2 < g*rim**2/2

# Bound |A''| by applying the energy bound on |A'| to the derivative
# of the 64-mode motion, whose starting state is G applied to launch.
a1 = -H*sum(x*w for x, w in zip(initial, weights))
u1 = [-r*j*j*x for (j, _), x in zip(rows, initial)]
assert 4*H*energy(a1, u1)*sum(w*w for w in weights) < 5**2
# Between grid dates linear interpolation costs at most 5/(8 ticks²).
# The longer-list error grows linearly, so interpolate the bands too.
band = [int(unit*(error + Q(5, 8*ticks**2) + i*extra/ticks))+1
        for i in range(last+1)]
excess = [a-int(unit*rim) for a in sealed]
lo = [x-b for x, b in zip(excess, band)]
hi = [x+b for x, b in zip(excess, band)]
active = [i for i in range(last) if max(hi[i:i+2]) > 0]
first, stop = min(active), max(active)+1
assert stop-first <= ticks//4
assert max(hi) <= 91*unit//10000
assert Q(218, 75)*Q(91, 10000)**3 < Q(2, 1000)**2  # bisection bracket
assert 10**2 > g*H   # 2W/c > 1 second
assert 0 < first < stop < ticks and max(hi[first], hi[stop]) <= 0

# B(s)=1/√(sD(s))=a(1−m̂(s))^(−1/2) for the chosen odd list, with
# m(t)=r Σ exp(−rj²t)/Σ j⁻². Thus ρ=a(m/2+3m*m/8+...) by the binomial
# expansion in positive convolutions. Use Σ_{odd} j⁻² = π²/8 for
# the infinite list.
pi_hi = Q(22, 7)
inv = sum(Q(1, j*j) for j, _ in rows)
scale, a_min, a_max = 100000, 30168, 30229
assert Q(a_min, scale)**2*g*H < 1
assert Q(a_max, scale)**2*8*g*H*inv > pi_hi**2

# Bound m(t) by b/√t+d. Twice the sum of a decreasing Gaussian on
# positive odds minus its first term is at most its sum over positive
# integers, hence at most its integral on [0,∞).
assert Q(1773, 1000)**2 > pi_hi
b, d = r/inv * Q(1773, 1200), r/(2*inv)
mass = b + d/4  # ∫m up to a quarter second
assert mass < 1
# On this interval m*m ≤ π (b+d/2)² since ∫₀ᵗ du/√(u(t−u))=π.
# Each further convolution costs ≤mass and the coefficients decrease.
# Hence ρ(t) ≤ alpha/√t + beta. Integrate over consecutive age cells.
alpha = Q(a_max, scale)*b/2
beta = Q(a_max, scale)*(d/2 + Q(3, 8)*pi_hi*(b+d/2)**2/(1-mass))
roots = [isqrt(k*unit**2//ticks) for k in range(stop-first+1)]
cell_mass = [int(2*alpha*(y+1-x)+beta*unit/ticks)+1
             for x, y in zip(roots, roots[1:])]


def discharge(e, a):
    """Floor of unit times the direct solution Φ(e), with a scaled."""
    if e <= 0:
        return 0
    left, right = 0, 2*unit//1000
    while right-left > 1:
        q = (left+right)//2
        if 75*unit*scale**3*q*q <= 218*(scale*e-a*q)**3:
            left = q
        else:
            right = q
    return left


def average(e, f, a, upper):
    """Directed mean of Φ along a linear input over one time cell."""
    e, f = sorted((e, f))
    if f <= 0:
        return 0
    if e == f:
        return discharge(f, a) + upper
    # ∫₀ᵉ Φ(y) dy = (2/5) e q + (1/10) a q² by the inverse law.
    def primitive(x, round_up):
        if x <= 0:
            return 0
        q = discharge(x, a) + round_up
        return 4*scale*x*q + a*q*q
    top = primitive(f, upper) - primitive(e, not upper)
    return max(0, top//(10*scale*(f-e)) + upper)


# Lower bounds on ρ at each age. Use only 64 terms of m and
# (1−x/4096)^4096 ≤ exp(−x). Every product here rounds down.
assert Q(1099, 100000) < Q(a_min, scale)*4*r/pi_hi**2
density = [0]*(stop-first+1)
for j, _ in rows:
    factor = unit - (9*j*j*unit + 409600*ticks-1)//(409600*ticks)
    assert factor > 0
    for _ in range(12):
        factor = factor*factor//unit
    decay = unit
    for k in range(1, len(density)):
        decay = decay*factor//unit
        density[k] += decay
density = [1099*x//100000 for x in density]

# For a lower drop bound take the oldest possible age of each past
# cell. For the upper bound shift each past cell as close as possible
# and charge the entire first age cell for the current release too.
lower = upper = 0
past_lo, past_hi = [], []
for i in range(first, stop):
    q_max = discharge(max(hi[i:i+2]), a_min)+1
    recent = sum(x*q for x, q in zip(cell_mass, reversed(past_hi)))
    debit_hi = (recent+cell_mass[0]*q_max)//unit+1
    old = sum(density[k+2]*q for k, q in enumerate(reversed(past_lo)))
    debit_lo = old//(unit*ticks)
    past_lo.append(discharge(min(lo[i:i+2])-debit_hi, a_max))
    past_hi.append(q_max)
    lower += average(lo[i]-debit_hi, lo[i+1]-debit_hi, a_max, False)
    upper += average(hi[i]-debit_lo, hi[i+1]-debit_lo, a_min, True)

# One m² is 10⁶ mL per metre.
low = Q(lower*10**6, unit*ticks)
high = Q(upper*10**6, unit*ticks)
assert Q(18807, 100) < low <= high < Q(18834, 100)
print("Continuous wall, minus launch with at least 64 odd modes")
print("All discharge lies between", Q(first, ticks), "and", Q(stop, ticks), "seconds.")
print("188.07 < released volume in mL per metre < 188.34")
