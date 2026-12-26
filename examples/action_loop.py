"""A short shear loop. Amplitudes, impulse, action and raw price use fractions."""

from fractions import Fraction as F
from math import exp, fsum, isclose, log

KICKS = (F(1, 12), -F(1, 8), F(1, 24))


def loop(n, simultaneous=False):
    """Use physical amplitudes and measure time in units of log(2)/n²."""
    rate = n**2
    gap = 0 if simultaneous else 1
    amplitude = action = impulse = primitive_area = raw = F(0)
    changes, charges = [], []
    for i, scaled in enumerate(KICKS):
        d = n * scaled
        if i:
            primitive_area += gap * abs(impulse) / n
            # Integrate W₀² over the coast with heat multiplier 2^(-gap).
            decay = F(1, 2**gap)
            action += amplitude**2 * (1 - decay**2) / (2 * rate)
            amplitude *= decay
        before = exp(-action - amplitude**2 / (2 * rate))
        impulse += d
        raw += 3 * abs(d) / n
        amplitude += d
        changes.append(exp(-action - amplitude**2 / (2 * rate)) - before)
        charges.append(3 * exp(-action) * abs(d) / n)

    if (amplitude, impulse, raw) != (0, 0, F(3, 4)):
        raise ArithmeticError("The loop must close with raw price 3/4")
    if action != gap * F(1, 192) or primitive_area != gap * F(1, 8):
        raise ArithmeticError("Incorrect action or integrated impulse norm")
    q = exp(-action)
    price = fsum(charges)
    if not isclose(fsum(changes), q - 1, abs_tol=1e-14):
        raise ArithmeticError("Signed balance failed")
    if not fsum(map(abs, changes)) <= price <= raw:
        raise ArithmeticError("Variation exceeds its budget")
    unit = log(2) / rate
    return 2 * gap * unit, primitive_area * unit, action, q, price


if __name__ == "__main__":
    print("      N     duration    L1 primitive   action     final Q       price")
    for n in (1, 4, 16, 64, 256, 1024, 4096, None):
        dt, area, action, q, price = loop(n or 1, simultaneous=n is None)
        print(f"{n or 'same t':>7}  {dt:11.4g}    {area:11.4g}   {str(action):>6}  "
              f"{q:10.8f}  {price:10.8f}")
