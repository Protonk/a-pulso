"""Two opposite kicks from rest or during the restoring shear experiment."""

from math import exp, expm1, inf, isclose, log


def coast(low, high, rate, t):
    """Exact heat formula for two parallel shears, evaluated in floating point."""
    def integral(decay):
        return -expm1(-decay * t) / decay

    cross = 2 * abs(low * high) * integral(1 + rate)
    action = low**2 * integral(2) + high**2 * integral(2 * rate) + cross
    return low * exp(-t), high * exp(-rate * t), action, cross


def run(n, background):
    # Mode one, if present, is restored every h. Mode n is kicked at 0 and τ.
    cells, horizon, beta = (n, 1/8, 1/32) if background else (1, 1, 1/8)
    rate = n**2
    h, tau = horizon / cells, 1 / rate
    if tau > h or (background and n == 1):
        raise ValueError("The high-frequency kicks must fit in the first cell")
    initial = float(background)
    restore = -initial * expm1(-h)
    low, high, action, cross = coast(initial, beta * n, rate, tau)
    high -= beta * n
    price = 3 * beta * (1 + exp(-action))
    for i in range(cells):
        low, high, step, mixed = coast(low, high, rate, h - tau if i == 0 else h)
        action += step
        cross += mixed
        low += restore
        price += 3 * exp(-action) * restore

    # Include the unforced tail in Q, even when a small high mode survives.
    _, _, tail, mixed = coast(low, high, rate, inf)
    q = exp(-action - tail)
    cross += mixed
    base_action = cells * initial**2 * (-expm1(-2*h)) / 2
    control = exp(-base_action - initial**2 / 2)
    self_action = beta**2 * (-expm1(-1))
    if not 0 <= cross <= 4 * initial * beta * (-expm1(-1)) / n + 1e-12:
        raise ArithmeticError("Cross term outside its integral bound")
    if not isclose(log(control / q), self_action + cross, abs_tol=1e-12, rel_tol=0):
        raise ArithmeticError("Discounted ratio disagrees with integrated action")
    raw = 6 * beta + 3 * cells * restore
    if price > raw + 1e-12 or raw >= exp(-initial**2 / 2):
        raise ArithmeticError("Lost the strict intervention margin")
    return control, q, cross, price


if __name__ == "__main__":
    for background in (False, True):
        print("Restored unit shear" if background else "From rest")
        print("     N      control Q      pulsed Q   cross term       price")
        for n in ((8, 16, 64, 256, 1024) if background else (1, 2, 4, 8, 16)):
            control, q, cross, price = run(n, background)
            print(f"{n:6}  {control:13.10f}  {q:12.10f}  {cross:11.3g}  {price:10.8f}")
        if background:
            beta, horizon = 1/32, 1/8
            extra = beta**2 * (1 - exp(-1))
            first = beta**2 * (1 - exp(-2)) / 2
            base = exp(-horizon - 1/2)
            target = 3 * beta * (1 + exp(-first)) + 3 * exp(-extra) * (1 - exp(-horizon))
            print(f" limit  {base:13.10f}  {base * exp(-extra):12.10f}  {0:11}  {target:10.8f}")
            if abs(price - target) > 1e-4 or abs(q - base * exp(-extra)) > 1e-4:
                raise ArithmeticError("Largest frequency missed the background limits")
