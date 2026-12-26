"""One exact-time edit of a continuously sustained shear.

Run python3 -B examples/forced_replay.py. Use rational clocks for all
choices of cell, then evaluate the heat formulas in floating point.
"""

from fractions import Fraction
from math import exp, expm1, isclose


H = Fraction(1, 8)
KICK = -1 / 24
MARGIN = 0.1


def fresh(x):
    return exp(-x*x / 2)


def coast(x, length):
    dt = float(length)
    return x * exp(-dt), -x*x * expm1(-2*dt) / 2


def reference(time, kick):
    """Unit background plus the decaying excess amplitude."""
    lag = float(H - time)
    x = 1 + kick * exp(-lag)
    action = float(H) - 2*kick*expm1(-lag) - kick*kick*expm1(-2*lag)/2
    return x, action


def replay(nodes, time, kick):
    x, action, mesh = 1.0, 0.0, 0
    if time == 0:
        x += kick
    for left, right in zip(nodes, nodes[1:]):
        dt = right - left
        mesh = max(mesh, dt)
        start = left
        if left < time <= right:
            x, spent = coast(x, time - left)
            action += spent
            x += kick
            start = time
        x, spent = coast(x, right - start)
        action += spent
        x += float(dt)  # Deliver the full original integral once.
    return x, action, float(mesh)


def check(nodes, time):
    x, action, h = replay(nodes, time, KICK)
    b, total = reference(time, KICK)
    weight = exp(-total)
    # F = M = 1 for this force and the two reference arcs.
    error = 5 * (1 + 2 + float(H)) * h * float(H)
    joint = abs(exp(-action) - weight) + 3 * weight * abs(x - b)
    if not (joint <= error < weight and exp(-action)*fresh(x) >= MARGIN):
        raise ArithmeticError("Mesh estimate or reserve failed")
    # Compare with the unedited mesh. The excess evolves independently here.
    original = replay(nodes, time, 0)[0]
    if not isclose(x - original, b - 1, abs_tol=2e-13):
        raise ArithmeticError("Intervention mistimed or scheduled impulse changed")
    return h, abs(x - b), abs(action - total), abs(fresh(x) - fresh(b))


def main():
    if 3 * (float(H) + abs(KICK)) > fresh(1) - MARGIN:
        raise ArithmeticError("Insufficient budget")
    time = H / 3
    print(f"Jump at {time} with amplitude {KICK:.8f}. Horizon {H}.")
    print(f"Continuous fresh G = {fresh(reference(time, KICK)[0]):.10f}")
    print("  cells      max width    field error   action error        G error")
    for n in (1, 4, 16, 64, 256, 1024):
        nodes = [H * j / n for j in range(n + 1)]
        if time in nodes:
            raise ArithmeticError("Expected an interior jump")
        print(f"{n:7d}" + "".join(f"{x:15.6e}" for x in check(nodes, time)))
        uneven = [H * j**2 / n**2 for j in range(n + 1)]
        for clock in (0, time, uneven[n // 2], H):
            check(uneven, clock)


if __name__ == "__main__":
    main()
