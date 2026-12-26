"""Restore a unit cosine shear after each coast. See README.md for the formulas."""

from math import exp, expm1, isclose, log

H = 1 / 8


def G(amplitude):
    return exp(-amplitude**2 / 2)


def check(x, y):
    if not isclose(x, y, rel_tol=1e-12, abs_tol=1e-12):
        raise ArithmeticError(f"{x} differs from {y}")


def restore(n):
    h = H / n
    decay = exp(-h)
    kick = -expm1(-h)
    action = -expm1(-2 * h) / 2
    a = p = 1.0
    q = G(a)
    signed = variation = price = 0.0
    for _ in range(n):
        # Coast from unit amplitude. The prefix weight changes, Q stays fixed.
        a *= decay
        p *= exp(-action)
        before = p * G(a)
        check(before, q)

        # Kick at the new prefix weight, including at the final clock.
        a += kick
        check(a, 1.0)
        q = p * G(a)
        jump = q - before
        signed += jump
        variation += abs(jump)
        price += 3 * p * abs(kick)

    check(p, exp(-n * action))
    check(signed, q - G(1))
    check(variation, -signed)  # Each restoration lowers G.
    check(price, 3 * kick * (-expm1(-n * action)) / expm1(action))
    if not (0 < variation <= price < G(1)):
        raise ArithmeticError("Expected a nonzero change and a positive lower bound")
    # A final switch-off adds exactly 1/2 to the action of the coasts.
    if n * action + 0.5 > -log(G(1) - price):
        raise ArithmeticError("Past and unforced tail exceed the action bound")
    return p, q, signed, variation, price


if __name__ == "__main__":
    print(f"H = {H}, Q(0) = G(b_1) = {G(1):.8f}")
    print(f"One kick at H takes G from {G(exp(-H)):.8f} back to {G(1):.8f}.")
    print("     n         p(H)         Q(H)     Q(H)-Q(0)       Var(Q)        price")
    for n in (1, 2, 8, 32, 128, 512, 2048):
        p, q, change, variation, price = restore(n)
        print(f"{n:6} {p:12.8f} {q:12.8f} {change:13.8f} {variation:12.8f} {price:12.8f}")
    p = exp(-H)
    drop = G(1) * (1 - p)
    print(f" limit {p:12.8f} {p * G(1):12.8f} {-drop:13.8f} {drop:12.8f} {3 * (1 - p):12.8f}")
