"""One kick and one reading per run. Only the Python standard library.

s = 0, merger and switch H = 1. The two unedited vertical amplitudes
are ±(1-t)_+². Read at 1+d in the unforced continuation. The recorded
trials use the analytic remainder bound in Nine.RowSystem.order_error.
All numbers printed here use ordinary floating-point arithmetic.
"""

from math import exp, expm1, sqrt


def recorded(n):
    delay = 1 / n
    kick = exp(-n)
    end = 1 + delay
    # The unedited shear stops at 1. Its whole action is 1/5.
    assert 3 * kick < exp(-1 / 5)
    # Profile difference h(t)=2(1-t)^2 up to 1. The input to row 1
    # is exp(-t) h(t)/4. Integrate its mass and its rate-2 heat response.
    mass = (1 - 2 * exp(-1)) / 2
    direct = exp(-2 * end) * (2 * exp(1) - 5) / 2
    gamma = kick * end
    assert gamma < 1
    # Transfer 1 cannot return to row 1. The error after transfers
    # 0 and 1 is bounded by gamma times the full feedback cost.
    error = gamma**2 * mass / (1 - gamma)
    lo = kick * (direct - error)
    hi = kick * (direct + error)
    assert 0 < lo <= hi
    return end, kick, lo, hi


def live(sign, kick, tilt, end):
    """Return vertical field amplitude, horizontal amplitude and discount.

    The live law cancels advection. Until the horizon the two remaining
    amplitudes are sign * (r-t)_+² and kick * exp(-t). Integrate the
    square of the sum of their absolute values to get the action.
    """
    assert abs(tilt) < 1
    r = sqrt(1 + sign * tilt)
    elapsed = min(end, r)
    left = r - elapsed
    vertical = (r**5 - left**5) / 5
    horizontal = -kick**2 * expm1(-2 * end) / 2
    mixed = (r - 1)**2 + 1 - exp(-elapsed) * ((left - 1)**2 + 1)
    action = vertical + horizontal + 2 * abs(kick) * mixed
    return sign * left**2, kick * exp(-end), exp(-action)


if __name__ == "__main__":
    print("Switch at H=1. Recorded bounds on T_plus - T_minus after coasting.")
    print(" n      read at        kick          lower          upper     live gap")
    for n in (2, 3, 4, 6, 10, 20, 40):
        end, eps, lower, upper = recorded(n)
        # The live trials reach the same horizontal shear and discount
        # at switch-off. Both coasts are pure heat and both tests are zero.
        plus = live(1, eps, 0, 1)
        minus = live(-1, eps, 0, 1)
        assert plus == minus and plus[0] == 0
        print(f"{n:2}   {end:10.6f}  {eps:10.3e}   {lower:12.6e}   {upper:12.6e}        0")

    print("\nMove the switch itself. Live trials with horizontal kick 1/8.")
    print("   H     tilt      vertical gap      discount gap")
    for horizon in (1, 1.125, 2):
        for tilt in (0, 0.25, -0.25):
            a, b, q = live(1, 0.125, tilt, horizon)
            c, d, w = live(-1, 0.125, tilt, horizon)
            assert b == d
            assert (a == c) == (abs(tilt) <= horizon**2 - 1)
            assert (q == w) == (tilt == 0)
            print(f"{horizon:5.3f}   {tilt:+5.2f}     {a-c:13.7f}     {q-w:+13.7f}")
