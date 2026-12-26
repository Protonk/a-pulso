"""Locate the simultaneous zero from APulso.ReversalExample.

The Lean example proves existence, crossing and signs for the infinite
system. Here we estimate WHEN with a finite set of rows and classical
fourth-order Runge-Kutta. The refinements are numerical checks only.
"""

from math import exp, log


def crossing(eps, modes, steps):
    # For the initially positive branch, row (1,m,0) has vertical
    # coefficient (-i)^m h_m, h_0 = A/2 and h_1 = the signed test T.
    # The horizontal velocity amplitude is b = eps * exp(-t).
    # Before crossing put z = sqrt(A). Then dz/dt = -1 - b*T/z.
    # Use z=(1-x)^3, 0 <= x <= 1, instead of stepping across zero.
    # Store D=1-z-t so the tiny advance does not require subtracting
    # two nearly equal clock times. D(1) = 1 - crossing time.
    def rate(x, state):
        z = (1 - x)**3
        t = 1 - z - state[0]
        b = eps * exp(-t)
        extra = b * state[1]
        scale = 3 * (1 - x)**2 / (z + extra)
        dt = scale * z
        h = [z*z/2, *state[1:], 0.0]  # zero beyond the chosen cutoff
        return [scale * extra] + [
            dt * (-(1+m*m) * h[m] + b/2 * (h[m-1] - h[m+1]))
            for m in range(1, modes+1)
        ]

    state = [0.0] * (modes + 1)
    dx = 1 / steps

    def step(direction, fraction):
        return [a + dx * fraction * b for a, b in zip(state, direction)]

    for j in range(steps):
        x = j / steps
        k1 = rate(x, state)
        k2 = rate(x+dx/2, step(k1, 0.5))
        k3 = rate(x+dx/2, step(k2, 0.5))
        k4 = rate((j+1)/steps, step(k3, 1))
        state = step([a+2*b+2*c+d for a, b, c, d in zip(k1, k2, k3, k4)], 1/6)
    advance, test = state[:2]
    assert 0 < advance < 1 and test / eps > 0
    slope = -2 * eps * exp(advance - 1) * test
    return advance, test, slope


def show():
    print("s = 0, M = 1, H = 9/8, kick = 1/128")
    print("rows  steps    crossing time     signed test    right derivative of A")
    eps = 1/128
    for modes, steps in ((2, 512), (4, 1024), (8, 2048), (8, 4096)):
        delta, test, slope = crossing(eps, modes, steps)
        print(f"{modes:4}  {steps:5}   {1-delta:.12f}   {test:.7e}   {slope:+.7e}")
    fine = crossing(eps, 8, 8192)
    assert all(abs(x/y-1) < 1e-6 for x, y in zip((delta, test, slope), fine))
    other = crossing(-eps, 8, 4096)
    assert other == (delta, -test, slope)

    # Diagnostic for a possible logarithmic correction to quadratic
    # scaling. The last column is a difference at two adjacent sizes.
    print("\n     kick       1 - tau      Q = (1 - tau)/eps^2    change in Q / log(4)")
    last = None
    for j in range(7, 13):
        eps = 2.0**(-j)
        delta = crossing(eps, 8, 8192)[0]
        coefficient = delta / eps**2
        change = "    -" if last is None else f"{(coefficient-last)/log(4):.8f}"
        print(f"1/{2**j:<6}    {delta:.7e}       {coefficient:.8f}            {change}")
        last = coefficient
    # Refine the mesh and Fourier cutoff for the last, smallest kicks.
    q1, q2 = (crossing(1/k, 12, 16384)[0] * k**2 for k in (2048, 4096))
    refined = (q2-q1)/log(4)
    assert f"{refined:.8f}" == change
    print("Refined final difference divided by log(4)   ", f"{refined:.8f}")
    # exp(-1) times the direct heat response at the old merger.
    print("Candidate coefficient from the unedited shear",
          f"{exp(-3)*(2*exp(1)-5)/4:.8f}")


if __name__ == "__main__":
    show()
