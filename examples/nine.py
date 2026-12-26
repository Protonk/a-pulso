"""Rotate two returning shears and read the same retrospective kick.

Numerical illustration of docs/nine.md. Truncate the x-frequency one
rows to |m| <= M. Only the post-horizon action enters the fresh reading.
Lean proves the strict order independently of either numerical cutoff.
"""

from math import exp, pi, sin

S, H = 0.5, 1.0
B = 1/32


def pulse(t):
    return sin(pi*t)**2


def loop(t):
    return -B * sin(2*pi*t)


def balanced(t):
    x = 4*t - 3
    return B * x * max(0, 1 - x*x)**2


def solve(profile, eps, m, steps, coast):
    # z_j is the vertical excess divided by the signed kick.
    # The final three components accumulate the direct heat response,
    # the absolute input integral and the action AFTER switch-off.
    rates = [1 + j*j for j in range(-m, m+1)]
    state = [0j] * len(rates) + [0., 0., 0.]

    def rhs(t, state, forced):
        z = state[:-3]
        speed = eps * exp(S-t)
        source = exp(S-t) * profile(t)/4 if forced else 0.
        padded = [0j] + z + [0j]
        dz = [-r*v - 0.5j*speed*(padded[i]+padded[i+2])
              for i, (v, r) in enumerate(zip(z, rates))]
        dz[m-1] -= 1j*source
        dz[m+1] -= 1j*source
        # Include the conjugate x-frequency minus one rows.
        mass = 0. if forced else abs(speed) + 2*abs(eps)*sum(map(abs, z))
        return dz + [exp(2*(t-H))*source, abs(source), mass**2]

    def shift(y, dy, h):
        return [v + h*d for v, d in zip(y, dy)]

    dt = 1/steps
    for start, count, forced in [(S, steps//2, True), (H, steps*coast, False)]:
        for i in range(count):
            t = start + i*dt
            k1 = rhs(t, state, forced)
            k2 = rhs(t+dt/2, shift(state, k1, dt/2), forced)
            k3 = rhs(t+dt/2, shift(state, k2, dt/2), forced)
            k4 = rhs(t+dt, shift(state, k3, dt), forced)
            state = [v + dt*(a+2*b+2*c+d)/6
                     for v, a, b, c, d in zip(state, k1, k2, k3, k4)]
        if forced:
            test = -(state[m-1].imag + state[m+1].imag)/2
            direct, total = state[-3:-1]
            gamma = abs(eps)*(H-S)
            error = total * gamma/(1-gamma)
            assert abs(test-direct) <= error < direct
            assert state[-1] == 0.
    parallel = exp(-(eps * exp(S-H))**2 / 2)
    transverse = exp(-state[-1])
    assert 0 < transverse < parallel
    return test, direct-error, transverse, parallel


def main():
    print("Illustrative values. The two G columns start at switch-off.")
    print("profile        kick   test/kick    R - error    transverse G      parallel G")
    for profile, size in [(pulse, 1/8), (loop, 1/32), (balanced, 1/128)]:
        for eps in (size, -size):
            coarse = solve(profile, eps, 4, 256, 12)
            fine = solve(profile, eps, 8, 512, 16)
            assert max(abs(x-y) for x, y in zip(coarse, fine)) < 2e-10
            test, lower, x, y = fine
            print(f"{profile.__name__:<9} {eps:+.7f} {test:11.5g}  {lower:11.5g}"
                  f"  {x:14.11f}  {y:14.11f}")


if __name__ == "__main__":
    main()
