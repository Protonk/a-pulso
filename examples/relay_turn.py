"""Does the comparison turn while the generated wave is still present?

Run python3 -B examples/relay_turn.py with NumPy. See relay.md for the
launch, the exact phase law and the limits of a finite calculation.
"""

import numpy as np

DATES = (0.074, 0.076, 0.150, 0.160)


def coast(cutoff, steps_per_unit, b, labels):
    # Each product has support out to twice the cutoff. With n > 3*cutoff
    # its periodic copies miss every retained frequency.
    n = 8 * (3 * cutoff // 8 + 1)
    k = np.fft.fftfreq(n, d=1/n).round()
    x, y = k[:, None], k[None, :]
    square = x*x + y*y
    keep = (abs(x) <= cutoff) & (abs(y) <= cutoff) & (square > 0)
    inverse = 1 / np.maximum(1, square)

    # One planar vorticity and a vertical velocity for each launch.
    state = np.zeros((1 + len(labels), n, n), dtype=complex)
    state[0, 0, 1] = -1j
    state[0, 2, 1] = 5j*b
    state[1:, 1, 0] = labels
    state[1:, 1, 1] = 1j * np.asarray(labels)
    for i, j in [(0, 1), (2, 1), (1, 0), (1, 1)]:
        state[:, -i, -j] = state[:, i, j].conj()

    def rate(fields):
        stream = 1j * inverse * fields[0]
        velocity = np.stack((y * stream, -x * stream))
        physical = np.fft.ifft2(np.concatenate((velocity, fields)), norm='forward').real
        flux = np.fft.fft2(physical[:2, None] * physical[None, 2:], norm='forward')
        return -square * fields - 1j * keep * (x * flux[0] + y * flux[1])

    dt = 1 / steps_per_unit
    for step in range(1, round(DATES[-1] * steps_per_unit) + 1):
        k1 = rate(state)
        k2 = rate(state + dt/2 * k1)
        k3 = rate(state + dt/2 * k2)
        k4 = rate(state + dt * k3)
        state += dt/6 * (k1 + 2*k2 + 2*k3 + k4)

        time = step / steps_per_unit
        if time >= DATES[0]:
            omega, vertical = state[0], state[1:]
            h = 1j * omega[0, 1]
            wave = -0.5j * omega[2, 0]
            readings = (vertical[:, 1, 0].conj() * (-1j*h) * vertical[:, 1, -1]).real
            yield time, readings, wave


def compare(cutoff, steps_per_unit):
    direct = coast(cutoff, steps_per_unit, 15j, (1+1j, 1, 1j, 0))
    axes = coast(cutoff, steps_per_unit, 15, (1, 1j))
    samples = {}
    last_signal = 0
    for (time, d, wave), (_, f, axis_wave) in zip(direct, axes, strict=True):
        # At phase pi/2 the two unit labels have the same reading.
        mean = (f[0] + f[1]) / 2
        np.testing.assert_allclose(d, [2*f[0], mean, mean, 0], rtol=0, atol=1e-10)
        np.testing.assert_allclose(wave, 1j * axis_wave, rtol=0, atol=1e-10)

        change_i, change_0 = d[0] - d[2], d[1] - d[3]
        delta = change_i - change_0
        signal = wave.real
        assert signal > last_signal
        last_signal = signal
        if time <= DATES[1]:
            assert max(change_i, change_0, *f) < 0
        if time >= DATES[2]:
            assert min(change_i, change_0, *f) > 0
        if time in DATES:
            samples[time] = (delta, signal, change_i, change_0)

    for time, sign in zip(DATES, (-1, 1, 1, -1)):
        assert sign * samples[time][0] > 0
    print(f'{cutoff:3} {steps_per_unit:6}', *(f'{samples[t][0]:12.8f}' for t in DATES))
    return samples


if __name__ == '__main__':
    print('  m   1/dt     Δ(.074)      Δ(.076)      Δ(.150)      Δ(.160)')
    for resolution in [(7, 1000), (11, 2000), (15, 2000), (15, 4000), (19, 4000)]:
        table = compare(*resolution)

    print('\n    t            Δ            S     change at i   change at 0')
    for t, values in table.items():
        print(f'{t:.3f}', *(f'{value:13.9f}' for value in values))
