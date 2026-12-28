"""Compare a wave, the transport it supplies and a directional reading.

Run python3 -B examples/relay_turn.py with NumPy. See relay.md for the
launch, the exact phase law and the limits of a finite calculation.
"""

from typing import NamedTuple

import numpy as np

BRACKETS = (0.074, 0.076, 0.150, 0.160)
DATES = (0.075, 0.154, 0.180, 0.200, 0.240)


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
    for step in range(round(DATES[-1] * steps_per_unit) + 1):
        k1 = rate(state)
        time = step / steps_per_unit
        if time >= BRACKETS[0]:
            yield time, observe(state, k1)
        if time >= DATES[-1]:
            break
        k2 = rate(state + dt/2 * k1)
        k3 = rate(state + dt/2 * k2)
        k4 = rate(state + dt * k3)
        state += dt/6 * (k1 + 2*k2 + 2*k3 + k4)


class Reading(NamedTuple):
    wave: complex
    wave_rate: complex
    transfer: np.ndarray
    transfer_rate: np.ndarray
    through_p: np.ndarray


def observe(state, rate):
    # Use the right-hand side of the equations at this step.
    omega, vertical = state[0], state[1:]
    h, dh = 1j * omega[0, 1], 1j * rate[0, 0, 1]
    a, da = -0.5j * omega[2, 0], -0.5j * rate[0, 2, 0]
    q, p = vertical[:, 1, 0], vertical[:, 1, -1]
    dq, dp = rate[1:, 1, 0], rate[1:, 1, -1]
    # Only the two terms of dp carried by ±(2,0). Keep dh and dq separate.
    carried = 1j * (a * vertical[:, -1, -1] + a.conjugate() * vertical[:, 3, -1])
    return Reading(a, da, (q.conj() * h * p).imag,
                   (dq.conj()*h*p + q.conj()*dh*p + q.conj()*h*dp).imag,
                   (q.conj() * h * carried).imag)


def contrast(values):
    return (values[0] - values[2]) - (values[1] - values[3])


def compare(cutoff, steps_per_unit):
    direct = coast(cutoff, steps_per_unit, 15j, (1+1j, 1, 1j, 0))
    axes = coast(cutoff, steps_per_unit, 15, (1, 1j))
    samples = {}
    last_signal = 0
    for (time, live), (_, control) in zip(direct, axes, strict=True):
        # At phase pi/2 the two unit labels have the same reading.
        d, f = live.transfer, control.transfer
        mean = (f[0] + f[1]) / 2
        np.testing.assert_allclose(d, [2*f[0], mean, mean, 0], rtol=0, atol=1e-10)
        np.testing.assert_allclose([live.wave, live.wave_rate],
                                   [1j * control.wave, 1j * control.wave_rate],
                                   rtol=0, atol=1e-10)
        for values, pair in [(live.transfer_rate, control.transfer_rate),
                             (live.through_p, control.through_p)]:
            np.testing.assert_allclose(contrast(values), pair[0]-pair[1], rtol=0, atol=1e-10)

        change_i, change_0 = d[0] - d[2], d[1] - d[3]
        signal = live.wave.real
        if time <= BRACKETS[-1]:
            assert signal > last_signal
        last_signal = signal
        if time <= BRACKETS[1]:
            assert max(change_i, change_0, *f) < 0
        if BRACKETS[2] <= time <= BRACKETS[3]:
            assert min(change_i, change_0, *f) > 0
        samples[time] = live

    for time, sign in zip(BRACKETS, (-1, 1, 1, -1)):
        assert sign * contrast(samples[time].transfer) > 0
    after = {t: sample for t, sample in samples.items() if t >= BRACKETS[-1]}
    assert all(contrast(sample.transfer) < 0 for sample in after.values())
    turns = (
        next(t for t, sample in after.items() if sample.wave_rate.real < 0),
        next(t for t, sample in after.items() if contrast(sample.through_p) < 0),
        next(t for t, sample in after.items() if contrast(sample.transfer_rate) > 0),
    )
    assert turns[0] < turns[1] < turns[2]
    print(f'{cutoff:3} {steps_per_unit:6}',
          *(f'{contrast(samples[t].transfer):12.8f}' for t in BRACKETS),
          *(f'{t:8.5f}' for t in turns))
    return samples


if __name__ == '__main__':
    print('First samples from t = 0.16 satisfying each of the last three tests')
    print("  m   1/dt     Δ(.074)      Δ(.076)      Δ(.150)      Δ(.160)    S'<0    via p<0   Δ'>0")
    for resolution in [(7, 1000), (11, 2000), (15, 2000), (15, 4000), (19, 4000)]:
        table = compare(*resolution)

    print('\n    t            Δ            S     change at i   change at 0')
    for t in BRACKETS:
        d = table[t].transfer
        values = contrast(d), table[t].wave.real, d[0]-d[2], d[1]-d[3]
        print(f'{t:.3f}', *(f'{value:13.9f}' for value in values))

    print("\n    t         S        S'      Δ         Δ'       via ±A at p     rest")
    for t in DATES:
        reading = table[t]
        slope = contrast(reading.transfer_rate)
        direct = contrast(reading.through_p)
        values = (reading.wave.real, reading.wave_rate.real, contrast(reading.transfer),
                  slope, direct, slope - direct)
        print(f'{t:.3f}', *(f'{value:10.6f}' for value in values))
