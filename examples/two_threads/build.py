# /// script
# requires-python = ">=3.11,<3.15"
# dependencies = ["numpy==2.3.5", "scipy==1.16.3"]
# ///
"""Reproduce A pulso's Two threads figure, starting in the repository root.

    uv run --script examples/two_threads/build.py          # verify
    uv run --script examples/two_threads/build.py --write  # regenerate

Or run python3 examples/two_threads/build.py with NumPy 2.3.5 and SciPy
1.16.3 installed. All calculations use model time. The checks below test
the numerical illustration against a finer calculation on the same labels.
They do not certify the exact solution.
"""

import argparse
from math import cos, exp, pi, sin
from pathlib import Path

import numpy as np
from scipy.integrate import cumulative_simpson, solve_ivp
from scipy.interpolate import BPoly, CubicHermiteSpline


ASSET = Path(__file__).resolve().parents[2] / "site/data/blue.f32"
A, S, H, END = 8/5, 1/2, 1, 5
LABELS = np.arange(-240, 721) * (pi/480)
RATE = 600
# More knots during the drive. Both pieces share the same value and slope at H.
KNOTS = np.r_[0:300:10, 300:2701:30]  # 60 per unit to H, then 20 per unit


def a(t):
    """Vertical background speed amplitude P'(t) after the edit."""
    return -4*A*pi*sin(pi*t)**3*cos(pi*t) if S < t < H else 0.0


def heights(cutoff, rate):
    """Return blue minus gold height and vertical speed on the whole lifted period."""
    m = np.arange(-cutoff, cutoff+1)
    source = 2*(abs(m) == 1)
    decay = 1 + m**2

    def rhs(t, g):
        # w(x,y,t) = Im(exp(ix) Σ_m g_m(t) exp(imy)). Zero exterior modes.
        p = exp(S-t)
        neighbors = np.convolve(g, [1, 0, 1], mode="same")
        return -decay*g - 2j*p*neighbors + p*a(t)*source

    # Split the solve exactly when the driving force stops.
    t = S + np.arange(round((END-S)*rate)+1)/rate
    h = round((H-S)*rate)
    g = np.zeros((len(t), len(m)), dtype=complex)
    for start, stop in ((0, h), (h, len(t)-1)):
        result = solve_ivp(rhs, (t[start], t[stop]), g[start],
                           t_eval=t[start:stop+1], method="DOP853",
                           rtol=2e-13, atol=2e-15, max_step=1/200)
        if not result.success:
            raise RuntimeError(result.message)
        g[start:stop+1] = result.y.T

    # Evaluate the vertical velocity at the moving x, y=r. Subtract the
    # known gold velocity before quadrature. Process labels in small batches.
    speed = np.array([a(u) for u in t])[:, None]
    drift = -4*np.expm1(S-t[:, None])
    z = np.empty((len(t), len(LABELS)))
    speeds = np.empty_like(z)
    for start in range(0, len(LABELS), 64):
        block = slice(start, start+64)
        r = LABELS[block]
        x = r + drift*np.cos(r)
        w = np.imag(np.exp(1j*x) * (g @ np.exp(1j*m[:, None]*r)))
        velocity = w + speed*(np.cos(x)-np.cos(r))
        speeds[:, block] = velocity
        z[:, block] = cumulative_simpson(velocity, dx=1/rate, axis=0, initial=0)
    return z, speeds


def encode(z, velocity):
    """Interleave height and speed rows in little-endian binary32.

    At each knot store the first 481 labels. Reflection sends r to π−r,
    so entries at i>480 equal minus entry 960−i. The two fixed labels
    have zero excess. See the Hermite interpolation in site/threads.js.
    """
    for values in (z, velocity):
        np.testing.assert_allclose(values, -values[:, ::-1], rtol=0, atol=1e-12)
    samples = np.stack((z[KNOTS, :481], velocity[KNOTS, :481]), axis=1)
    samples[:, :, [0, 480]] = 0
    return samples.astype("<f4")


def drawing_error(samples, z, velocity):
    """Check positions and derivatives against the full calculation."""
    time = np.arange(len(z))/RATE
    spline = CubicHermiteSpline(time[KNOTS], samples[:, 0], samples[:, 1])
    # At the push the two vertical velocities vanish. Their material
    # derivatives agree there as well. Use that third datum on the first span.
    first = BPoly.from_derivatives(time[KNOTS[:2]], [
        [*samples[0], np.zeros_like(samples[0, 0])], samples[1]
    ])
    assert not samples[0].any()

    def error(reference, values):
        return max(np.max(abs(values-reference[:, :481])),
                   np.max(abs(values+reference[:, :479:-1])))

    positions, speeds = spline(time), spline(time, nu=1)
    start = slice(None, KNOTS[1])
    positions[start] = first(time[start])
    speeds[start] = first(time[start], nu=1)
    return error(z, positions), error(velocity, speeds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="replace site/data/blue.f32 after checking the calculation")
    args = parser.parse_args()
    z, velocity = heights(16, RATE)
    fine, fine_velocity = heights(24, 2*RATE)
    refinement = np.max(abs(z-fine[::2]))
    print(f"Height change at 961 labels and 2701 times after refinement: {refinement:.4g}")
    if not refinement < 2e-9:
        raise ValueError("Check Fourier modes and time steps")
    print(f"Speed change after refinement: {np.max(abs(velocity-fine_velocity[::2])):.4g}")
    np.testing.assert_allclose(velocity, fine_velocity[::2], atol=1e-10, rtol=0)
    h = round((H-S)*RATE)
    if not (velocity[h, 240] > 1 and velocity[h, 720] < -1):
        raise ValueError("Check the signs and speeds of the two marked particles")
    for i, label in [(240, "0"), (720, "π")]:
        print(f"At H, r={label}: height {z[h, i]:+.9f}, vertical speed {velocity[h, i]:+.9f}")
    samples = encode(z, velocity)
    if args.write:
        data = samples
    else:
        data = np.fromfile(ASSET, dtype="<f4").reshape(samples.shape)
        np.testing.assert_allclose(data, samples, atol=1e-7, rtol=1e-7)
    position, speed = drawing_error(data, z, velocity)
    print(f"Max playback error at shared samples: height {position:.4g}, speed {speed:.4g}")
    if not (position < 1e-6 and speed < 2e-4):
        raise ValueError("Check playback samples")
    if args.write:
        ASSET.parent.mkdir(parents=True, exist_ok=True)
        data.tofile(ASSET)
    print(f"{'Wrote' if args.write else 'Verified'} {ASSET.name} ({data.nbytes} bytes)")


if __name__ == "__main__":
    main()
