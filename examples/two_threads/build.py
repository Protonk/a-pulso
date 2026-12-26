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


ASSET = Path(__file__).resolve().parents[2] / "site/data/blue.f32"
A, S, H, END = 8/5, 1/2, 1, 5
LABELS = np.arange(-240, 721) * (pi/480)
RATE = 60


def a(t):
    """Vertical background speed amplitude P'(t) after the edit."""
    return -4*A*pi*sin(pi*t)**3*cos(pi*t) if S < t < H else 0.0


def heights(cutoff, rate):
    """Return z_blue − z_gold on the whole lifted period and speeds at H."""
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
                           rtol=2e-13, atol=2e-15)
        if not result.success:
            raise RuntimeError(result.message)
        g[start:stop+1] = result.y.T

    # Evaluate the vertical velocity at the moving x, y=r. Subtract the
    # known gold velocity before quadrature. Process labels in small batches.
    speed = np.array([a(u) for u in t])[:, None]
    drift = -4*np.expm1(S-t[:, None])
    z = np.empty((len(t), len(LABELS)))
    terminal = np.empty_like(LABELS)
    for start in range(0, len(LABELS), 64):
        block = slice(start, start+64)
        r = LABELS[block]
        x = r + drift*np.cos(r)
        w = np.imag(np.exp(1j*x) * (g @ np.exp(1j*m[:, None]*r)))
        velocity = w + speed*(np.cos(x)-np.cos(r))
        terminal[block] = velocity[h]
        z[:, block] = cumulative_simpson(velocity, dx=1/rate, axis=0, initial=0)
    return z, terminal


def encode(z):
    """Little-endian binary32, 273 time rows × 481 labels, no header.

    Rows 1 to 271 are samples at t = 1/2 + (row−1)/60. Two cubic guard
    rows support a four-point interpolation all the way to both endpoints.
    Reflection sends r to π−r, so entries at i>480 equal minus entry 960−i.
    """
    np.testing.assert_allclose(z, -z[:, ::-1], rtol=0, atol=1e-12)
    samples = np.empty((273, 481))
    samples[1:-1] = z[::600//RATE, :481]
    # The edit changes horizontal speed only. Choose the first guard
    # to make the cubic's derivative vanish at S, where row 1 is zero.
    samples[0] = 3*samples[2] - samples[3]/2
    samples[-1] = [4, -6, 4, -1] @ samples[-2:-6:-1]
    samples[:, [0, 480]] = 0
    return samples.astype("<f4")


def drawing_error(samples, z):
    """Compare cubic playback to every uncompressed sample in the movie."""
    table = samples.astype(float)
    x = np.arange(len(z))*RATE/600
    k = np.minimum(x.astype(int), len(table)-4)
    u = (x-k)[:, None]
    reconstructed = (
        -table[k]*u*(u-1)*(u-2)/6
        + table[k+1]*(u+1)*(u-1)*(u-2)/2
        - table[k+2]*(u+1)*u*(u-2)/2
        + table[k+3]*(u+1)*u*(u-1)/6
    )
    return max(np.max(abs(reconstructed-z[:, :481])),
               np.max(abs(reconstructed+z[:, :479:-1])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="replace site/data/blue.f32 after checking the calculation")
    args = parser.parse_args()
    z, velocity = heights(16, 600)
    fine, fine_velocity = heights(24, 1200)
    refinement = np.max(abs(z-fine[::2]))
    print(f"Height change at 961 labels and 2701 times after refinement: {refinement:.4g}")
    if not refinement < 2e-9:
        raise ValueError("Check Fourier modes and time steps")
    np.testing.assert_allclose(velocity, fine_velocity, atol=1e-10, rtol=0)
    np.testing.assert_allclose(velocity, -velocity[::-1], atol=1e-12, rtol=0)
    if not (velocity[240] > 1 and velocity[720] < -1):
        raise ValueError("Check the signs and speeds of the two marked particles")
    for i, label in [(240, "0"), (720, "π")]:
        print(f"At H, r={label}: height {z[300, i]:+.9f}, vertical speed {velocity[i]:+.9f}")
    samples = encode(z)
    if args.write:
        data = samples
    else:
        data = np.fromfile(ASSET, dtype="<f4").reshape(samples.shape)
        np.testing.assert_allclose(data, samples, atol=1e-7, rtol=1e-7)
    error = drawing_error(data, z)
    print(f"Max height change from binary32 and cubic interpolation: {error:.4g}")
    if not error < 1e-5:
        raise ValueError("Check playback samples")
    if args.write:
        ASSET.parent.mkdir(parents=True, exist_ok=True)
        data.tofile(ASSET)
    print(f"{'Wrote' if args.write else 'Verified'} {ASSET.name} ({data.nbytes} bytes)")


if __name__ == "__main__":
    main()
