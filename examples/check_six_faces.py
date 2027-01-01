"""Compare direct velocity differences with the two waves in docs/six-faces.md.

Turn the cube about the vertical. Sample all six faces by midpoints.
The field is independent of height, so one layer of centres suffices.
"""

from itertools import product
from math import cos, pi, sin


def velocity(x, y):
    return cos(2 * y), 0, cos(2 * x) + sin(2 * (x + y))


def face_reading(rho, angle, bins):
    # Products of three velocities have coordinate frequencies at most 6.
    points = [2 * pi * i / 8 for i in range(8)]
    centres = [(x, y, *velocity(x, y)) for x, y in product(points, repeat=2)]
    c, s = cos(angle), sin(angle)

    def average(h, k):
        # Rotate the displacement into the field's axes. Its height drops out.
        hx, hy = h * c - k * s, h * s + k * c
        along_x = along_z = 0
        for x, y, u, _, w in centres:
            v, _, r = velocity(x + hx, y + hy)
            dx, dz = v - u, r - w
            square = dx * dx + dz * dz
            along_x += square * dx
            along_z += square * dz
        return along_x / len(centres), along_z / len(centres)

    offsets = [rho * ((2 * i + 1) / bins - 1) for i in range(bins)]
    total = 0
    for a, b in product(offsets, repeat=2):
        for sign in (-1, 1):
            face = sign * rho
            # The three positive normals are (c,s,0), (-s,c,0) and (0,0,1).
            # No velocity has a y component in this example.
            total += sign * c * average(face, a)[0]
            total -= sign * s * average(a, face)[0]
            total += sign * average(a, b)[1]
    return -1.5 * total / (6 * bins**2)


def sinc(x):
    return sin(x) / x if x else 1


def wave_reading(rho, angle):
    x, y = 2 * rho * cos(angle), 2 * rho * sin(angle)
    return rho * (sinc(x) * sinc(y) - sinc(x + y) * sinc(x - y))


if __name__ == "__main__":
    print("Half side    Turn     L from faces    L from waves")
    for rho, degrees in [(2, 0), (2, 45), (2, 15), (1, 0)]:
        angle = degrees * pi / 180
        waves = wave_reading(rho, angle)
        faces = face_reading(rho, angle, 64)
        print(f"{rho:9} {degrees:6}° {faces:16.7f} {waves:15.7f}")
        assert abs(faces - waves) < 0.0001
