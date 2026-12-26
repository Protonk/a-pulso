"""Exact checks for a lift at a prefix and a common hull at the terminal visit."""

from fractions import Fraction
from itertools import product

HALF = Fraction(1, 2)
Q = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 2), (1, 2),
     (1, 3), (2, 3), (2, 2), (3, 2), (3, 1), (4, 1)]


def walk(bits):
    rooms = Q.copy()
    for j, bit in enumerate(bits):
        t = 4 + 2*j
        rooms.extend([(t, 2*bit), (t+1, 2*bit), (t+1, 1), (t+2, 1)])
    X = 7 + 2*len(bits)
    rooms.extend([(X-x, y) for x, y in reversed(Q)][2:])
    return rooms


def corners(rooms, lift=0):
    for i, (x, y) in enumerate(rooms):
        bottom = y-HALF + (lift if i == 0 else 0)
        yield from product((x-HALF, x+HALF), (bottom, y+HALF))


def height(rooms, j, lift):
    # Certify the disk by a diameter and containment. No bit supplied.
    points = set(corners(rooms[:14+4*j], lift))
    h = 5 + 2*j
    for p, q in [((-HALF, -HALF+lift), (h+HALF, 2+HALF)),
                 ((-HALF, 2+HALF), (h+HALF, -HALF))]:
        if p in points and q in points:
            # A right or obtuse angle at each point means containment.
            assert all((x-p[0])*(x-q[0]) + (y-p[1])*(y-q[1]) <= 0
                       for x, y in points)
            return (p[1]+q[1])/2
    raise AssertionError("no diameter")


def hull(points):
    def chain(seq):
        out = []
        for p in seq:
            while len(out) >= 2:
                (x, y), (u, v) = out[-2:]
                if (u-x)*(p[1]-y) > (v-y)*(p[0]-x):
                    break
                out.pop()
            out.append(p)
        return out[:-1]

    pts = sorted(set(points))
    return chain(pts) + chain(reversed(pts))


def check(n):
    count = 0
    # Keep only the 20 fixed end-piece rooms other than the two endpoints.
    core = walk([0]*n)
    core = core[1:12] + core[-10:-1]
    target = hull(corners(core))
    for bits in product((0, 1), repeat=n):
        rooms = walk(bits)
        assert len(rooms) == 4*n + 22
        assert hull(corners(rooms[1:-1])) == target
        for lift in (0, Fraction(1, 7), 1):
            for j, bit in enumerate(bits):
                assert 2*(height(rooms, j, lift)-1) == lift*bit
                count += 1
    return count


if __name__ == "__main__":
    bits = (1, 0, 0, 1, 1)
    print("word", *bits)
    for e in (0, Fraction(1, 7), 1):
        print("lift", e, "   heights", *(height(walk(bits), j, e) for j in range(len(bits))))
    print(sum(check(n) for n in range(1, 6)), "prefix checks, 62 words, one core hull per length")
