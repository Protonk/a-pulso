"""Send one fixed-width shear table before learning the marked kick.

All arithmetic through the final comparison is rational. Run with Python 3.
"""
from fractions import Fraction as F

MASS, EXTRA, TOL = F(1, 4), F(1, 24), F(1, 384)
BOUND = abs(EXTRA) * MASS
BINS = 1 + (2 * BOUND) // TOL
WIDTH = (BINS - 1).bit_length()


def forward_and_backward(q, kicks):
    """Post-kick amplitude and influence of the remaining kicks."""
    x, forward = F(0), []
    for d in kicks:
        x = q*x + d
        forward.append(x)
    g, backward = F(0), []
    for d in reversed(kicks):
        backward.append(g)
        g = q*(d + g)
    return zip(forward, reversed(backward))


def public_bins(q, sizes):
    """The reader sees the gaps and magnitudes, with no signs."""
    prefix = F(0)
    for d, (p, g) in zip(sizes, forward_and_backward(q, sizes)):
        prefix += d
        coordinate = 2*prefix - p + g
        yield (abs(EXTRA) * coordinate) // TOL


def write(q, kicks):
    bins = [[] for _ in range(BINS)]
    for j, (x, g) in zip(public_bins(q, list(map(abs, kicks))),
                         forward_and_backward(q, kicks)):
        bins[j].append(EXTRA * (x + g))
    words = []
    for group in bins:
        middle = (min(group) + max(group)) / 2 if group else F(0)
        digit = (middle + BOUND) // TOL
        words.append(format(digit, '0{}b'.format(WIDTH)))
    return ''.join(words)


def read(message, key):
    digit = int(message[WIDTH*key:WIDTH*(key+1)], 2)
    return (digit + F(1, 2))*TOL - BOUND + EXTRA**2 / 2


def loss(q, kicks, mark=None):
    """Independent replay using the signed jump in loss at each kick."""
    x = result = F(0)
    for i, d in enumerate(kicks):
        x *= q
        result += x*d + d*d/2
        x += d
        if i == mark:
            result += x*EXTRA + EXTRA**2/2
            x += EXTRA
    return result


def check(n):
    q = F(n, n + 4)
    kicks = [MASS/n if 2*i < n else -MASS/n for i in range(n)]
    sizes = list(map(abs, kicks))
    if 3 * (sum(sizes) + abs(EXTRA)) != F(7, 8):
        raise ArithmeticError("Unexpected intervention cost")
    message = write(q, kicks)
    if len(message) != WIDTH * BINS:
        raise ArithmeticError("Wrong number of bits")
    # The verifier retains the schedule. The reader receives only a bin
    # computed from public data and the message written above.
    base = loss(q, kicks)
    keys = list(public_bins(q, sizes))
    errors = [abs(read(message, key) - (loss(q, kicks, i) - base))
              for i, key in enumerate(keys)]
    if max(errors) > TOL:
        raise ArithmeticError("Accuracy target missed")
    print(f"{n:5}    {len(message):4}    {len(set(keys)):4}     {float(max(errors)/TOL):.4f}")


if __name__ == "__main__":
    print(f"Extra kick {EXTRA}, tolerance {TOL}, {BINS} slots of {WIDTH} bits")
    print("marks    bits    used     max error / tolerance")
    for count in (8, 32, 128, 256):
        check(count)
