"""Choose the extra kick's direction after erasing the original schedule.

Each coast lasts log(2)/N². On this shell W₀/N is the sum of the absolute
amplitudes after combining all kicks in each direction. Run with Python 3.
"""
from fractions import Fraction as F

TOL = F(1, 2304)


def directions(n):
    """Clear the denominators as in APulso.Modes.exists_directions."""
    radius = 1
    for t in range(1, n + 1):
        radius *= 1 + t*t
    modes = []
    for t in range(1, n + 1):
        a = radius // (1 + t*t)
        modes.append((2*t*a, 0, (t*t - 1)*a))
    if len(set(modes)) != n or any(x <= 0 or x*x + z*z != radius**2
                                   for x, _, z in modes):
        raise ArithmeticError("Expected distinct cosine pairs on one shell")
    return radius, modes


def size(field):
    return sum(map(abs, field.values()), F(0))


def replay(hidden, probe=None):
    """From rest, add the optional probe immediately after the first kick."""
    half = F(1, 2)
    moves = [(1, hidden, F(1, 12)), (half, hidden, -F(1, 8)),
             (half, hidden, F(1, 24))]
    if probe is not None:
        moves.insert(1, (1, probe, -F(1, 24)))
    field, impulse, trace = {}, {}, []
    action = raw = F(0)
    clock = 0  # measured in half-lives
    for q, mode, d in moves:
        if q == half:
            action += 3 * size(field)**2 / 8
            field = {k: x/2 for k, x in field.items()}
            clock += 1
            trace.append((clock, None, size(field), action))
        for table in (field, impulse):
            table[mode] = table.get(mode, 0) + d
            if not table[mode]:
                del table[mode]
        raw += 3 * abs(d)
        # These rows also determine each discounted charge 3 |d| exp(-action).
        trace.append((clock, abs(d), size(field), action))
    # The terminal field and action determine all future answers.
    return (trace, impulse, field), raw, action + size(field)**2 / 2


def check(n):
    if n < 2:
        raise ValueError("The separation test needs at least two histories")
    radius, modes = directions(n)
    common, charge, base = replay(modes[0])
    if common[1:] != ({}, {}) or charge != F(3, 4) or base != F(1, 192):
        raise ArithmeticError("Original loop failed to close at the expected loss")
    matrix = []
    for hidden in modes:
        if replay(hidden) != (common, charge, base):
            raise ArithmeticError("Original public records differ")
        row = []
        for probe in modes:
            (_, _, terminal), raw, loss = replay(hidden, probe)
            if terminal != {probe: -F(1, 96)}:
                raise ArithmeticError("The edited endpoint must depend only on the probe")
            change = loss - base
            if raw != F(7, 8) or change != (-1 if probe == hidden else 11) * TOL:
                raise ArithmeticError("Unexpected edited charge or loss change")
            row.append(change)
        matrix.append(row)

    # Column i distinguishes history i from every other history. Naming i suffices.
    gap = min(abs(matrix[i][i] - matrix[k][i])
              for i in range(n) for k in range(n) if i != k)
    if gap <= 2 * TOL:
        raise ArithmeticError("A pair may share a message at this tolerance")
    print(f"N = {radius}. One original record, zero impulse, final rest.")
    print(f"Original loss {base}, edited raw charge {raw}.")
    print("Each edited column ends at amplitude -1/96 in the chosen direction.")
    print(f"Change in -log Q in units of {TOL}. Columns choose the extra kick.")
    print("hidden   " + "".join(f"{j:5}" for j in range(1, n+1)))
    for i, row in enumerate(matrix, 1):
        print(f"{i:6}   " + "".join(f"{str(x/TOL):>5}" for x in row))
    print(f"Gap {gap}, tolerance {TOL}. Minimum width for these {n} histories"
          f" = {(n-1).bit_length()} bits.")


if __name__ == "__main__":
    check(5)
