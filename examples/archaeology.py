"""Two late questions about signed shear histories, using exact arithmetic.

The public rows fix the price too. A charge is 3 exp(-A) times the kick
magnitude, so two identical sequences of rows have identical charges.
"""

from fractions import Fraction as F
from itertools import product


def play(kicks):
    """Start at rest. Each gap between consecutive kicks halves amplitude."""
    x = action = F(0)
    rows = []
    for d in kicks:
        action += 3 * x**2 / 8
        x = x / 2 + d
        rows.append((abs(d), abs(x), action))
    return rows, x, action + x**2 / 2


def omission():
    print("Omit kick two. Changes in L = -log Q are edited minus original.")
    print("second loop   at kick 2   after loop 1   after loop 2")
    records = []
    for sign in (1, -1):
        kicks = [F(a, 48) for a in (2, -3, 1, 2*sign, -3*sign, sign)]
        omitted = kicks.copy()
        omitted[1] = F(0)
        records.append(play(kicks))
        changes = [play(omitted[:k])[2] - play(kicks[:k])[2] for k in (2, 3, 6)]
        if changes != [-F(1, 1536), 0, F(sign, 4096)] or play(omitted)[1] != F(1, 256):
            raise ArithmeticError("Unexpected omission effect")
        print(f"{sign:+11}   {str(changes[0]):>9}   {str(changes[1]):>12}   {str(changes[2]):>12}")
    if records[0] != records[1] or records[0][1:] != (0, F(1, 384)):
        raise ArithmeticError("The original runs must give identical records")


def menu(n):
    r = F(1, 12*n)
    records, answers = set(), set()
    print(f"\n{n} loops. Would adding {r/2} just after the chosen loop's first kick improve Q?")
    print("hidden signs   answers in loop order")
    for signs in product((1, -1), repeat=n):
        kicks = [d for s in signs for d in (s*r, -3*s*r/2, s*r/2)]
        rows, x, loss = play(kicks)
        records.add((tuple(rows), sum(kicks), x, loss))
        raw = 3 * sum(map(abs, kicks))
        if raw != F(3, 4) or x or sum(kicks) or loss != F(1, 192*n):
            raise ArithmeticError("Loop failed to close at the predicted price and loss")
        reply = []
        for j in range(n):
            edited = kicks.copy()
            # Adjacent kicks combine for the velocity and loss. Price them separately.
            edited[3*j] += r/2
            change = play(edited)[2] - loss
            if raw + 3*r/2 > F(7, 8) or not r**2/28 <= signs[j] * change <= 19*r**2/56:
                raise ArithmeticError("Loss change outside the comparison bounds")
            reply.append(change < 0)
        answers.add(tuple(reply))
        print("".join("+" if s > 0 else "-" for s in signs).ljust(15),
              " ".join("yes" if b else "no " for b in reply))
    if len(records) != 1 or len(answers) != 2**n:
        raise ArithmeticError("Unexpected number of records or answers")
    print(f"{len(records)} public record, {len(answers)} answer patterns")


if __name__ == "__main__":
    omission()
    menu(3)
