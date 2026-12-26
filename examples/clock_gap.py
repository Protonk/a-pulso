"""What does rounding an insertion time cost on a motionless original run?

Run python3 -B examples/clock_gap.py. The exact formulas are proved in
APulso/ClockGap.lean. The two columns use the same time error in each row.
"""

from math import exp, expm1, isclose, log


R = 1 / 8
T = 1


def gap(frequency, lag):
    """Fresh G at lag minus fresh G at lag zero, evaluated near zero."""
    x = R**2 / 2
    return exp(-x) * expm1(-x * expm1(-2 * frequency**2 * lag))


def main():
    exact = exp(-R**2 / 8) - exp(-R**2 / 2)
    # Rest has zero action and G = 1. Even a margin of 1/2 is available.
    if 3 * R + 1 / 2 > 1:
        raise ArithmeticError("Insufficient room for the test kick")
    print("Original run at rest. Round T-h to T. Both kicks have W_-1 = 1/8.")
    print("     N       time error h     G error at k=1     G error at k=N")
    previous = 1
    for n in (1, 2, 4, 16, 64, 256, 1024, 4096):
        h = log(2) / n**2
        fixed, matched = gap(1, h), gap(n, h)
        if not (0 < h < T and 0 < fixed < previous):
            raise ArithmeticError("The fixed shear error should decrease")
        if not isclose(matched, exact, rel_tol=1e-13):
            raise ArithmeticError("The matched shear should lose half its amplitude")
        print(f"{n:6}   {h:16.8e}   {fixed:16.8e}   {matched:16.8e}")
        previous = fixed


if __name__ == "__main__":
    main()
