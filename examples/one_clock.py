"""Hide an initial segment of the transfer orders, with exact cancellation.

Time x runs backwards from H. An exponential polynomial is a dictionary
(rate, degree) -> rational coefficient of exp(rate*x) * x**degree.
Only the displayed numerical sizes use decimal approximations.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import comb

L = Q(1, 2)


def add(*terms):
    out = {}
    for term in terms:
        for key, c in term.items():
            out[key] = out.get(key, 0) + c
    return {k: c for k, c in out.items() if c}


def scale(f, c):
    return {k: c*v for k, v in f.items() if c*v}


def multiply(f, g):
    terms = []
    for (r, j), a in f.items():
        terms.append({(r+s, j+k): a*b for (s, k), b in g.items()})
    return add(*terms)


def derivative(f):
    return add({(r, j): r*c for (r, j), c in f.items()},
               {(r, j-1): j*c for (r, j), c in f.items() if j})


def at(f, x):
    # Retain a formal symbol exp(x) until all rational cancellations.
    return add(*({r if x else 0: c*x**j} for (r, j), c in f.items()))


def integral(f):
    """Exact integral from 0 to the argument, by parts on monomials."""
    terms = []
    for (r, j), c in f.items():
        if not r:
            terms.append({(0, j+1): c/(j+1)})
            continue
        v = c/r
        for i in range(j, -1, -1):
            terms.append({(r, i): v})
            if not i:
                terms.append({(0, 0): -v})
            v = -i*v/r
    result = add(*terms)
    assert derivative(result) == f and not at(result, 0)
    return result


def kernels(count):
    # Start at the measured row. Each backward step adds one earlier
    # transfer. Keep every reachable row, including both source signs.
    layer = {1: {(-1, 0): Q(1)}}
    for k in range(2*count-1):
        if k % 2 == 0:
            f = add(layer.get(1, {}), layer.get(-1, {}))
            # At zero lag only shortest paths contribute to derivative k.
            diff = f
            for _ in range(k):
                assert not at(diff, 0)
                diff = derivative(diff)
            assert at(diff, 0) == {0: Q(comb(k+1, k//2), 2**k)}
            yield f
            if k == 2*count-2:
                return
        new = {}
        for m in {i+h for i in layer for h in (-1, 1)}:
            near = add(layer.get(m-1, {}), layer.get(m+1, {}))
            source = multiply({(1+m*m, 0): Q(1, 2)}, near)
            new[m] = multiply({(-m*m, 0): Q(1)}, integral(source))
        layer = new


def operator(f, roots, adjoint=False):
    for r in roots:
        f = add(scale(derivative(f), -1 if adjoint else 1), scale(f, -r))
    return f


def decimal(symbols):
    def dec(q):
        return Decimal(q.numerator) / Decimal(q.denominator)

    return sum(dec(c)*(r*dec(L)).exp() for r, c in symbols.items()) or Decimal(0)


def hide(count):
    *early, last = kernels(count+1)
    # P(D) kills all the early kernels. Use the formal adjoint to
    # move P onto a smooth function vanishing to high order at both ends.
    multiplicity = {}
    for f in early:
        for r, j in f:
            multiplicity[r] = max(multiplicity.get(r, 0), j+1)
    roots = [r for r, n in sorted(multiplicity.items()) for _ in range(n)]
    assert all(not operator(f, roots) for f in early)
    g = operator(last, roots)
    assert g  # Distinct exponential monomials are linearly independent.
    d = len(roots)+2
    weight = {(0, d+j): comb(d, j)*(-1)**j*L**(d-j) for j in range(d+1)}
    profile = operator(multiply(weight, g), roots, adjoint=True)
    for f in (profile, derivative(profile)):
        assert not at(f, 0) and not at(f, L)
    for kernel in early:
        assert not at(integral(multiply(kernel, profile)), L)
    value = at(integral(multiply(last, profile)), L)
    assert value == at(integral(multiply(weight, multiply(g, g))), L)
    # By construction this last integral is strictly positive.
    with localcontext() as ctx:
        ctx.prec = 100
        coeff = decimal(value)*decimal({-(2*count+1): Q(1, 4)})
        assert coeff > 0
        print("zero kick powers", list(range(1, 2*count, 2)),
              "   first nonzero", 2*count+1, "   coefficient",
              f"{(-1)**count * coeff:+.7E}")


if __name__ == "__main__":
    for count in (1, 2, 3):
        hide(count)
