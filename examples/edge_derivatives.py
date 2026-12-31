"""Exact derivatives at a silent finite snapshot. Run python3 -B examples/edge_derivatives.py.

Compute every Fourier row of the normal velocity W at each derivative order.
Independently predict its outermost level by the two-variable polynomial
calculation in APulso.EdgeIteration. All keys have zero third component.
"""

from collections import defaultdict
from fractions import Fraction
from math import comb, factorial


def dot(p, q):
    return p[0]*q[0] + p[1]*q[1]


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def product(a, b, transport=False):
    # Ordinary product or -J grad(a) . grad(b), with J(x,y) = (-y,x).
    out = defaultdict(int)
    for p, u in a.items():
        for q, v in b.items():
            out[p[0]+q[0], p[1]+q[1]] += u*v*(det(p, q) if transport else 1)
    return {k: v for k, v in out.items() if v}


def derivatives(psi, polynomial, last):
    """W' = ΔW + exp(-rate*t) M W, starting at F(psi) minus its mean."""
    rate, = {dot(p, p) for p in psi}
    power = {(0, 0): 1}
    initial = defaultdict(int)
    for a in polynomial[1:]:
        power = product(psi, power)
        for k, v in power.items():
            initial[k] += a*v
    initial.pop((0, 0), None)
    rows = [{k: v for k, v in initial.items() if v}]
    transported = []
    for n in range(last):
        next_rows = defaultdict(int, {k: -dot(k, k)*v for k, v in rows[n].items()})
        transported.append(product(psi, rows[n], transport=True))
        for r, terms in enumerate(transported):
            factor = comb(n, r)*(-rate)**(n-r)
            for k, v in terms.items():
                next_rows[k] += factor*v
        rows.append({k: v for k, v in next_rows.items() if v})
    assert not transported[0]
    return rows


def check_edge(rows, psi, polynomial, p, q):
    d = len(polynomial)-1
    m = d-2
    c = det(p, q)
    delta = (p[0]-q[0], p[1]-q[1])
    scale = d*(d-1)*dot(delta, delta)*polynomial[d]
    assert d >= 2 and c and scale
    normal = (p[0]+q[0], p[1]+q[1])
    unit = dot(p, normal)
    assert unit == dot(q, normal) and unit > 0
    assert {k for k in psi if dot(k, normal) >= unit} == {p, q}

    # H starts at PQ. Entry i counts the coefficient of Q^i after setting P = 1.
    h = [0, 1, 0]
    for j in range(1, len(rows)-1):
        level = d+j
        new = [0]*(len(h)+1)
        for i, v in enumerate(h):
            new[i] += c*i*v
            new[i+1] -= c*(j+1-i)*v
        h = new
        lifted = [0]*(level+1)
        for i, v in enumerate(h):
            for k in range(m+1):
                lifted[i+k] += comb(m, k)*v
        # Coefficient of z^m under X = z-1, including the surviving (1+X)^m.
        alternating = sum(comb(i, m)*lifted[i]*(-1)**(i-m) for i in range(m, level+1))
        assert alternating == -c**j*factorial(j+1)
        assert comb(level, m)*sum(map(abs, lifted)) >= abs(alternating)
        assert lifted[1] == c**j

        predicted = {}
        for i, v in enumerate(lifted):
            if v:
                key = tuple((level-i)*a+i*b for a, b in zip(p, q))
                predicted[key] = scale*v*psi[p]**(level-i)*psi[q]**i
        assert all(dot(k, normal) < unit*level for earlier in rows[:j+1] for k in earlier)
        actual = {k: v for k, v in rows[j+1].items() if dot(k, normal) >= unit*level}
        assert predicted == actual, (p, q, d, j, predicted, actual)


def main():
    psi = dict.fromkeys([(1, 0), (-1, 0), (0, 1), (0, -1)], Fraction(1, 2))
    square = [0, 0, 1]
    rows = derivatives(psi, square, 16)
    check_edge(rows, psi, square, (1, 0), (0, 1))
    print("psi = cos x + cos y, F(z) = z^2")
    for order in (2, 3):
        edge = sorted((k, v) for k, v in rows[order].items() if sum(k) == order+1)
        print(f"Order {order}   " + "   ".join(f"{k} = {v}" for k, v in edge))
    for j in range(1, 16):
        total = sum(v*(-1)**k[1] for k, v in rows[j+1].items() if sum(k) == j+2)
        assert total == -Fraction(factorial(j+1), 2**j)
    print("Alternating sums equal -(j+1)! / 2^j for j = 1 through 15.")

    # More than two directions, both signs of c, and all lower powers present.
    pairs = {(5, 0): 1, (4, 3): -2, (3, 4): 2, (0, 5): -3, (-3, 4): 1, (-4, 3): -4}
    shell = {**pairs, **{(-x, -y): v for (x, y), v in pairs.items()}}
    edges = [((3, 4), (0, 5)), ((0, 5), (3, 4)), ((4, 3), (3, 4))]
    for d in range(2, 7):
        polynomial = [(-1)**i*(i+1) for i in range(d+1)]
        rows = derivatives(shell, polynomial, 7)
        for p, q in edges:
            check_edge(rows, shell, polynomial, p, q)
    print("All rows matched on 3 directed edges of a 12-key shell for d = 2..6 and j = 1..6.")


if __name__ == "__main__":
    main()
