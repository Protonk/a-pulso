"""Exact characteristic polynomial when a full-degree recurrence is found.

Supply a prime p and a square, centered int8 matrix. The output
coefficients are 0,...,p-1 in ascending order, ending with a monic 1.
Random vectors are only used to search. A failed attempt returns no answer.

Choose k starting columns and advance all k together. If their first n
Krylov columns are a basis, solving for the next block gives a conjugate
block companion matrix. Its shift is free, so only k dense rows are applied
to generate 2n scalar observations. Berlekamp-Massey proposes a recurrence.
Check it by multiplication and polynomial gcd, independently of the search.
A monic degree-n polynomial f satisfying the recurrence on 2n samples gives
f(X) sum_i s_i X^(-1-i) = g(X) + O(X^(-1-n)). Cayley-Hamilton gives another
such identity for the characteristic polynomial F and some G. Consequently
f G = F g, as the difference has only negative powers. If gcd(f,g)=1 this
proves f=F.
"""

import numpy as np


def center(values, p):
    """Integer reduction. Inputs from float32 products must be exact integers."""
    ints = values.astype(np.int32, copy=False)
    half = p // 2
    return ((ints + half) % p - half).astype(np.int8)


def dot(a, b, p):
    # Every product and every partial sum has magnitude at most 2^24.
    if a.shape[-1] * (p // 2)**2 > 2**24:
        raise OverflowError('single-precision dot product bound exceeded')
    return np.asarray(a, dtype=np.float32) @ np.asarray(b, dtype=np.float32)


def product(a, b, p):
    return center(dot(a, b, p), p)


class Retry(Exception):
    pass


def small_panel(panel, p):
    """Select a nonsingular row square and return its inverse."""
    m, n = panel.shape
    a = panel.astype(np.int32)
    coeff = np.zeros((m, n), dtype=np.int32)
    order = np.arange(m)
    # Unselected rows are eliminated alongside the selected ones. If
    # row j enters the pivot set, track its original identity in order.
    for i in range(n):
        nz = np.flatnonzero(a[i:, i])
        if not len(nz):
            raise Retry('singular panel')
        j = i + nz[0]
        if i != j:
            a[[i, j]] = a[[j, i]]
            coeff[[i, j]] = coeff[[j, i]]
            order[i], order[j] = order[j], order[i]
        pivot = pow(int(a[i, i]), -1, p)
        row = pivot * a[i] % p
        # Track the coefficients in the ordered basis of chosen rows.
        # The next original row contributes one new coefficient.
        coeff[i, i] = 1
        v = pivot * coeff[i] % p
        factors = a[:, i:i+1].copy()
        a = (a - factors * row) % p
        coeff = (coeff - factors * v) % p
        a[i] = row
        coeff[i] = v
    return order, center(coeff[:n], p)


def panel_inverse(a, p):
    """Select n independent rows of a tall panel, using Schur complements."""
    n = a.shape[1]
    if n <= 40:
        return small_panel(a, p)
    k = n // 2
    perm, u = panel_inverse(a[:, :k], p)
    top, bottom = perm[:k], perm[k:]
    v = product(u, a[top, k:], p)
    schur = center(a[bottom, k:] - dot(a[bottom, :k], v, p), p)
    second, w = panel_inverse(schur, p)
    bottom = bottom[second]
    lower = -product(product(w, a[bottom[:n-k], :k], p), u, p)
    inv = np.empty((n, n), dtype=np.int8)
    inv[k:, :k], inv[k:, k:] = lower, w
    inv[:k] = -product(v, inv[k:], p)
    inv[:k, :k] = center(inv[:k, :k].astype(np.int32) + u, p)
    return np.concatenate((top, bottom)), inv


def solve(a, b, p, panel=1024):
    """Solve a x=b; consumes a and b. A singular system is rejected."""
    n = len(a)
    for i in range(0, n, panel):
        j = min(i + panel, n)
        # Extra rows make a second search over the tall panel rare.
        try:
            order, inv = panel_inverse(a[i:j+3, i:j], p)
        except Retry:
            if j + 3 >= n:
                raise
            order, inv = panel_inverse(a[i:, i:j], p)
        rows = slice(i, i + len(order))
        a[rows, i:] = a[i+order, i:]
        b[rows] = b[i+order]
        a[i:j, j:] = product(inv, a[i:j, j:], p)
        b[i:j] = product(inv, b[i:j], p)
        right = np.ascontiguousarray(a[i:j, j:], dtype=np.float32)
        for k in range(j, n, 512):
            lower = slice(k, min(k+512, n))
            left = a[lower, i:j].astype(np.float32)
            a[lower, j:] = center(a[lower, j:] - dot(left, right, p), p)
            b[lower] = center(b[lower] - dot(left, b[i:j], p), p)
    for i in reversed(range(0, n, panel)):
        j = min(i + panel, n)
        b[i:j] = center(b[i:j] - dot(a[i:j, j:], b[j:], p), p)
    return b


def block_companion(a, k, p, rng, panel, log):
    """Return the nontrivial k rows of C transpose, with A K = K C."""
    n = len(a)
    if k <= 0 or n % k:
        raise ValueError('block size must divide matrix order')
    v = rng.integers(-(p//2), p//2 + 1, size=(n, k), dtype=np.int8)
    basis = np.empty((n, n), dtype=np.int8)
    matrix = np.asarray(a, dtype=np.float32, order='C')
    for i in range(0, n, k):
        basis[:, i:i+k] = v
        v = product(matrix, v, p)
    del matrix
    log(f'Krylov matrix complete, block width {k}')
    rows = solve(basis, v, p, panel)
    log('Block solve complete')
    return np.ascontiguousarray(rows.T)


def scalar_sequence(rows, p, rng):
    """Generate 2n samples of uᵀ(Cᵀ)^i v using a sliding window."""
    k, n = rows.shape
    h = p // 2
    lag = n // k
    history = np.empty((2*n + lag, k), dtype=np.float32)
    history[:lag] = rng.integers(-h, h+1, size=(lag, k))
    left = rng.integers(-h, h+1, size=n).astype(np.float32)
    weights = rows.astype(np.float32)
    samples = np.empty(2*n, dtype=np.int32)
    for i in range(2*n):
        state = history[i:i+lag].reshape(-1)
        samples[i] = int(left @ state) % p
        history[i+lag] = center(weights @ state, p)
    return samples


def shortest(sequence, p):
    """Berlekamp-Massey on field residues. Return coefficients low first."""
    m = len(sequence)
    seq = sequence[::-1].astype(np.int32, copy=True)
    poly = np.zeros(m + 1, dtype=np.int32)
    poly[0] = 1
    saved = poly.copy()
    degree = old = 0
    shift, inverse = 1, 1
    for i in range(m):
        d = int(poly[:degree+1] @ seq[m-1-i:m+degree-i]) % p
        if d == 0:
            shift += 1
            continue
        grows = 2 * degree <= i
        if grows:
            backup = poly.copy()
        target = poly[shift:shift+old+1]
        target[:] = (target - (d * inverse % p) * saved[:old+1]) % p
        if grows:
            old, degree = degree, i+1-degree
            saved = backup
            inverse = pow(d, -1, p)
            shift = 1
        else:
            shift += 1
    return poly[:degree+1][::-1].copy()


def verify(poly, seq, p):
    """Check the recurrence and show that it has full degree."""
    n = len(seq) // 2
    if len(poly) != n+1 or poly[-1] != 1:
        raise ArithmeticError('expected a monic polynomial of degree n')
    # Convolution coefficients before reduction are at most
    # (n+1)*(p-1)^2 < 2^31 under the float32 bound above.
    values = np.convolve(poly, seq[::-1]) % p
    if values[n:2*n].any():
        raise ArithmeticError('scalar recurrence does not hold')
    a, b = poly.copy(), np.trim_zeros(values[2*n:], trim='b')
    while len(b):
        leading = int(a[-1]) * pow(int(b[-1]), -1, p) % p
        a[-len(b):] = (a[-len(b):] - leading * b) % p
        a = np.trim_zeros(a, trim='b')
        if len(a) < len(b):
            a, b = b, a
    if len(a) != 1:
        raise ArithmeticError('scalar recurrence has a common factor')


def width(n):
    return next(k for k in range(min(n, 256), 0, -1) if n % k == 0)


def characteristic(a, p, k=None, panel=1024, seed=1, tries=4, log=lambda msg: None):
    if not 3 <= p <= 127 or any(p % i == 0 for i in range(2, p)):
        raise ValueError('expected an odd prime below 128')
    if a.dtype != np.int8 or a.ndim != 2 or a.shape[0] != a.shape[1] or not len(a):
        raise ValueError('expected a nonempty square int8 matrix')
    if a.min() < -(p // 2) or a.max() > p // 2:
        raise ValueError('residues must be centered')
    n = len(a)
    if n * (p // 2)**2 + p // 2 > 2**24:
        raise OverflowError('single-precision accumulation bound exceeded')
    if k is None:
        k = width(n)
    rng = np.random.default_rng(seed)
    for _ in range(tries):
        try:
            rows = block_companion(a, k, p, rng, panel, log)
            break
        except Retry:
            log('Singular block Krylov matrix, retrying')
    else:
        raise Retry('no block Krylov basis')
    for _ in range(tries):
        seq = scalar_sequence(rows, p, rng)
        log('Scalar sequence complete')
        poly = shortest(seq, p)
        degree = len(poly) - 1
        log(f'Recurrence of degree {degree}')
        if degree == n:
            if poly[-1] != 1 or (poly[-2] + int(np.trace(a))) % p:
                raise ArithmeticError('leading coefficient or trace check failed')
            verify(poly, seq, p)
            return poly
        if degree > n:
            raise ArithmeticError('scalar degree exceeds matrix order')
    raise Retry('no full-degree scalar recurrence')
