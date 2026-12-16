"""Deterministic finite checks of the phase-space decoder, using integer residues.

These are checks of finite-field identities at sampled points, not a simulation
of amplitudes or a proof that every nonstabilizer has positive probability.
No tensor of dimension p**p is built. Python 3.10+, no external packages.
"""
from itertools import product
from math import factorial
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def combine(coef, vectors, p):
    return [dot(coef, column) % p for column in zip(*vectors)]


def add(x, a, y, p):
    return [(u+a*v) % p for u, v in zip(x, y)]


def kernel_vector(mat, p):
    """Return one nonzero null vector or None."""
    rows = [list(x) for x in mat]
    n = len(rows[0])
    pivots = []
    for j in range(n):
        h = len(pivots)
        k = next((r for r in range(h, len(rows)) if rows[r][j]), None)
        if k is None:
            x = [0]*n
            x[j] = 1
            for r, pivot in enumerate(pivots):
                x[pivot] = -rows[r][j] % p
            assert all(dot(row, x) % p == 0 for row in mat)
            return x
        rows[k], rows[h] = rows[h], rows[k]
        inv = pow(rows[h][j], -1, p)
        rows[h] = [c*inv % p for c in rows[h]]
        for r, row in enumerate(rows):
            if r != h and row[j]:
                rows[r] = add(row, -row[j], rows[h], p)
        pivots.append(j)
    return None


def deriv(x, p):
    # Logarithm of the cyclic shift via finite differences.
    delta = list(x)
    result = [0]*len(x)
    for j in range(1, p):
        shifted = rotate(delta, p)
        delta = add(shifted, -1, delta, p)
        result = add(result, (-1)**(j+1)*pow(j, -1, p), delta, p)
        if not any(delta):
            break
    return result


def rotate(x, p):
    return [x[i-i % p+(i+1) % p] for i in range(len(x))]


def symp(x, y, p):
    h = len(x)//2
    return (dot(x[h:], y[:h])-dot(x[:h], y[h:])) % p


def decode(v, p):
    """Follow the general adaptive rule along the outcomes of one point."""
    br = lambda x, y: symp(x, y, p)
    N = lambda x: deriv(x, p)
    size = len(v)
    L = []
    basis = [[int(i == j) for i in range(size)] for j in range(size)]
    jet = [v]
    for _ in range(p):
        jet.append(N(jet[-1]))
    assert not any(jet[p])
    assert all(br(v, jet[j]) == 0 for j in range(0, p, 2))
    g = combine([pow(factorial(i), -1, p) for i in range(p)], jet[:-1], p)
    assert g == rotate(v, p)
    X = jet[1]

    def in_L(x):
        return all(br(b, x) == 0 for b in basis + L)

    while basis:
        images = [N(b) for b in basis]
        constraints = [[br(b, t) for t in images] for b in basis]
        constraints.append([br(b, X) for b in basis])
        c = kernel_vector(constraints, p)
        if c is None:
            break
        a = combine(c, basis, p)
        assert in_L(N(a))
        assert br(a, X) == 0
        assert all(br(a, b) == 0 for b in L)
        # Choose a quotient basis for the new reduced space.
        i = next(i for i, b in enumerate(basis) if br(b, a))
        j = next(j for j in range(len(c)) if j != i and c[j])
        b = basis[i]
        inv = pow(br(b, a), -1, p)
        basis = [add(x, -br(x, a)*inv, b, p)
                 for k, x in enumerate(basis) if k not in (i, j)]
        L.append(a)

    moments = {j: br(v, jet[j]) for j in range(3, p, 2)}
    high = max((j for j, val in moments.items() if val), default=1)
    assert len(basis) == high-1
    assert all(in_L(rotate(a, p)) and br(a, add(g, -1, v, p)) == 0 for a in L)
    if high == 3:
        c = moments[3]
        Z = [z*pow(c, -1, p) % p for z in jet[2]]
        assert in_L(jet[3]) and br(Z, X) == 1
        # The measured space must remain N-invariant. Without this,
        # NZ in L alone need not imply that N^2 Z belongs to L.
        assert all(in_L(N(a)) for a in L)
        assert in_L(N(Z)) and in_L(N(N(Z)))
        for alpha in range(p):
            moved = add(v, alpha, Z, p)
            moved_X = N(moved)
            moved_NX = N(moved_X)
            moved_c = br(moved_NX, moved_X)
            assert moved_c == c
            moved_Z = [x*pow(moved_c, -1, p) % p for x in moved_NX]
            assert in_L(add(moved_X, -1, X, p))
            assert in_L(add(moved_Z, -1, Z, p))
            dz = (br(moved, moved_X)-br(v, X))*pow(2, -1, p) % p
            assert dz == alpha
            # On |t_L>, the extra D(-alpha Z) contributes -alpha*t
            # up to a scalar. The recomputed correction contributes dz*t.
            minus = [-alpha*u % p for u in Z]
            assert all((br(minus, X)*t+dz*t) % p == 0 for t in range(p))
        assert in_L(add(rotate(X, p), -1, add(X, c, Z, p), p))
        assert in_L(add(rotate(Z, p), -1, Z, p))
        assert in_L(add(add(g, -1, v, p), -1, add(X, c*pow(2, -1, p), Z, p), p))
        target = lambda t: (c*t**3*pow(6, -1, p)-br(v, X)*t*pow(2, -1, p)) % p
        for t in range(p):
            phase = (-br(v, g)+c*t*t+c*t+c*pow(2, -1, p))*pow(2, -1, p)
            assert (target((t+1) % p)-target(t)-phase) % p == 0
    return high


def cayley(p, lam):
    """Build the p-by-p matrix using the interpolation kernel."""
    F = range(p)
    def column(j):
        t = [int(i == j) for i in F]
        E = [0]*p
        for k in range(1, p):
            t = [sum(pow(i-l, p-2, p)*t[l] for l in F) % p for i in F]
            E = add(E, lam.get(k, 0), t, p)
        return E
    E = list(zip(*(column(j) for j in F)))
    out = []
    for j in F:
        col = [int(i == j) for i in F]
        power = col
        for r in range(1, p):
            power = [dot(row, power) % p for row in E]
            if not any(power):
                break
            col = add(col, pow(2, 1-r, p), power, p)
        out.append(col)
    assert all(dot(x, y) % p == int(i == j)
               for i, x in enumerate(out) for j, y in enumerate(out))
    assert all(sum(x) % p == 1 and dot(x, F) % p == i for i, x in enumerate(out))
    assert all(sum(bool(z) for z in x) >= 2 for x in out)
    return E, out  # out lists columns, hence also the rows of the inverse


def five_level_comparison():
    """Identify the one-sector and pooled effects in the five-copy basis."""
    def newton(x):
        coeff = []
        while x:
            coeff.append(x[0])
            x = [(v-u) % 5 for u, v in zip(x, x[1:])]
        return coeff

    F = range(5)
    _, columns = cayley(5, {3: 1})
    ranks = [0]*5
    for x in product(F, repeat=5):
        u, v, z, r, c = newton(x)
        shear = [(x[i]+i*sum(x)-dot(F, x)) % 5 for i in F]
        assert combine(x, columns, 5) == shear
        assert newton(shear) == [(u+r+c) % 5, (v+c) % 5, z, r, c]
        # Positive Fourier readouts for u,v replace them by a,b. The chosen
        # momentum word has sum -a and first moment -b.
        a, b = u, v
        momenta = [b-a, -b, 0, 0, 0]
        score = (a*(r+c)+b*c) % 5
        m3 = 2*dot(momenta, add(shear, -1, x, 5)) % 5
        assert m3 == -2*score % 5
        sectors = [(score+3*j) % 5 == 0 for j in F]
        assert sum(sectors) == 1 and sectors[m3]
        assert any(sectors[1:]) == (score != 0)
        ranks[m3] += 1
    assert ranks == [725, 600, 600, 600, 600]
    print(f'p= 5  all {sum(ranks)} transformed labels  sector ranks {ranks}'
          f'  pooled rank {sum(ranks[1:])}')


def run(p):
    rng = Random(173+p)
    F = range(p)
    rand = lambda: [rng.randrange(p) for _ in F]
    J = list(range(3, p, 2))
    observed = []
    for j in [1]+J:
        q = rand()
        q[0] = (q[0]+1-sum(q)) % p
        coefs = rand()[:j]+[rng.randrange(1, p)]
        r = [sum(a*pow(i, k, p) for k, a in enumerate(coefs)) % p for i in F]
        observed.append(decode(q+r, p))
        assert observed[-1] == j
    if p in (5, 7, 11, 13):
        q, y = rand(), rand()
        q[0] = (q[0]+1-sum(q)) % p
        r = [(i**3+7*i+1) % p for i in F]
        assert decode(q+y+r+[3]*p, p) == 3
        assert decode(rand()*2, p) == 1

    count = 0
    for j in J:
        lam = {k: (rng.randrange(1, p) if k >= j else 0) for k in J}
        E, inv = cayley(p, lam)
        q, r = rand(), rand()
        eq = [dot(row, q) % p for row in E]
        x = add(q, -pow(2, -1, p), eq, p)
        gx = combine(x, inv, p)
        assert add(gx, 1, x, p) == [(2*i) % p for i in q]
        assert (2*dot(r, add(x, -1, q, p))+dot(r, eq)) % p == 0
        for s in range(1, p):
            w = [(i**3*s**3-(p % 3 == 2)*s*i) % p for i in F]
            assert [dot(row, w) % p for row in inv] == [
                (z-6*lam[3]*s**3) % p for z in w]
            count += 1
    freq = {pow(-12*s**3, -1, p) for s in range(1, p)}
    assert len(freq) == (p-1 if p % 3 == 2 else (p-1)//3)
    print(f'p={p:2}  terminal dimensions {[j-1 for j in observed]}  '
          f'cubic-word checks {count}  frequencies {len(freq)}')


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for prime in (5, 7, 11, 13, 19):
        run(prime)
    five_level_comparison()

