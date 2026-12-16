"""Affine supports, linear identities and the common-restriction count. Run under any Python 3.9+."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

P = 5
F = range(P)


def systems(k):
    """Enumerate full-rank row spaces exactly once by their reduced echelon form."""
    for r in range(k + 1):
        for pivots in combinations(range(k), r):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p + 1, k) if j not in pivots]
            for fill in product(F, repeat=len(free)):
                rows = [[int(j == p) for j in range(k)] for p in pivots]
                for (i, j), value in zip(free, fill):
                    rows[i][j] = value
                yield rows


def all_minimum_orbits(k):
    """Count every orbit meeting an affine support at minimum Hamming weight."""
    counts = Counter()
    supports = 0
    tuples = list(product(F, repeat=k))
    orbits = [tuple(sorted(z for z in x if z)) for x in tuples]
    for rows in systems(k):
        fibers = defaultdict(Counter)
        for x, orbit in zip(tuples, orbits):
            rhs = tuple(sum(c * z for c, z in zip(row, x)) % P for row in rows)
            fibers[rhs][orbit] += 1
        assert len(fibers) == P ** len(rows)
        supports += len(fibers)
        for orbits_in_support in fibers.values():
            w = min(map(len, orbits_in_support))
            for orbit, size in orbits_in_support.items():
                if len(orbit) == w:
                    assert 1 <= size <= comb(k, w)
                    assert size % P, (k, rows, orbit, size)
                    counts[size] += 1
    return supports, dict(sorted(counts.items()))


def fourier_identities():
    for z in product(F, repeat=5):
        x = [sum(comb(j, i) * z[i] for i in F) % P for j in F]
        z1 = [(z[i] + (z[i + 1] if i != 4 else 0)) % P for i in F]
        assert [sum(comb(j, i) * z1[i] for i in F) % P for j in F] == x[1:] + x[:1]
        assert sum(x) % P == z[4]
        assert (sum(j * y for j, y in enumerate(x)) + z[3] + z[4]) % P == 0
        for a, b in product(F, repeat=2):
            assert (a*z1[0] + (b-a)*z1[1] - a*z[0] - b*z[1] - (b-a)*z[2]) % P == 0
    for c, a, r0, b0, t, w in product(F, repeat=6):
        h = a*r0 + a*c + b0*c
        L = (b0-a)*(r0-c)
        r, b = r0 + t*c, b0 - t*a
        assert (a*r+a*c+b*c-h) % P == 0
        z = w + t*r0
        assert (z+r - (t+1)*r0 - (w+t*c)) % P == 0
        delta = (b-a)*z - (t+1)*(b0-a)*(w+t*c) + t*(b0-a)*w
        assert (delta - (-h*t*t + L*t - t*a*(w+3*t*c))) % P == 0
        for lam in F:
            def cubic(v):
                return -h*v*(v-1)*(2*v-1) + 3*(L+lam)*v*(v-1)
            assert (cubic(t+1) - cubic(t) + h*t*t - (L+lam)*t) % P == 0
            if h % P:
                assert sum((-2*h*u**3) % P == 1 for u in range(1,P)) == 1


def syndrome_orthogonality():
    for k, s, h in product(range(1,5), product(F, repeat=2), product(F, repeat=2)):
        # Delta(S=s) character expansion, with S and H fixed.
        def bracket(u, v):
            return u[1]*v[0] - u[0]*v[1]
        counts = Counter()
        for trial, u in product(product(F, repeat=2), repeat=2):
            e = bracket(u, s) - bracket(u, trial) + k*bracket(trial, h)
            counts[e % P] += 1
        counts[k*bracket(s,h) % P] -= P**2
        assert len(set(counts.values())) == 1


def bounds():
    for n in range(2, 51):
        limit = P ** (2*n) - 1
        assert 31 * 4 * P**(n-1) < limit
        for d in range(n+1, 2*n+1):
            assert 4*(P**(d-1)+P**n+P**(1+2*n-d)) < limit


def companion_identity():
    """Differentiate cardinal polynomials and compare fixed and pooled scores."""
    deriv = [[pow(i-j,3,P) for j in F] for i in F]
    def mm(A,B):
        return [[sum(A[i][k]*B[k][j] for k in F)%P for j in F] for i in F]
    d3 = mm(mm(deriv,deriv),deriv)
    assert all(d3[i][j] == (i-j)%P for i,j in product(F,repeat=2))
    assert all(not any(row) for row in mm(d3,d3))
    for u,v,z,r,c in product(F,repeat=5):
        x = [(u+i*v+comb(i,2)*z+comb(i,3)*r+comb(i,4)*c)%P for i in F]
        y = [sum(t*q for t,q in zip(row,x))%P for row in d3]
        assert y == [(r+c+i*c)%P for i in F]
    for a,b,r,c in product(F,repeat=4):
        h = (a*(r+c)+b*c)%P
        matches = []
        for k in range(1,P):
            phases = Counter((lam*(6*k*3+a*(r+c)+b*c))%P for lam in F)
            if phases == Counter({0:5}):
                matches.append(k)
            else:
                assert phases == Counter(F)
        assert matches == ([(-2*h)%P] if h else [])
    print('Dimension-five specialization: fixed score h = -3*kappa, pooled score h != 0.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required. Run without -O.')
    for k in range(1, 5):
        supports, hist = all_minimum_orbits(k)
        print(f'k={k} affine supports={supports} minimum orbit multiplicities={hist}')
    assert supports == 41056
    fourier_identities()
    syndrome_orthogonality()
    bounds()
    companion_identity()
    print('Cyclic, phase, syndrome and counting checks passed.')
