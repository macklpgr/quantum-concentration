"""Deterministic regressions for the streaming update, the witness
duality identity and the growth and prediction counts. Python 3.10+.
These tests neither enumerate instruments nor replace a general proof.
"""
from itertools import combinations, permutations, product
from math import factorial, prod
from pathlib import Path
from random import Random
from runpy import run_path

def load(script):
    return run_path(str(Path(__file__).with_name(script)))

protocol = load('protocol.py')
converse = load('converse.py')
kernel_vector = protocol['kernel_vector']
combine = protocol['combine']
rank = converse['rank']


def prefix_test(p, kappa):
    """A high stop, then exact cancellation, then the prescribed cubic.
    Keep ambient lifts for comparisons, unlike the compressed circuit.
    """
    br = lambda x, y: protocol['symp'](x, y, p)
    add = lambda x, t, y: protocol['add'](x, t, y, p)
    N = lambda x: protocol['deriv'](x, p)
    low = [int(i == 0) for i in range(p)]
    high = [pow(i, p-2, p) for i in range(p)]
    cubic = [(-kappa*pow(2, -1, p)*i**3) % p for i in range(p)]
    point = low + [(-x) % p for x in low] + low + high + high + cubic
    n = len(point)
    v = [0]*n
    d = [0]*n
    mu = 0
    basis = []
    measured = []
    stops = []

    def reduce_vector(x):
        # Remove components in each measured hyperbolic plane.
        for a, b in measured:
            x = add(add(x, -br(x, b), a), br(x, a), b)
        return x

    for site in range(3):
        for start in (site*p, n//2+site*p):
            basis.extend([[int(i == j) for i in range(n)]
                          for j in range(start, start+p)])
        assert len(basis) <= 3*p-3
        while basis:
            cells = [N(x) for x in basis]
            matrix = [[br(x, y) for y in cells] for x in basis]
            matrix.append([br(x, d) for x in basis])
            sol = kernel_vector(matrix, p)
            if sol is None:
                break
            a = combine(sol, basis, p)
            assert not any(reduce_vector(N(a))) and br(a, d) == 0
            i = next(i for i, x in enumerate(basis) if br(a, x))
            j = next(j for j, z in enumerate(sol) if z and j != i)
            b = [(x*pow(br(a, basis[i]), -1, p)) % p for x in basis[i]]
            assert br(a, b) == 1
            e = (br(a, point)-br(a, v)) % p
            u = [e*x % p for x in b]
            Tu = reduce_vector(N(u))
            mu = (mu + 2*br(u, d) + br(u, Tu)) % p
            d = add(d, 1, Tu)
            v = add(v, 1, u)
            measured.append((a, b))
            d = reduce_vector(d)
            basis = [reduce_vector(x) for l, x in enumerate(basis) if l not in (i, j)]
            assert d == reduce_vector(N(v)) and mu == br(v, N(v))
            assert all(br(x, v) == br(x, point) for x, _ in measured)
        stops.append(len(basis))
    assert stops == [p-3, 0, 2]
    assert (-br(d, reduce_vector(N(d)))-6*kappa) % p == 0
    assert len(measured) == 3*p-1
    return tuple(stops)


def all_spaces(k, p):
    """Reduced row echelon generators, one per subspace."""
    for r in range(k+1):
        for pivots in combinations(range(k), r):
            free = [(i, j) for i, a in enumerate(pivots)
                    for j in range(a+1, k) if j not in pivots]
            for data in product(range(p), repeat=len(free)):
                m = [[int(a == j) for j in range(k)] for a in pivots]
                for (i, j), x in zip(free, data):
                    m[i][j] = x
                dual = []
                for j in range(k):
                    if j in pivots:
                        continue
                    v = [int(l == j) for l in range(k)]
                    for i, a in enumerate(pivots):
                        v[a] = -m[i][j] % p
                    dual.append(v)
                yield m, dual


def complementary_moments(k):
    p = 5
    h = p-1
    exps = list(product(range(p), repeat=k))
    powers = [[pow(x, e, p) for x in range(p)] for e in range(p)]

    def points(m):
        return [combine(c, m, p) if m else [0]*k
                for c in product(range(p), repeat=len(m))]

    def moment(words, a):
        return sum(prod(powers[e][x] for e, x in zip(a, word)) for word in words) % p

    count = total = 0
    for m, dual in all_spaces(k, p):
        r = len(m)
        left, right = points(m), points(dual)
        for a in exps:
            if sum(a) != r*h:
                continue
            f = moment(left, a)
            g = moment(right, [h-e for e in a])
            assert (f*factorial(h)**r - (-1)**k*g*prod(map(factorial, a))) % p == 0
            total += 1
        count += 1
    assert count == {3: 64, 4: 1120}[k]
    print(f'Complementary moments over F_5^{k}:', count, 'subspaces,', total, 'identities')


def predictions(p, k, n):
    """Track flags of commuting shift labels, including nongeneric flags.
    A basis row is a k-tuple of blocks of n entries. The momentum half
    is zero. For each permutation compute all dimensions by elimination.
    """
    rng = Random(p*100 + k*10 + n)
    dim = k*n
    basis = [[int(i == j) for j in range(dim)] for i in range(dim)]
    flags = []
    for j in range(4):
        rng.shuffle(basis)
        if j:
            for _ in range(j*dim):
                a, b = rng.sample(range(dim), 2)
                basis[a] = protocol['add'](basis[a], rng.randrange(1, p), basis[b], p)
        assert rank(basis, p) == dim
        flags.append(basis[:-1])
    count = decreases = 0
    for g in permutations(range(k)):
        r = k-len(list(converse['cycles'](g)))
        if r == 0:
            continue
        for flag in flags:
            space = []
            h = pred = 0
            for i, x in enumerate(flag):
                gx = [x[g[j]*n+b] for j in range(k) for b in range(n)]
                old = i+h
                diff = protocol['add'](x, -1, gx, p)
                space2 = space+[x, gx]
                new = rank(space2, p)
                # x mod (H + gH + span(x-gx)) vanishes exactly at predictions.
                predicts = rank(space+[diff], p) == new
                pred += predicts
                if new == old:
                    assert predicts
                    decreases += 1
                if new == old+2:
                    assert not predicts
                space = space2
                h = new-i-1
            assert pred+h >= n-int(r == 1)
            count += 1
    assert decreases > 0
    print(f'F_{p}, k={k}, n={n}: {count} flags and permutations, {decreases} decreases')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    for p in (5, 7, 11, 13):
        stops = {prefix_test(p, t) for t in (1, 2, 4)}
        print(f'F_{p}: prefix dimensions {sorted(stops)}, three target checks')
    complementary_moments(3)
    complementary_moments(4)
    predictions(7, 4, 3)
    predictions(11, 5, 2)
