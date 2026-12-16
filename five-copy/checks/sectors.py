"""Exact one-site sector checks, independent of the choice of relative basis in the paper.

The rank-one test checks the two-by-two minors through a nonzero pivot
in Z[omega]. Diagonal checks use the support and finite differences of
the resulting column.
No floating point, external packages or random sampling.
"""
from collections import Counter
from itertools import product, combinations_with_replacement, permutations
from math import factorial

F = range(5)
NZ = range(1, 5)
B = tuple(product(F, repeat=3))
ZERO = (0, 0, 0)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y)) % 5


def lift(x):
    """Section of 1-perp modulo 1 with final symbol fixed to zero."""
    return x + ((-sum(x)) % 5, 0)


def pair(x, y):
    return dot(lift(x), lift(y))


def shift(x, y, t=1):
    return tuple((a + t*b) % 5 for a,b in zip(x,y))


def normal(x):
    a = next(c for c in x if c)
    return shift(ZERO, x, pow(a, -1, 5))


DIRECTIONS = sorted({normal(x) for x in B if x != ZERO})
NULL = [x for x in DIRECTIONS if not pair(x, x)]
Q = {x: pair(x, x) for x in B}
PHASE = {x: (-sum(i**3 for i in lift(x))*pow(3*Q[x], -1, 5)) % 5
         for x in B if Q[x]}


def words():
    hist = Counter()
    constant = Counter()
    for x in combinations_with_replacement(F, 5):
        if sum(x) % 5:
            continue
        q = dot(x,x)
        hist[q] += 1
        if q == 0:
            assert len(set(x)) in (1, 5)
            constant[len(set(x))] += 1
    assert hist == Counter({0:6, 1:5, 2:5, 3:5, 4:5})
    assert constant == Counter({1:5, 5:1})
    assert len(DIRECTIONS) == 31 and len(NULL) == 6
    assert all(len(set(lift(x))) == 5 for x in NULL)
    print('Sum-zero multisets by Q:', dict(sorted(hist.items())), 'null directions:', len(NULL))


def nonzero(poly):
    return any(v != poly[0] for v in poly)


def independent(a, b, c, d):
    # Entries are lists of exponents. Return whether a*d - b*c is nonzero.
    diff = [0]*5
    for j in a:
        for k in d:
            diff[(j+k) % 5] += 1
    for j in b:
        for k in c:
            diff[(j+k) % 5] -= 1
    return nonzero(diff)


def rank_one(table):
    pivot = next(((i,j) for i, row in enumerate(table) for j, entry in enumerate(row)
                  if nonzero([entry.count(k) for k in F])), None)
    assert pivot is not None, "zero table cannot be counted as rank greater than one"
    r, c = pivot
    return not any(independent(table[r][c], table[r][j], table[i][c], table[i][j])
                   for i in F if i != r for j in range(4) if j != c)


def checks(exponent):
    census = Counter()
    for d in DIRECTIONS:
        inside = [x for x in B if not pair(x,d)]
        directions = [x for x in DIRECTIONS if x in inside]
        assert len(directions) == 6
        for alpha in NZ:
            origin = next(x for x in B if pair(d, x) == alpha)
            for b in directions:
                e = next(x for x in directions if x != b)
                rows = [[shift(shift(origin, e, s), b, t) for t in F] for s in F]
                assert len({x for row in rows for x in row}) == 25
                terms = []
                for s, row in enumerate(rows):
                    # Two diagonal checks restrict to one line.
                    values = {Q[x] for x in row} - {0}
                    assert values
                    if len(values) == 1:
                        assert all(Q[x] for x in row)
                        phases = [(exponent*PHASE[x]) % 5 for x in row]
                        assert len({(a-2*f+g) % 5 for a,f,g in zip(phases, phases[1:], phases[2:])}) == 1
                        census['diagonal stabilizer'] += 1
                    else:
                        census['diagonal rank > 1'] += 1
                    terms.append([(t,Q[x]-1,(exponent*PHASE[x]) % 5) for t,x in enumerate(row) if Q[x]])
                # Second check translates along b. Test all quadratic
                # coefficients on this plane involving its Fourier digit.
                for r, u, v in product(F, repeat=3):
                    table = [[[] for _ in NZ] for _ in F]
                    for s,row in enumerate(terms):
                        for t, col, phase in row:
                            table[s][col].append((phase + (r*t+u*s+v)*t) % 5)
                    if not rank_one(table):
                        census['translating rank > 1'] += 1
                        continue
                    assert b == d and b in NULL and r == 0 and u != 0
                    assert all(len(cell) == 1 for row in table for cell in row)
                    p = [row[0][0] for row in table]
                    for _ in range(3):
                        p = [(a-b) % 5 for a,b in zip(p[1:],p)]
                    assert p[0] == p[1] != 0
                    census['translating cubic'] += 1
    assert census['translating cubic'] == 120
    assert census['translating rank > 1'] == 92880
    assert census['diagonal stabilizer'] + census['diagonal rank > 1'] == 3720
    print(f'Ordered relative checks at collective exponent {exponent}:', dict(sorted(census.items())))


def haar():
    # Test the fixed word counts in the symmetric trace formula.
    ordered = list(product(F, repeat=5))
    transformed = []
    for x in ordered:
        c = sum(x)
        m = dot(F,x)
        transformed.append(tuple((z + i*c - m) % 5 for i,z in enumerate(x)))
    counts = Counter(sum(y == tuple(x[i] for i in perm) for x,y in zip(ordered, transformed))
                     for perm in permutations(F))
    assert counts == Counter({5:49, 25:60, 125:11})
    trace = sum(size*cnt for size,cnt in counts.items()) // factorial(5)
    assert trace == 26
    assert 4*(126 - trace)*63 == 40*5*126
    print('Fixed word counts:', dict(sorted(counts.items())), 'Haar success: 40/63')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required. Run without -O.')
    words()
    for exponent in NZ:
        checks(exponent)
    haar()
