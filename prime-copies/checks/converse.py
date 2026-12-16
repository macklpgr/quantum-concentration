"""Small independent checks supporting the copy lower bounds.

Check all affine functions on the three-cube, the four-variable
equal-coefficient obstruction, two-offset word counts, and the dimension
of the space moved by each permutation through k = 7.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial


def faces(p):
    bad_sets = set()
    for a, b, c, d in product(range(p), repeat=4):
        bad = frozenset(v for v in range(8)
                        if (a+b*(v & 1)+c*((v >> 1) & 1)+d*(v >> 2)) % p > 1)
        if 0 < len(bad) < 3:
            assert len(bad) == 2
            bad_sets.add(bad)
    for a in bad_sets:
        for b in bad_sets:
            assert a == b or len(a | b) >= 3
    peak = max(sum(comb(4, k) for k in range(5) if (a+b*k) % p <= 1)
               for a in range(p) for b in range(1, p))
    assert peak <= 10
    print(f'p={p:2}  affine forms {p**4}  exceptional pairs {len(bad_sets)}  '
          f'four-face maximum {peak}/16')


def pairs(p, sizes, split):
    """Compare slope calculations to actual fixed-sum orbits, including a=c."""
    # Fix all but the last two columns, then impose centering. These examples
    # have M_2 divisible by p, so total pair count alone cannot exclude them.
    slopes = [t for t, n in enumerate(sizes) for _ in range(n)]
    b = [1]*(len(slopes)-2)
    if split:
        b[:2] = [3, p-1]
    x = -sum(i*t for i, t in zip(b, slopes))
    y = -sum(b)
    z = (x-y*slopes[-2])*pow(slopes[-1]-slopes[-2], -1, p) % p
    b.extend([(y-z) % p, z])
    assert all(b)
    columns = [(i*t % p, i) for i, t in zip(b, slopes)]
    columns.extend([(0, 0)]*(8-len(columns)))
    assert all(sum(v) % p == 0 for v in zip(*columns))
    counts = Counter()
    for i, j in combinations(range(len(slopes)), 2):
        d = slopes[i]-slopes[j]
        if d:
            a = pow(b[i]*d, -1, p)
            c = pow(-b[j]*d, -1, p)
            counts[tuple(sorted((a, c)))] += 1
    assert sum(counts.values()) % p == 0
    # Direct count in layer s=3. A word is generated once, also for a=c.
    actual = Counter()
    for a, c in combinations_with_replacement(range(1, p), 2):
        base = (3-a-c)*pow(8, -1, p) % p
        for i, j in permutations(range(8), 2):
            if a == c and i > j:
                continue
            w = [base]*8
            w[i] += a
            w[j] += c
            value = tuple(sum(t*u for t, u in zip(w, row)) % p
                          for row in zip(*columns))
            if value == (1, 0):
                actual[a, c] += 1
    assert actual == counts and any(v % p for v in actual.values())
    if split:
        assert len(counts) >= 3
    else:
        cross = sum(v*(a*pow(c, -1, p)+c*pow(a, -1, p))
                    for (a, c), v in counts.items())
        assert (sum(n*n for n in sizes)-cross) % p == 0
    print(f'p={p:2}  slopes {sizes}  split {split}  pairs {sum(counts.values())}'
          f'  offset multisets {len(counts)}')


def cycles(g):
    seen = set()
    for x in range(len(g)):
        if x in seen:
            continue
        orb = []
        while x not in seen:
            seen.add(x)
            orb.append(x)
            x = g[x]
        yield orb


def rank(rows, p):
    pivots = {}
    for vector in rows:
        v = list(vector)
        for i in range(len(v)):
            z = v[i] % p
            if not z:
                continue
            if i not in pivots:
                pivots[i] = [x*pow(z, -1, p) % p for x in v]
                break
            v = [(x-z*y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def perm_test(k, p=11):
    checked = 0
    for g in permutations(range(k)):
        parts = list(cycles(g))
        r = k-len(parts)
        # Columns of I minus cycle-averaging, arranged by cycle.
        cols = []
        for part in parts:
            inv = pow(len(part), -1, p)
            for i in part:
                cols.append([(int(j == i)-inv*int(j in part)) % p
                             for j in range(k)])
        assert rank(cols, p) == r
        # Flatten g^j T. Dependence here bounds every vector orbit
        # after tensoring with the identity, for any label dimension.
        m = cols
        powers = []
        for _ in range(r+1):
            powers.append(sum(m, []))
            m = [[v[j] for j in g] for v in m]
        assert rank(powers, p) <= r
        checked += 1
    assert checked == factorial(k)
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for prime in (5, 7, 11, 13, 19):
        faces(prime)
    for prime, sizes in ((11, (5, 1, 1)), (11, (3, 3, 1, 1)),
                         (13, (6, 1, 1)), (13, (2, 2, 1, 1, 1, 1))):
        for split in (False, True):
            pairs(prime, sizes, split)
    n = sum(perm_test(k) for k in range(1, 8))
    print("Permutation checks over F_11 through k=7:", n)

