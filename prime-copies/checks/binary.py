"""Exact probabilities for two-symbol inputs, via two counts.

Rows separate pairs by common Hamming weight. Summing rows gives H[j],
the count of retained pairs with 3*lambda_3 = j. For equal weights the
probability at kappa is sum_j H[j]*omega**(kappa*j)/(2**p * B).
Constant words each contribute zero after summing the nontrivial character.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import factorial


def cayley(p):
    """Solve 2(y-x) = E(x+y) in successive divided moments, one pair at a time."""
    hist = [[0]*p for _ in range(p)]
    checked = 0
    inv = [pow(factorial(r), -1, p) for r in range(p)]
    for k in range(1, p):
        buckets = defaultdict(list)
        for s in combinations(range(p), k):
            moments = tuple(sum(i**r for i in s)*inv[r] % p for r in range(p))
            buckets[moments[1:3]].append(moments)
        div = pow(2*k, -1, p)
        for group in buckets.values():
            for x, y in product(group, repeat=2):
                checked += 1
                lam = [0]*p
                for r in range(3, p):
                    rhs = 2*(x[r]-y[r])-sum(lam[j]*(x[r-j]+y[r-j])
                                            for j in range(3, r, 2))
                    if r % 2:
                        lam[r] = rhs*div % p
                    elif rhs % p:
                        break
                else:
                    hist[k][3*lam[3] % p] += 1
    return hist, checked


def correlations(p):
    """A second count using cyclic autocorrelations and cubic moments only."""
    groups = defaultdict(list)
    for k in range(1, p):
        for s in combinations(range(p), k):
            differences = [0]*p
            for i in s:
                for j in s:
                    differences[(i-j) % p] += 1
            key = (sum(s) % p, tuple(differences))
            groups[key].append(sum(i**3 for i in s)*pow(2*k, -1, p) % p)
    hist = [[0]*p for _ in range(p)]
    for (_, differences), group in groups.items():
        k = differences[0]
        for a, b in product(group, repeat=2):
            hist[k][(a-b) % p] += 1
    return hist


def two_symbol_polynomial(p, rows):
    """Exact numerator polynomial in a = |alpha*beta|^2 for p = 5,11."""
    # H_r = u^r + (1-u)^r satisfies H_r = H_(r-1) - a H_(r-2).
    H = [[2]+[0]*(p-1), [1]+[0]*(p-1)]
    for _ in range(2, p+1):
        H.append([x-y for x, y in zip(H[-1], [0]+H[-2][:-1])])
    coefficients = [0]*p
    for k in range(1, (p+1)//2):
        zero, *other = rows[k]
        assert len(set(other)) == 1
        factor = zero-other[0]
        for j, value in enumerate(H[p-2*k][:p-k]):
            coefficients[k+j] += factor*value
    while coefficients[-1] == 0:
        coefficients.pop()
    assert coefficients == {5: [0, 5, -5], 11: [0, 11, -44, 66, -22, 11]}[p]
    print(f"  coefficients in a, constant first {coefficients}, denominator {p**((p-3)//2)}")
    return sum(Fraction(c, 4**i) for i, c in enumerate(coefficients))/p**((p-3)//2)


def check(p):
    rows, checked = cayley(p)
    assert rows == correlations(p)
    assert rows[1:] == rows[:0:-1]
    for row in rows:
        assert row[1:] == row[:0:-1]
        assert all(row[j] == row[j*s**3 % p] for j in range(p) for s in range(1, p))
    hist = [sum(col) for col in zip(*rows)]
    den = (2**p)*p**((p-3)//2)
    print(f"p={p:2}, candidate pairs {checked}, H={hist}, denominator {den}")
    # Subtract the cyclotomic relation 1 + omega + ... + omega**(p-1).
    c = min(hist[1:])
    base = hist[0]-c
    error = sum(a-c for a in hist[1:])
    assert 0 < base-error <= base+error <= den
    if error == 0:
        prob = Fraction(base, den)
        assert prob == two_symbol_polynomial(p, rows)
        assert prob == {5: Fraction(3, 16), 11: Fraction(89, 1362944)}[p]
        print(f"  total success for each nonzero kappa = {prob}")
    else:
        print(f"  total success for every nonzero kappa lies in [{base-error}/{den}, {base+error}/{den}]")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for prime in (5, 7, 11, 13):
        check(prime)
