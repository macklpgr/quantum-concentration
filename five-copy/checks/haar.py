"""Exact finite-field nullity counts for one and two copies of the shear.

The paper proves the asymptotics by rank estimates. This independent check
computes all terms in the first two moments, including the lower orders.
"""
from collections import Counter
from fractions import Fraction
from math import factorial, prod

F = range(5)
G = tuple(tuple((int(i == j)+i-j) % 5 for j in F) for i in F)


def census(blocks):
    """Recursive row reduction modulo five on G^direct sum - permutation."""
    n = 5*blocks
    cols = tuple(range(n))
    rows = [[tuple((G[i%5][j%5]*(i//5 == j//5) - int(j == p)) % 5
                   for j in cols) for p in cols] for i in cols]
    result = Counter()
    pivots = [None]*n
    inv = (0,1,3,2,4)

    def visit(i, free, rank, k):
        if i == n:
            result[k, n - rank] += 1
            return
        # For two blocks require a marked crossing in the first row.
        # The two independent cyclic index translations are symmetries.
        for p in ((5,) if i == 0 and blocks == 2 else free):
            a = list(rows[i][p])
            pivot = None
            for j,c in enumerate(a):
                if not c:
                    continue
                b = pivots[j]
                if b is None:
                    pivot = j
                    pivots[j] = tuple((u*inv[c]) % 5 for u in a)
                    break
                for l in range(j+1,n):
                    a[l] = (a[l]-c*b[l]) % 5
            visit(i+1, tuple(x for x in free if x != p),
                  rank + (pivot is not None), k + (i < 5 <= p))
            if pivot is not None:
                pivots[pivot] = None
    visit(0,cols,0,0)
    return result


def moments():
    first = {d:v for (_,d),v in census(1).items()}
    assert first == {1:49, 2:60, 3:11}
    second = Counter()
    for i, a in first.items():
        for j, b in first.items():
            second[0,i+j] += a*b
    for (k,d),v in census(2).items():
        # Sum over the 25 possible positions of a marked crossing;
        # each permutation occurs exactly k times in that sum.
        assert k > 0 and v*25 % k == 0 and d <= 5
        second[k,d] = v*25//k
    assert sum(second.values()) == factorial(10)
    for k in range(6):
        by_dim = {d:second[k,d] for d in range(1,7) if second[k,d]}
        print(f'{k} crossings in each direction, nullities {by_dim}')
    total = Counter()
    for (_,d),v in second.items():
        total[d] += v
    print('Two-block nullities',dict(sorted(total.items())))
    assert total == Counter({1:1258880, 2:1744301, 3:551020, 4:69978, 5:4500, 6:121})
    for D in (5,25,125,625,3125):
        mean = Fraction(sum(v*D**d for d,v in first.items()),prod(range(D,D+5)))
        mean2 = Fraction(sum(v*D**d for d,v in total.items()),prod(range(D,D+10)))
        assert mean == Fraction(11*D+49,(D+2)*(D+3)*(D+4))
        assert mean2 >= mean**2
        print('D',D,'mean P',Fraction(4,5)*(1-mean),'variance P',Fraction(16,25)*(mean2-mean**2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required. Run without -O.')
    moments()
