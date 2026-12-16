"""Check the active Fourier action and the sharp quadratic term near a stabilizer."""
from collections import Counter
from itertools import combinations, product

F = range(5)


def newton(x):
    out = []
    while x:
        out.append(x[0])
        x = tuple((v-u) % 5 for u, v in zip(x, x[1:]))
    return tuple(out)


def shear(x, lam=1):
    return tuple(sum(((i == j) + lam*(i-j))*v for j,v in enumerate(x)) % 5
                 for i in F)


def compare():
    # In the Newton/Fourier basis compare the entire column of each
    # companion effect with the diagonal selection on a basis word.
    n = 0
    for x in product(F, repeat=5):
        moved = [newton(shear(x, l)) for l in F]
        u, v, z, r, c = moved[0]
        assert all(y[2:] == (z, r, c) for y in moved)
        for a, b in product(F, repeat=2):
            h = (a*(r+c)+b*c) % 5
            # Positive Fourier gate, applied after each active permutation.
            phase = [(a*(y[0]-u)+b*(y[1]-v)) % 5 for y in moved]
            assert phase == [l*h % 5 for l in F]
            for kappa in F:
                terms = [(e+3*l*kappa) % 5 for l,e in enumerate(phase)]
                if kappa == (-2*h) % 5:
                    assert terms == [0]*5
                else:
                    assert sorted(terms) == list(F)
                n += 1
    print(n, "Fourier matrix entries, including kappa = 0, agree exactly.")


def weights(n):
    zero = (0,)*n
    nz = [v for v in product(F, repeat=n) if v != zero]
    total = Counter()
    for i,j in combinations(F,2):
        if (j-i) % 5 == 2:
            i,j = j,i
        for a,b in product(nz,repeat=2):
            x = [zero]*5
            x[i],x[j] = a,b
            y = list(zip(*(shear(column) for column in zip(*x))))
            w = sum(v != zero for v in y)
            total[w] += 1
            expected = (i-j) % 5 == 2 and all((p+2*q) % 5 == 0 for p,q in zip(a,b))
            assert (w == 2) == expected and w >= 2
            if expected:
                assert y[(j+1)%5] == a and y[(j+3)%5] == b
    assert total[2] == 5*len(nz)
    print("Sites", n, "weight-two words by image weight", dict(sorted(total.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O.")
    compare()
    for sites in (1,2):
        weights(sites)
