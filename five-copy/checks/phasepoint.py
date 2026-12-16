"""Exact independent checks of the compressed modes and phase-point witnesses."""
from collections import Counter
from itertools import permutations, product

F = range(5)
NZ = range(1, 5)
IJ = tuple(permutations(F, 2))


def verify():
    counts = Counter(sum(i*i for i in x) % 5 for x in product(F, repeat=5) if sum(x) % 5 == 0)
    assert counts == {0: 125, 1: 150, 2: 100, 3: 100, 4: 150}
    assert {(q-p) % 5 for q in NZ for p in NZ} == set(F)
    codes = modes = witnesses = 0
    for d in permutations(F):
        # In physical coordinates x = u 1 + t d + y d^2 - alpha d^3.
        # For each y,u,alpha, the five t values yield each Q exactly once.
        for alpha in NZ:
            rows = []
            for y, u in product(F, repeat=2):
                values = set()
                for t in F:
                    x = tuple((u+t*k+y*k*k-alpha*k**3) % 5 for k in d)
                    q = sum(i*i for i in x) % 5
                    assert sum(x) % 5 == 0
                    assert sum(i*j for i,j in zip(x,d)) % 5 == alpha
                    assert -sum(i*j*j for i,j in zip(x,d)) % 5 == y
                    values.add(q)
                    if q:
                        phase = -sum(i**3 for i in x)*pow(3*q,-1,5)
                        rows.append((t, y, u, q, phase % 5))
                assert len(values) == 5
            for a in NZ:
                U = -a*pow(2*alpha,-1,5) % 5
                cubic = a*pow(4*alpha*alpha,-1,5) % 5
                # For positions e_i-e_j, all ordered pairs meeting this z.
                pairs = [(i,j) for i,j in IJ if (d[i]-d[j]) % 5 == alpha]
                assert len(pairs) == 5
                for r in F:
                    codes += 1
                    V = 2*alpha*r % 5
                    for t, y, u, q, phase in rows:
                        # Add the two positive Fourier bra phases to the physical mode.
                        actual = a*phase + a*u + (U*y+V)*t
                        assert (actual - cubic*y**3-r*(y*y+q)) % 5 == 0
                        modes += 1
                    for R in F:
                        hits = 0
                        for i,j in pairs:
                            # On reflecting about x, trace against the code ket gives
                            # two independent linear Fourier sums (digits u,t).
                            p = tuple((-3*a*((k==i)+(k==j))-2*R*((k==i)-(k==j))) % 5 for k in F)
                            y = (d[j]**2 - d[i]**2) % 5
                            pu = sum(p) % 5
                            pt = sum(v*k for v,k in zip(p,d)) % 5
                            hits += (pu+a) % 5 == (pt+U*y+V) % 5 == 0
                        assert hits == (5 if R == r else 0)
                        witnesses += 20
    print(f"{codes} ordered codes, {modes} Fourier terms, {witnesses} phase-point incidences")
    print("All sectors a != 0, 120 ordered directions, 4 nonzero z, 5 r.")
    print("Exactly 5/20 hits for the matching frequency and 0/20 for every other frequency.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify()
