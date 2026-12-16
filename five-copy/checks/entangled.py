"""Exact two-site test with Schmidt rank two and nonconstant phases.

The input coefficient at x is A[x][0] times omega**A[x][1], before
normalization. Every Fourier label is tested. Three pairs (c,a) are
also followed coherently, with all origins, Pauli outcomes and work
digits. The forward simulation never divides by a measured amplitude.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod

K = range(5)
V = tuple(product(K, repeat=2))
O = (0,0)
A = {(0,0):(1,0), (1,0):(2,1), (2,0):(-1,0), (4,0):(1,3), (0,1):(1,2)}
N = sum(a*a for a,_ in A.values())
TEST = {(O,(1,0)):(500,2500), ((1,0),O):(2500,2500),
        ((1,1),(1,2)):(60500,62500)}


def add(x,y,k=1):
    return ((x[0]+k*y[0]) % 5, (x[1]+k*y[1]) % 5)


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def zero():
    return [0]*5


def reduced(a):
    return tuple(x-a[4] for x in a[:4])


def mass(a,out):
    for j,r in enumerate(a):
        if r:
            for k,s in enumerate(a):
                out[(j-k)%5] += r*s


def data():
    by_c = defaultdict(list)
    trace = zero()
    for x in product(A,repeat=5):
        row = x
        delta = []
        for _ in K:
            delta.append(row[0])
            row = [add(v,u,-1) for u,v in zip(row,row[1:])]
        u,v,z,r,c = delta
        a = prod(A[t][0] for t in x)
        e = sum(A[t][1] for t in x)
        by_c[c].append((u,v,z,r,a,e))
        # Evaluate the permutation directly in the computational basis.
        y = tuple((sum((int(i==j)+i-j)*x[j][0] for j in K) % 5,
                   sum((int(i==j)+i-j)*x[j][1] for j in K) % 5) for i in K)
        if all(t in A for t in y):
            trace[(e-sum(A[t][1] for t in y))%5] += a*prod(A[t][0] for t in y)
    val = reduced(trace)
    assert val[1] == 0 and val[2] == val[3]
    return by_c, val


def forward(c,a,accepted):
    # A choice of pivot decomposes the physical (r,b) into its coset
    # label and position. Scatter one Fourier component into each origin.
    S = c + add(O,a,-1)
    pivot = next(i for i,b in enumerate(S) if b)
    inv = pow(S[pivot],-1,5)
    final = defaultdict(lambda: [zero() for _ in K])
    for (r,b,z),poly in accepted.items():
        y0 = (r+b)[pivot]*inv
        for origin in K:
            y = (y0-origin)%5
            r0,b0 = add(r,c,-y),add(b,a,y)
            h = (dot(a,r0)+dot(a,c)+dot(b0,c))%5
            assert h
            t = y*pow(-2*h,-1,5)%5
            w = add(z,r0,-y)
            beta = add(b0,a,-1)
            base = -y*dot(beta,w)
            ell = dot(beta,add(r0,c,-1))
            # Forward controlled powers W^s, followed by negative Fourier.
            # These give the same projector after changing s to -s.
            for s in K:
                for j in K:
                    m = ell+j
                    correction = (3*h+3*m)*y*y-(h+3*m)*y
                    out = final[r0,b0,j,w][t]
                    shift = (base-j*s-correction-t**3)%5
                    for e,v in enumerate(poly):
                        out[(shift+e)%5] += v
                base -= dot(a,add(w,c,3))
                w = add(w,c)
    norm = zero()
    count = 0
    for row in final.values():
        vals = [reduced(a) for a in row]
        assert len(set(vals)) == 1
        count += any(vals[0])
        for poly in row:
            mass(poly,norm)
    assert count and (c != O or count < len(final))
    return reduced(norm),count,len(final)


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required. Run without -O.')
    groups,trace = data()
    total = zero()
    good = zero()
    seen = set()
    for c,rows in sorted(groups.items()):
        for a in V:
            ft = defaultdict(zero)
            for u,v,z,r,k,e in rows:
                phase = e + dot(a,u)
                for b in V:
                    ft[r,b,z][(phase+dot(b,v))%5] += k
            coarse = zero()
            accepted = {}
            for (r,b,z),p in ft.items():
                mass(p,total)
                if (dot(a,r)+dot(a,c)+dot(b,c))%5:
                    mass(p,coarse)
                    accepted[r,b,z] = p
            for j,v in enumerate(coarse):
                good[j] += v
            if (c,a) in TEST:
                fine,live,records = forward(c,a,accepted)
                assert (live,records) == TEST[c,a]
                assert fine == tuple(125*v for v in reduced(coarse))
                print('c,a',c,a,'nonzero records',live,'of',records,'visited')
                seen.add((c,a))
    assert seen == set(TEST)
    denominator = 25**2*N**5
    assert reduced(total) == (denominator,0,0,0)
    p = reduced(good)
    for j in range(4):
        assert 5*p[j] == 4*25**2*((N**5 if j==0 else 0)-trace[j])
    def real(v,d):
        # omega^2 + omega^3 = -(1+sqrt(5))/2.
        assert v[1] == 0 and v[2] == v[3]
        return f'({Fraction(2*v[0]-v[2],2*d)}) + ({Fraction(-v[2],2*d)})*sqrt(5)'
    print('Entangled input, T =',real(trace,N**5),'P =',real(p,denominator))


if __name__ == '__main__':
    main()
