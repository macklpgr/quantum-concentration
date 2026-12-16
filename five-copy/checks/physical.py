"""Section 5. Compute physical code projectors, compressed phases and parity
traces in F5. Uses no functions from the manuscript's verification code.
All phase exponents are modulo 5. No complex floating point operations.
"""
from itertools import permutations,product
if not __debug__: raise RuntimeError("Assertions must be enabled")
from collections import Counter,defaultdict
F=range(5)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))%5
words=[w for w in product(F,repeat=5) if sum(w)%5==0]
q={w:dot(w,w) for w in words}
c={w:sum(t**3 for t in w)%5 for w in words}
pairs=list(permutations(F,2))
descriptions=0
projectors=defaultdict(list)
for d in permutations(F):
    for z in range(1,5):
        # Physical support in F5^5, grouping words into the five code kets.
        fibres=defaultdict(list)
        for w in words:
            if dot(d,w)!=z: continue
            y=-dot(tuple(k*k for k in d),w)%5
            u=w[d.index(0)]
            t=(w[d.index(1)]-u-y+z)%5
            assert w==tuple((u+t*k+y*k**2-z*k**3)%5 for k in d)
            fibres[y].append((w,u,t))
        assert len(fibres)==5 and all(len(f)==25 for f in fibres.values())
        for a,j in product(range(1,5),F):
            lines=[]
            for y,points in fibres.items():
                h={w:(a*u+(2*z*j-a*pow(2*z,-1,5)*y)*t)%5 for w,u,t in points}
                # Gauge-invariant key of the projector. Each disjoint ket can
                # be permuted and rephased, but its physical support is fixed.
                base=h[min(h)]
                lines.append(tuple(sorted((w,(v-base)%5) for w,v in h.items())))
            projectors[tuple(sorted(lines))].append((a,d,z,j))
            descriptions+=1
assert descriptions==9600 and len(projectors)==480
assert Counter(map(len,projectors.values()))=={20:480}
for lines,descs in projectors.items():
    a,d,z,j=descs[0]
    assert set(descs)=={(a,tuple((s*x+b)%5 for x in d),s*z%5,j)
                         for s in range(1,5) for b in F}
    byword={}
    for line in lines:
        # Positive Fourier bra on each of the four physical symmetric modes.
        phases=defaultdict(list)
        for w,h in line:
            byword[w]=line
            if q[w]:
                phases[q[w]].append((h-a*c[w]*pow(3*q[w],-1,5))%5)
        assert set(phases)=={1,2,3,4}
        assert all(len(v)==5 and len(set(v))==1 for v in phases.values())
        assert all((phases[i][0]-phases[1][0])%5==j*(i-1)%5 for i in phases)
    # Compute the parity operator trace from physical matrix entries.
    # On a 25-word support its magnitude factor is 1/25. A complete
    # collection of fifth roots sums to zero.
    for r in F:
        traces=[]
        for i,k in pairs:
            x=tuple(int(l==i)-int(l==k) for l in F)
            x=tuple(t%5 for t in x)
            if x not in byword: continue  # affine support closed under midpoints
            p=tuple((-3*a*int(l in (i,k))-2*r*x[l])%5 for l in F)
            line=dict(byword[x])
            counts=Counter()
            for w,h in line.items():
                other=tuple((2*u-t)%5 for u,t in zip(x,w))
                counts[(2*(dot(x,p)-dot(w,p))+line[other]-h)%5]+=1
            assert counts==({0:25} if r==j else dict.fromkeys(F,5))
            traces.append(counts)
        assert len(traces)==5
print('9600 descriptions, 480 physical projectors, exactly 20 affine lifts each.')
print('All 2400 disjoint code-ket calculations agree with the assigned frequency.')
print('480 x 5 x 20 physical parity tests: 5 hits at the compressed frequency, none elsewhere.')
