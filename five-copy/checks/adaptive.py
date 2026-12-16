"""Two-site adaptive improvement. Two independent exact counts modulo 1+w+...+w^4.
A scalar amplitude is (signed integer, exponent of w). No floating point."""
from collections import defaultdict
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O.")

amp = {
    (0,0):(4,0), (1,1):(1,0), (2,2):(-1,3),
    (2,4):(4,2), (3,1):(-1,4), (3,3):(4,0), (4,3):(1,3)
}
N = sum(r*r for r,t in amp.values())
assert N == 52

def sq(z):
    # squared modulus as a + b sqrt(5), represented by (2a, 2b)
    c = [sum(z[i]*z[(i-k)%5] for i in range(5)) for k in range(3)]
    return (2*c[0] - c[1] - c[2], c[1] - c[2])

def accumulate(a, b, w=1):
    return tuple(x+w*y for x,y in zip(a,b))

# Direct ordered-input count of the changed sector.
terms = defaultdict(lambda: [0]*5)
kept = 0
for word in product(amp, repeat=5):
    x,y = zip(*word)
    if sum(x)%5 or sum(y)%5:
        continue
    kept += 1
    key = tuple(tuple((u-v[0])%5 for u in v) for v in (x,y))
    r,t = zip(*(amp[k] for k in word))
    terms[key][(x[0]+sum(t))%5] += prod(r)
raw=(0,0)
counts=defaultdict(int)
for (x,y), p in terms.items():
    ordinary = bool(sum(i*v for i,v in enumerate(x)) % 5)
    adaptive = ordinary if not any(y) else (
        len(set(y))==5 and bool(sum(u*v for u,v in zip(x,y)) % 5))
    w = int(adaptive)-int(ordinary)
    counts[w]+=1
    raw = accumulate(raw, sq(p), w)
print("Ordered words",len(amp)**5,"in sector c=0",kept,"relative classes",len(terms))
assert kept == 767 and len(terms) == 561 and counts == {0:161,-1:360,1:40}
print("Classes by change",dict(counts),"raw twice numerator",raw)

# Arithmetic for the orbit proof.
def line_cost(slope):
    ans=(0,0)
    for j in [1,2]:
        for h in [1,2]:
            v=[0]*5
            for t in range(5):
                ds=[t]*(5-2*j)+[(t+h)%5]*j+[(t-h)%5]*j
                r,s=zip(*(amp.get((d,(slope*d)%5),(0,0)) for d in ds))
                v[(t+sum(s))%5]+=prod(r)
            ans=accumulate(ans,sq(v),20)
            print("line",slope,"j,h",j,h,"polynomial",v,"twice square",sq(v))
    return ans

mixed=(0,0)
# One pair of opposite nonzero points from each line and the origin.
# Or a triple on one line and a pair on the other.
for first,second,weight in [
    ("023","23",40), ("113","23",-40), ("122","23",-60),
    ("23","442",-40), ("23","433",-60)
]:
    a=prod(amp[(int(t),int(t))][0] for t in first)
    b=prod(amp[(int(t),2*int(t)%5)][0] for t in second)
    mixed=accumulate(mixed,(2*(a*b)**2,0),weight)
    print("mixed",first,second,"weight",weight,"weighted term",weight*(a*b)**2)
costs = [line_cost(r) for r in (1,2)]
print("Twice costs",costs,"twice mixed gain",mixed)
total=accumulate(accumulate(mixed,costs[0],-1),costs[1],-1)
assert raw == total == (-40*6544,40*3856)
assert 5*raw[1]**2 > raw[0]**2 and raw[1]>0
print("PASS. Gain = (4/5)*(3856 sqrt(5)-6544)/52^5 > 0.")

# Check the modified circuit from the ordered input amplitudes. Work directly
# with positive Fourier readouts a=(1,0), b arbitrary. The collective projection
# can be commuted past the reorder, then absorbed in the a readout.
def newton(word):
    digits = []
    while word:
        digits.append(word[0])
        word = tuple((b-a) % 5 for a,b in zip(word,word[1:]))
    return digits

def cycle_test(modified):
    table = defaultdict(lambda: [0]*5)
    for word in product(amp, repeat=5):
        x,y = zip(*word)
        if sum(x) % 5 or sum(y) % 5:
            continue
        record = ()
        if modified:
            record = tuple((d-y[0]) % 5 for d in y)
            if len(set(record)) == 5:
                x,y = zip(*(w for _,w in sorted(zip(record,word))))
            elif any(record):
                continue
        r,t = zip(*(amp[k] for k in word))
        u,v,z,h,c = zip(newton(x),newton(y))
        assert c == (0,0)
        for b in product(range(5),repeat=2):
            phase = sum(t) + u[0] + sum(i*j for i,j in zip(b,v))
            table[record,h,z,b][phase%5] += prod(r)
    total = (0,0)
    for (record,h,z,b),p in table.items():
        b1 = ((b[0]-1)%5,b[1])
        z1 = tuple((j+i)%5 for i,j in zip(h,z))
        next_row = table.get((record,h,z1,b1), [0]*5)
        phase = sum(i*j for i,j in zip(b1,z))
        assert len({next_row[(i+phase)%5]-p[i] for i in range(5)}) == 1
        if h[0]:
            total = accumulate(total,sq(p))
    print("Reordered" if modified else "Original", "Fourier keys",len(table),
          "twice accepted numerator, denominator 625*52^5",total)
    return total

original = cycle_test(False)
modified = cycle_test(True)
assert accumulate(modified,original,-1) == tuple(25*i for i in raw)
print("The full Fourier count gives the same gain. Both cycle identities hold.")
