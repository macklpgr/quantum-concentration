"""An integer certificate for the sharp maximum of the one-site probability.

A term c:uvw:xy denotes c*z_u*z_v*z_w*conjugate(z_x*z_y). No radicals,
finite precision, or solver are involved. Terms are the expanded polynomials from the paper.
"""
from collections import Counter
from itertools import product
from math import prod

K = range(5)
A = """
 1:0112:4 -1:0133:2 -1:0224:3  1:0344:1
 1:1114:2  1:1444:3 -1:2223:4 -1:2333:1
"""
B = """
 2:0012:3  2:0034:2  1:0113:0  1:0244:0  1:1113:1
-1:1123:2 -1:1133:3 -1:1134:4 -1:1244:1 -2:2233:0
-1:2244:2 -1:2344:3  1:2444:4
"""
C = """
 3:000:00 -2:001:01 -2:002:02 -2:003:03 -2:004:04
-1:011:11 -1:022:22 -1:033:33 -1:044:44
 6:012:12  6:013:13  6:014:14  6:023:23  6:024:24  6:034:34
 8:112:04  8:133:02  8:224:03  8:344:01
 4:114:33  4:144:22  4:223:11  4:233:44
"""


def key(word):
    return tuple(sorted(word))


def square(target, polynomial, shift, scale, weight):
    def transform(word):
        return tuple((shift+scale*int(t)) % 5 for t in word)
    terms = [(int(c),transform(u),transform(v))
             for c,u,v in (entry.split(':') for entry in polynomial.split())]
    for a,u,v in terms:
        for b,r,s in terms:
            target[key(u+s), key(v+r)] += weight*a*b


def check():
    if not __debug__:
        raise RuntimeError('Assertions are required. Run without -O.')
    lhs, rhs = Counter(), Counter()
    for x in product(K, repeat=5):
        c = sum(x)
        m = sum(j*a for j,a in enumerate(x))
        y = tuple((a+i*c-m) % 5 for i,a in enumerate(x))
        lhs[key(x),key(y)] += 48
        lhs[key(x),key(x)] -= 3
    for shift in K:
        square(rhs,A,shift,1,80)
        for scale in (1,2):
            square(rhs,B,shift,scale,40)
        square(rhs,C,shift,1,5)
    assert all(lhs[t] == rhs[t] for t in set(lhs)|set(rhs))
    assert sum(bool(v) for v in lhs.values()) == 446
    print('All 126 x 126 coefficients of 48*T - 3*norm^10 agree with the 20 squares.')
    print('Nonzero coefficients',sum(bool(v) for v in lhs.values()))
    # Each parity-odd vector (0,x,y,-y,-x) attains the bound.
    signs=(0,1,1,-1,-1)
    labels=(0,1,2,2,1)
    reduced=Counter()
    for (u,v),c in lhs.items():
        reduced[key(map(labels.__getitem__,u)),key(map(labels.__getitem__,v))] += c*prod(signs[i] for i in u+v)
    assert all(value==0 for value in reduced.values())
    print('The entire parity-odd plane attains equality.')


if __name__ == '__main__':
    check()
