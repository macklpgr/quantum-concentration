"""Integer check from the three printed seeds. Independent of every release Python module.

Read paper/peak.tex as published. One base-six digit counts the
multiplicity of each variable. Multiplication is addition of exponents.
No term of either bidegree-(5,5) expression can carry into the next digit.
"""
import re
from pathlib import Path
from itertools import product, combinations
from collections import defaultdict
from math import factorial, prod
from hashlib import sha256
if not __debug__:
    raise RuntimeError('Run without -O.')

K = range(5)
X = [6**j for j in K]
B = 6**5
source = (Path(__file__).resolve().parent.parent / 'paper' / 'peak.tex').read_bytes()
tex = source.decode()
print('peak.tex SHA-256',sha256(source).hexdigest())
assert r'48T-3N^5' in tex and r'\chi(1)=\chi(4)=1' in tex and r'\chi(2)=\chi(3)=-1' in tex
assert r'80|A_{s,1}|^2+40|B_{s,1}|^2+40|B_{s,2}|^2+5|C_{s,1}|^2' in tex
assert r'3[000\mid00]+6\sum_{1\le i<j\le4}[0ij\mid ij]' in tex
parts = re.findall(r'\\big\(([^)]*)\\big\)_\{0,d\}',tex)
assert len(parts)==3
def coefficient(c):
    return 1 if c in ('','+') else -1 if c=='-' else int(c)
def exponents(word, s, d):
    return sum(X[(s+d*int(t))%5] for t in word)
def polynomial(which,s,scale):
    values = defaultdict(int)
    if which==2:
        values[X[s]*3,X[s]*2] = 3
        for i,j in combinations(range(1,5),2):
            p = X[(s+i)%5]+X[(s+j)%5]
            values[X[s]+p,p] += 6
    terms = re.findall(r'([+\-]?\d*)\[([0-4]+)\\mid([0-4]+)\]',parts[which])
    assert len(terms)==(2,7,4)[which]
    for d in ((1,4) if which==1 else (1,2,3,4)):
        for c,u,v in terms:
            sign=-1 if which==0 and d*d%5!=1 else 1
            values[exponents(u,s,d*scale),exponents(v,s,d*scale)]+=coefficient(c)*sign
    return values
squares = defaultdict(int)
for s in K:
    for which,scale,weight in [(0,1,80),(1,1,40),(1,2,40),(2,1,5)]:
        poly = polynomial(which,s,scale)
        for (a,b),u in poly.items():
            for (c,d),v in poly.items():
                squares[(a+B*b)+(d+B*c)] += u*v*weight
# Build 48*T by column action, independently of the shear-moment checker.
lhs = defaultdict(int)
for word in product(K, repeat=5):
    y = [sum((int(i==j)+i-j)*word[j] for j in K)%5 for i in K]
    lhs[sum(X[i] for i in word)+B*sum(X[i] for i in y)] += 48
# Subtract 3*N^5 by multinomial coefficients.
monomials = set()
for nu in product(range(6),repeat=5):
    if sum(nu)==5:
        exp = sum(k*u for k,u in zip(nu,X))
        lhs[exp*(1+B)] -= 3*factorial(5)//prod(map(factorial,nu))
        monomials.add(exp)
assert len(monomials)==126
keys={i+B*j for i in monomials for j in monomials}
assert (set(lhs)|set(squares))<=keys
assert all(lhs[k]==squares[k] for k in keys)
assert sum(bool(c) for c in lhs.values())==446
print('PASS on all 15,876 exponent pairs with 446 nonzero coefficients. No imports from checks/.')
print('SHA-256 of lexicographically ordered integer table',sha256(','.join(str(lhs[k]) for k in sorted(keys)).encode()).hexdigest())
