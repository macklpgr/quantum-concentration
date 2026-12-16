"""Exact n=1 circuit check using integer cyclotomic arithmetic. Python 3.9+, no packages.

Use a formal variable for each of the five input amplitudes. Each coefficient
is an integral polynomial in omega, a primitive fifth root. All omitted
normalizations are restored explicitly in the comparison of success weights.
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb


F = range(5)


def zero():
    return [0] * 5


def reduced(v):
    """Canonical coordinates in Z[omega], since 1+omega+...+omega^4=0."""
    return tuple(x-v[-1] for x in v[:-1])


def modulus_squared(v):
    return [sum(v[i]*v[(i-d) % 5] for i in F) for d in F]


def form_key(poly):
    return tuple(sorted((m, v) for m,v in poly.items() if any(v)))


def compare_norms(outputs, inputs):
    """Compare every coefficient of psi^m conjugate(psi)^n, m <= n."""
    gram = defaultdict(zero)
    for data, factor in ((outputs, 5), (inputs, -125)):
        for polynomial, count in data.items():
            multiple = factor*count
            for i, (m, a) in enumerate(polynomial):
                for n, b in polynomial[i:]:
                    v = gram[m, n]
                    for s,x in enumerate(a):
                        if x:
                            for t,y in enumerate(b):
                                v[(s-t) % 5] += multiple*x*y
    assert all(not any(reduced(v)) for v in gram.values())
    return len(gram)


def raw_table():
    """Start with each ordered computational word. Use forward differences."""
    table = defaultdict(list)
    for word in product(F, repeat=5):
        coeffs = []
        differences = word
        for _ in F:
            coeffs.append(differences[0])
            differences = [(b-a) % 5 for a, b in zip(differences, differences[1:])]
        assert all(word[j] == sum(comb(j, i)*coeffs[i] for i in F) % 5 for j in F)
        u, v, z, r, c = coeffs
        assert c == sum(word) % 5 and sum(j*x for j, x in enumerate(word)) % 5 == (-r-c) % 5
        table[c, r, z].append((u, v, tuple(sorted(word))))
    assert len(table) == 125 and all(len(rows) == 25 for rows in table.values())
    return table


def character_step(c, a, w_in):
    """W(c,-a) on a ket, iterated forward by the measured control digit."""
    return (w_in+c) % 5, -a*(w_in+3*c)


def trial_terms(c, r, b, a, j, w, output):
    h = (a*r+a*c+b*c) % 5
    assert h
    # Physical input y, relabelled by t = y / (-2h) after correction.
    y = (-2*h*output) % 5
    ell = (b-a)*(r-c)+j
    # Sum the integrated recurrence, then remove its cubic part.
    integrated = sum(-h*m*m+ell*m for m in range(y))
    low = integrated - (-2*h)*y**3
    assert low % 5 == ((3*h+3*ell)*y**2-(h+3*ell)*y) % 5
    R, B = (r+y*c) % 5, (b-y*a) % 5
    # Uniform control s, ordinary forward powers W^s, negative Fourier at j.
    for s in F:
        w_in = (w-s*c) % 5
        z = (w_in+y*r) % 5
        x, phase = w_in, -y*(b-a)*w_in
        for _ in range(s):
            x, change = character_step(c, a, x)
            phase += change
        assert x == w
        phase -= j*s+low
        # Lean uses the opposite dummy index and negative powers.
        d = (-s) % 5
        explicit = j*d + d*a*w + 3*d*d*a*c - y*(b-a)*(w+d*c) - low
        assert phase % 5 == explicit % 5
        yield R, B, z, phase


def check():
    table = raw_table()
    # Precompute the two positive Fourier exponents for each monomial.
    ft = {(c, r, z, b, a): [(m, (a*u+b*v) % 5) for u,v,m in rows]
          for (c,r,z),rows in table.items() for b,a in product(F, repeat=2)}
    # Independently group the joint (r,b) values by the physically measured
    # quotient, preserving the longitudinal digit. Include both pivot cases.
    lines = defaultdict(set)
    for c, a, R, B in product(F, repeat=4):
        if (c,a) == (0,0):
            continue
        t = R*pow(c, -1, 5) if c else -B*pow(a, -1, 5)
        r0, b0 = (R-t*c) % 5, (B+t*a) % 5
        h = (a*R+a*c+B*c) % 5
        assert h == (a*r0+a*c+b0*c) % 5
        if h:
            lines[c,a,r0,b0].add((R,B))
    assert len(lines) == 96 and all(len(group)==5 for group in lines.values())
    # Direct coarse measurement via the Fourier labels for comparison.
    inputs, outputs = Counter(), Counter()
    for (c,r,z,b,a), coeffs in ft.items():
        if (a*r+a*c+b*c) % 5:
            poly = defaultdict(zero)
            for monomial, phase in coeffs:
                poly[monomial][phase] += 1
            inputs[form_key({m: reduced(v) for m,v in poly.items()})] += 1
    assert sum(inputs.values()) == 2400
    records = live = 0
    balanced_mass = zero()
    for (c,a,r0,b0), representatives in lines.items():
        assert representatives == {((r0+d*c)%5, (b0-d*a)%5) for d in F}
        for r,b in representatives:
            for j,w in product(F, repeat=2):
                records += 1
                expected = None
                for t in F:
                    coeffs = defaultdict(zero)
                    for R,B,z,shift in trial_terms(c,r,b,a,j,w,t):
                        # Remove the predicted cubic so all five answers must agree.
                        for monomial,phase in ft[c,R,z,B,a]:
                            coeffs[monomial][(phase+shift-t**3)%5] += 1
                    canonical = {m: reduced(v) for m,v in coeffs.items() if any(reduced(v))}
                    if t == 0:
                        expected = canonical
                        live += bool(expected)
                    else:
                        assert expected == canonical
                outputs[form_key(expected)] += 1
                # Check all 30 one-site stabilizer inputs exactly, including
                # every full-support quadratic phase. The basis checks are
                # exactly the constant monomial coefficients.
                assert all((x,)*5 not in expected for x in F)
                # Rotations by all linear terms can be collected by total
                # degree-weight, and likewise for quadratic terms.
                groups = defaultdict(zero)
                for monomial, values in expected.items():
                    key = (sum(monomial)%5, sum(i*i for i in monomial)%5)
                    v = groups[key]
                    for i, weight in enumerate(values):
                        v[i] += weight
                assert all(not any(reduced(v)) for v in groups.values())
                # Evaluate on |0>+|1>. Restore the five coherent output digits.
                v = zero()
                for monomial, values in expected.items():
                    if max(monomial) <= 1:
                        for i,weight in enumerate(values):
                            v[i] += weight
                for i,q in enumerate(modulus_squared(v)):
                    balanced_mass[i] += 5*q
    # Two Fourier transforms give 1/D^2, the eigenprojector gives 1/25,
    # choosing a representative gives 1/5, normalized binaries give 1/32.
    denominator = 5**2 * 25 * 5 * 2**5
    assert reduced(balanced_mass) == (3*denominator//4,0,0,0)
    assert records == 12000 and live == 10400
    print(f"{len(lines)} accepted lines, {records} refined records, {live} nonzero polynomials")
    coeffs = compare_norms(outputs, inputs)
    assert coeffs == 1510
    print(f"all {coeffs} represented upper triangular probability coefficients agree")
    print("all cubic amplitudes, 30 stabilizer rejections and balanced probability 3/4 passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O.")
    check()
