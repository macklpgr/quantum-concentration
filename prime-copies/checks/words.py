"""Exact cubic-word checks. Run with Python 3.10+ and assertions enabled.

A nonzero residue of an unnormalized cyclotomic integer certifies
nonvanishing over C. These checks do not require the logarithm argument.
"""
from math import comb, isqrt, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def interpolation(p):
    """Check reduced coefficients of the Teichmuller expansions."""
    h = p-1
    F = range(p)
    for j in range(1, p):
        vals = [sum(comb(t, k)*pow(t, j, p) for t in F) % p for k in F]
        assert next(i for i, v in enumerate(vals) if v) == h-j
    if p % 3 == 2:
        f = [(t**3-t) % p for t in F]
        assert len(set(f)) < p and len({pow(i, 3, p) for i in F}) == p
        return
    m = h//3
    # Compute lifts modulo p^2 without using a symbolic finite-field library.
    mod = p*p
    lift = [pow(t, p, mod) for t in F]
    assert all(pow(u, p, mod) == u for u in lift)
    inv_h = pow(h, -1, mod)
    for d in range(1, p):
        T = [sum(pow(lift[(t+i**3) % p], d, mod) for i in F) % mod for t in F]
        for e in range(1, p):
            B = sum((T[t]-T[0])*pow(lift[t], h-e, mod)
                    for t in range(1, p))*inv_h % mod
            if (d-e) % m:
                assert B == 0
            if e > d-m:
                assert B % p == 0
            if e == d-m:
                assert B % p == -comb(d, m) % p != 0
    vals = [sum(comb((i**3) % p, k) for i in F) % p for k in F]
    assert next(i for i, v in enumerate(vals) if v) == m
    vals = [sum(comb(t, k)*prod(t+i**3 for i in F) for t in F) % p
            for k in F]
    assert next(i for i, v in enumerate(vals) if v) == m-1


def packets(p):
    F = range(p)
    ell = next(k*p+1 for k in range(2, 1000, 2) if prime(k*p+1))
    zeta = next(z for z in range(2, ell) if pow(z, p, ell) == 1)
    wt = [pow(zeta, i, ell) for i in F]
    chirp = [[[wt[(a*y*y+t*y) % p] for y in F] for t in F] for a in F]
    f = [(i**3-int(p % 3 == 2)*i) % p for i in F]
    words = [[[(A*(t+v)) % p for v in f] for t in F] for A in range(1, p)]
    phases = [[wt[b*t % p] for t in F] for b in F]

    def test(x, should_detect):
        pending = set(range(1, p))
        for mat in chirp:
            z = [sum(x[i]*row[i] for i in F) % ell for row in mat]
            for block in words:
                G = [prod(z[i] for i in w) % ell for w in block]
                pending = {b for b in pending if sum(
                    phases[b][t]*G[t] for t in F) % ell == 0}
                if not pending or (p % 3 == 2 and len(pending) < p-1):
                    assert should_detect, (p, x, pending)
                    return
        assert not should_detect and len(pending) == p-1, (p, x, pending)

    # All nonzero binary amplitude vectors, not a loop over p^p words.
    for mask in range(1, 1 << p):
        test([(mask >> j) & 1 for j in F], 1 < mask.bit_count() < p)
    for a in F:
        for b in F:
            test([wt[(a*j*j+b*j) % p] for j in F], False)
    for k in range(3, p):
        for a in range(1, p):
            test([wt[a*pow(j, k, p) % p] for j in F], True)
    print(f'p={p:2}, root {zeta} mod {ell}: binary {(1<<p)-1}, '
          f'quadratic phases {p*p}, higher monomial phases {(p-3)*(p-1)}')


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    primes = [p for p in range(5, 80) if prime(p)]
    for p in primes:
        interpolation(p)
    print("Reduced Fourier and interpolation checks:", *primes)
    for p in (5, 7, 11, 13):
        packets(p)

