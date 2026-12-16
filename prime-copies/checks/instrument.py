"""Reference controller and a direct exact test of successful output amplitudes.

controller(p, n, kappa, read) calls read(label) for each Weyl measurement,
in order. Each label is (q,r) concatenated, with the p copy indices fastest
within each physical site. Return the integer exponent of the measured
eigenvalue. The controller never uses the unknown amplitudes.

None means reject. Otherwise apply D(shift), decode the zero-syndrome code
with its displayed logical Weyl pair and multiply amplitude t by omega**(z*t).
execute() implements that decoding using a fresh Bell pair and Pauli callbacks.
Set pool=True to accept every coefficient convertible to kappa by rescaling.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import isqrt


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def dual(x):
    # dual(x) . y = [x,y]
    h = len(x)//2
    return list(x[h:]) + [-a for a in x[:h]]


def axpy(x, a, y, p):
    return [(u+a*v) % p for u, v in zip(x, y)]


def derivative(x, p):
    return [sum(pow(i-j, p-2, p)*x[h+j] for j in range(p)) % p
            for h in range(0, len(x), p) for i in range(p)]


def eliminate(rows, width, p):
    """RREF, pivoting only on the first width columns."""
    out = {}
    for row in rows:
        v = list(row)
        for j, b in out.items():
            if v[j] % p:
                v = axpy(v, -v[j], b, p)
        j = next((i for i in range(width) if v[i] % p), None)
        if j is not None:
            c = pow(v[j], -1, p)
            v = [c*a % p for a in v]
            for k, b in out.items():
                if b[j]:
                    out[k] = axpy(b, -b[j], v, p)
            out[j] = v
    return out


def perpendicular(rows, size, p):
    reduced = eliminate([dual(x) for x in rows], size, p)
    for j in range(size):
        if j not in reduced:
            x = [0]*size
            x[j] = 1
            for k, b in reduced.items():
                x[k] = -b[j] % p
            yield x


def representative(L, values, size, p):
    rows = [dual(x)+[s] for x, s in zip(L, values)]
    reduced = eliminate(rows, size, p)
    assert len(reduced) == len(L)
    v = [0]*size
    for j, row in reduced.items():
        v[j] = row[-1]
    assert [dot(dual(x), v) % p for x in L] == values
    return v


@dataclass
class Success:
    checks: list
    shift: list
    X: list
    Z: list
    z: int


def controller(p, n, kappa, read, *, pool=False):
    if p < 5 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError("p must be a prime at least five")
    if n < 1 or kappa % p == 0:
        raise ValueError("n must be positive and kappa nonzero modulo p")
    size = 2*n*p
    L, values = [], []
    while True:
        v = representative(L, values, size, p)
        X = derivative(v, p)
        basis = list(perpendicular(L, size, p))
        # Orthogonality to N(L^perp) is equivalent to Na in L.
        constraints = L + [derivative(b, p) for b in basis] + [X]
        new = next((a for a in perpendicular(constraints, size, p)
                    if len(eliminate(L+[a], size, p)) > len(L)), None)
        if new is None:
            break
        assert all(dot(dual(new), b) % p == 0 for b in L)
        values.append(int(read(tuple(new))) % p)
        L.append(new)
    NX = derivative(X, p)
    c = dot(dual(NX), X) % p
    if len(L) != n*p-1 or not c:
        return None
    # Use the old logical coordinate t=s*r. This does not change the
    # measured Pauli labels or the origin of the logical code.
    scales = range(1, p) if pool else (1,)
    s = next((u for u in scales if (c*u**3-6*kappa) % p == 0), None)
    if s is None:
        return None
    X = [s*a % p for a in X]
    Z = [a*pow(s*c, -1, p) % p for a in NX]
    correction = dot(dual(v), X)*pow(2, -1, p) % p
    return Success(L, [-a % p for a in v], X, Z, correction)


def teleport(branch, p, read, displace, prepare_bell):
    """Transfer the corrected logical state to the last appended site."""
    displace(tuple(branch.shift))
    prepare_bell()  # Append B,C in sum_s |s>|s>/sqrt(p).
    width = len(branch.X)//2

    def extend(x, q, r):
        return tuple(x[:width]+[q, 0]+x[width:]+[r, 0])

    a = int(read(extend(branch.X, 1, 0))) % p
    b = int(read(extend(branch.Z, 0, p-1))) % p
    zeros = [0]*(width+1)
    displace(tuple(zeros+[b]+zeros+[(branch.z-a) % p]))


def execute(p, n, kappa, read, displace, prepare_bell, *, pool=False):
    """Use read(label), displace(label) and prepare_bell() on a register.

    read measures D(label) and returns its eigenvalue exponent.
    displace applies D(label). Both labels cover the current register.
    prepare_bell appends two fresh sites. If True, keep only the last site.
    """
    branch = controller(p, n, kappa, read, pool=pool)
    if branch is None:
        return False
    teleport(branch, p, read, displace, prepare_bell)
    return True


def check_teleport(branch, p):
    """Check every Bell outcome on a whole logical basis with relative phases."""
    width = len(branch.X)//2
    half = pow(2, -1, p)
    for a, b in product(range(p), repeat=2):
        outcomes = iter((a, b))
        events = []

        def read(label):
            events.append(("read", label))
            return next(outcomes)

        teleport(branch, p, read, lambda x: events.append(("move", x)),
                 lambda: events.append(("pair", ())))
        assert [e[0] for e in events] == ["move", "pair", "read", "read", "move"]
        assert events[0][1] == tuple(branch.shift)
        A, B, C = [e[1] for e in events[2:]]
        assert dot(dual(A), B) % p == 0
        assert len(C) == len(A) == len(B) == 2*(width+2)
        assert all(x == 0 for j, x in enumerate(C)
                   if j not in (width+1, 2*width+3))
        q, r = C[width+1], C[-1]
        global_phase = None
        for t in range(p):
            # Verify that the proposed Bell bra is the conjugate of an
            # eigenket for both of the Pauli labels actually measured.
            s = (t-b) % p
            for op, val in ((A, a), (B, b)):
                v = list(op[:width]+op[width+2:-2])
                x = dot(dual(branch.Z), v) % p
                z = dot(dual(v), branch.X) % p
                assert v == [(x*i+z*j) % p for i, j in zip(branch.X, branch.Z)]
                assert op[width+1] == op[-1] == 0
                y, w = op[width], op[-2]
                assert (t+x-s-y) % p == b
                phase = -a*t+z*(t+half*x)+w*(s+half*y)
                assert (phase-val+a*(t+x)) % p == 0
            # Projection leaves |s> on C with the conjugate phase a*t.
            assert (s+q) % p == t
            offset = (a*t+r*(s+half*q)-branch.z*t) % p
            if global_phase is None:
                global_phase = offset
            assert offset == global_phase


def binary_amplitudes(branch, p, n):
    """Return phase histograms of each decoded amplitude, before comparison.

    The unnormalized binary input has coefficient one on each binary word.
    A logical amplitude is a sum of p-th roots divided by sqrt(p**rank).
    """
    width = p*n
    S = branch.checks + [branch.Z]
    assert len(S) == width and len(eliminate(S, 2*width, p)) == width
    assert all(dot(dual(x), y) % p == 0 for x in S for y in S)
    assert dot(dual(branch.Z), branch.X) % p == 1
    assert all(dot(dual(a), branch.X) % p == 0 for a in branch.checks)
    # Row-reduce the displacement labels keeping the momentum halves.
    # The diagonal stabilizers describe the orthogonal complement of the
    # projected row space, so this suffices to recover the origin vector.
    rows = eliminate(S, width, p)
    half = pow(2, -1, p)

    def apply(x, a):
        y = axpy(x, 1, a[:width], p)
        return y, half*dot(a[width:], [i+j for i, j in zip(x, y)])

    def origin(x):
        # For a supported x, choose a lift (x,r) in S and compute r.x/2.
        v = list(x)+[0]*width
        for j, b in rows.items():
            if v[j]:
                v = axpy(v, -v[j], b, p)
        if any(v[:width]):
            return None
        return -half*dot(v[width:], x)

    shifted = [apply(list(y)*n, branch.shift) for y in product(range(2), repeat=p)]
    out = []
    for t in range(p):
        minus = [-t*c % p for c in branch.X]
        hist = [0]*p
        for x, u in shifted:
            y, v = apply(x, minus)
            w = origin(y)
            if w is not None:
                hist[(u+v-w+branch.z*t) % p] += 1
        out.append(hist)
    return out, len(rows)


def example(p, kappa, n=1, verbose=False):
    # Prescribe a record, not a hidden-variable simulation of a quantum
    # measurement. The amplitude calculation below proves this record occurs.
    point = ([1]+[0]*(p-1))*n
    point += [(-kappa*pow(2, -1, p)*t**3) % p for t in range(p)] + [0]*(p*(n-1))
    values = []
    def read(label):
        val = dot(dual(label), point) % p
        values.append(val)
        if verbose:
            print("measure", label, "record", val)
        return val
    branch = controller(p, n, kappa, read)
    assert branch is not None
    check_teleport(branch, p)
    out, rank = binary_amplitudes(branch, p, n)
    assert all(sum(hist) == 1 for hist in out)
    phases = [hist.index(1) for hist in out]
    assert all((phase-phases[0]-kappa*t**3) % p == 0
               for t, phase in enumerate(phases))
    print(f'p={p:2}, n={n}, kappa={kappa}: readouts {values}')
    print(f'  corrected exponents {phases}, support rank {rank}')
    print("  exact record probability", Fraction(p, (2**p)*(p**rank)))
    print(f"  verified all {p*p} Bell corrections")
    if verbose:
        print(branch)
        print("Bell readouts below are an example conditional on the record.")
        outcomes = iter(values + [1, 2])
        def replay(label):
            value = next(outcomes)
            if len(label) > 2*p*n:
                print("Bell measurement", label, "record", value)
            return value
        assert execute(p, n, kappa, replay, lambda x: print("displace", x),
                       lambda: print("append Bell pair"))
        assert next(outcomes, None) is None
        print("Keep the last site.")


def pooled_test(p):
    """Use the same readouts to request every cubic coefficient in turn."""
    point = [1]+[0]*(p-1) + [(-pow(2, -1, p)*t**3) % p for t in range(p)]
    record = []

    def record_measurement(label):
        val = dot(dual(label), point) % p
        record.append((label, val))
        return val

    initial = controller(p, 1, 1, record_measurement)
    assert initial is not None
    accepted = []
    for kappa in range(1, p):
        readings = iter(record)

        def replay(label):
            expected, value = next(readings)
            assert label == expected
            return value

        branch = controller(p, 1, kappa, replay, pool=True)
        assert next(readings, None) is None
        if branch is None:
            continue
        accepted.append(kappa)
        # A complete check of the logical basis change, including z.
        j = next(j for j, a in enumerate(initial.X) if a)
        s = branch.X[j]*pow(initial.X[j], -1, p) % p
        assert branch.shift == initial.shift and branch.checks == initial.checks
        assert branch.X == [s*x % p for x in initial.X]
        assert initial.Z == [s*x % p for x in branch.Z]
        assert branch.z == s*initial.z % p
        for t in range(p):
            exponent = (s*t)**3 - initial.z*s*t + branch.z*t
            assert (exponent-kappa*t**3) % p == 0
        if kappa == p-1:
            check_teleport(branch, p)
            amplitudes, _ = binary_amplitudes(branch, p, 1)
            assert all(sum(hist) == 1 for hist in amplitudes)
            phase = amplitudes[0].index(1)
            assert all((hist.index(1)-phase+t**3) % p == 0
                       for t, hist in enumerate(amplitudes))
    assert accepted == sorted({pow(u, 3, p) for u in range(1, p)})
    # The zero readouts must reject before any Bell or displacement call.
    def unexpected(*args):
        raise AssertionError("A rejected record reached the decoding stage")
    assert not execute(p, 1, 1, lambda _: 0, unexpected, unexpected, pool=True)
    print(f"p={p:2}  pooled readout with original coefficient 1  outputs {accepted}")


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    if sys.argv[1:] == ["--trace-11"]:
        example(11, 1, verbose=True)
    elif sys.argv[1:]:
        raise SystemExit("Usage: python3 instrument.py [--trace-11]")
    else:
        for prime, k in ((5, 1), (7, 1), (7, 2), (7, 3), (11, 1),
                         (13, 1), (13, 2), (13, 4)):
            example(prime, k)
        example(11, 1, 2)
        for prime in (5, 7, 11, 13):
            pooled_test(prime)
