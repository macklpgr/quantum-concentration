"""Check the coefficient of M^(-2) in B E[Q] at p=5 and p=7.

Group nonzero tuples by lambda_3 and count permutations with rank two
in G_lambda - P. Skip the identity matrix since its exact contribution
to B E[Q] is one. No permutation symmetries or floating point arithmetic.
"""
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

cayley = run_path(str(Path(__file__).with_name('protocol.py')))['cayley']


def rank_at_most_two(columns, perm, p):
    basis = {}
    for col, i in zip(columns, perm):
        u = list(col)
        u[i] = (u[i] - 1) % p
        for j, x in enumerate(u):
            if not x:
                continue
            if j in basis:
                for k in range(j, p):
                    u[k] = (u[k] - x * basis[j][k]) % p
            else:
                if len(basis) == 2:
                    return False
                inv = pow(x, -1, p)
                basis[j] = [a * inv % p for a in u]
                break
    assert len(basis) == 2
    return True


def counts(p):
    indices = range(3, p, 2)
    grouped = [0] * p
    for coeff in product(range(p), repeat=len(indices)):
        if not any(coeff):
            continue
        _, columns = cayley(p, dict(zip(indices, coeff)))
        grouped[coeff[0]] += sum(rank_at_most_two(columns, perm, p)
                                for perm in permutations(range(p)))
    return grouped


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for p, expected in [(5, [0]+[11]*4), (7, [6]+[0]*6)]:
        result = counts(p)
        assert result == expected, result
        print('p =', p, 'rank-two counts by lambda_3:', result,
              'leading coefficient:', result[0] - result[1])
