"""Directly enumerate the terms of total excitation degree at most five.

Normalize the amplitude at zero to sqrt(1-delta) and each of the
other four amplitudes to +/-sqrt(delta)/2.  For a word of weight j
mapped to weight k, its term in the shear expectation has total
degree j+k in sqrt(delta) and a factor (1-delta)^((10-j-k)/2).
"""
from collections import Counter
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def shear(x):
    total = sum(x)
    moment = sum(i * t for i, t in enumerate(x))
    return tuple((v + i * total - moment) % 5 for i, v in enumerate(x))


def nonzero(x):
    return tuple(sorted(t for t in x if t))


terms = Counter()
for x in product(range(5), repeat=5):
    a, b = nonzero(x), nonzero(shear(x))
    if len(a) + len(b) <= 5:
        terms[a, b] += 1

predicted = Counter({((), ()): 1})
for v in range(1, 5):
    pair = nonzero((v, 2 * v % 5))
    repeated = (v, v)
    triple = nonzero((2 * v % 5, 2 * v % 5, 3 * v % 5))
    predicted[pair, pair] += 5
    predicted[repeated, triple] += 5
    predicted[triple, repeated] += 5
assert terms == predicted

for sign in (1, -1):
    totals = Counter()
    for (a, b), count in terms.items():
        degree = len(a) + len(b)
        totals[degree] += count * Fraction(sign, 2) ** degree
    # The vacuum term (1-delta)^5 contributes -5 delta + 10 delta^2.
    scale = Fraction(-4, 5)
    half = scale * totals[5]
    assert scale * (10 + totals[4]) == -9
    assert half == -sign
    print(f"sign {sign:+d}: P = 4 delta - 9 delta^2 {int(half):+d} delta^(5/2) + O(delta^3)")

# A separate two-site check of the signed conic example in Section 7.
points = {(x, y) for x in range(5) for y in range(5) if (x*x + 2*y*y) % 5 == 1}
assert len(points) == 6
survivors = Counter()
for word in product(points, repeat=5):
    image = tuple(zip(*(shear(x) for x in zip(*word))))
    if set(image) <= points:
        hits = Counter(word + image)
        survivors[tuple(sorted(hits.values()))] += 1
assert survivors == {(10,): 6, (1, 1, 1, 1, 3, 3): 60}
overlap = Fraction(6 - 60, 6**5)
assert Fraction(4, 5) * (1 - overlap) == Fraction(29, 36)
print("Two-site example: 6 constant words and 60 negative terms give P = 29/36.")
