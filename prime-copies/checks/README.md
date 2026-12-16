# Verification scope

The [paper](../paper/main.pdf) proves the all-prime construction and uniform rate by hand. The ten-copy obstruction at 11 and 13 also uses an exhaustive computation. From the package root run `sh scripts/verify.sh`. To see the transcript directly, run `sh checks/run.sh` and compare with [expected.txt](expected.txt). Both use a single worker. The Python checks use assertions, the Lean development uses the pinned Std library and the exhaustive computation uses C++17 without external libraries.

## The ten-copy computation

[Section 6](../paper/finite.tex) reduces a hypothetical nonzero exact success map to a finite question. A witness for a subspace B of rank r is a symmetric homogeneous polynomial of degree r(p−1) with nonzero sum over B modulo p. Complementing the exponents passes to the orthogonal space. Multiplying by the (p−1)st power of the coordinate sum handles a possible extra, noncentered check. Both steps are needed before translating a result on centered isotropic spaces to the affine support of a general Choi vector.

A common Pauli direction is chosen separately for each site. The bases are fixed along a single nonzero path through the Choi vector. In the final affine support, the direction of the set of allowed next words is independent of the supported prefix. Since witness sums are unchanged by translation, summing over these fibers from the last site to the first would give a nonzero sum on the entire input support. Orbit divisibility forbids this. The proof of this implication is by hand and applies for every n.

[obstruction.cpp](obstruction.cpp) checks the remaining finite condition with k = 10 at 11 and 13. For each r = 2, 3, 4 it searches systematic generators [I | A] with zero row sums and AAᵀ = −I. Ranks zero and one are immediate. Higher ranks cannot occur in the nondegenerate centered space of dimension nine. The small cases at 5 and 7 require no computation.

To rerun just the finite part, use the following commands from the package root.

```sh
(
  set -eu
  work=$(mktemp -d)
  trap 'rm -f "$work/obstruction" && rmdir "$work"' EXIT
  c++ -std=c++17 -O3 -Wall -Wextra -pedantic checks/obstruction.cpp -o "$work/obstruction"
  "$work/obstruction"
)
```

The search keeps at least one representative up to permutations. It does not claim uniqueness. The completeness argument in Section 6.3 uses a minimum-weight first word, then the least row-major tail compatible with its sorted multiset. For the second row it suffices to check the weight of every difference with a multiple of the first. No comparison with alternative pivot pairs is used.

| Program output | Meaning |
| --- | --- |
| `prefixes` | Number of row prefixes accepted at each depth. The last number counts full matrices before the basis test. |
| `divisible` | Matrices for which p divides the number of independent r-subsets of columns. Others have witness Sₕʳ by equation (18), with h = p−1 and Sⱼ the jth power sum. |
| `minimal` | Among these, matrices whose first row really has minimum weight, checked against all projective words. |
| `last` | Largest index of the first successful witness among these matrices. Partitions of rh with parts in [3,h] are ordered decreasingly by their lists of parts. The product of their power sums is evaluated on one word per projective point, using leading nonzero coefficient one. The full sum differs by the unit p−1. |
| `failures` | Number left without a witness. Any failure aborts the run. |

All six failure counts were zero. At most the first seven partitions were needed. All determinants have magnitude at most 4!·12⁴ before reduction. There are at most 2,380 projective points. Products of values are reduced after each multiplication, and the counters use 64-bit integers. The program solves the linear row constraints by elimination and the last norm constraint by a quadratic equation, handling a zero leading coefficient. The versioned text of the algorithm, symmetry proof and counts are in the manuscript. This computation is separate from the binary-vector tests of cubic words.

### Repeating the enumeration a different way

The optional [second program](alternative.cpp) lists admissible single rows first, intersects the lists using dot products, then counts bases by square minors of the tail. It uses the same symmetry and minimum-weight reductions. A common omission in those reductions could survive both programs.

The [second transcript](alternative.txt) reports the single-row list size, then the prefix counts. Compare `div`, `full` and `zero` to `divisible`, `minimal` and `failures` in the [main transcript](expected.txt). All six rows agree in these fields and at every prefix length. There are 364,586,959 full matrices before the basis test, including repeat representatives. Of the 12,430,003 that reach the final witness search, none lacks a witness. The second program does not track the partition index.

Run this extra check from the package root.

```sh
(
  set -eu
  work=$(mktemp -d)
  trap 'rm -f "$work/check" "$work/out" && rmdir "$work"' EXIT
  c++ -std=c++17 -O3 checks/alternative.cpp -o "$work/check"
  "$work/check" > "$work/out"
  diff -u checks/alternative.txt "$work/out"
)
```


## The cancellation comparison in Lean

The four modules use only Std. The [runner](run.sh) rebuilds both imports with one worker in a fresh temporary directory and checks [Series.lean](Series.lean) against those exact objects. The fourteen printed axiom reports contain only propext, Classical.choice and Quot.sound. The [toolchain](../lean-toolchain) is pinned.

[Slope.lean](Slope.lean) treats the step before the logarithm. Its coefficients are indexed by 2s or 2s+1 and their scaled valuations are at least sj or sj+a respectively. Here j is the valuation scale, 3m = (p−1)j and the putative slope a satisfies 0 ≤ 2a < j. For any list of p coefficients with total degree 1 modulo p−1, `Group` assumes the grouped Fourier valuation is nonnegative, at least 4m−j at degree one and at least m−j at degree p. Under these hypotheses `Slope.first_isolation` proves that matching or beating the all-ones valuation pa+m−j requires every index to be one. The Fourier bounds and equality for the all-ones multiset are justified in the paper.

In [Compression.lean](Compression.lean), `digits` divides the original multiplicity k by p repeatedly, accumulating the remainders and the quotients separately. `digits_spec` proves that the digit sum plus (p−1) times the quotient sum is k. Counting factors of p in k! identifies the quotient sum with the unscaled factorial valuation in the paper. For any finite list of multiplicities and valuations strictly above the scale j, `compression` proves the exact cost decomposition and shows that the surcharge is zero precisely when no digits were discarded. `positive_single` covers the reduction of a nonlinear term to one factor. `tail_bound` proves the lower bound Kj/2 before division by p whenever every valuation is at least 3j/2.

[Cancellation.lean](Cancellation.lean) makes the comparison after digit reduction.

- Multiply indices and valuations by one common positive integer to clear denominators in the chosen finite extension of the p-adic field. In `Data`, j is the scaled value of 1, m the scaled value of (p−1)/3, and W the function d ↦ v(L_d)+m−d in scaled coordinates. The hypotheses `logs` are exactly the two bounds in the logarithm estimate. Unused indices and infinite weights may be assigned a sufficiently large finite sentinel. Only nonzero coefficients yield factors.
- A `Valid` atom has an input character d, a lifted variable exponent e and valuation u. It assumes the degree restriction modulo m, integrality of B and divisibility by p when e > d−m. The lemma `atom_bounds` proves both lower bounds and the additional slack off the leading exponent.
- A `Term` is a nonlinear monomial after replacing the multiplicities by their base-p digit sums. It uses the list of retained atoms, t for the reduced total exponent S*, and an extra cost for discarded digits. The proof only assumes t ≤ S, t ≤ 3m and t ≤ S−3m when S > 3m. With one retained atom the extra cost must be strictly positive. The function `grade` adds the d indices modulo 3m using representatives 1 through 3m.
- Given any least-weight index d, `Cubic.isolation` proves that either every nonlinear term in its character has strictly larger valuation than W(d), or W(2m) = 0, W(m) > 0 and the sole possible nonlinear term of nonpositive valuation at m has exactly two copies of the atom (2m,m,m), reduced exponent 2m and zero extra cost. The theorem does not assume the absence of ties.

[Series.lean](Series.lean) combines these checks. Its `Raw` data use the original multiplicities, with total at least two, the coefficient hypotheses just described, and both indices divisible by the common scale j. The relation 3m = (p−1)j is explicit. `retained_congruent` proves preservation of exponents modulo 3m, and `raw_to_term` constructs the reduced term and its cost. The main formal statement `Cubic.raw_isolation` proves the comparison directly for every such original monomial. In the square case it also proves that the original total multiplicity was two and the cost was zero.

The field embedding, analytic convergence, interpretation of the factorial and Fourier valuations, coefficient estimates used as inputs, actual nonzero square coefficient and passage from dominance to nonvanishing are proved in the text. The formal theorem concerns the arithmetic of weights. It makes no assertion about the circuit or general quantum states on its own.

## Review scope

AI review of the earlier argument identified two points about Section 3. The logarithm can lose roots of unity. Only product ratios inside the inversion disc are exponentiated, and the cost of the regrouped series is bounded. The half-degree estimate alone does not justify dividing the first coefficient by ω−1. Interpolation of the recovered p-th roots first supplies the missing integrality.

A shortened decoding argument had omitted the invariant NL ⊆ L, essential to preserving both logical labels under a representative shift. Section 2 uses this invariant and [protocol.py](protocol.py) checks both labels, the cubic coefficient and the linear correction at nine sampled stops. For the streaming update a different check cancels a long first stop by adding a second site before selecting the prescribed cubic at a third.

The all-prime converse arguments, finite-to-arbitrary-block reduction and enumeration filters received internal mathematical scrutiny. This revision drops the second-pivot shortcut used in the original search. The resulting larger counts include repeated representatives. The supplied checker is the one required to reproduce the proof. Agreement cannot settle the completeness of the mathematical reduction or certify historical priority.

## Independent finite checks

| Program | Checked | Boundary |
| --- | --- | --- |
| [protocol.py](protocol.py) | Differentiation via the finite logarithm of the shift, adaptive reduction at sampled phase points, stopping dimensions, decoded Weyl signs and Cayley actions for p = 5, 7, 11, 13, 19. At 5 it also compares the shear and sign on all 3,125 one-site transformed labels. | Tracks phase points and finite matrices. It does not simulate input amplitudes. |
| [instrument.py](instrument.py) | Generates the measurement sequence from readout exponents. It recovers branch probabilities, checks every output amplitude for selected binary inputs, including an entangled two-site example, and verifies every Bell correction on a logical basis. | Single records give lower bounds on total probability. A physical implementation must provide the Pauli and Bell callbacks. |
| [binary.py](binary.py) | Counts the entire success probability for the equal superposition of two basis states at 5, 7, 11 and 13 using divided moments and, separately, cyclic autocorrelations. At 5 and 11 it also computes the polynomial for arbitrary amplitudes. | Uses the formula for the projector. These counts concern one input family. |
| [words.py](words.py) | Reduced Fourier sums and interpolation through p = 79. Direct cubic-word tests on all nonzero binary amplitude vectors, quadratic phases and nonzero higher monomial phases at 5, 7, 11, 13 | A nonzero finite-field residue certifies nonvanishing over the complex numbers. Vanishing of a residue alone has no converse. |
| [extra.py](extra.py) | Three-site streaming updates at 5, 7, 11, 13, all 80,364 complementary monomial identities on subspaces of F₅³ and F₅⁴ at the required degrees, and the growth inequality on 568 combinations of flags and permutations. | Uses lifted labels for comparison and flags of commuting shifts. It does not exhaust adaptive protocols. |
| [converse.py](converse.py) | Affine functions on the three-cube, the four-variable face bound at five primes, two-offset counts for eight examples at 11 and 13, and the moved-space calculation for all permutations through seven letters over the field of order 11 | Checks ingredients of the two converses. It does not enumerate stabilizer protocols. |

For the cubic-word tests zeta is sent to a primitive p-th root modulo a prime congruent to 1 modulo p. At primes congruent to 1 modulo 3 each frequency is tested directly. At primes congruent to 2 modulo 3 any detected frequency suffices because cubing is bijective. The computations use small matrices and scalar products throughout.

## Checking the Haar bias at five and seven

Section 7 proves the mean and variance bounds by hand. Run `python3 -I -B -S checks/haar_bias.py` from the package root to check the leading coefficients independently of the classification of permutations.

For each prime, loop over all tuples λ indexed by 3, 5, …, p−2 except the all-zero tuple. For each tuple construct the columns of G from the derivative matrix and try every permutation σ. Subtract the coordinate vector at σ(i) from column i. Count matrices of rank two over the prime field by λ₃. A third pivot allows immediate rejection. No symmetry reduction is used.

| p | Nonidentity tuples × permutations | Rank-two counts in order from λ₃ = 0 | Leading coefficient in B E[Q] − 1 at order M⁻² |
| --- | ---: | --- | ---: |
| 5 | 4 × 120 | 0, 11, 11, 11, 11 | −11 |
| 7 | 48 × 5,040 | 6, 0, 0, 0, 0, 0, 0 | 6 |

The identity tuple contributes exactly one to BQ before averaging. For both rows the counts at nonzero indices are equal, so the character-weighted sum is the zero bin minus any nonzero bin. Section 7.2 proves the coefficient p−1 for all primes from seven onwards. This check shares the matrix builder from [protocol.py](protocol.py). It does not check the two-block variance argument.

## An exact record at 11

Run `python3 -I -B -S checks/instrument.py --trace-11` from the release root. The example uses eleven copies of (|0⟩ + |1⟩)/√2 and requests κ = 1. The readouts are

```text
0 0 0 0 0 0 0 3 1 9
```

The corrected exponents at labels 0 through 10 are

```text
2 3 10 7 0 6 9 4 8 5 1
```

Subtract the common 2 to get t³ modulo 11. The probability of this one record is 1/(2¹¹·11⁸). The instrument accepts other records too.

The controller knows only p, n, κ and the readings supplied to it. It solves the current linear constraints anew at each step, choosing a label a orthogonal to L, to N applied to L⊥, and to Nv. It returns either rejection or the displacement, zero-syndrome checks, logical Weyl pair and final phase correction. This specifies what a Clifford decoder must do.

To test a branch, the example supplies a reproducible set of readouts. It then calculates their joint amplitude independently. This is a conditional calculation, not a model that samples quantum probabilities by drawing classical phase points. The stabilizer of the logical origin projects to a displacement space of rank r. On a displacement x with lifted momentum y, the origin has amplitude p^(−r/2) times ω^(y·x/2). The test applies the two Weyl displacements to each supported binary word and takes the inner product with this origin. It sums exactly by keeping a histogram of exponents for each logical label. Each example here has one surviving word per label, so the squared norm of the record is p/(2^p·p^r). The two-site example uses (|00⟩ + |11⟩)/√2. Only 2^p words are needed for these inputs.

## Producing a physical output

`execute(p, n, kappa, read, displace, prepare_bell)` needs three operations. The label for the current register consists of all position displacements followed by all momentum displacements, with the p copies consecutive within each site.

1. `read(label)` measures the Weyl operator of that label and returns its eigenvalue exponent.
2. `displace(label)` applies the Weyl operator.
3. `prepare_bell()` appends sites B and C in the state ∑ₛ |s,s⟩/√p.

The function returns false on rejection. On acceptance, after shifting the code to zero syndrome, it measures the commuting pair D(X) ⊗ X_B and D(Z) ⊗ Z_B⁻¹. Here X and Z in D are the logical labels from the paper. The outcomes a and b select the normalized joint eigenvector

    ∑ₜ ω^(−at) |t_L⟩ |t−b⟩ / √p.

Its bra transfers a logical basis vector |t_L⟩ to ω^(at) |t−b⟩/p on C. If the required linear correction is z = m₁(v)/2, applying D(b,z−a) leaves ω^(zt) |t⟩ up to a common scalar. The function returns true and only C is kept. Each Bell outcome has conditional probability 1/p². The trace uses (a,b) = (1,2) as an example. The ten-readout probability quoted above sums over all Bell outcomes. The successful trace thus uses 12 Pauli readings. In general this implementation uses pn−1 syndrome readings and two Bell readings on success. The direct Clifford decoder in Theorem 1 needs no Bell transfer.

### Accepting a full cube class

By default, the controller uses the single sector c = 6κ. With `pool=True`, the controller and `execute` accept a two-dimensional stop with nonzero observed c exactly when c s³ = 6κ has a solution s. For p ≡ 1 modulo 3 this admits one of the three nonzero cube classes. They use logical labels sX and Z/s and correction sz. This replaces the old coordinate by t = sr, so the corrected exponent is κr³. All earlier measurements stay the same. The tests replay a coefficient-one record against every target at 5, 7, 11 and 13, verify the rescaled frame and check the amplitudes and Bell outcomes directly for the target −1. A zero record is also checked for rejection before any final operations.

## Total probability at 11

The trace above follows one branch. Run `python3 -I -B -S checks/binary.py` for the total over all branches of the same instrument, without the optional rescaling among coefficients. For the same input the answer is **89/1,362,944** for every nonzero κ. At 11 all ten nonzero coefficients are cubes, so the pooled probability for this input is ten times that amount, **445/681,472**. At five the corresponding figures are 3/16 and 3/4.

Write x and y for binary words of length p. The success projector in the paper gives a count H[j] of triples (x,y,λ) with y = G_λ x and 3λ₃ = j. Omit constant x, whose contributions cancel upon summing over λ₃. The probability is

    ∑ⱼ H[j] ω^(κj) / (2^p B).

At 11 the two methods below give H[0] = 2090 and H[j] = 132 for each j ≠ 0. Thus the numerator is 2090 − 132 = 1958. For other primes the transcript gives the full histogram and either an exact rational answer or a rigorous interval. The interval follows by subtracting the same integer from every bin, then bounding all nonconstant terms by their absolute values.

**Divided moments.** Write Mᵣ(x) = ∑ᵢ iʳ xᵢ / r! in the field for 0 ≤ r < p. These moments determine x, and skewness gives Mᵣ(Nx) = −Mᵣ₋₁(x) with the missing moment zero. The equation 2(y−x) = E_λ(x+y) implies equal moments of orders 0, 1 and 2. In particular the two nonconstant binary words have the same weight k. In increasing order of r solve

    2(Mᵣ(x)−Mᵣ(y)) = ∑_{odd j, 3 ≤ j ≤ r} λⱼ Mᵣ₋ⱼ(x+y).

For odd r the new coefficient has multiplier 2k ≠ 0. For even r check consistency. At 11 only 6,490 ordered pairs share the first three moments.

**Cyclic autocorrelations.** A second method groups by the first moment and all sums ∑ᵢ xᵢ xᵢ₊ₛ. To see sufficiency, work modulo uᵖ and put X(u) = ∑ᵣ Mᵣ(x) uʳ, and similarly Y. Equality of these correlations is equivalent to X(u)X(−u) = Y(u)Y(−u), by expanding in the basis of truncated exponentials exp(su). Their independence follows from the same Vandermonde matrix as for the moments. The zero-shift correlation fixes k, so X+Y is a unit. The quotient 2(X−Y)/(X+Y) is odd and its linear coefficient vanishes. Its coefficients are exactly the λⱼ above. Conversely any solution has these correlations by orthogonality and commutation with the cyclic shift. The second count needs only 3λ₃ = ∑ᵢ i³(xᵢ−yᵢ)/(2k) after grouping.

### Unequal amplitudes

For α|0⟩ + β|1⟩ with |α|² + |β|² = 1, put u = |β|² and a = u(1−u). Both methods count the same pairs at each weight k. Since x and y have equal weight, the contribution of their amplitudes is uᵏ(1−u)^(p−k), independent of relative phase.

Complementing both words preserves λ because G fixes the all-ones word. This pairs weights k and p−k. For nonzero d, moving the entry at di to i in both words multiplies the r-th moments by d^(−r) and the bin label by d^(−3). At 11 cubing is bijective, so all ten nonzero bins agree at each weight.

Pairing complementary weights introduces aᵏ times Hₚ₋₂ₖ, where Hᵣ = uʳ + (1−u)ʳ satisfies H₀ = 2, H₁ = 1 and Hᵣ = Hᵣ₋₁ − aHᵣ₋₂. Here Hᵣ denotes this polynomial, separate from the bin count H[j] above.

At 11, subtracting the common nonzero-frequency count from the zero bin gives 11, 55, 154, 308 and 451 at weights 1 through 5. The resulting single-sector probability is

    (a − 4a² + 6a³ − 2a⁴ + a⁵) / 1331.

The derivative of the numerator is (1−4a)² + 2a²(1−4a) + 5a⁴, positive on [0,1/4]. Thus equal amplitudes in modulus maximize this decoder's probability within the two-symbol family. At five the corresponding polynomial is a − a².
