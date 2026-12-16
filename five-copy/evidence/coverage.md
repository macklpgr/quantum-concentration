# Verification and scope

[Paper](../paper/main.pdf) · [Reproduction commands](../README.md) · [Lean replay](lean.txt) · [Finite checks](finite.txt)

## What the proofs establish

| Claim | Proof and assumptions | Additional checks |
|---|---|---|
| A. Uniform concentration | Section 2 constructs a linear-size instrument. Section 3 proves 9/20 by a noncommuting-line estimate and collision argument. The upper slope 4 and both extreme second-order coefficients 8 and 9 are attained. | Lean verifies the amplitude arrays, a lower coefficient of 2/5, both upper bounds and the sharp slope 4. Gate implementation, 9/20 and the second-order formula are hand proofs. |
| B. Fewer copies | Section 4 passes to a closed cone of Choi matrices, forces zero-sum checks and restricts all four copies to a common code. A surviving row prevents the final restriction from killing the symmetric space. Exactness on a set of positive Haar measure suffices, including any nonempty open set. | The affine-support and finite counts test steps in the hand proof. The argument requires only the success Choi condition. |
| C. One-site success effects | Section 5 classifies two relative checks and decodes the target. Twenty phase-space points per frequency bound the sum of the weights of the productive codes. The five frequencies in 24 sectors give independent parameters. | Exact checks cover the relative tables, mode phases and symbol incidences. The reduction to those tables, the failure condition, attainability and uniqueness are hand proofs. |
| Largest one-site yield | The 20-square identity in Proposition 5.2 uses one finite integer comparison. Its upper bound for other instruments relies on C. | Two independent expansions check all 15,876 coefficients. |
| D. Two sites and beyond | Section 6 changes the copy order on one collective sector using differences of the second digit. The resulting projected vector has cyclic symmetry. Only the test in that sector changes. | A hand count gives the strict gain. Exact programs check the input, the cases, the Fourier recurrence and the gain. |
| Haar-random blocks | Section 7 counts fixed words and bounds ranks of two-block differences. The averaging is over normalized complex pure states, for the decoder of A. | Finite-field elimination checks both moments and yields the additional constants below. |

The proofs use the usual finite-dimensional Born rule and tensor products. The allowed readouts are spectral projections for the individual eigenvalues of a Pauli. A classical controller uses past records and fresh randomness. Each step uses finite registers. Only success on a finite record counts. The two limiting outcomes have unnormalized Choi matrices in the closed cones of stabilizer mixtures, discarding outputs on failure. Exactness passes to each term of a finite decomposition by positivity. The phase-point proof of C needs nonnegative symbols for the complementary effect. Positive semidefiniteness alone does not give this property.

Theorem C compares **compressions** to the symmetric space. It identifies neither the implementing instrument nor its action on the complementary subspace. For a block of several sites, a single logical site encoded by a Clifford with stabilizer ancillas remains a family on which P is optimal. D concerns more general inputs. The improvement in (27) is for the unmixed modification. The equal mixture in the proof halves the improvement and preserves a positive linear guarantee.

## Lean interface

The declarations are in namespace `Five`. [FiveMain.lean](../formal/FiveMain.lean) states `five_copy`, `born_sharp`, `cubic_energy`, `nonzero_example` and `fixed_share`.

* [FiveFidelity](../formal/FiveFidelity.lean) defines stabilizer rays as nonzero common Weyl eigenvectors of a self-orthogonal label set equal to its symplectic orthogonal. The supremum uses squared overlaps divided by the witness energy. This is the paper's maximum because there are finitely many rays.
* [FiveDecoder](../formal/FiveDecoder.lean) and [FiveBranches](../formal/FiveBranches.lean) use the order `(c,r₀,w,b₀,a)` followed by the Pauli exponent `j` and output digit `t`. The array is zero on rejected labels. The success amplitude omits the common scalar 1/(5√5 D). Its square is restored by the denominator 125 D² in `outputMass`. The formal cubic is unnormalized and has squared norm 5. Factorization includes zero records.
* [FiveLower](../formal/FiveLower.lean) proves the lower bound with coefficient 2/5. [FiveCollision](../formal/FiveCollision.lean) uses a rational weighted Cauchy estimate to prove the same 3/7 threshold as the paper. [FivePower](../formal/FivePower.lean) takes the supremum in the fifth-power upper bound.
* [FiveTrace](../formal/FiveTrace.lean), [FiveAtoms](../formal/FiveAtoms.lean) and [FiveSlope](../formal/FiveSlope.lean) transport the shear overlap to a stabilizer Weyl frame. This proves the slope bound without assuming a circuit for the change of reference basis. [FiveSharp](../formal/FiveSharp.lean) constructs a normalized one-site counterexample to each smaller coefficient.
* [FiveOutcome](../formal/FiveOutcome.lean) checks the matrix cube giving the shear, the field identity relating h = −3κ to −2h = κ and the P/4 mass of each nonzero score on identical copies. The last check alone cannot distinguish the two Fourier signs. Section 1 derives the Cayley transform and the eigenvalue sign by hand. It then identifies the pooled acceptance effect on arbitrary five-register inputs from the companion's formula. The comparison is of effects only. Neither circuit implementation is formalized.

## Scope of the finite checks

* [Circuit](../checks/circuit.py) starts from all ordered one-site words, retaining symbolic amplitudes. It tests 12,000 refined records, the full Born polynomial, all 30 stabilizer rays and the balanced example.
* [Entangled input](../checks/entangled.py) starts with a Schmidt-rank-two input, sums every Fourier label and follows three choices of the measured pair through all origins and Pauli outcomes. The 67,500 visited records include 4,000 zero records.
* [Supports](../checks/supports.py) checks all 41,056 affine supports in four coordinates. It also tests the differentiation matrix, the resulting shift in Newton coordinates and the scalar character sums for the stated positive Fourier convention. Its numeric restriction counts only test block sizes 2 through 50. The general count is proved in Section 4.
* [Sectors](../checks/sectors.py) fixes the last digit of the relative representative at zero. It tests 372,000 translating and 14,880 diagonal tables across all four nonzero collective exponents. These are ordered choices, with repetitions of equivalent codes. For a translating table the program requires a nonzero pivot and tests rank one by the minors through that pivot. For a diagonal table it checks support and finite differences.
* [Peak](../checks/peak.py) expands the three polynomials of Section 5, compares all coefficients of two words of length five, and verifies equality for the whole odd plane. [Printed seeds](../checks/printed.py) parses the compact formulas from the manuscript, encodes exponents in base six and obtains the same coefficient comparison.
* [Haar](../checks/haar.py) uses one marked crossing and cyclic relabeling to count all ten-letter permutations, including those preserving the two blocks.
* [Physical projectors](../checks/physical.py) reconstructs the code kets in physical coordinates. The 9,600 descriptions give 480 projectors, each represented by 20 affine lifts. For every projector the test compares relative phases on four symmetric modes with direct parity traces at 100 phase points. This tests the coordinate argument in Section 5. It assumes the classification of productive branches.
* [Phase points](../checks/phasepoint.py) tests 9,600 ordered code descriptions using all 120 permutations of the digits. It checks the normalized Fourier phases on 960,000 terms and counts five hits out of twenty for the matching witness frequency. Equivalent descriptions recur.
* [Two-site advantage](../checks/adaptive.py) enumerates the 16,807 ordered supported words. Of these, 767 have sum zero and give 561 relative classes. It computes the change directly, reproduces the orbit proof and compares with the full Fourier readout at the changed sector. The latter also tests both cycle identities after grouping records. The change before mixing is 4(3856√5−6544)/(5·52⁵).
* [Shear](../checks/shear.py) compares the entire columns of the five fixed-score effects on one site in the Newton/Fourier basis, retaining the sign of the active permutation. It also checks which words of weight two retain that weight on one and two sites. The general case is proved in Section 3.

### Reading the Haar calculation

The [nullity counts](finite.txt) give a numerical refinement of Section 7. In its notation the numerator of the second moment of T, with denominator D(D+1)⋯(D+9), is

**1,258,880 D + 1,744,301 D² + 551,020 D³ + 69,978 D⁴ + 4,500 D⁵ + 121 D⁶.**

Subtract the square of (11D+49)/((D+2)(D+3)(D+4)) and multiply by 16/25 to obtain the variance of the success probability. For D = 5 this gives 340/81081. The permutations with at least two crossings in each direction contribute 150 + 5 terms of degree five. After the cancellation in Section 7, **Var(T) ∼ 155 D⁻⁵** and **Var(P) ∼ (496/5) D⁻⁵**. These coefficients use the finite enumeration. The order of decay in the paper has a separate counting proof.

## Review scope

During development, separate Codex reviews examined the operational reduction, relative two-check proof, recent primary literature and larger-block extensions. Those sessions also contributed new mathematics, including the phase-point bound, the stronger lower estimate and the adaptive construction. They read different versions during development. The two derivations of the one-site weight bound use different hypotheses, as explained in Section 5.3. Earlier Gemini criticism concerned excerpts predating the stronger results. No human peer review or historical priority check is implied by the proofs or tests.
