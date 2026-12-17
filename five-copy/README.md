# Five copies suffice for exact magic state concentration in dimension five

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean statement](formal/FiveMain.lean) · [Verification notes](evidence/coverage.md) · [Citation](#citation)

On one five-level site, a single five-copy circuit maximizes the probability of extracting a fixed cubic phase state at every pure input. Every other probability attainable by an exact protocol for this target comes from choosing how often to keep each of the circuit’s 120 success labels. On two sites, choosing a cyclic order after a measurement can beat that circuit.

The circuit extracts the same cubic phase state exactly from five identical copies of **any unknown pure nonstabilizer**, including entangled blocks. Let F be the largest squared overlap with a stabilizer of the entire block. The decoder's success probability satisfies

**9(1−F)/20 ≤ P ≤ min{1−F⁵, 4(1−F)}.**

A single instrument and target must work on all pure powers unless a promise is specified. The circuit may fail. Whenever it succeeds, the corrected conditional output must equal the target. Pauli measurements resolve individual eigenvalues. The model allows classical randomness, feedforward, discards and success at any finite depth.

| Question | Result |
|---|---|
| Can four copies suffice? | Exactness on a set of positive Haar measure for a fixed pure nonstabilizer forces the entire success map to vanish. The same holds for a fixed mixed target outside the convex hull of pure stabilizers. The output can have any finite size. |
| Which pure nonstabilizer targets are reachable? | On one site, success on even one pure power forces Clifford equivalence to the cubic with stabilizer padding. For larger blocks the same classification holds if success is positive on **all** pure nonstabilizers. |
| How high can the probability go on one site? | Keeping all 120 labels gives the pointwise optimum P. Its maximum is 3/4 and its Haar mean is 40/63. The compressed success effect maximizing this mean is unique. |
| What changes on two sites? | Section 6 gives a state where another exact instrument beats P. Mixing the two instruments equally retains half the gain and guarantees at least 9(1−F)/40 everywhere. Whether some instrument is optimal simultaneously at all inputs remains open. |
| Which constants are sharp? | For δ = 1−F, the decoder has P = 4δ − (8+4R)δ² − 8Lδ^(5/2) + O(δ³), with 2\|L\| ≤ R ≤ 1/4. Both extreme second-order coefficients and both signs of the largest next coefficient occur. The decoder’s optimal uniform lower coefficient lies between 9/20 and 4/5. |
| What is typical on large blocks? | For D = 5ⁿ the Haar mean tends to 4/5 and the variance is asymptotic to 496/(5D⁵). Section 7 gives the exact variance and a two-site example with P = 29/36, above the limiting mean. |

**Where the model matters.** The threshold and target restrictions need only a completely stabilizer-preserving success map. The one-site probability classification holds when both outcomes have this property. Section 5 shows how the classification fails if only positivity is imposed on the complementary effect. Exactness extends to joint inputs supported on the symmetric space. A tensor power of a mixed input generally falls outside it.

**Relation to the companion.** [Exact cubic phase concentration in prime dimension](https://github.com/macklpgr/quantum-concentration/blob/v2/prime-copies/paper/main.pdf) constructs a protocol for prescribed cubics at every prime p ≥ 5. At five, pooling the four nonzero scores gives this decoder’s acceptance projector. Each nonzero score has probability P/4 on identical copies. The companion already rules out four copies for prescribed cubics and other flat phase targets. Here we treat arbitrary fixed nonstabilizer targets and determine the one-site optimum. The paper is self-contained.

**What Lean covers.** Lean verifies the amplitude and Born formulas, the **2/5** lower coefficient, both upper bounds and sharp slope 4. The **9/20** guarantee, local expansion, converses, two-site separation, Haar mean and variance order have written proofs. The one-site peak uses an integer certificate. The exact variance and its leading constant use a finite count. See the [proof map](evidence/coverage.md).

## Reproduce the checks

Run from this folder. Check the manifest first if you plan to regenerate the PDF. The Python programs need only the standard library (tested with CPython 3.10.9). All eleven finite checks use exact arithmetic. They include the complete coefficient comparison for the one-site maximum.

```sh
python3 -I -B -S checks/run.py
```

Compare with [finite check output](evidence/finite.txt). The [20-square certificate](checks/peak.py) runs on its own. A [second checker](checks/printed.py) reads the polynomials from the TeX, and the [adaptive example](checks/adaptive.py) checks the gain in three ways.

The [Haar check](checks/haar.py) uses cyclic symmetry to speed up the count. The optional [C++ check](checks/haar_full.cpp) enumerates all 10! permutations directly. The [variance calculation](evidence/coverage.md#reading-the-haar-calculation) gives the histogram, closed form and reproduction steps.

### Lean

The reference build uses Lean 4.24.0 and a **compiled Git checkout** of [mathlib at f897ebc](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Set `MATHLIB_ROOT` to the checkout and `LEAN4_ROOT` to the installation prefix containing `bin/lean`. With Lean available through Elan and a new external checkout, the dependency preparation is

```sh
export MATHLIB_ROOT="$HOME/mathlib4-five-copy"
git clone https://github.com/leanprover-community/mathlib4.git "$MATHLIB_ROOT"
git -C "$MATHLIB_ROOT" checkout --detach f897ebcf72cd16f89ab4577d0c826cd14afaafc7
(cd "$MATHLIB_ROOT" && lake exe cache get)
export LEAN4_ROOT="$(cd "$MATHLIB_ROOT" && lean --print-prefix)"
```

The recorded run used an existing matching checkout. The download steps were not part of that run. With the compiled dependencies in place, run

```sh
python3 -I -B -S formal/replay.py
```

The [replay](formal/replay.py) checks the Lean commit, mathlib and its eight pinned dependency revisions, checks for tracked changes, then builds every local module in a new temporary tree with one worker. It matches each requested axiom report by name and permits only `propext`, `Classical.choice` and `Quot.sound`. The compiled toolchain and mathlib cache are trusted prerequisites. The [recorded run](evidence/lean.txt) gives source hashes and 71 axiom reports for 42 local modules.

### Paper

Use pdfLaTeX from TeX Live with the packages listed in the [preamble](paper/main.tex). The supplied PDF uses pdfTeX 1.40.29 from TeX Live 2026. All inputs are in the paper directory. There is no external bibliography or figure build.

```sh
(
  set -e
  cd paper
  export TZ=UTC SOURCE_DATE_EPOCH=1797379200
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
  done
)
```

The [file manifest](checksums.sha256) covers the supplied files except itself. Check it before regenerating the PDF, since different TeX installations can produce different bytes.

```sh
shasum -a 256 -c checksums.sha256
```

OpenAI Codex developed the mathematics, manuscript, Lean sources and check programs and performed adversarial checks. Gemini reviewed selected arguments in an earlier version. This is a primarily AI-generated preprint. It has not been peer reviewed. No third-party code, preprints, dependency archives or compiled Lean objects are bundled.

### Additional exact checks

Run `python3 -I -B -S checks/near.py` to enumerate all 3,125 one-site words. For the two equal-modulus perturbations of opposite sign, the order-five-halves coefficients of the success probability are −1 and +1. The calculation tests these examples. The bound for every block size uses Cauchy–Schwarz in Section 3.

## Citation

[Mack Grenfell](https://orcid.org/0009-0009-6690-5121) (contributor). *Five copies suffice for exact magic state concentration in dimension five*. Preprint, 2026. [hexagon:2612.03080v1](https://hexagonmath.org/2612.03080v1).

The text is primarily AI-generated. The [citation file](CITATION.cff) lists names for contributor credit only.

[GitHub v3](https://github.com/macklpgr/quantum-concentration/releases/tag/v3) · [Source and checks at `a7761a730163`](https://github.com/macklpgr/quantum-concentration/tree/a7761a73016382abd2d4c0219e4027620fe1e52b/five-copy) · [Original release PDF](https://github.com/macklpgr/quantum-concentration/releases/download/v3/five-copy.pdf)

SHA-256 of the release PDF

`c7dbb0f806908c5e598069b755c6b35919a8ad7dcfe2f4e0bcb2fd9714a8543b`
