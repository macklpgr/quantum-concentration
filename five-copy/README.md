# Five copies suffice for exact magic state concentration in dimension five

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean statement](formal/FiveMain.lean) · [Verification notes](evidence/coverage.md)

A stabilizer circuit takes five identical copies of an unknown pure state on any number of five-level sites. It can extract the same cubic phase state exactly from every pure nonstabilizer, including entangled blocks. The input need not be described to the circuit. Let F be its largest **squared** overlap with a stabilizer of the entire block. The decoder's success probability satisfies

**9(1−F)/20 ≤ P ≤ min{1−F⁵, 4(1−F)}.**

| Question | Result |
|---|---|
| Can four copies ever suffice? | At any fixed block size, exactness on a set of positive Haar measure for a fixed pure nonstabilizer target forces zero success on every pure input. This includes every nonempty open set. Arbitrary finite output size, adaptive measurements, discards and classical randomness are allowed. |
| Which probabilities are possible on one site? | All arise by independently choosing how often to retain each of 120 success labels. Keeping every label gives the pointwise optimum P, with maximum 3/4 on pure powers and Haar mean 40/63. The compressed success effect maximizing the mean is unique. |
| Which targets are reachable? | On one site, any success forces a pure nonstabilizer target to be Clifford-equivalent to the cubic with stabilizer padding. At larger block sizes the same classification holds under success on **all** pure nonstabilizers. |
| Is P pointwise optimal on larger blocks? | **No.** Starting at two sites, choosing a cyclic order from a relative measurement beats P on a specific input. This leaves open whether a different protocol is optimal simultaneously on all inputs. |
| Which constants are sharp? | Near stabilizers write δ = 1−F. The decoder has P = 4δ − cδ² + O(δ^(5/2)), with 8 ≤ c ≤ 9 and both endpoints attained. Its best uniform lower coefficient lies between 9/20 and 4/5. |

The paper gives the physical model and exactness condition in Section 1. It assumes no stabilizer-rank bound. The converse proofs also treat instruments whose success and failure maps are each completely stabilizer-preserving. Exactness extends to joint inputs supported on the symmetric subspace. A power of a mixed state generally falls outside that subspace.

The companion *Exact cubic phase concentration in prime dimension* has the same acceptance projector at dimension five after pooling the four nonzero outcomes. Each has probability P/4 on identical copies. The comparison in Section 1 uses the active shear and the positive Fourier gate. This package is self-contained.

**What Lean covers.** It verifies the exact amplitude and Born formulas, the **2/5** lower coefficient, both upper bounds and sharp slope 4, among other identities. The improved **9/20**, the second-order term, the converses, the two-site separation and the Haar law have written proofs. The one-site peak uses a finite integer certificate. See the [proof map](evidence/coverage.md).

## Reproduce the checks

Run from this folder. Check the manifest first if you plan to regenerate the PDF. The Python programs need only the standard library (tested with CPython 3.10.9). All eleven finite checks use exact arithmetic. They include the complete coefficient comparison for the one-site maximum.

```sh
python3 -I -B -S checks/run.py
```

Compare with [finite check output](evidence/finite.txt). The [20-square certificate](checks/peak.py) runs on its own. A [second checker](checks/printed.py) reads the polynomials from the TeX, and the [adaptive example](checks/adaptive.py) checks the gain in three ways.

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
