# Exact cubic phase concentration in prime dimension

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Proof coverage](checks/README.md) · [Expected transcript](checks/expected.txt) · [Citation](#citation)

For each prime **p ≥ 5**, choose a nonzero cubic coefficient κ in advance. A fixed stabilizer protocol takes **p identical copies** of an unknown pure state on n ≥ 1 sites of dimension p. It returns the ray with amplitudes exp(2πi κt³/p)/√p on every nonzero success record. Entanglement within each copy is unrestricted. Stabilizers are rejected.

Write δ for one minus the largest squared overlap with a pure stabilizer of the whole block. The protocol has success probability at least cₚδ. The same positive cₚ works for every n and κ. [Appendix A](paper/constant.tex) gives a closed expression. Its value is too small to estimate practical repetition counts.

## How many copies?

| Requirement | Result for this prescribed target |
| --- | --- |
| Positive success for every pure nonstabilizer, at fixed n | Exactly p copies for 5, 7 and 11. Between 11 and 13 copies at 13. If k < p works then p ≤ 5·2^(k−7). Proposition 4 also gives k ≥ C log₂ p with C ≈ 1.294. |
| A positive floor independent of n when δ ≥ b for fixed 0 < b < 1 | Exactly p copies. With k < p the Haar mean of exact success is O(p^(−n)) for fixed p and k. Even outputs beating the best stabilizer fidelity by a fixed margin cannot sustain this floor. |
| A positive lower bound linear in δ on all pure inputs | Exactly p copies. With k < p every exact protocol satisfies P ≤ k(k−1)δ²/2 at every n. |

The [ten-copy obstruction](paper/finite.tex) is stronger than a missed input. At 11 and 13, any protocol on at most ten copies exact for this target on a set of positive Haar measure must have zero success on every identical pure input. The proof uses the [exhaustive finite computation](checks/obstruction.cpp). The all-prime construction, its uniform linear guarantee and its optimality for that guarantee are independent of this computation. Pointwise optimal success probabilities in general and the positive-only threshold above 11 remain open here. No mixed-input guarantee is claimed.

## Typical success on large blocks

For a Haar-random pure input put M = pⁿ and B = p^((p−3)/2). As n grows, the success probability Q of the [single-sector decoder](paper/haar.tex) concentrates near 1/B. For each fixed prime its variance is at most (2p)!/M⁵. The shift of its mean from 1/B is large enough to determine which side of the limit a typical block lies on.

| Prime | Mean-square limit of M²(BQ − 1) | With probability tending to one |
| --- | ---: | --- |
| 5 | −11 | Q < 1/B |
| Every prime ≥ 7 | p − 1 | Q > 1/B |

The proof counts rank-two differences between the decoder matrices and copy permutations by hand. The [small-prime check](checks/haar_bias.py) enumerates all 242,400 pairs at five and seven. This result concerns the specified decoder. Optimal probabilities for general protocols can differ.

## How the proof works

1. The [cyclic decoder](paper/decoder.tex) converts permutation symmetry into a recurrence for one logical coordinate. It needs at most pn Pauli readings and O(p²n) one- and two-site Clifford gates with arbitrary pair connectivity. A streaming implementation retains at most (p−3)/2 logical digits between sites.
2. The [one-site proof](paper/rigidity.tex) shows that among nonzero identical tensor powers, the projector for one prescribed coefficient kills exactly the stabilizer powers. At 13, rescaling reaches four of twelve nonzero coefficients. The proof for p ≡ 1 mod 3 uses just one Fourier frequency and controls cancellation using a valuation at p.
3. The [uniform estimate](paper/probability.tex) combines restrictions to lines with a Pauli fourth moment. It includes the odd-prime inverse argument and the additive lemma it needs.
4. The [orbit counts](paper/lower.tex), [symmetric polynomial test](paper/finite.tex) and [Haar bound](paper/haar.tex) apply to general stabilizer protocols with classical randomness, adaptive Pauli measurements, discards and success after a finite number of steps. The proof permits unbounded depth by truncation.

At five, accepting all four nonzero sectors gives the same success effect as in the companion [*Five copies suffice for exact magic state concentration in dimension five*](https://github.com/macklpgr/quantum-concentration/blob/v2/five-copy/paper/main.pdf). Each sector has a quarter of that probability on identical copies by Section 7.2. The companion proves a pooled lower bound of 9δ/20 by hand, reports a Lean proof of 2δ/5 and proves one-site optimality. Section 1 fixes the positive Fourier convention. Neither paper needs the other for its main proof.

## Reproduce

From this directory use Python 3.10+, a C++17 compiler, Lean 4.24.0 with its bundled Std library, pdfLaTeX, `shasum` and `diff`. The recorded versions were CPython 3.10.9, Apple Clang 17.0.0, Lean commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and pdfTeX 1.40.29 from TeX Live 2026. The [toolchain pin](lean-toolchain) is included. No Mathlib, network service, external figures, shell escape or bibliography processor is required with these tools installed.

```sh
sh scripts/verify.sh
sh scripts/build.sh
```

[Verification](scripts/verify.sh) checks the distributed [manifest](SHA256SUMS) before running the Python, Lean and C++ sources serially in [checks](checks/README.md). It compares the full output to the supplied transcript. Set `CXX` to the compiler executable if needed. The exhaustive computation runs on one core. [Building](scripts/build.sh) uses only the TeX inputs in a new temporary directory and replaces `paper/main.pdf` after three passes. A different TeX installation can produce different bytes.

For a worked record run `python3 -I -B -S checks/instrument.py --trace-11`. For eleven copies of (|0⟩ + |1⟩)/√2 the [total success probability](checks/README.md#total-probability-at-11) in a single sector is 89/1,362,944. With [pooling](checks/README.md#accepting-a-full-cube-class) it is 445/681,472. The example uses ten syndrome readings and two Bell readings. The ten-reading prefix has probability 1/(2¹¹·11⁸), summed over both Bell readings. Theorem 1 uses direct code decoding and at most pn readings in total.

## Status

This is a primarily AI-generated preprint. It has not been peer reviewed. The proofs are written arguments with the computation identified above. Lean checks two discrete valuation comparisons under stated coefficient hypotheses. It does not establish the full theorem. AI systems contributed to mathematical derivation, writing, verification programs and adversarial review. No independent human verification or priority is claimed.

## Citation

[Mack Grenfell](https://orcid.org/0009-0009-6690-5121) (contributor). *Exact cubic phase concentration in prime dimension*. Preprint, 2026. [hexagon:2612.03081v1](https://hexagonmath.org/2612.03081v1).

The text is primarily AI-generated. The [citation file](CITATION.cff) lists names for contributor credit only.

[GitHub v3](https://github.com/macklpgr/quantum-concentration/releases/tag/v3) · [Source and checks at `a7761a730163`](https://github.com/macklpgr/quantum-concentration/tree/a7761a73016382abd2d4c0219e4027620fe1e52b/prime-copies) · [Original release PDF](https://github.com/macklpgr/quantum-concentration/releases/download/v3/prime-copies.pdf)

SHA-256 of the release PDF

`35c431d4c4237f02c5bd4c7a4ebf8662c5e2e3d2d2994155c76f0e3ef6ad708a`
