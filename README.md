# Exact magic state concentration

Mack Grenfell · 16 December 2026 · [GitHub v3](https://github.com/macklpgr/quantum-concentration/releases/tag/v3) · [BibTeX for both papers](papers.bib)

Suppose you have identical copies of an unknown pure quantum state. You want to use only stabilizer operations to extract a particular resource state. The protocol can fail, but whenever it signals success it must return exactly the state you chose in advance. How many copies do you need?

These two preprints study that question in odd prime dimensions. **Both were primarily AI-generated and have not been peer reviewed.** OpenAI Codex developed the arguments, manuscripts and verification programs. Gemini reviewed selected arguments. The papers identify which claims rely on written proofs, computation or Lean. No independent human verification is claimed.

Each paper has a separate Hexagon v1 record. The two PDFs and verification files share the GitHub v3 release. Both citations credit Mack Grenfell as a contributor.

## [Five copies suffice for exact magic state concentration in dimension five](five-copy/paper/main.pdf)

Five copies suffice for every pure nonstabilizer input in dimension five, including blocks with entanglement between sites. Four copies cannot give positive success under the exactness condition of Theorem B.

The interesting change happens at the second site. On one site the same decoder maximizes the probability of success for every input. On two sites, a measurement can tell us how to reorder the copies and beat that decoder on a specific input. Section 6 gives the state and counts the gain. Whether a different decoder is optimal on every two-site input remains open.

[hexagon:2612.03080v1](https://hexagonmath.org/2612.03080v1) · [Citation and PDF checksum](five-copy/README.md#citation) · [Proof map](five-copy/evidence/coverage.md) · [Reproduction instructions](five-copy/README.md) · [Two-site calculation](five-copy/checks/adaptive.py)

## [Exact cubic phase concentration in prime dimension](prime-copies/paper/main.pdf)

For each prime p ≥ 5, the protocol uses p copies to extract a prescribed cubic phase state. Its success probability is bounded below by a positive constant depending on p times the infidelity to the nearest stabilizer. Fewer copies cannot maintain that linear guarantee.

If we only ask for positive success on every pure nonstabilizer, the minimum is exactly p at 5, 7 and 11. At 13 it could still be 11, 12 or 13. The ten-copy obstruction at 11 and 13 uses a finite search. The general construction is independent of that search.

[hexagon:2612.03081v1](https://hexagonmath.org/2612.03081v1) · [Citation and PDF checksum](prime-copies/README.md#citation) · [Proof map](prime-copies/checks/README.md) · [Reproduction instructions](prime-copies/README.md) · [Search counts](prime-copies/checks/expected.txt)

## What changed in version 3

The first paper now gives the exact variance of the success probability for a uniformly sampled pure state. The [direct count](five-copy/checks/haar_full.cpp) checks all 3,628,800 permutations without grouping them by symmetry.

The second paper sharpens the concentration bound for the prescribed decoder. Take a uniformly sampled pure state on n sites. In dimension five the success probability of one sector approaches 1/5 from below with probability tending to one as n grows. At every prime p ≥ 7 it approaches its limit from above, in particular 1/49 at seven. The [finite count](prime-copies/checks/haar_bias.py) checks the coefficients behind that sign change.

## A short first check

From an extracted copy of the repository, with Python 3 installed, run

```sh
python3 -I -B -S five-copy/checks/adaptive.py
python3 -I -B -S prime-copies/checks/instrument.py --trace-11
python3 -I -B -S prime-copies/checks/haar_bias.py
```

The first command checks the two-site example. The second follows a particular eleven-copy input through the decoder. The third recovers the coefficients −11 and +6. Each paper has its own full instructions and file manifest.

For the first paper, Lean proves the lower coefficient 2/5. The improvement to 9/20 uses the written argument in Section 3. In the second paper Lean verifies specific valuation comparisons under stated hypotheses. The two C++ searches use different enumeration algorithms and share the mathematical reductions of Section 6.

If you find an error, please [open an issue](https://github.com/macklpgr/quantum-concentration/issues) with the paper, version and first equation or proof step in question. A small counterexample or the exact command that failed is particularly helpful.
