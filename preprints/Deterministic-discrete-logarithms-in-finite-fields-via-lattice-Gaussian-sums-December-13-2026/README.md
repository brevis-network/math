# [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](paper.pdf)

13 December 2026 · Version 1 · [Family 001](../../CONTENTS.md#family-001)

[PDF](paper.pdf) · [pdfLaTeX sources](build/) · [Source ZIP](https://github.com/kzoacn/math/releases/download/dlog-v1/hexagon-source.zip) · [Lean](../../lean/dlog/) · [Experiments](../../experiments/dlog/) · [Benchmarks](../../experiments/dlog/benchmarks/)

## Abstract

Let $Q=p^m$ and let $g,h$ be nonzero elements of a finite field of order $Q$, given in a polynomial basis. We give a deterministic classical algorithm that returns the least nonnegative $x$ with $g^x=h$, or reports that no such $x$ exists. Its worst-case bit time is

$$
\exp\!\left(\sqrt{6\ln Q\,\ln\ln Q}+O(\sqrt{\ln Q})\right)
$$

and its working space is $\exp(O(\sqrt{\ln Q}))$ bits, uniformly in the characteristic and degree. The algorithm uses neither smoothness tests nor a factorization of $Q-1$. A signed digit ball represents candidate exponents, while an exact geometric sum tests equality. We lift the count to characteristic $Q$ and recover it from one evaluation per auxiliary prime using short polynomial multipliers. A one-dimensional integral for each pair of digit windows reduces the remaining bilinear sums to real positive definite Gaussian sums. Normalized theta duplication evaluates these sums in time singly exponential in the rank and polynomial in the precision. A companion Lean development proves correctness and a weighted operation bound for the prime-field solver. The bit and space bounds are proved here by hand.

## Reading the proof

For a shorter route to the $L_p[1/2,O(1)]$ bound, start with the [prime-field companion note](short-proof.md). Its example over $\mathbb F_7$ shows exactly which integers get lifted. The preprint develops the sharper bound for all finite fields.

- [Section 2](build/search.tex) explains the signed search. [Section 3](build/reconstruction.tex) derives a small multiplier from each block of roots.
- [Section 4](build/fourier.tex) turns each residue into bilinear sums. [Section 5](build/windows.tex) pairs the digit windows.
- [Section 6](build/shells.tex) extracts a ball by interpolation. [Section 7](build/theta.tex) evaluates the resulting theta functions. [Appendix A](build/closest.tex) gives the lattice subroutine.
- [Section 8](build/cost.tex) combines the bit and storage bounds. [Section 9](build/evidence.tex) describes formalization, small-input checks, practical limitations and AI assistance.

## Build

The entry point is [`build/main.tex`](build/main.tex). Install pdfLaTeX with the AMS packages, PSNFSS and Pazo fonts, Latin Modern, microtype, geometry, booktabs, fancyhdr, xcolor and hyperref. The bibliography is included in the sources. No BibTeX process or shell escape is needed.

From this directory, run

```sh
cd build
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

Alternatively, from the repository root run `make RESULT=dlog paper`. This builds a ZIP containing the twelve TeX files at its root, extracts it in a fresh directory and compiles the paper there. It writes [`paper.pdf`](paper.pdf) here and `dist/dlog/hexagon-source.zip` at the repository root. The archive excludes the PDF, Lean project and experiment code.

The checked-in PDF was built with pdfTeX 1.40.25 (TeX Live 2023). The command `make RESULT=dlog check-paper` compares the rebuilt file byte for byte. Other TeX distributions and fonts can change the bytes.

## Reproduction

Run the following targets from the repository root. The [build rules](../../scripts/dlog/targets.mk) select the files for this result. The default project is `dlog`, so the shorter commands in the original release also work.

| Command | What it does |
| --- | --- |
| `make RESULT=dlog paper` | Rebuild the preprint and the [source archive](https://github.com/kzoacn/math/releases/download/dlog-v1/hexagon-source.zip) |
| `make RESULT=dlog check-paper` | Compare the rebuilt PDF byte for byte on the same TeX installation |
| `make RESULT=dlog check-results` | Regenerate the five timing tables and check the quadrature call count using the Python standard library |
| `make RESULT=dlog test` | Run the solver and baseline tests after installing the [Python requirements](../../experiments/dlog/requirements.txt) |
| `make RESULT=dlog check-lean` | Build the pinned [Lean project](../../lean/dlog/README.md), run the axiom audits and replay the proofs |
| `make RESULT=dlog verify` | Run all four checks |

### Formal statements

| Result | Entry point |
| --- | --- |
| Correctness on prime-field inputs | [`PrimeFieldAnswer.correct`](../../lean/dlog/verification/PrimeField.lean#L36) |
| Asymptotic weighted operation bound in prime fields | [`PrimeFieldAnswer.main`](../../lean/dlog/verification/PrimeField.lean#L67) and [`DLog.FastPair.main`](../../lean/dlog/DLog/FastPair.lean#L61) |
| Conditional recovery using one root per auxiliary prime | [`Blocks.count_of_blocks`](../../lean/dlog/verification/Blocks.lean#L827) |
| Verification records | [Lean](../../lean/dlog/verification/) and [experiments](../../experiments/dlog/verification/) |

The formalization covers selected algebraic steps over extension fields. The paper proves the complete bit-time and working-space bounds. The [benchmark guide](../../experiments/dlog/benchmarks/README.md) explains the large constants and the branches used for the comparisons.

## Citation

Use the [citation metadata](CITATION.cff) for this preprint. The [version 1 release](https://github.com/kzoacn/math/releases/tag/dlog-v1) contains the [original repository snapshot](https://github.com/kzoacn/math/tree/dlog-v1), [source ZIP](https://github.com/kzoacn/math/releases/download/dlog-v1/hexagon-source.zip), and [checksums](https://github.com/kzoacn/math/releases/download/dlog-v1/SHA256SUMS.txt).

This unrefereed preprint and its source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Section 9](build/evidence.tex) describes AI assistance and the scope of verification.
