# [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](paper.pdf)

**Kaiyi Zhang** · Tsinghua University

13 December 2026 · Version 1 · [Family 001](../../CONTENTS.md#family-001)

[PDF](paper.pdf) · [pdfLaTeX sources](build/) · [Lean](../../lean/) · [Experiments](../../experiments/) · [Benchmarks](../../experiments/benchmarks/)

## Abstract

Let $Q=p^m$ and let $g,h$ be nonzero elements of a finite field of order $Q$, given in a polynomial basis. We give a deterministic classical algorithm that returns the least nonnegative $x$ with $g^x=h$, or reports that no such $x$ exists. Its worst-case bit time is

$$
\exp\!\left(\sqrt{6\ln Q\,\ln\ln Q}+O(\sqrt{\ln Q})\right)
$$

and its working space is $\exp(O(\sqrt{\ln Q}))$ bits, uniformly in the characteristic and degree. The algorithm uses neither smoothness tests nor a factorization of $Q-1$. A signed digit ball represents candidate exponents, while an exact geometric sum tests equality. We lift the count to characteristic $Q$ and recover it from one evaluation per auxiliary prime using short polynomial multipliers. A one-dimensional integral for each pair of digit windows reduces the remaining bilinear sums to real positive definite Gaussian sums. Normalized theta duplication evaluates these sums in time singly exponential in the rank and polynomial in the precision. A companion Lean development proves correctness and a weighted operation bound for the prime-field solver. The bit and space bounds are proved here by hand.

## Reading the proof

- [Sections 2 and 3](build/search.tex) explain the signed search and [how a block of roots yields a small multiplier](build/reconstruction.tex).
- [Sections 4 and 5](build/fourier.tex) turn each residue into a bilinear sum and [pair the digit windows](build/windows.tex).
- [Sections 6 and 7](build/shells.tex) extract a ball by interpolation and [evaluate the resulting theta functions](build/theta.tex). [Appendix A](build/closest.tex) gives the lattice subroutine.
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

Alternatively, from the repository root run `make paper`. This builds a ZIP containing the twelve TeX files at its root, extracts it in a fresh directory and compiles the paper there. It writes [`paper.pdf`](paper.pdf) here and `dist/hexagon-source.zip` at the repository root. The archive excludes the PDF, Lean project and experiment code.

The checked-in PDF was built with pdfTeX 1.40.25 (TeX Live 2023). The command `make check-paper` compares the rebuilt file byte for byte. Other TeX distributions and fonts can change the bytes.

## Citation

```bibtex
@unpublished{Zhang2026LatticeDLog,
  author = {Zhang, Kaiyi},
  title  = {Deterministic discrete logarithms in finite fields via lattice {Gaussian} sums},
  year   = {2026},
  note   = {Preprint, version 1, 13 December 2026},
  url    = {https://github.com/kzoacn/math/tree/dlog-v1/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026}
}
```

Copyright © 2026 Kaiyi Zhang. The manuscript and its source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
