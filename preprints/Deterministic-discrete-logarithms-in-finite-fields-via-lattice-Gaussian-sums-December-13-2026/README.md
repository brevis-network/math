# [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](paper.pdf)

**A polynomial-space algorithm** · Preprint v2 · 13 December 2026 · [Family 001](../../CONTENTS.md#family-001)

[PDF](paper.pdf) · [Proof guide](short-proof.md) · [pdfLaTeX](build/) · [Source ZIP](https://github.com/kzoacn/math/releases/download/dlog-v2/hexagon-source.zip) · [Lean](../../lean/dlog/) · [Experiments](../../experiments/dlog/CONTINUOUS_PREFIX.md) · [Timings](../../experiments/dlog/benchmarks/)

## Abstract

For $Q=p^m$, we give a deterministic classical algorithm for discrete logarithms in $\mathbb{F}_Q^\times$ using $L_Q[1/2,2\sqrt{6}]$ bit operations and $(\log Q)^{O(1)}$ working bits in the worst case. The algorithm performs no smoothness tests and requires no search for smooth integers or polynomials. The analysis is unconditional and uses no smoothness assumptions or estimates.

Given the field in a polynomial basis and nonzero $g,h$, the algorithm returns the least nonnegative $x$ with $g^x=h$ or determines that no such $x$ exists. Both bounds are uniform in the characteristic and extension degree. No factorization of $Q-1$ is required.

We count solutions in a prefix of the exponent range and lift the count to characteristic $Q$. Short polynomial multipliers reduce its recovery to one scalar evaluation per auxiliary prime. A continuous decomposition of the digit intervals lets a family of Gaussian centers share one lattice enumeration. We apply Poisson summation on a selected sublattice and integrate a quadratic exponential at each enumerated point. A recursion over faces of a cube evaluates the required moments in polynomial space. A companion Lean development proves correctness and a weighted operation bound for the finite-field algorithm. The bit-time and peak-space bounds are proved by hand.

## What changed

| Version | Deterministic bit-time upper bound | Working bits | Main technique |
| --- | --- | --- | --- |
| **v2** | $L_Q[1/2,2\sqrt{6}]$ | $(\log Q)^{O(1)}$ | Prefix search, partial Poisson summation and modular integration |
| [v1.1](https://github.com/kzoacn/math/tree/dlog-v1.1) | $L_Q[1/2,\sqrt{6}]$ | $\exp(O(\sqrt{\ln Q}))$ | Signed-digit balls, paired quadrature and normalized theta duplication |

The coefficient in $L_Q[1/2,c]=\exp((c+o(1))\sqrt{\ln Q\ln\ln Q})$ multiplies the exponent. The two bounds describe a time-space tradeoff. The [comparison data](../../experiments/dlog/benchmarks/) illustrate the scale of the constants on small instances. No crossover is claimed.

## Reading the proof

1. [Count](build/search.tex) the solutions in a digit prefix in characteristic $Q$. [Recover](build/reconstruction.tex) an exact integer with a short multiplier per block of primes.
2. [Invert](build/fourier.tex) the weights of a scalar sum using the auxiliary group. [Expand](build/windows.tex) both boxes into integrals with a shared squared-distance budget.
3. [Choose a sublattice](build/lattice.tex) and enumerate a ball once for a range of moving centers. [Integrate](build/integration.tex) over a cube by splitting paths at intermediate faces.
4. [Balance the costs](build/cost.tex). [Appendix A](build/reduction.tex) proves the lattice reduction bound. [Section 9](build/evidence.tex) gives verification scope, measurements, limitations and AI assistance.

## Reproduction

Run the following from the repository root. Use Python 3.12 with the [pinned dependencies](../../experiments/dlog/requirements.txt), pdfLaTeX and [Elan](https://github.com/leanprover/elan). The default project is `dlog`.

| Command | Result |
| --- | --- |
| `make RESULT=dlog paper` | Build the source archive, extract it in a fresh directory and compile the preprint there. |
| `make RESULT=dlog check-paper` | Rebuild and compare the submitted sources and PDF byte for byte. |
| `make RESULT=dlog check-results` | Recreate timing tables from raw logs, verify the recorded inputs and check the prescribed call counts. |
| `make RESULT=dlog test` | Run the solver and comparison regression suites. |
| `make RESULT=dlog check-lean` | Verify hashes, build with the pinned toolchain, check dependencies and replay the proofs. |
| `make RESULT=dlog verify` | Run all four checks. |

The paper was built with pdfTeX 1.40.25 from TeX Live 2023 using AMS packages, PSNFSS and Pazo fonts, Latin Modern, microtype, geometry, booktabs, fancyhdr, xcolor and hyperref. Other TeX distributions or fonts can change the PDF bytes. From [build/](build/), three passes of `pdflatex -no-shell-escape -halt-on-error main.tex` suffice. The bibliography is embedded. The Hexagon ZIP contains only the twelve TeX files at its root.

## Formal statements

- [DLog.DiscreteLog.solve_correct](../../lean/dlog/DLog/Polyspace/DiscreteLog.lean#L51) proves the answer for the given polynomial-basis field.
- [DLog.DiscreteLog.main](../../lean/dlog/DLog/Polyspace/DiscreteLog.lean#L91) includes the block-size and weighted operation bounds.
- [PrimeFieldAnswer.main](../../lean/dlog/verification/PrimeField.lean#L68) gives a natural-number formulation for the executable prime-field specialization.
- The [proof map](../../lean/dlog/README.md) and [verification records](../../lean/dlog/verification/) describe exactly which claims have been formalized.

## Citation

Use the [citation metadata](CITATION.cff) and the [version 2 release](https://github.com/kzoacn/math/releases/tag/dlog-v2). The mathematical manuscript and this companion material are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Software and Lean sources use [MIT](../../lean/dlog/LICENSE). This is an unrefereed preprint.
