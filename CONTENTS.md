# Contents

## Family 001

### [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/)

`dlog` · 13 December 2026 · [`dlog-v1.1`](https://github.com/kzoacn/math/tree/dlog-v1.1)

[Preprint](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) · [Short prime-field proof](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) · [Build directory](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/) · [Citation](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/README.md#citation) · [Verification guide](lean/dlog/verification/README.md)

| Paper | Mathematical step | Corresponding material |
| --- | --- | --- |
| [§1](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/introduction.tex) | Problem, main result and related work | [Bibliography](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/references.tex) |
| [§2](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/search.tex) | Signed digits, witnesses, order and lifted count | [Ball search](lean/dlog/DLog/BallSearch.lean), [field lift](lean/dlog/verification/Extension.lean) |
| [§3](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/reconstruction.tex) | Scalar reconstruction by block multipliers | [Lean lemmas](lean/dlog/verification/Blocks.lean), [Python](experiments/dlog/extension_block.py), [audit](experiments/dlog/verification/blocks.txt) |
| [§4](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/fourier.tex) | Integer recovery by Fourier inversion | [Ball Fourier](lean/dlog/DLog/BallFourier.lean) |
| [§5](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/windows.tex) | Paired integrals and sparse quadrature | [Identity](lean/dlog/DLog/Plackett.lean), [sparse sum](lean/dlog/DLog/PairSparse.lean), [numerical checks](experiments/dlog/audit_plackett.py) |
| [§6](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/shells.tex) | Ball interpolation and Poisson summation | [Interpolation](lean/dlog/DLog/BallInterpolation.lean), [Poisson step](lean/dlog/DLog/PairPoisson.lean) |
| [§7](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/theta.tex) | Normalized theta duplication | [Adaptive evaluator](lean/dlog/DLog/AdaptiveTheta.lean), [reference program](experiments/dlog/duplication.py) |
| [§8](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/cost.tex) | Bit complexity | [Prime-field weighted count](lean/dlog/DLog/PairCost.lean), [scope](lean/dlog/README.md#what-the-weights-measure) |
| [§9](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/evidence.tex) | Formalization and experiments | [Declarations](lean/dlog/formalization.yaml), [benchmarks](experiments/dlog/benchmarks/README.md) |
| [Appendix A](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/closest.tex) | Closest vectors in a rational metric | [Parity tables](lean/dlog/DLog/ParityTable.lean), [Voronoi descent](experiments/dlog/voronoi.py) |

The links point to related declarations and tests. See the [formalization guide](lean/dlog/README.md) for differences between the written and formal algorithms.
