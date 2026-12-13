# Contents

## Family 001

### [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/)

Kaiyi Zhang · Tsinghua University · 13 December 2026 · [`dlog-v1`](https://github.com/kzoacn/math/tree/dlog-v1)

[Preprint](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) · [Short prime-field proof](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) · [Build directory](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/) · [Citation](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/README.md#citation) · [Verification guide](lean/verification/README.md)

| Paper | Mathematical step | Corresponding material |
| --- | --- | --- |
| [§1](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/introduction.tex) | Problem, main result and related work | [Bibliography](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/references.tex) |
| [§2](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/search.tex) | Signed digits, witnesses, order and lifted count | [Ball search](lean/DLog/BallSearch.lean), [field lift](lean/verification/Extension.lean) |
| [§3](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/reconstruction.tex) | Scalar reconstruction by block multipliers | [Lean lemmas](lean/verification/Blocks.lean), [Python](experiments/extension_block.py), [audit](experiments/verification/blocks.txt) |
| [§4](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/fourier.tex) | Integer recovery by Fourier inversion | [Ball Fourier](lean/DLog/BallFourier.lean) |
| [§5](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/windows.tex) | Paired integrals and sparse quadrature | [Identity](lean/DLog/Plackett.lean), [sparse sum](lean/DLog/PairSparse.lean), [numerical checks](experiments/audit_plackett.py) |
| [§6](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/shells.tex) | Ball interpolation and Poisson summation | [Interpolation](lean/DLog/BallInterpolation.lean), [Poisson step](lean/DLog/PairPoisson.lean) |
| [§7](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/theta.tex) | Normalized theta duplication | [Adaptive evaluator](lean/DLog/AdaptiveTheta.lean), [reference program](experiments/duplication.py) |
| [§8](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/cost.tex) | Bit complexity | [Prime-field weighted count](lean/DLog/PairCost.lean), [scope](lean/README.md#what-the-weights-measure) |
| [§9](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/evidence.tex) | Formalization and experiments | [Declarations](lean/formalization.yaml), [benchmarks](experiments/benchmarks/README.md) |
| [Appendix A](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/closest.tex) | Closest vectors in a rational metric | [Parity tables](lean/DLog/ParityTable.lean), [Voronoi descent](experiments/voronoi.py) |

The links point to related declarations and tests. See the [formalization guide](lean/README.md) for differences between the written and formal algorithms.
