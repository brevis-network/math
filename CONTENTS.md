# Contents

## Family 001

### [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/)

`dlog` · 13 December 2026 · [Version 2.2](https://github.com/kzoacn/math/tree/dlog-v2.2)

[PDF](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) · [Short proof guide](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) · [TeX](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/) · [Citation](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/CITATION.cff) · [Formalization](lean/dlog/) · [Experiments](experiments/dlog/)

The polynomial-space result is Theorem 1.1. Start with [the least-exponent statement](lean/dlog/DLog/Polyspace/DiscreteLog.lean#L51), [polynomial divisibility](lean/dlog/DLog/Polyspace/DiscreteLog.lean#L59) or [the weighted work theorem](lean/dlog/DLog/Polyspace/DiscreteLog.lean#L91).

| Paper | Argument | Verification material |
| --- | --- | --- |
| [§1](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/introduction.tex) | Bound and relation to earlier work | [Bibliography](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/references.tex) |
| [§2](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/search.tex) | Prefix counts and the characteristic-$q$ lift | [Raw field input](lean/dlog/DLog/Polyspace/FieldInput.lean) · [Digit polynomials](lean/dlog/DLog/Polyspace/PrefixBlocks.lean) |
| [§3](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/reconstruction.tex) | Short block multipliers and signed CRT | [Prime supply](lean/dlog/DLog/Polyspace/PrimeSupply.lean) · [Block plan](lean/dlog/DLog/Polyspace/BlockPlan.lean) · [Stream](lean/dlog/DLog/Polyspace/BlockStream.lean) |
| [§4](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/fourier.tex) | Weighted Fourier inversion | [Arithmetic](lean/dlog/DLog/Polyspace/StreamTransform.lean) · [Auxiliary residues](experiments/dlog/dlog.py) |
| [§5](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/windows.tex) | Continuous digit windows and a joint grid budget | [Convolution](lean/dlog/DLog/Polyspace/ContinuousWindow.lean) · [Cell traversal](lean/dlog/DLog/Polyspace/Subdivision.lean) |
| [§6](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/lattice.tex) | Partial Poisson summation, HKZ and one common ball | [Shared frame](lean/dlog/DLog/Polyspace/MovingPoisson.lean) · [Tail](lean/dlog/DLog/Polyspace/UniformTail.lean) |
| [§7](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/integration.tex) | Cube moments, modular recovery and rounding | [Recurrences](lean/dlog/DLog/Polyspace/FaceMoments.lean) · [Modular integral](lean/dlog/DLog/Polyspace/ModularIntegral.lean) · [Finite sum](lean/dlog/DLog/Polyspace/FiniteTransform.lean) |
| [§8](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/cost.tex) | Bit time and working space | [Weighted work](lean/dlog/DLog/Polyspace/ContinuousCost.lean) · [Storage inequalities](lean/dlog/DLog/Polyspace/Resources.lean) |
| [§9](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/evidence.tex) | Formal scope, checks and limitations | [Reproduction](lean/dlog/verification/) · [Reference solver](experiments/dlog/CONTINUOUS_PREFIX.md) · [Comparisons](experiments/dlog/benchmarks/) |
| [Appendix A](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/reduction.tex) | Exact lattice reduction and intermediate bit lengths | [Kannan reduction](lean/dlog/DLog/Kannan.lean) · [Realization](lean/dlog/DLog/Realization.lean) |

[Earlier versions](history.md) retain their original code and paper snapshots.
