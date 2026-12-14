# Contents

[Family 001 · General finite fields](#family-001) · [Family 002 · Binary fields](#family-002)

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

## Family 002

### [A deterministic polynomial-time algorithm for discrete logarithms in binary fields](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/)

`binary-dlog` · 14 December 2026 · [Version 1.2](https://github.com/kzoacn/math/tree/binary-dlog-v1.2) · [Release](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.2)

[PDF](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/paper.pdf) · [Short proof guide](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/short-proof.md) · [TeX](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/main.tex) · [Citation](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/CITATION.cff) · [中文导读](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/GUIDE.zh.md) · [Formalization](lean/binary-dlog/) · [Experiments](experiments/binary-dlog/)

The manuscript gives a deterministic polynomial-time algorithm for the order and least logarithm or a nonmembership witness in a binary field. The argument in §§2–7 proves the basic result. Later sections give refinements. See §29 for the exact scope of machine checking and disclosure of AI use.

| Paper | Question | Where to look |
| --- | --- | --- |
| [§2](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/interpolation.tex) | Can one decode a common power despite an unknown multiplier? | [Interpolation code](experiments/binary-dlog/reference/interpolate.py) |
| [§§3–5](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/secants.tex) | Why do the [curve equations](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/circles.tex) determine the required coordinates up to a common unit? | [Lean comparison](lean/binary-dlog/formal/BinarySecant/Comparison.lean) · [Circle equations](experiments/binary-dlog/reference/circles.py) |
| [§§6–7](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/solution.tex) | How are composite moduli and proper subgroups handled? | [Correctness](lean/binary-dlog/formal/BinaryCM/Main.lean) · [Elementary bit costs](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/cost.tex) |
| [§§8–13](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/folding.tex) | What changes with randomization or a reusable table? | [Table](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/online.tex) · [Signed sums](lean/binary-dlog/extra/pauli.md) |
| [§§14–21](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/adaptive.tex) | Where do the faster deterministic bounds come from? | [Time](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/budget.tex) · [Space](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/projector.tex) · [Supplementary Lean results](lean/binary-dlog/extra/) |
| [§§22–28](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/stationary.tex) | Which smaller examples and alternative representations are covered? | [Singular grids](experiments/binary-dlog/tests/check_singular.py) · [Numerical checks](experiments/binary-dlog/tests/) · [Opaque labels](lean/binary-dlog/oracle/) |
| [§29](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/checks.tex) | What exactly is proved in Lean? | [Single-tape problem](lean/binary-dlog/formal/BinaryPT/PublicStatement.lean) · [Bit-level problem](lean/binary-dlog/bare/BitDLPStatement.lean) · [Numerical exponent](lean/binary-dlog/priced/SingleStatement.lean) |
