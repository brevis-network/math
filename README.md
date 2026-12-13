# Math

Mathematical preprints, Lean formalizations and reproducible experiments.

[Contents](CONTENTS.md) · [Version history](history.md) · [Licenses](LICENSE)

## Results

| Project | Paper | Formalization | Experiments |
| --- | --- | --- | --- |
| `dlog` · v2.2 | [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/) · [PDF](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) · [Proof guide](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) | [Main theorem](lean/dlog/DLog/Polyspace/DiscreteLog.lean#L91) · [Lean guide](lean/dlog/) | [Solver](experiments/dlog/continuous_prefix.py) · [Checks](experiments/dlog/CONTINUOUS_PREFIX.md) · [Timings](experiments/dlog/benchmarks/) |

**Finite-field discrete logarithms.** Version 2.2 gives a deterministic algorithm with worst-case bit time $L_q[1/2,2\sqrt{6}]$ and polynomial working space. It finds the least nonnegative exponent or proves nonmembership. It requires no smoothness hypothesis or factorization of $q-1$. The constants make the result theoretical.

Lean proves correctness for the polynomial-basis input, bounds weighted work and verifies individual storage bounds. The [preprint](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) proves the multitape bit-time and peak-space bounds. The earlier signed-ball algorithm is preserved in [v1.1](https://github.com/kzoacn/math/tree/dlog-v1.1).

## Reproduction

Each project has a directory in [preprints](preprints/). Its short name selects the associated [Lean](lean/), [experiment](experiments/) and [script](scripts/) directories. Run `make list` to see available projects. For `dlog`, the [reproduction guide](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/README.md#reproduction) covers the build, Lean checks and timing tables.
