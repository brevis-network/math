# Math

Mathematical preprints, Lean formalizations and reproducible experiments.

[Contents](CONTENTS.md) · [Version history](history.md) · [Licenses](LICENSE)

## Results

| Project | Paper | Formalization | Experiments |
| --- | --- | --- | --- |
| `binary-dlog` · v1.2 | [A deterministic polynomial-time algorithm for discrete logarithms in binary fields](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/) · [PDF](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/paper.pdf) · [Proof guide](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/short-proof.md) | [Specification](lean/binary-dlog/formal/BinaryPT/PublicStatement.lean#L57) · [Theorem](lean/binary-dlog/formal/BinaryPT/Solve.lean#L14) · [Lean guide](lean/binary-dlog/) | [Reference code](experiments/binary-dlog/reference/) · [Checks](experiments/binary-dlog/) · [Downloads](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.2) |
| `dlog` · v2.2 | [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/) · [PDF](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) · [Proof guide](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) | [Main theorem](lean/dlog/DLog/Polyspace/DiscreteLog.lean#L91) · [Lean guide](lean/dlog/) | [Solver](experiments/dlog/continuous_prefix.py) · [Checks](experiments/dlog/CONTINUOUS_PREFIX.md) · [Timings](experiments/dlog/benchmarks/) |

**Binary fields.** [Preprint v1.2](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/) presents a deterministic polynomial-time algorithm for discrete logarithms in binary fields. Including all preprocessing, the algorithm runs in $\widetilde{O}(n^{14})$ time and uses $\widetilde{O}(n^9)$ space. It needs no supplied generator, order, advice, or factorization. Lean 4 verifies correctness and polynomial running time. The paper derives the explicit bit bounds separately. The manuscript is primarily AI-generated and awaits independent human review. [Verification scope](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/checks.tex) · [中文导读](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/GUIDE.zh.md)

**Finite-field discrete logarithms.** Version 2.2 gives a deterministic algorithm with worst-case bit time $L_q[1/2,2\sqrt{6}]$ and polynomial working space. It finds the least nonnegative exponent or proves nonmembership. It requires no smoothness hypothesis or factorization of $q-1$. The constants make the result theoretical.

Lean proves correctness for the polynomial-basis input, bounds weighted work and verifies individual storage bounds. The [preprint](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) proves the multitape bit-time and peak-space bounds. The earlier signed-ball algorithm is preserved in [v1.1](https://github.com/kzoacn/math/tree/dlog-v1.1).

## Reproduction

Each project has a directory in [preprints](preprints/). Its short name selects the associated [Lean](lean/), [experiment](experiments/) and [script](scripts/) directories. Run `make list` to see available projects. Start with `make RESULT=binary-dlog check-results` for the [binary-field checks](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/README.md#reproduce-the-checks). For `dlog`, the [reproduction guide](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/README.md#reproduction) covers the build, Lean checks and timing tables.
