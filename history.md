# Version history

## 13 December 2026

[Family 001](CONTENTS.md#family-001) · [`dlog-v1`](https://github.com/kzoacn/math/tree/dlog-v1)

Initial public preprint of [*Deterministic discrete logarithms in finite fields via lattice Gaussian sums*](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/) by Kaiyi Zhang.

- [The paper](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) gives the finite-field algorithm and the bit and space analysis.
- A [shorter prime-field proof](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) illustrates the rectangular construction over the field of seven elements.
- [The Lean development](lean/) includes the prime-field solver, its weighted count, and supplementary results for extensions.
- [The experiments](experiments/) include reconstruction tests, timing comparisons and the data required to regenerate the tables.
