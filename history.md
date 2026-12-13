# Version history

## 13 December 2026

[Family 001](CONTENTS.md#family-001) · `dlog` · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v1) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v1)

Initial preprint of [*Deterministic discrete logarithms in finite fields via lattice Gaussian sums*](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/).

- [The paper](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) gives the finite-field algorithm and the bit and space analysis.
- A [shorter prime-field proof](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) illustrates the rectangular construction over the field of seven elements.
- [The Lean development](lean/dlog/) includes the prime-field solver, its weighted count, and supplementary results for extensions.
- [The experiments](experiments/dlog/) include reconstruction tests, timing comparisons, and the data required to regenerate the tables.

The release predates the project subdirectories. Its versioned links keep the original paths. On the main branch the corresponding directories are `lean/dlog/`, `experiments/dlog/`, and `scripts/dlog/`.
