# Version history

## 13 December 2026

### Discrete logarithms, version 1.1

[Family 001](CONTENTS.md#family-001) · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v1.1) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v1.1)

The [revised abstract](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/README.md#abstract) states the worst-case bit bound in $L$ notation. It explains that the algorithm does not search for smooth integers or polynomials, and that the proof needs no smoothness assumptions or estimates. The theorems, proofs, and experiments are unchanged. The paper retains its citation to the original code and data in `dlog-v1`.

### Discrete logarithms, version 1

[Family 001](CONTENTS.md#family-001) · `dlog` · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v1) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v1)

Initial preprint of [*Deterministic discrete logarithms in finite fields via lattice Gaussian sums*](https://github.com/kzoacn/math/tree/dlog-v1/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/).

- [The paper](https://github.com/kzoacn/math/blob/dlog-v1/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) gives the finite-field algorithm and the bit and space analysis.
- A [shorter prime-field proof](https://github.com/kzoacn/math/blob/dlog-v1/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) illustrates the rectangular construction over the field of seven elements.
- [The Lean development](https://github.com/kzoacn/math/tree/dlog-v1/lean/) includes the prime-field solver, its weighted count, and supplementary results for extensions.
- [The experiments](https://github.com/kzoacn/math/tree/dlog-v1/experiments/) include reconstruction tests, timing comparisons, and the data required to regenerate the tables.

The release predates the project subdirectories. Its versioned links keep the original paths. On the main branch the corresponding directories are `lean/dlog/`, `experiments/dlog/`, and `scripts/dlog/`.
