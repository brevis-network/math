# Version history

## 16 December 2026

### Elliptic Curve Discrete Logarithms in L[1/2] Time, version 1

[Family 003](CONTENTS.md#family-003) · [Release](https://github.com/kzoacn/math/releases/tag/ec-dlog-sqrt12-v1) · [Paper](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/paper.pdf) · [Proof guide](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/proof-guide.md) · [Checks](lean/ec-dlog-sqrt12/)

This 37-page manuscript gives a mathematical proof of a worst-case $L_q[1/2,\sqrt{12}]$ time bound on a single tape. It uses sphere isolation, rational weights, interpolation before division and local evaluation of each node. It keeps the dense coefficient arrays. The earlier multitape proposal and the fully verified existence theorem remain separately available. This version includes seven finite checks, conditional Lean proofs of locality and the clock estimate, and a comparison with the public specification.

### Discrete logarithms in binary fields, version 1.3

[Family 002](CONTENTS.md#family-002) · [Release](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.3) · [Tagged source](https://github.com/kzoacn/math/tree/binary-dlog-v1.3)

The [title page](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/paper.pdf) and [citation metadata](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/CITATION.cff) list Kaiyi Zhang’s affiliation as Tsinghua University. The TeX sources now specify the reference types for 33 lemmas, propositions and corollaries. The mathematical results, Lean proofs and experiments are unchanged.

### Discrete logarithms, version 2.4

[Family 001](CONTENTS.md#family-001) · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v2.4) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v2.4)

The title page and citation metadata list Kaiyi Zhang's affiliation as Tsinghua University. The body of the paper, including the references to the v2.3 proofs and experiments, is unchanged.

### Discrete logarithms, version 2.3

[Family 001](CONTENTS.md#family-001) · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v2.3) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v2.3) · [Previous Hexagon version](https://hexagonmath.org/2612.01628v1)

The main theorem, its time and space bounds and the archived short-axis timings are unchanged. The revised paper compares earlier algorithms for general finite fields, uniform theta truncation and integration over faces.

- [Section 7.2](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/integration.tex) recovers the moments of an unscaled quadratic and applies the dyadic scalar by binary splitting.
- [Lean](lean/dlog/README.md#deferred-scalar-evaluation) proves equality of the adaptive and original answers and bounds the encoding size of the pending modular matrices.
- [Section 9](experiments/dlog/MOMENTS.md) compares two complete moving-axis sums with independent references. It also records weighted inversion, small-field search with a forced continuous branch, 32 coupled cells and peak memory on one cell. A full solve with naturally long axes remains unmeasured.

### Verified elliptic curve discrete logarithms, version 1

[Family 003](CONTENTS.md#family-003) · [Release](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1) · [Paper](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/paper.pdf) · [Lean proof](lean/ec-dlog-lean/) · [Input specification](lean/ec-dlog-lean/certified/ECSolve/Specification.lean)

This companion gives an unconditional Lean proof of deterministic worst-case bit time $L_q[1/2,c]$ for some fixed $c>0$ on explicit finite-field inputs. It includes least-solution recovery, failure and an alternative output with the base order. The release provides a 508-module core, 14 additional refinement modules, exported proof terms and seven finite checks. The sharper numerical and storage estimates in the preceding paper remain separate research claims.

## 15 December 2026

### Elliptic curve discrete logarithms, version 1

[Family 003](CONTENTS.md#family-003) · [English preprint](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/paper.pdf) · [TeX ZIP](https://raw.githubusercontent.com/kzoacn/math/main/preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/hexagon-source.zip) · [Chinese guide](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/GUIDE.zh.md)

This first public version joins the earlier Chinese search argument with a joint interval calculation. The proposed general time constant is $\sqrt{12}$. The manuscript separately treats subgroup membership, checking a proposed order and known-order quotient evaluation. It includes the [limits of the machine checks](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/verification.tex). The repository preserves 14 Chinese PDFs, the original 145-file manifest, the later research notes, 104 distinct audited Lean modules and 117 archived fixed-example programs.

## 14 December 2026

### Discrete logarithms in binary fields, version 1.2

[Family 002](CONTENTS.md#family-002) · [Release](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.2) · [Tagged source](https://github.com/kzoacn/math/tree/binary-dlog-v1.2)

The [abstract](https://github.com/kzoacn/math/blob/binary-dlog-v1.2/preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/paper.pdf) now opens with the equation to be solved and the time and space bounds. The full input and output specification remains in Theorem 1.1. The rest of the abstract and all mathematical results are unchanged.

### Discrete logarithms in binary fields, version 1.1

[Family 002](CONTENTS.md#family-002) · [Release](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.1) · [Tagged source](https://github.com/kzoacn/math/tree/binary-dlog-v1.1)

The revised [title and abstract](https://github.com/kzoacn/math/blob/binary-dlog-v1.1/preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/paper.pdf) highlight the deterministic polynomial-time algorithm. The abstract gives the elementary time and space bounds, describes the Lean 4 verification and outlines the method. The mathematical results, Lean proof sources and experimental data are unchanged.

### Discrete logarithms in binary fields, version 1

[Family 002](CONTENTS.md#family-002) · [Release](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1) · [Tagged source](https://github.com/kzoacn/math/tree/binary-dlog-v1)

This separate project uses interpolation and elliptic curves in characteristic two. The [paper](https://github.com/kzoacn/math/blob/binary-dlog-v1/preprints/Discrete-logarithms-in-binary-fields-by-interpolation-and-elliptic-curves-December-14-2026/paper.pdf) distinguishes the all-input single-tape result proved in Lean from the multitape complexity estimates. Independent statement and proof exports are available for the Mathlib, bit-level and numerical single-tape formulations. The [release checksums](https://github.com/kzoacn/math/blob/binary-dlog-v1/preprints/Discrete-logarithms-in-binary-fields-by-interpolation-and-elliptic-curves-December-14-2026/SHA256SUMS.txt) include the 32-file pdfLaTeX submission archive.

## 13 December 2026

### Discrete logarithms, version 2.2

[Family 001](CONTENTS.md#family-001) · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v2.2) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v2.2)

The title page and citation metadata now list the author's name alone. The mathematical content is unchanged.

### Discrete logarithms, version 2.1

[Family 001](CONTENTS.md#family-001) · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v2.1) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v2.1)

The preprint drops the subtitle and writes the field size as $q=p^m$. The Fourier period for an auxiliary prime $r$ is $\kappa=r-1$. The theorem, proofs, algorithms and reported measurements are unchanged.

### Discrete logarithms, version 2

[Family 001](CONTENTS.md#family-001) · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v2) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v2)

The polynomial-space algorithm became the main result in version 2. It uses $L_q[1/2,2\sqrt{6}]$ deterministic bit time and $(\log q)^{O(1)}$ working bits. It needs no smoothness tests, estimates or assumptions. The earlier version gives a smaller leading time coefficient with higher memory consumption.

- The [rewritten paper](https://github.com/kzoacn/math/tree/dlog-v2/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/) uses two digit prefixes, a joint grid budget, one common lattice enumeration and modular integration over cube faces.
- The [Lean theorem](https://github.com/kzoacn/math/blob/dlog-v2/lean/dlog/DLog/Polyspace/DiscreteLog.lean#L91) covers arbitrary polynomial-basis finite fields. It combines correctness, a block size bound and a weighted count. The paper contains the bit-time and full workspace arguments.
- The [experiments](https://github.com/kzoacn/math/blob/dlog-v2/experiments/dlog/CONTINUOUS_PREFIX.md) include all nonzero pairs in nine small fields, separate mixed-box checks, and [fresh comparisons](https://github.com/kzoacn/math/tree/dlog-v2/experiments/dlog/benchmarks/) with BSGS and Pollard rho.

### Discrete logarithms, version 1.1

[Family 001](CONTENTS.md#family-001) · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v1.1) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v1.1)

The [revised abstract](https://github.com/kzoacn/math/blob/dlog-v1.1/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/README.md#abstract) states the worst-case bit bound in $L$ notation. It explains that the algorithm does not search for smooth integers or polynomials, and that the proof needs no smoothness assumptions or estimates. The theorems, proofs, and experiments are unchanged. The paper retains its citation to the original code and data in `dlog-v1`.

### Discrete logarithms, version 1

[Family 001](CONTENTS.md#family-001) · `dlog` · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v1) · [Tagged source](https://github.com/kzoacn/math/tree/dlog-v1)

Initial preprint of [*Deterministic discrete logarithms in finite fields via lattice Gaussian sums*](https://github.com/kzoacn/math/tree/dlog-v1/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/).

- [The paper](https://github.com/kzoacn/math/blob/dlog-v1/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) gives the finite-field algorithm and the bit and space analysis.
- A [shorter prime-field proof](https://github.com/kzoacn/math/blob/dlog-v1/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) illustrates the rectangular construction over the field of seven elements.
- [The Lean development](https://github.com/kzoacn/math/tree/dlog-v1/lean/) includes the prime-field solver, its weighted count, and supplementary results for extensions.
- [The experiments](https://github.com/kzoacn/math/tree/dlog-v1/experiments/) include reconstruction tests, timing comparisons, and the data required to regenerate the tables.

The release predates the project subdirectories. Its versioned links keep the original paths. On the main branch the corresponding directories are `lean/dlog/`, `experiments/dlog/`, and `scripts/dlog/`.
