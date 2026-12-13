# Math

Mathematical preprints, formal proofs and computational checks by **Kaiyi Zhang**, Tsinghua University.

[Contents](CONTENTS.md) · [Version history](history.md) · [Lean index](lean/formalization.yaml) · [Licenses](LICENSE)

## [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/)

**Preprint · 13 December 2026 · [Version 1](https://github.com/kzoacn/math/releases/tag/dlog-v1)**

[Read the paper](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) · [Short prime-field proof](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) · [LaTeX source](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/main.tex) · [Lean formalization](lean/README.md) · [Experiments](experiments/README.md) · [Timing data](experiments/benchmarks/README.md)

Given a finite field of order $Q$ in a polynomial basis and two nonzero elements $g,h$, the paper gives a deterministic algorithm to return the least nonnegative $x$ with $g^x=h$, or decide that none exists. The base can generate a proper subgroup. The method does not need a factorization of $Q-1$ or a search for smooth numbers.

$$
\ln T \le \sqrt{6\ln Q\,\ln\ln Q}+O(\sqrt{\ln Q}),
\qquad \ln S=O(\sqrt{\ln Q}).
$$

Here $T$ is worst-case bit time and $S$ is working space in bits. The large constants make this a theoretical bound. The [comparison with baby-step giant-step and Pollard rho](experiments/benchmarks/README.md#python) reports the branches actually timed.

### What is proved where

| Result | Start here |
| --- | --- |
| Finite-field algorithm, proof of the bit bound and peak space | [Theorem 1.1 and Section 8](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) |
| Prime-field correctness on natural-number inputs | [`PrimeFieldAnswer.correct`](lean/verification/PrimeField.lean#L36) |
| Prime-field correctness and asymptotic weighted operation count | [`PrimeFieldAnswer.main`](lean/verification/PrimeField.lean#L67) and [`DLog.FastPair.main`](lean/DLog/FastPair.lean#L61) |
| Recovery from one root per auxiliary prime under local block hypotheses | [`Blocks.count_of_blocks`](lean/verification/Blocks.lean#L827) |
| Verification records and limitations | [Lean audit](lean/verification/README.md) and [numerical checks](experiments/verification/README.md) |

The Lean development proves a weighted count for the prime-field algorithm. For general extension fields it covers selected algebraic steps. The complete bit-time and working-space arguments are in the paper. This is an unrefereed preprint.

### Reproduce the work

The [release](https://github.com/kzoacn/math/releases/tag/dlog-v1) includes the [pdfLaTeX archive](https://github.com/kzoacn/math/releases/download/dlog-v1/hexagon-source.zip) and the [SHA-256 checksums](https://github.com/kzoacn/math/releases/download/dlog-v1/SHA256SUMS.txt). For an exact checkout of the version cited in the paper, run

```sh
git clone --branch dlog-v1 --depth 1 https://github.com/kzoacn/math.git
cd math
make check-results
```

From the repository root, choose the checks you need. The [paper guide](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/README.md), [Lean guide](lean/README.md) and [experiment guide](experiments/README.md) describe the dependencies and smaller checks.

| Command | Output or check |
| --- | --- |
| `make paper` | Compile the source archive with pdfLaTeX and write the preprint and `dist/hexagon-source.zip` |
| `make check-results` | Recompute all five timing tables and the quadrature call count with the Python standard library |
| `make test` | Run the Python solver and baseline tests after installing [the requirements](experiments/requirements.txt) |
| `make check-lean` | Build the pinned Lean library, run the axiom audits and replay the library and supplements |
| `make check-paper` | Check exact PDF reproduction on the same TeX installation |
| `make verify` | Run all four checks above |

### Authorship and reuse

Kaiyi Zhang proposed the research objective. OpenAI Codex contributed substantially to the design, derivations, formalization, software, experiments and writing. The [paper](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) records the scope of this assistance.

The preprint and its LaTeX sources are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Lean and software are licensed under [MIT](LICENSES/MIT.txt). See [citation metadata](CITATION.cff).
