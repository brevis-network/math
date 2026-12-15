# A machine-checked subexponential algorithm for elliptic curve discrete logarithms

**Kaiyi Zhang** · Tsinghua University · Version 1 · 16 December 2026

[Paper, 29 pages](paper.pdf) · [Proof guide](proof-guide.md) · [中文导读](GUIDE.zh.md) · [Lean sources](../../lean/ec-dlog-lean/) · [Release and proof export](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1) · [Citation](CITATION.cff)

Let $K=\mathbb F_p[Z]/(f)$ have $q$ elements. Given a smooth long Weierstrass equation over $K$ and two rational points $P,Q$, the problem is to return the least nonnegative $i$ with $[i]P=Q$, or report that none exists.

**Theorem 1.1.** For some absolute $c>0$, a fixed deterministic single-tape machine solves this problem in worst-case bit time

$$
 L_q[1/2,c]=\exp\!\left((c+o(1))\sqrt{\ln q\,\ln\ln q}\right).
$$

The bound includes preprocessing and output. All characteristics are allowed. A second machine also returns the order of the base, even when the target is outside the cyclic subgroup. The prime, irreducible polynomial, curve and points are given. No group order, factorization, advice or membership certificate is supplied.

## Scope

- The [formal specification](../../lean/ec-dlog-lean/certified/ECSolve/Specification.lean) defines the digit and point codes, transition count and output relation. [Verification.lean](../../lean/ec-dlog-lean/certified/ECSolve/Verification.lean) gives the completed theorems.
- The constant is existential. The [15 December paper](https://github.com/kzoacn/math/tree/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/) proposes $\sqrt{12}$ via a different summation scheme and gives a separate working-space estimate. These sharper claims remain outside the present formal result.
- [Section 8](build/time.tex) optimizes an upper bound with the same symbolic compiler exponent for two digit choices. The size of an interpolation table and the cost of a machine run are distinct quantities.
- [Section 9](build/checks.tex) specifies the scope of the Lean and external checks. No practical performance or security conclusion is inferred from the asymptotic theorem or the small examples.

## Materials

| Material | Where to start |
| --- | --- |
| Manuscript | [PDF](paper.pdf), [pdfLaTeX entry](build/main.tex), [TeX ZIP](https://raw.githubusercontent.com/kzoacn/math/main/preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/hexagon-source.zip), [ZIP checksum](hexagon-source.sha256) |
| Source verification | [Lean instructions](../../lean/ec-dlog-lean/README.md), [complete build record](../../lean/ec-dlog-lean/verification/build-all.txt) |
| Proof-term checks | [Independent checkers](../../lean/ec-dlog-lean/checks/), [standalone propositions](../../lean/ec-dlog-lean/checks/Expected.lean), [compressed proofs](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1) |
| Small examples | [Seven finite checks](../../experiments/ec-dlog-lean/), [Lean examples](../../lean/ec-dlog-lean/certified/Examples.lean) |
| Reproduction | [Commands](../../scripts/ec-dlog-lean/), [checksums](SHA256SUMS.txt) |

For a quick local check run `make RESULT=ec-dlog-lean check-results` at repository root. The full source rebuild uses `make RESULT=ec-dlog-lean verify PACKAGES=/path/to/.lake/packages`. The release has a self-contained project archive excluding the external Lean toolchain and Mathlib.

## Provenance

Kaiyi Zhang set the research objective. OpenAI Codex contributed substantially to algorithm design, derivations, Lean formalization, finite tests, proof checking and writing. This manuscript is primarily AI-generated. As of this version, no part of the work has been both checked and understood by a human.

The preprint and companion notes use [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt). The code uses the [MIT License](../../lean/ec-dlog-lean/LICENSE).
