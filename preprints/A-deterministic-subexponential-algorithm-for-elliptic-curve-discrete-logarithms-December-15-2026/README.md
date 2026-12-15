# A deterministic subexponential algorithm for elliptic curve discrete logarithms

**Kaiyi Zhang** · Tsinghua University · 15 December 2026 · Research preprint, version 1

[Read the paper](paper.pdf) · [Proof guide](short-proof.md) · [Results and limitations](results.md) · [中文导读](GUIDE.zh.md) · [4 页导读](guide.zh.pdf) · [交互图解](explainer.zh.html) · [Citation](CITATION.cff)

Given a smooth elliptic curve over an explicit finite field and two rational points $P,Q$, find the least nonnegative $i$ for which $[i]P=Q$, or decide that no such integer exists. The general algorithm receives no point order, group-order factorization or subgroup promise.

**Status.** This is a proposed proof awaiting independent review. The text is primarily AI-generated. As of this version, no part of the work has been both checked and understood by a human. Lean verifies selected steps under their stated hypotheses. The fixed examples support individual calculations. The complete mathematical proof and worst-case bit bounds remain to be independently checked.

## Main claims

Write $L_q[1/2,c]=\exp((c+o(1))\sqrt{\ln q\ln\ln q})$ and $n=3+\lceil\log_2 q\rceil$. The proposed bounds below are deterministic classical bit bounds with $2^{O(\sqrt n)}$ working bits. The English manuscript makes no GRH assumption.

| Task | Inputs beyond the field and curve | Time | Location |
| --- | --- | --- | --- |
| Search or establish nonmembership | $P,Q$, arbitrary characteristic | $L_q[1/2,\sqrt{12}]$ | Theorem 1.1, [cost calculation](build/cost.tex) |
| Decide subgroup membership | $P,Q$, characteristic at least five | $L_q[1/2,2]$ | Theorem 1.2(i), [translation sums](build/membership.tex) |
| Test a proposed order | $P$ and an integer $1\le M\le4q$, characteristic at least five | $L_q[1/2,2]$ | Theorem 1.2(ii), [inversion test](build/order.tex) |
| Evaluate a cyclic quotient and its kernel polynomial | $P$, its **true order** and an argument, characteristic at least five | $L_q[1/2,2]$ | Theorem 1.2(iii), [calibration](build/kernel.tex) |

The two decision procedures and the evaluation procedure do not recover the integer $i$. The [original Chinese manuscript](supplement/output/pdf/elliptic-discrete-logarithms.pdf) gives the earlier constant $3\sqrt2$. The [joint interval argument](supplement/research/joint-windows.md) gives the improvement used in this version. Other constants require additional hypotheses or address different outputs. See the [results table](results.md).

## Files for the reader

| Material | Entry point |
| --- | --- |
| English preprint | [40-page PDF](paper.pdf) · [pdfLaTeX source](build/main.tex) · [Bibliography](build/references.tex) |
| TeX-only submission files | [Download ZIP](https://raw.githubusercontent.com/kzoacn/math/main/preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/hexagon-source.zip) · [SHA-256](hexagon-source.sha256) · [Individual inputs](build/) |
| Formal checks | [Lean guide](../../lean/ec-dlog/) · [Audit code](../../lean/ec-dlog/formal/Audit.lean) · [Verification scope](build/verification.tex) |
| Numerical and exact examples | [Experiment guide](../../experiments/ec-dlog/) · [Examples in this paper](../../experiments/ec-dlog/paper_examples.py) |
| Chinese supporting record | [14 PDFs by topic](GUIDE.zh.md#中文文稿索引) · [Four-page guide](guide.zh.pdf) · [Original proof notes](supplement/notes/README.md) · [Research index](supplement/research/README.md) |
| Research in progress | [Open targets](supplement/roadmap/constants.md) · [External dependencies of special cases](external-sources.md) |
| Reproducibility | [Project scripts](../../scripts/ec-dlog/) · [Artifact checksums](SHA256SUMS.txt) |

To try the finite example and compare cost models, save the [Chinese interactive explanation](explainer.zh.html) and open it in a browser. It works offline. The [Chinese guide](guide.zh.pdf) uses the same numbering as the [Chinese index](GUIDE.zh.md#中文文稿索引).

The ZIP contains only `main.tex` and its 16 direct inputs. It builds with pdfLaTeX and no shell escape. It is prepared for [Hexagon](https://hexagonmath.org/about). This directory makes no claim of acceptance or external review.

## Reproduce the checks

Run these commands from the root of [kzoacn/math](../../). The first command uses only Python 3.10 or later and its standard library. The next needs `pypdf`. It checks archived transcripts and reruns the three short examples. The third recompiles from the ZIP and compares the PDF byte for byte.

```sh
make RESULT=ec-dlog examples
make RESULT=ec-dlog check-results
make RESULT=ec-dlog check-paper
```

For a fresh full replay, use SageMath, Python with `mpmath` and `pypdf`, a pdfLaTeX installation and Lean with the pinned mathlib. See the [tool versions and replay instructions](../../scripts/ec-dlog/README.md). With the prebuilt package directory available, run

```sh
make RESULT=ec-dlog verify PACKAGES=/path/to/.lake/packages
```

The original research paths are reconstructed under `dist/ec-dlog/companion/`. The assembler checks all 591 restored files against their recorded SHA-256 digests. It leaves other projects untouched. The fixed programs are intended for small mathematical examples. This project contains no implementation of the complete asymptotic search algorithm.

## Attribution

Kaiyi Zhang set the research objective. OpenAI Codex contributed substantially to the algorithm design, derivations, proof scripts, finite checks, verification and writing. The [paper and companion notes](../../LICENSE) use CC BY 4.0. The [software](../../experiments/ec-dlog/LICENSE) and [Lean sources](../../lean/ec-dlog/LICENSE) use the MIT License. The existing licenses of external works are unchanged.
