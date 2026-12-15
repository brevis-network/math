<h1 align="center">Math</h1>

<p align="center">
  Mathematical preprints, formal proofs, and reproducible experiments<br>
  <a href="CONTENTS.md">Papers</a> ·
  <a href="lean/">Lean 4</a> ·
  <a href="experiments/">Experiments</a> ·
  <a href="scripts/">Build guides</a>
</p>

## Results

### Discrete logarithms

| Preprint | Worst-case time and Lean 4 scope |
| :--- | :--- |
| **Elliptic curves · single-tape algorithm**<br>[PDF][single-pdf] · [Guide][single] · [中&#8288;文][single-zh] | $L_q[1/2,\sqrt{12}]$<br>[Conditional time bounds](lean/ec-dlog-sqrt12/) |
| **Elliptic curves · machine-checked search**<br>[PDF][verified-pdf] · [Guide][verified] · [中&#8288;文][verified-zh] | $L_q[1/2,c]$<br>[Correctness and bit time](lean/ec-dlog-lean/) |
| **Elliptic curves · multitape algorithm**<br>[PDF][multi-pdf] · [Guide][multi] · [中&#8288;文][multi-zh] | $L_q[1/2,\sqrt{12}]$<br>[Selected lemmas](lean/ec-dlog/) |
| **Binary fields** $\mathbb{F}_{2^n}$<br>[PDF][binary-pdf] · [Guide][binary] · [中&#8288;文][binary-zh] | $\widetilde O(n^{14})$<br>[Correctness and polynomial time](lean/binary-dlog/) |
| **General finite fields**<br>[PDF][field-pdf] · [Guide][field] · [中&#8288;文][field-zh] | $L_q[1/2,2\sqrt{6}]$<br>[Correctness and weighted cost](lean/dlog/) |

The [Lean theorem for elliptic curves](lean/ec-dlog-lean/certified/ECSolve/Verification.lean) leaves $c>0$ unspecified. Both $\sqrt{12}$ bounds await full formal verification.

*These preprints await independent review. The elliptic curve and binary field papers are primarily AI-generated.*

## Reproduction

Run `make list` at the repository root, then follow the [build guide](scripts/) for your project.

---

[Releases](https://github.com/kzoacn/math/releases) · [Version history](history.md) · [Licenses](LICENSE)

[single]: preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/proof-guide.md
[single-pdf]: preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/paper.pdf
[single-zh]: preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/GUIDE.zh.md

[verified]: preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/proof-guide.md
[verified-pdf]: preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/paper.pdf
[verified-zh]: preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/GUIDE.zh.md

[multi]: preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/short-proof.md
[multi-pdf]: preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/paper.pdf
[multi-zh]: preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/GUIDE.zh.md

[binary]: preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/short-proof.md
[binary-pdf]: preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/paper.pdf
[binary-zh]: preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/GUIDE.zh.md

[field]: preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md
[field-pdf]: preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf
[field-zh]: preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/GUIDE.zh.md
