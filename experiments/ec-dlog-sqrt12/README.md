# Finite checks for Elliptic Curve Discrete Logarithms in L[1/2] Time

[Preprint](../../preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/) · [Expected output](finite-tests.txt) · [Reproduction](../../scripts/ec-dlog-sqrt12/) · [Lean checks](../../lean/ec-dlog-sqrt12/)

These tests isolate seven parts of the mathematical argument. They cover finite examples and deliberate mistakes in the order of operations. They cannot certify the asymptotic bound or the universal correctness of the algorithm.

Use Python 3.10 or newer with assertions enabled. The first six groups use the standard library. The final group requires [mpmath 1.3.0](requirements.txt). With this dependency installed, run `make RESULT=ec-dlog-sqrt12 examples` at the repository root. To run a single test, use `python3 -IBS check_net.py` or the corresponding filename in this directory. For the numerical group use `python3 -IB check_gaussian.py`.

| Section | Program | Comparison |
| --- | --- | --- |
| 3 | [Net identities](check_net.py) | The example over $\mathbf F_{13}$ and 2,520 comparisons involving the confluent formula, odd quotients and the recurrence. |
| 4 | [Isolation](check_spheres.py) | Six sphere families, 586 balanced digit vectors and 1,758 target residue checks. |
| 5 | [Tate expansions](check_tate.py) | 900 comparisons modulo $t^8$ over six fields, including characteristics two and three. |
| 5–6 | [Signed cones](check_cones.py) | Laurent coefficients, slope endpoints, reflections of the zero slice and parity substitutions. |
| 7 | [Lifting](check_lift.py) | Interpolation modulo 9 and 27 and independent recovery over the field of 243 elements. Incorrectly chosen lifts can give the wrong answer even when the low coefficients are divisible. |
| 10 | [Data at a node](check_locality.py) | Each of 144 independent child processes receives the evaluated data only. The test checks signed CRT and interpolation on a small algebraic example by enumerating the short phase sums. |
| 8–9, Appendix A | [Gaussian sums](check_gaussian.py) | High-precision comparisons of the doubling identity, a Gram column, the reciprocal identity and simultaneous filters. |

The node test uses all 72 units of $(\mathbf Z/9)[u]/(u^2+1)$ twice. Two evaluations give zero, and 16 give nonzero nonunits. In 124 of the remaining 126 cases, replacing the evaluation of a truncated inverse series by the inverse of an evaluation gives an incorrect result. This is why both values occur in Lemma 10.2.
