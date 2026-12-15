# Fixed examples for the elliptic curve preprint

[Preprint](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/) · [Verification scope](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/verification.tex) · [Reproduction](../../scripts/ec-dlog/)

The programs exercise finite identities, precision estimates, special families and failure cases. All curve and point inputs are fixed in the sources. These are mathematical examples, with no implementation of the full worst-case search algorithm or prediction of its practical running time.

## Three examples with no external packages

Run `make RESULT=ec-dlog examples` from the repository root. [paper_examples.py](paper_examples.py) uses standard-library arithmetic throughout. Its [expected output](paper-examples.txt) is separate from the two archived test suites.

| Example | What is checked |
| --- | --- |
| 2.3 | Four rows of the telescoping-weight table over $\mathbb F_{13}$. The program also checks all 37 signed indices from $-18$ to $18$. |
| 5.2 | The rational weights $1,-15,1/3$ on shells $0,2,66$ yield total weight one for all 25 residue pairs modulo five. |
| 12.3 | On the curve over $\mathbb F_{47}$ the true order is 53. The proposed multiple 901 passes both coordinate tests if the small-order step is skipped. The three coefficients in the two-torsion label are tested symbolically. |

## Archived computations

The [original 22 programs](checks/) have a [combined transcript](verification/samples.log). Each of the [95 additional programs](research/) has a same-stem `.log` file. Some of the latter explore rejected approaches or conditional hypotheses. Each statement should be read with its corresponding note.

| Topic | Program | Result |
| --- | --- | --- |
| Confluent determinants and regular quotients | [net_identities.py](checks/net_identities.py) | [Combined log](verification/samples.log) |
| Scalar rounding and interval enclosures | [certified_scalar.py](checks/certified_scalar.py) | [Combined log](verification/samples.log) |
| Geometric interpolation and finite residues | [stream_projection.py](checks/stream_projection.py) | [Combined log](verification/samples.log) |
| Joint windows and common extrapolation | [test_windows.py](research/test_windows.py) | [Transcript](research/test_windows.log) |
| Kernel calibration at finite points | [test_kernel_oracle.py](research/test_kernel_oracle.py) | [Transcript](research/test_kernel_oracle.log) |
| Leading coefficients and repeated roots | [test_kernel_at_infinity.py](research/test_kernel_at_infinity.py) | [Transcript](research/test_kernel_at_infinity.log) |
| Orders divisible by the characteristic and even orders | [test_kernel_general.py](research/test_kernel_general.py) | [Transcript](research/test_kernel_general.log) |
| Subgroup membership | [test_glued_quotient.py](research/test_glued_quotient.py) | [128 acceptances and 72 rejections](research/test_glued_quotient.log) |
| Order test | [test_order_reflection.py](research/test_order_reflection.py) | [71 cases](research/test_order_reflection.log) |
| Common solvability across rows | [test_joint_membership.py](research/test_joint_membership.py) | [Transcript](research/test_joint_membership.log) |

The [original manifest](verification/SHA256SUMS) uses the restored paths. Run `make RESULT=ec-dlog assemble` before using its relative filenames. The [combined supplementary log](../../scripts/ec-dlog/research/verify.log) records both finite checks and a separate Lean audit. Software is licensed under [MIT](LICENSE).
