# ECSolve

[Problem statement](ECSolve/Specification.lean) · [End-to-end theorem](ECSolve/Verification.lean) · [Reproduction](../README.md) · [Checksums and logs](../verification/) · [External checkers](../checks/)

The main import is `ECSolve`. The ordinary build includes 508 modules and the direct example checks. Add `import ECSolve.TunedResult` to inspect the separate parameter refinement. The 522-module build loads all shipped local dependencies, including the analytic support in `auxiliary` and the shared identities in `../formal/ECIdentity`.

In this directory, run `python3 -BS check.py /path/to/.lake/packages --all --jobs 2` for the full source check. Use a package cache built with the pinned toolchain and Mathlib revision. The Python checker is the recorded reproduction path.

[输入与编码](Input.zh.md) · [全群湮灭数](Count.zh.md) · [论文中文导读](../../../preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/GUIDE.zh.md)
