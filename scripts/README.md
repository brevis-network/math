# Build and verification scripts

Run `make list` at the repository root to discover projects. The root [Makefile](../Makefile) loads the rules in `scripts/<project>/targets.mk` for the selected project. Each project defines its own commands.

| Project | Rules | Documentation |
| --- | --- | --- |
| [`ec-dlog-sqrt12`](ec-dlog-sqrt12/) | [Build and verification targets](ec-dlog-sqrt12/targets.mk) | [Reproduction guide](ec-dlog-sqrt12/README.md) |
| [`ec-dlog-lean`](ec-dlog-lean/) | [Build and verification targets](ec-dlog-lean/targets.mk) | [Reproduction guide](ec-dlog-lean/README.md) |
| [`ec-dlog`](ec-dlog/) | [Build and verification targets](ec-dlog/targets.mk) | [Reproduction guide](ec-dlog/README.md) |
| [`binary-dlog`](binary-dlog/) | [Build and verification targets](binary-dlog/targets.mk) | [Reproduction guide](../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/README.md#reproduce-the-checks) |
| [`dlog`](dlog/) | [Build and verification targets](dlog/targets.mk) | [Reproduction guide](../preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/README.md#reproduction) |

For a new result, choose a short project name. Use it in the corresponding subdirectories of `scripts/`, `lean/`, and `experiments/` as applicable. Keep the preprint and its citation metadata together in `preprints/`. Add links to the [results table](../README.md#results) and [contents](../CONTENTS.md).

A file named `scripts/<project>/targets.mk` makes the project available through `make RESULT=<project>`. Its recipes can use `PROJECT_SCRIPTS`, `PROJECT_LEAN`, and `PROJECT_EXPERIMENTS` for the three directories. Generated archives go in `dist/<project>/` so builds for different results can coexist.
