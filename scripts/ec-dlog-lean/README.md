# Reproducing the verified elliptic curve result

[Manuscript](../../preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/) · [Lean project](../../lean/ec-dlog-lean/) · [Examples](../../experiments/ec-dlog-lean/) · [Release](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1)

Run these commands at repository root. Python 3.10 or later suffices for the first three.

~~~sh
make RESULT=ec-dlog-lean check-results
make RESULT=ec-dlog-lean examples
make RESULT=ec-dlog-lean check-source
~~~

The first command checks the stored checksums, module inventories, exact build inputs, declaration counts and the example transcript. It runs the independent finite examples. It does not compile Lean. The second command prints the seven tests on their own. The third checks the TeX-only archive including its internal paths and references.

## Manuscript

~~~sh
make RESULT=ec-dlog-lean check-paper
~~~

The [paper builder](build_paper.py) extracts the TeX archive into an empty directory, disables shell escapes, and runs pdfLaTeX three times. It checks for warnings and requires the last two PDFs to match. The checked-in PDF was generated with TeX Live 2023. A different TeX installation can produce a bytewise different document. Use `paper` to regenerate or `source` for just the ZIP. The entry point is `main.tex`.

## Formalization

From [the Lean project](../../lean/ec-dlog-lean/), prepare the pinned dependency tree. Set `PACKAGES` to its absolute path ending in `.lake/packages`. It must contain the built `mathlib` package and its sibling packages. No other local projects or prior compilation of the theorem are needed.

~~~sh
make RESULT=ec-dlog-lean check-lean PACKAGES="$PACKAGES"
make RESULT=ec-dlog-lean check-all PACKAGES="$PACKAGES" JOBS=2
make RESULT=ec-dlog-lean verify PACKAGES="$PACKAGES" JOBS=2
~~~

`check-lean` checks the 508-module main target. `check-all` includes 14 additional modules. The checker first takes a copy of all source inputs, adds the extra imports to the copy of the umbrella file for the larger build, and records the actual hash of each compiled input. It rejects compiler warnings and unexpected axiom dependencies. `verify` combines the material checks, the deterministic paper rebuild and the complete 522-module source check. The [full build log](../../lean/ec-dlog-lean/verification/build-all.txt) records the compiler version, individual module hashes and the complete local axiom audit.

Use [the external-checker instructions](../../lean/ec-dlog-lean/checks/) to replay exported declarations or reproduce the exports. A replay with `leanchecker --fresh` uses the Lean kernel. Nanoda and con-leche check exported declarations independently. These procedures serve different purposes.
