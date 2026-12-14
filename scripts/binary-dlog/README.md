# Building the binary-field preprint and source bundle

Use the [root Makefile](../../Makefile) with `RESULT=binary-dlog`. See the [preprint guide](../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/README.md#reproduce-the-checks) for the verification targets.

* `make RESULT=binary-dlog paper` runs [build_paper.py](build_paper.py). It creates a flat ZIP with `main.tex` and exactly its 31 chapter inputs. Three runs of pdfLaTeX with shell escape disabled in an empty directory produce the deposited PDF. Use `check-paper` to compare the committed version without changing it.
* `make RESULT=binary-dlog source` runs [assemble.py](assemble.py). It restores the relative Markdown links and paths in the independent source layout, verifies each member against [the manifest](standalone.sha256) and runs [build_release.py](build_release.py) **inside that temporary tree**. The archive must match the [release checksums](../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/SHA256SUMS.txt).
* To reconstruct every archive, first collect the `proof/`, `bitproof/` and `singleproof/` directories containing the compressed statement and proof pairs from the corresponding downloads. Pass their parent directory to `python3 -BS scripts/binary-dlog/assemble.py --proof-dir /path/to/output`. Add `--check` to leave the output directory untouched.

Generated assets live in `dist/binary-dlog/`. The paper requires Python 3.10+, TeX Live with pdfLaTeX and Poppler. The release used pdfTeX 1.40.25 (TeX Live 2023) and Python 3.12. Different TeX distributions, fonts or compression-library versions can change file hashes. Exact hash checks target the published version.
