# Building and checking the elliptic curve preprint

[Project overview](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/) · [Verification scope](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/verification.tex) · [Make rules](targets.mk)

Run from the repository root. The archived research layout is assembled under `dist/ec-dlog/companion/`. Only the `paper` and `source` targets rebuild tracked publication files. The check targets leave those files unchanged.

| Command after `make RESULT=ec-dlog` | Purpose | Tools |
| --- | --- | --- |
| `examples` | Recompute the three examples printed in the English paper | Python 3.10+ |
| `check-source` | Verify TeX inputs, labels, bibliography, archive contents and SHA-256 | Python |
| `assemble` | Reconstruct and verify all 591 research files | Python |
| `check-results` | Check the archived transcripts and manifest, test English PDF destinations and rerun the printed examples | Python, pypdf |
| `check-paper` | Compile from the ZIP in a clean directory and compare against the published PDF | Python, pdfLaTeX |
| `test` | Rerun all 22 original example programs | Python, mpmath, SageMath, Bash |
| `check-lean` | Recompile the 64 original project modules and audit dependencies | Lean, mathlib, Bash, Python |
| `check-supplement` | Rerun the 95 additional programs and 41-module audit, then check all Chinese supplements | All preceding replay dependencies, pypdf and GNU coreutils |
| `verify` | Run the source, PDF and record checks, followed by all three replay steps | All of the above |
| `paper` | Rebuild the submitted-format ZIP, its digest and the English PDF | Python, pdfLaTeX |
| `source` | Rebuild only the TeX ZIP and digest | Python |

## Tool versions for this snapshot

The comparison environment used Python 3.12.12, mpmath 1.3.0, pypdf 6.13.3, SageMath 10.7, Lean 4.30.0-rc2 for Linux x86-64, and pdfTeX 1.40.25 from TeX Live 2023. The [entry point](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/main.tex) lists the LaTeX packages. A TeX Live installation with the standard LaTeX extra packages and recommended fonts covers this configuration. Versions, fonts, compression libraries and platform banners can affect exact hashes and transcripts. A byte difference should be examined separately from the mathematical assertions.

## Replaying from the assembled directory

Install the matching Lean toolchain via elan. For an initial Lake setup the assembled project contains the [pinned mathlib revision](../../lean/ec-dlog/formal/lakefile.toml).

```sh
make RESULT=ec-dlog assemble
(
  cd dist/ec-dlog/companion/formal
  lake update
  lake exe cache get
)
make RESULT=ec-dlog verify
```

To reuse compiled dependencies, set `PACKAGES` to the parent directory of `mathlib/` and the other Lake package checkouts. The two audit scripts compare the mathlib Git revision against the pin before using its build.

```sh
make RESULT=ec-dlog test
make RESULT=ec-dlog check-lean PACKAGES=/path/to/.lake/packages
make RESULT=ec-dlog check-supplement PACKAGES=/path/to/.lake/packages
```

[replay.py](replay.py) unsets `PYTHONOPTIMIZE`, runs each selected command from the restored root and compares the output byte for byte. The original audit and the supplementary one share the module `Rate`. A total of 104 distinct modules is covered. Neither audit checks the entire mathematical argument.

## What the assembler preserves

[record.json](record.json) specifies the source and archived path of every member, its SHA-256 and the reverse mapping for relative Markdown links. [assemble.py](assemble.py) restores links to the original layout in memory, checks the digest, then writes each file. It refuses to overwrite a different local copy. If the working copy in `dist/` has been edited, preserve it separately before assembling a new version. The original 145-file manifest and all 14 Chinese PDFs are included. The [external sources note](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/external-sources.md) identifies historical references to separate projects. Those adjacent projects are not needed for the replay.

The archived [paper builder](paper/) and [supplementary builders](research/) use the restored directory layout and their original dependencies. The English [build script](build_paper.py) is independent of those Chinese builders. It makes a flat ZIP of 17 TeX files, compiles it three times with shell escape disabled and checks that the last two PDFs agree. Logs are written under `dist/ec-dlog/build/`.
