# Reproducing Elliptic Curve Discrete Logarithms in L[1/2] Time

[Paper](../../preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/) · [Lean](../../lean/ec-dlog-sqrt12/) · [Finite tests](../../experiments/ec-dlog-sqrt12/) · [Release](https://github.com/kzoacn/math/releases/tag/ec-dlog-sqrt12-v1)

Run the commands below at the repository root. The short name is `ec-dlog-sqrt12`. The top-level Makefile discovers the [targets](targets.mk) automatically.

## Paper and examples

Use Python 3.10 or later, pdfLaTeX and mpmath 1.3.0. With the desired interpreter active, install the numerical dependency if necessary.

~~~sh
python3 -m pip install -r experiments/ec-dlog-sqrt12/requirements.txt
make RESULT=ec-dlog-sqrt12 check-source
make RESULT=ec-dlog-sqrt12 check-paper
make RESULT=ec-dlog-sqrt12 check-results
~~~

[build_paper.py](build_paper.py) checks that the TeX archive contains exactly the 14 files used by `main.tex`, including the embedded bibliography. The paper check extracts that archive into a clean directory, disables shell escapes, runs pdfLaTeX three times and compares the resulting bytes with the tracked PDF. Reproducing the PDF hash may require the same TeX Live 2023 installation and fonts. The `source` and `paper` targets regenerate the archive and the manuscript respectively.

[reproduce.py](reproduce.py) checks the [paper manifest](../../preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/SHA256SUMS.txt), [code manifest](sources.sha256), source digests in the Lean reports and the complete transcript of the seven finite tests. `check-results` uses the archived Lean reports. For fresh compilation use the targets below. The `examples` target also prints the full finite transcript.

## Lean

Use the [pinned toolchain](../../lean/ec-dlog-sqrt12/lean-toolchain) and the same Mathlib packages as [the full machine theorem](../../lean/ec-dlog-lean/README.md#build-from-source). Set `PACKAGES` to the directory holding the already built `mathlib` and its sibling packages.

~~~sh
make RESULT=ec-dlog-sqrt12 check-lean PACKAGES="$PACKAGES"
make RESULT=ec-dlog-sqrt12 check-fresh PACKAGES="$PACKAGES"
~~~

Both targets recompile the standalone proofs, check every local declaration for unexpected axioms and replay the modules. The second additionally replays all imports starting with an empty environment. To compare against the published `rate` and `halts` definitions, create the archived objects or use a matching clean build with sources retained.

~~~sh
work=$(mktemp -d)
python3 -BS lean/ec-dlog-lean/certified/check.py "$PACKAGES" --jobs 2 \
  --build-dir "$work/objects" --logdir "$work/logs"
make RESULT=ec-dlog-sqrt12 check-interface PACKAGES="$PACKAGES" V1_OBJECTS="$work/objects"
~~~

The interface check adds two declarations to the 17 standalone entry points. It still assumes the time charges and head confinement stated in Section 10. The complete Lean theorem in the other project has an existential time constant.

## Rebuild the release files

~~~sh
make RESULT=ec-dlog-sqrt12 verify PACKAGES="$PACKAGES"
make RESULT=ec-dlog-sqrt12 release
(cd dist/ec-dlog-sqrt12 && sha256sum -c SHA256SUMS.txt)
~~~

`verify` combines the paper, stored evidence, examples and standalone Lean checks. `release` checks the paper and recorded results, runs the finite tests and writes local files under `dist/ec-dlog-sqrt12/`. It performs no upload. The source ZIP is the pdfLaTeX input. The separate proof ZIP contains the test programs, selected Lean files, logs and instructions. The interactive guide is a standalone HTML file with a Chinese explanation of the parameter choice.
