# Binary discrete logarithms in Lean 4

[Preprint](../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/paper.pdf) · [Proof guide](../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/short-proof.md) · [Verification scope](../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/checks.tex) · [Proof downloads](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.3) · [中文说明](formal/README.md)

The public specification fixes one deterministic single-tape machine before quantifying over the input. An input concatenates the coefficients of the modulus and two elements, low bits first. The machine must halt on every word. It rejects invalid encodings. A valid answer gives the exact order of the base together with the least logarithm, or a witness of nonmembership.

## Read the statement before the proof

| Formulation | Statement | Proof and checks |
|---|---|---|
| Mathlib polynomials and a single tape | [PublicStatement.lean](formal/BinaryPT/PublicStatement.lean#L57) | [Solve.lean](formal/BinaryPT/Solve.lean#L14) · [Encoding coverage](checks/Coverage.lean) |
| Lists of bits, XOR convolution, tape indexed by integers | [BitDLPStatement.lean](bare/BitDLPStatement.lean#L95) | [Equivalence](bare/BitDLPEquivalence.lean) · [BitDLPSolve.lean](bare/BitDLPSolve.lean) |
| Fixed exponent $2^{2^{1139}}$ for the single-tape bound | [SingleStatement.lean](priced/SingleStatement.lean#L12) | [Quantitative construction](priced/README.md) · [SingleSolve.lean](priced/SingleSolve.lean) |
| Abstract finite binary fields | [AbstractField.lean](checks/AbstractField.lean) | [Application](checks/AbstractApply.lean) |

The [extra proofs](extra/) cover selected identities and inequalities used in the faster algorithms. The actual multitape costs $n^{9.6618+o(1)}$ and $\widetilde O(n^{8.486})$ in working bits are analyzed in the paper. The [opaque representation](oracle/) has its own proof and model.

## From a checkout

Use Linux, Bash, Python 3.10+, GNU coreutils and [Elan](https://github.com/leanprover/elan). The [toolchain](formal/lean-toolchain) and [Mathlib commit](formal/lake-manifest.json) are pinned. From the root of the repository run

```bash
make RESULT=binary-dlog check-results
make RESULT=binary-dlog check-lean
make RESULT=binary-dlog check-fresh
```

The first command checks recorded hashes and numerical certificates. The next builds the theorem and checks the independent statements, the abstract-field consequence, and seven supplementary modules. The last command replays the main theorem and imports from an empty kernel environment. To build only the theorem, run `lake build BinaryPT.Solve` inside [formal/](formal/).

Run the numerical construction separately from this directory with `python3 -BS priced/run.py --jobs 2 --replay --fresh` after building the main project. It creates a new directory outside the checkout. Some reductions need over 10 GiB of memory. The explicit exponent is a conservative upper bound.

## From a proof download

Choose one archive with a proof on the [release page](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.3). The files inside each `output/` subdirectory of this checkout are digests. Compressed exports are attached to the tagged release. For example, after extracting `binary-logarithms-complete.zip` enter `binary-logarithms/` and run

```bash
sha256sum --check --quiet SHA256SUMS
bash checks/external.sh output/proof compare
```

This checks the exact prefix of the public statement, the final theorem type and the axiom inventory. Follow [the checker instructions](checks/README.md) to run full type checking. The [Mathlib](checks/logs/recheck-external-proof.log), [bit](checks/logs/recheck-external-bitproof.log) and [numerical](priced/logs/) records report six configurations with shared components. Only `propext`, `Classical.choice` and `Quot.sound` occur in the respective proof exports.
