# A deterministic polynomial-time algorithm for discrete logarithms in binary fields

**Kaiyi Zhang** · Preprint v1.1 · 14 December 2026 · 117 pages

[Paper](paper.pdf) · [Proof guide](short-proof.md) · [TeX](build/main.tex) · [Statement](../../lean/binary-dlog/formal/BinaryPT/PublicStatement.lean) · [Lean proof](../../lean/binary-dlog/formal/BinaryPT/Solve.lean) · [Experiments](../../experiments/binary-dlog/tests/README.md) · [Citation](CITATION.cff) · [中文](README.zh.md)

We present a deterministic polynomial-time algorithm for computing discrete logarithms in $\mathbb{F}_{2^n}^{\times}$ on a classical computer. Given the field in a power basis and nonzero elements $g$ and $h$, the algorithm computes the exact order $e$ of $g$ and either returns the least nonnegative integer $x$ such that $g^x=h$ or certifies nonmembership by $g^e=1\ne h^e$. Including all preprocessing, it uses $\widetilde{O}(n^{14})$ bit operations and $\widetilde{O}(n^9)$ working bits. It needs no supplied generator, order, advice, or factorization.

We prove correctness and polynomial running time in Lean 4 and derive the stated bit bounds separately. After removing the small prime powers from $2^n-1$, we work modulo the remaining cofactor. We use a cyclic isogeny of elliptic curves and plane sections of an elliptic quartic to construct a linear system. A weighted incidence argument shows that this system determines the logarithms of selected ratios of linear factors up to a common unit. Two rounds of polynomial interpolation recover the logarithms of $g$ and $h$ up to the same unit, which cancels in a linear congruence for $x$.

## What to check

| Claim | Evidence and scope |
|---|---|
| A uniform polynomial-time algorithm | [Lean 4.33.1](../../lean/binary-dlog/formal/BinaryPT/Solve.lean) proves the existence of one finite deterministic single-tape machine with a polynomial bound on the number of transitions on every input word, including rejection of invalid encodings. |
| A numerical exponent for that model | [A separate proof](../../lean/binary-dlog/priced/README.md) fixes $k=2^{2^{1139}}$ in $(N+2)^k$ for $N$ input bits. This very large bound has little practical value. |
| Multitape bit complexity including preparation | [Theorem 1.1](build/main.tex) gives $\widetilde O(n^{14})$ time. [Theorem 15.1](build/adaptive.tex) and [Corollary 21.1](build/projector.tex) give $n^{9.6618+o(1)}$ time and $\widetilde O(n^{8.486})$ working bits. These are mathematical arguments. [Selected lemmas and arithmetic](../../lean/binary-dlog/extra/README.md) have Lean proofs. The full multitape complexity analysis has not been formalized. |
| Numerical examples | The [reference implementation](../../experiments/binary-dlog/reference/README.md) and [tests](../../experiments/binary-dlog/tests/README.md) exercise intermediate identities, small instances, and reduced parameter sets. They do not establish the general time bound or practical performance at large degrees. |

**Provenance.** The author set the research objective. OpenAI Codex contributed substantially to the algorithm design, derivations, formalization, programs, checks and writing. The text is primarily AI-generated. As of this version no part has been both checked and understood by a human. The manuscript awaits external peer review. Section 29 describes the scope of verification.

## Reproduce the checks

From a checkout of [this tag](https://github.com/kzoacn/math/tree/binary-dlog-v1.1), run the following from the repository root. The selector keeps this project separate from the general finite-field project `dlog`.

| Command | What it does |
|---|---|
| `make RESULT=binary-dlog check-paper` | Regenerate the TeX ZIP, compile its contents in an empty directory and compare the PDF and the source digest. |
| `make RESULT=binary-dlog check-results` | Verify the recorded Lean manifests and independent numerical certificates. |
| `make RESULT=binary-dlog test` | Run the extended reference checks and the eleven adaptive tests that use only the Python standard library. |
| `make RESULT=binary-dlog test-singular` | Check the singular-grid example using NumPy and python-flint. |
| `make RESULT=binary-dlog check-lean` | Build the main theorem, check the public and bit-level formulations, and replay the supplementary lemmas. |
| `make RESULT=binary-dlog source` | Assemble the self-contained source package and check every member against the release manifest. |

The tests require Python 3.10 or later with assertions enabled. The paper uses pdfLaTeX and Poppler. Use Elan with the pinned Lean version and Mathlib revision for the formal development. The first Lean build downloads its dependencies. The proof export checks below are an alternative when rebuilding is inconvenient.

## Standalone downloads

Choose one [release archive](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.1). Each includes the paper, source files, recorded tests and verification scripts.

| File | Additional content |
|---|---|
| `binary-logarithms-source.zip` | Source and records only |
| `binary-logarithms-complete.zip` | Mathlib formulation and proof |
| `binary-logarithms-bits.zip` | [Bit-level formulation](../../lean/binary-dlog/bare/BitDLPStatement.lean) and proof |
| `binary-logarithms-single.zip` | [Numerical single-tape formulation](../../lean/binary-dlog/priced/SingleStatement.lean) and proof |

Verify the download against `SHA256SUMS.txt`. After extracting a bundle, run the following inside `binary-logarithms/`. The paper's file paths are relative to this directory.

```bash
sha256sum --check --quiet SHA256SUMS
python3 -BS formal/verify-logs.py
python3 -BS checks/replay_adaptive.py
python3 -BS tests/check_published.py
```

For the Mathlib archive, run `bash checks/external.sh output/proof compare` to decompress and check the exact statement prefix, theorem type and axiom inventory. Use `nanoda` instead of `compare` for a full external type check with Nanoda installed. [Verifier setup](../../lean/binary-dlog/checks/README.md) covers the other checker configurations, storage needs and version requirements. These checks do not replace reading the public specification.

The [preprint](paper.pdf) and companion notes use [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt). The formalization, software and build scripts use [MIT](../../lean/binary-dlog/LICENSE). Third-party materials retain their own terms.
