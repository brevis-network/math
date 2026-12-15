# What was checked

| Record | Scope |
| --- | --- |
| [sources.sha256](sources.sha256) | The Lean sources, audit and build inputs, including optional refinements |
| [axioms.txt](axioms.txt) | Named axiom queries in the 508-module main build |
| [audit.txt](audit.txt) | Declaration-by-declaration audit summarized by local module in the main build |
| [build-all.txt](build-all.txt) | Complete fresh build of 522 modules including the refinements and test outputs. The machine-specific build path is omitted. |
| [unshortened.txt](unshortened.txt) | Output of [SlowExamples.lean](../certified/SlowExamples.lean) on three inputs, including the full annihilator calculation |
| [External proof checks](../checks/) | Exports of two main theorems and the separately elaborated statements, checker reports and reconstruction scripts |

The term “module” here counts local imports, including the root, and excludes the standard library and the pinned Mathlib dependencies. The raw export checks include all required library declarations. These counts have different scopes.

The full rebuild adds imports for the 14 optional refinements in memory, before compiling the temporary copy of `ECSolve.lean`. Its recorded input digest therefore differs from the checksum of the on-disk main entry point. The [material checker](../../../scripts/ec-dlog-lean/check_results.py) reconstructs that input and compares every digest.

The audit rejects project axioms. It checks transitive dependencies on `propext`, `Classical.choice` and `Quot.sound` and rejects all other axiom dependencies. The two standalone checkers process the exported terms. Verification times measure the checks themselves. They do not benchmark the discrete logarithm algorithm.

[Reproduction instructions](../README.md) · [Formal specification](../certified/ECSolve/Specification.lean)
