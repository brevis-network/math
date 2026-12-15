# Lean checks for elliptic curve discrete logarithms

[Preprint](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/) · [Scope of verification](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/verification.tex) · [Reproduction](../../scripts/ec-dlog/README.md)

These developments check selected algebraic, analytic and cost statements under their actual hypotheses. There is no end-to-end Lean theorem implementing the paper's algorithm on arbitrary finite-field inputs with the asserted bit bound. Read the premises of individual statements, especially the geometric comparison, auxiliary-prime estimates and cost assumptions.

## Where to start

| Question | Sources |
| --- | --- |
| What does the original reduction assume? | [Detailed guide in Chinese](formal/README.md) · [Umbrella import](formal/ECIdentity.lean) · [Odd component](formal/ECIdentity/RationalPrefix.lean) |
| How do division and cancellation interact? | [Division](formal/ECIdentity/Division.lean) · [Telescope](formal/ECIdentity/Telescope.lean) · [Transfer between characteristics](formal/ECIdentity/BaseReduction.lean) |
| Where are the digit and angular restrictions? | [Balanced digits](formal/ECIdentity/Balanced.lean) · [Cone](formal/ECIdentity/Cone.lean) · [Sectors](formal/ECIdentity/Sector.lean) |
| Which analytic identities are checked? | [Gram](formal/ECIdentity/Gram.lean) · [Poisson](formal/ECIdentity/Poisson.lean) · [Half grid](research/HalfGrid.lean) · [Short intervals](research/ShortWindow.lean) |
| What is proved about the constants? | [Window cost](research/WindowCost.lean) · [Targets under cost assumptions](roadmap/ConstantTargets.lean) |
| Which new decision steps have Lean counterparts? | [Kernel trace](research/KernelTrace.lean) · [Quotient](research/GluedQuotient.lean) |

## Audit record

| Audit | Modules | Compiled declarations | Theorem entries | Named axiom reports |
| --- | ---: | ---: | ---: | ---: |
| [Original](../../experiments/ec-dlog/verification/lean.log) | 64 | 7,479 | 5,634 | 2,202 |
| [Supplement](../../scripts/ec-dlog/research/verify.log) | 41 | 1,930 | 1,679 | 961 |

The two runs share [Rate](formal/ECIdentity/Rate.lean). There are 104 distinct audited modules. Counts include private and generated declarations. [Audit.lean](formal/Audit.lean) examines compiled dependencies, rejects project axioms and permits only `propext`, `Classical.choice` and `Quot.sound`. The named reports are an additional check. These checks rely on Lean's kernel, its environment and the audit procedure. They do not independently check definitions against the informal problem statement.

The [toolchain](formal/lean-toolchain) pins Lean 4.30.0-rc2. The [Lake file](formal/lakefile.toml) pins mathlib at `5450b53e5ddc75d46418fabb605edbf36bd0beb6`. For a byte-comparable replay use the assembled project paths and the package directory as described in the [build guide](../../scripts/ec-dlog/README.md). Running the supplement also runs 95 fixed computations. Lean sources are under the [MIT License](LICENSE).
