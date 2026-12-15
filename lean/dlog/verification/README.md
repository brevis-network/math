# Verifying the polynomial-space construction

[Scope and proof map](../README.md) · [Field theorem](../DLog/Polyspace/DiscreteLog.lean) · [Prime-field statement](PrimeField.lean) · [Declaration index](../formalization.yaml) · [Experiment records](../../../experiments/dlog/verification/)

Start in [lean/dlog](../). The [toolchain](../lean-toolchain) and [Lake manifest](../lake-manifest.json) pin Lean and Mathlib. The first build requires network access. From the repository root, `make RESULT=dlog check-lean` runs the project and compatibility checks together.

~~~bash
sha256sum --check --quiet verification/lean.sha256
lake exe cache get
LEAN_NUM_THREADS=4 lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Route.lean
lake env lean -DwarningAsError=true verification/PolynomialSpace.lean
lake env lean -DwarningAsError=true verification/Arithmetic.lean
lake env python3 verification/check_lifted.py
LEAN_NUM_THREADS=1 lake env leanchecker --verbose DLog
~~~

The [source manifest](lean.sha256) covers the 274 library modules, four driver files, the supplementary Lean files, both verification scripts and three build configuration files. It excludes generated objects, documentation and transcripts. Kernel replay uses a single worker to limit peak memory.

## What each check establishes

- [Audit](../Audit.lean) inspects the transitive axiom dependencies of every declaration in the imported `DLog` modules, including private declarations. The [record](lean.txt) covers 15,054 declarations including 10,414 theorems. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
- [PolynomialSpace](PolynomialSpace.lean) prints axiom dependencies for 881 named results. The [transcript](polynomial-space.txt) includes the proofs of the scalar query, numerical accuracy, weight and local storage estimates.
- [Route](../Route.lean) follows the local declarations referenced by types and definitions, skipping theorem bodies. It checks the original and adaptive versions separately. The adaptive entries must reach the unscaled modular table, adaptive degree and binary splitting. They exclude the uniform evaluator and exact real-integral specification. Both general-field entries must reach the streaming block computation. See [the recorded counts](lean.txt).
- [Arithmetic](Arithmetic.lean) follows definitions through imported libraries, skipping theorem bodies. It requires explicit generator and logarithm searches and excludes seven names, including `Nat.factorization`, `Nat.smoothNumbers` and `orderOf`. Removing the auxiliary-prime predicates `PrefixBlocks.BlockStream.test` and `DLog.PrimeStream.Source.accept` also removes `Nat.minFac` from the scans. The [record](arithmetic.txt) lists all ten entries. These are checks on specified dependencies. The mathematical justification for avoiding smoothness estimates is in the construction.
- [Kernel replay](lean-replay.txt) lists the complete set of project modules replayed by `leanchecker`. The [supplementary replay script](check_lifted.py) copies the standalone files to a temporary directory, compiles them with warnings treated as errors and replays each module.

## Supplementary statements

| Source | Record | Purpose |
| --- | --- | --- |
| [PrimeField](PrimeField.lean) | [Prime field](prime-field-lean.txt) | Natural-number statement for `DLog.StreamTransform.solve` and its weighted bound. |
| [Extension](Extension.lean) | [Lifting](extension-lean.txt) | Re-export the [characteristic-$q$ filter](../DLog/Polyspace/Extension.lean) and check selected dependencies. |
| [Blocks](Blocks.lean) | [Blocks](blocks-lean.txt) | Re-export [block reconstruction](../DLog/Polyspace/Blocks.lean), including the signed CRT. |
| [RootCRT](RootCRT.lean) | [Separation](root-crt-lean.txt) | Alternative coefficient-vector uniqueness via the Sylvester determinant. |
| [SingleRoot](SingleRoot.lean) | [Single root](single-root-lean.txt) | Alternative reconstruction certificate for a proposed polynomial. |
| [MomentRows](MomentRows.lean) | [Moment checks](moments.txt) | Decode signed integer rows using a denominator per order and apply binary splitting. |
| [MomentWorkspace](MomentWorkspace.lean) | [Moment checks](moments.txt) | Count bits for the pending modular matrices of an adaptive face calculation. |
| [MomentLayers](MomentLayers.lean) | [Moment checks](moments.txt) | Prove the two-layer scheduling identity for a local face recurrence. |
| [Coupled](Coupled.lean) | [Moment checks](moments.txt) | Separate the imaginary cross term in a two-axis reference integration and bound the remainder. |
| [Moments](Moments.lean) | [Moment checks](moments.txt) | Compare the exact moment rows and evaluation at $-5/24$ with the Python vector recurrence. |

After the build, run `lake env python3 -B verification/check_moments.py` with the [experiment dependencies](../../../experiments/dlog/requirements.txt) installed. The [driver](check_moments.py) passes rational coefficients to Lean. Both sides select their own modulus. It checks 53 complex moment rows, all energy bounds and ten rational evaluations. The root `make verify` includes this comparison. The longer numerical runs have their own [reproduction instructions](../../../experiments/dlog/MOMENTS.md).

The complete field solver constructs its own blocks, multipliers and finite approximations. Its [main theorem](../DLog/Polyspace/DiscreteLog.lean#L91) gives correctness, a cap on the size of each block product and an eventual bound on weighted work. [Resources](../DLog/Polyspace/Resources.lean) and [FaceHeight](../DLog/Polyspace/FaceHeight.lean) prove additional size bounds. The paper derives the multitape bit complexity and the total peak-space bound. The general quotient-field wrapper uses noncomputable Mathlib operations. The checks make no assertion about native allocation or the separate Python implementation.

## Historical computations

~~~bash
lake env lean -DwarningAsError=true Examples.lean
lake env lean -DwarningAsError=true RunSmall.lean
lake env python3 ../../experiments/dlog/benchmarks/run_lean.py check
~~~

[Examples](../Examples.lean) checks individual reduction, witness, CRT and lattice calculations. [RunSmall](../RunSmall.lean) uses a dedicated rank-one solver over the field of order five. The [transcript](../../../experiments/dlog/verification/small.txt) gives all sixteen nonzero input pairs. The benchmark helper checks [PairedPrimeField](PairedPrimeField.lean) and the [version 1 branch theorem](../../../experiments/dlog/benchmarks/Branch.lean). The [old timings](../../../experiments/dlog/benchmarks/legacy.md) measure that earlier algorithm.
