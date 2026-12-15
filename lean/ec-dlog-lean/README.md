# Elliptic curve discrete logarithms in Lean

[Paper](../../preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/) · [Specification](certified/ECSolve/Specification.lean) · [Machine theorems](certified/ECSolve/Verification.lean) · [Proof export](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1) · [中文导读](../../preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/GUIDE.zh.md)

This project proves a worst-case bound of $L_q[1/2,c]$ bit transitions for **some fixed $c>0$**. One deterministic single-tape machine works over all explicitly presented finite fields. It receives the prime, monic irreducible polynomial, five Weierstrass coefficients and two points on a nonsingular curve. It returns the least nonnegative logarithm or failure. A second specification includes the true order of the base even on failure.

The formal theorem has no group-order input, factorization, subgroup promise or numerical oracle. Inputs must satisfy the algebraic validity conditions. Malformed bit strings are outside the problem. The compiler gives an existential exponent. The numerical constant $\sqrt{12}$ and working-space bound in the [earlier paper](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/) remain separate claims.

## What to inspect

1. [Specification.lean](certified/ECSolve/Specification.lean) defines the raw bit encodings, Mathlib TM0 execution, the clock, and the mathematical predicate. The file is independent of the solver. [Wire.lean](certified/ECSolve/Wire.lean) proves the agreement with the internal representation. [Present.lean](certified/ECSolve/Present.lean) proves representability of finite fields and invariance under changes of coordinates.
2. [Algorithm.lean](certified/ECSolve/Algorithm.lean) defines `ECSolve.Algorithm.run` and proves correctness and exact order. [AlgorithmBits.lean](certified/ECSolve/AlgorithmBits.lean) isolates a prefix program obligation. [Gauss.lean](certified/ECSolve/Gauss.lean) and [NormalizeDegree.lean](certified/ECSolve/NormalizeDegree.lean) discharge it.
3. [Verification.lean](certified/ECSolve/Verification.lean) combines all steps. Read `ECSolve.single_tape` for the expanded statement, `ECSolve.elliptic_discrete_logarithm` for the packaged version, `ECSolve.order_and_logarithm` for both outputs and `ECSolve.all_finite_fields` for abstract field transport. Existence of an explicit representation does not price the conversion of arbitrary black-box fields.
4. [TunedResult.lean](certified/ECSolve/TunedResult.lean) gives a separate comparison with a common main exponent. [SizeRateTight.lean](certified/ECSolve/SizeRateTight.lean) computes growth rates of arrays. The two kinds of bounds have different meanings.

The [paper](../../preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/paper.pdf) and [guide](../../preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/proof-guide.md) give a section-by-section map. The [input convention](certified/Input.zh.md) and [annihilator argument](certified/Count.zh.md) are also available in Chinese.

## Build from source

Install Python 3.10 or later and Lean 4.30.0-rc2 with Lake. The pinned Mathlib commit is `5450b53e5ddc75d46418fabb605edbf36bd0beb6`. If you already have matching package objects, set `PACKAGES` to the directory containing `mathlib` and its sibling packages. To prepare a new dependency tree with network access, run the following from this directory.

~~~sh
cd certified
lake update
lake exe cache get
PACKAGES="$PWD/.lake/packages"
cd ..
~~~

Run all commands below from `lean/ec-dlog-lean`. The checker copies the selected sources to an empty directory. It uses only the dependency objects from `PACKAGES` and the pinned toolchain. Existing project object files are excluded.

~~~sh
python3 -BS certified/check.py "$PACKAGES" --jobs 2
python3 -BS certified/check.py "$PACKAGES" --jobs 2 --all
~~~

The default rebuild covers the 508-module entry point and the fast examples. `--all` loads the 14 additional modules for quartic precision and common-exponent tuning. Both builds reject warnings, check for project axioms, and run `Lean.collectAxioms` on every local kernel declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Unmodified Mathlib dependencies are assumed. Inspect [Audit.lean](certified/Audit.lean) and [check.py](certified/check.py) to see exactly what is tested.

~~~sh
work=$(mktemp -d)
python3 -BS certified/check.py "$PACKAGES" --build-dir "$work/objects" \
  --logdir "$work/logs" --jobs 2 --fresh
~~~

`--build-dir` and `--logdir` take new paths. `--fresh` replays the root and all imported constants from an empty environment with the same Lean kernel. `--replay` separately replays each local module against its own imports. Both can be expensive. Use one worker on a memory-constrained machine. `--slow` additionally evaluates three complete examples on two-element fields without the preliminary short-order test. These can take many minutes in the interpreter.

## Independent checks

The [export and checker kit](checks/) includes expected propositions, import inventories, checksums, and records of Nanoda and con-leche. Those checks target `elliptic_discrete_logarithm` and `single_tape` with their proof dependencies. The checked exports and the statement-only prefix can be downloaded together as `ec-dlog-lean-proof.zip` from the [versioned release](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1). The linked proof checks that the independently written types agree with the original theorem constants. The algebraic input conventions still merit human review.

## Source layout and licensing

The [source inventory](verification/sources.sha256) fixes the inputs. The 37 files in `formal/ECIdentity` are the required subset of the earlier [elliptic-curve project](https://github.com/kzoacn/math/tree/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/ec-dlog/formal/ECIdentity/). The 41 files in `certified/DLog` adapt lattice algorithms from [dlog](https://github.com/kzoacn/math/tree/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/). The arithmetic compiler and vector-field implementation include material from [binary-dlog](https://github.com/kzoacn/math/tree/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/binary-dlog/). The 28 modules in `certified/auxiliary` supply the finite and analytic theta identities, moment and enumeration lemmas used by this proof. The retained sources suffice without any other research checkout.

The [MIT license](LICENSE) covers this code and documentation, subject to the notices in the individual files. The preprint has a separate CC BY 4.0 license. The research and formalization are primarily AI-generated. No part of the work has been both checked and understood by a human as of this version.
