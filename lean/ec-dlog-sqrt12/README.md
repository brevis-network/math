# Lean checks for the single-tape bound

[Paper](../../preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/paper.pdf) · [Proof guide](../../preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/proof-guide.md) · [Reproduce the checks](../../scripts/ec-dlog-sqrt12/) · [中文复核说明](README.zh.md) · [Standalone ZIP](https://github.com/kzoacn/math/releases/download/ec-dlog-sqrt12-v1/proof-checks.zip)

The numerical constant in Theorem 1.2 is a mathematical claim. These modules verify two implications used in Section 10 and compare definitions with the archived machine theorem. The [full existence proof](../ec-dlog-lean/certified/ECSolve/Verification.lean) belongs to Theorem 1.1 and has an unspecified time constant.

| Module | What Lean checks | What is still required |
| --- | --- | --- |
| [LocalTape](LocalTape.lean) | The execution of a Mathlib TM0 machine, including states, head coordinates and updates, is unchanged by replacing the tape outside the visited interval. A halt test must also be inside the interval. | A bound on the addresses visited in the original run. |
| [RateSqrtTwelve](RateSqrtTwelve.lean) | The rounded parameters, the scan-cost calculation, the optimal parameter for the resulting upper bound, and a natural clock covering every field size. | The five size and operation bounds in `Schedule` and its scan inequality. |
| [AgainstV1](AgainstV1.lean) | The clock satisfies the archived `rate` predicate under the same cost hypotheses. The expression for `halts` uses exactly the TM0 steps and final test from the supplement. | Object files for the [published specification](../ec-dlog-lean/certified/ECSolve/Specification.lean) and its dependencies. |

For the rate calculation, read `Schedule.total_le` and `exact_clock`. For the tape argument, start with `left_return` and `buffer_return`. The latter includes the case of a zero-length buffer.

## Reproduction

The toolchain is Lean 4.30.0-rc2 and the pinned Mathlib revision is `5450b53e5ddc75d46418fabb605edbf36bd0beb6`. Supply the directory of built Mathlib packages. From this directory, run

~~~sh
python3 -IBS check_rate.py /path/to/.lake/packages --audit-all --fresh
~~~

Add `--v1-objects /path/to/objects` for the optional comparison. Build those objects with the [v1 instructions](../ec-dlog-lean/README.md#build-from-source). Use the directory passed to `--build-dir`, which must contain both the Lean sources and the compiled objects. The test checks the SHA-256 of the specification source. It relies on the provenance of the compiled objects.

[ECIdentity/Rate.lean](ECIdentity/Rate.lean) is the unchanged [public rate module](../ec-dlog-lean/formal/ECIdentity/Rate.lean). The copy lets the two new proofs compile with Mathlib independently of the larger project. The [checker](check_rate.py) enforces the source digest, treats warnings as errors, checks the declared roots and runs `leanchecker`. The `--fresh` option replays all imports in an empty environment. The `--audit-all` option also runs `Lean.collectAxioms` over every declaration in the selected local modules.

## Recorded runs

- [Standalone replay](lean-verification.txt) covers 17 named declarations.
- [Replay with the published specification](v1-interface.txt) adds two statements.
- [Declaration audit](declarations.txt) checks 101 declarations in `LocalTape`, 73 in `RateSqrtTwelve` and 2 in `AgainstV1`. The original rate module contributes a further 211 declarations. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The checked implications do not establish `SearchAt (Real.sqrt 12)` or `OrderAndSearchAt (Real.sqrt 12)`. [Section 10](../../preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/cost.tex) gives the argument that the hypotheses apply.
