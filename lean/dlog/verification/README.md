# Verifying the Lean results

Run the commands below from [`lean/dlog/`](../README.md) after `lake exe cache get` and `lake build`. The saved transcripts predate the repository layout. Where a recorded command starts a path with `../verification/`, use `verification/` in this checkout.

## Library and prime-field statement

```sh
sha256sum --check verification/lean.sha256
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Route.lean
lake env lean -DwarningAsError=true verification/Arithmetic.lean
lake env lean -DwarningAsError=true verification/PrimeField.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose DLog
```

- [`lean.sha256`](lean.sha256) covers the 235 library modules, four driver files and three build configuration files. The supplementary files in this directory are outside that manifest.
- [`Audit.lean`](../Audit.lean) checks transitive axiom dependencies of all declarations in the imported `DLog` modules, including private declarations. The [recorded run](lean.txt) checked 11,471 declarations, including 7,918 theorems. The permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
- [`Route.lean`](../Route.lean) inspects the definitions reached by the solvers. It checks for specific required steps and rules out dependencies on selected reference implementations.
- [`Arithmetic.lean`](Arithmetic.lean) follows definitions through imported libraries, skipping theorem bodies. For six entry points it requires [explicit power searches](../DLog/AuxStream.lean#L89) and excludes seven names, including `Nat.factorization`, `Nat.smoothNumbers` and `orderOf`. In the general solvers, `Nat.minFac` is used for the [auxiliary primality test](../DLog/PrimeStream.lean#L65). Cutting the path at `PrimeStream.Source.accept` removes this dependency from each scan. These [checks](arithmetic.txt) concern the listed names. The argument that the algorithm avoids smoothness assumptions rests on the construction itself.
- [`PrimeField.lean`](PrimeField.lean) imports the library and restates its paired result for natural-number inputs. Its [record](prime-field-lean.txt) includes both axiom checks and a separate replay.
- [`lean-replay.txt`](lean-replay.txt) lists all 235 modules replayed with `leanchecker`. The single-thread setting limits memory use during replay.

To compile and replay the natural-number statement and the small-input branch theorem together, use the benchmark helper. It copies the sources into a temporary directory.

```sh
lake env python3 ../../experiments/dlog/benchmarks/run_lean.py check
```

## Executable examples

```sh
lake env lean -DwarningAsError=true Examples.lean
lake env lean -DwarningAsError=true RunSmall.lean
lake env lean --run RunSmall.lean 2 4
lake env lean --run RunSmall.lean 4 2
```

[`Examples.lean`](../Examples.lean) exercises individual steps, including reduction, signed witnesses, Chinese remaindering and rectangular lattice sums. The [branch theorem](../../../experiments/dlog/benchmarks/Branch.lean#L31) proves that the general paired solver uses direct prefix counts when $\lceil\log_2 p\rceil<58$. The small examples in `PrimeField.lean` take this branch.

[`RunSmall.lean`](../RunSmall.lean) calls a different, specialized solver, [`SmallField`](../DLog/SmallField.lean). It computes the count for the prefix $0\le i<3$ in $\mathbb F_5$ using rank-one lattice sums, Fourier inversion and four auxiliary primes. It completes the search with single-exponent comparisons. The two commands above give exponent $2$ and no solution, respectively. Omit the arguments to run all 16 pairs. The harness computes reference powers after obtaining each answer. The [full transcript](../../../experiments/dlog/verification/small.txt) records 11 solvable pairs and 444 lattice sums. A separate [Python check](../../../experiments/dlog/verification/small-fixed.txt) uses fixed-point arithmetic.

## Extension fields

### Reconstruction with block multipliers

```sh
lake env lean -DwarningAsError=true verification/Blocks.lean
```

[`Blocks.lean`](Blocks.lean) checks the algebra behind recovery using one scalar evaluation per auxiliary prime. `Blocks.annihilates` and `Blocks.evaluation` show why this works. In the quotient ring modulo a prime in the block, replacing the input polynomial by its value at the chosen root leaves its product with the multiplier unchanged. The argument allows repeated roots. `Blocks.unit_coordinate` proves that the reduced product of the multipliers has a coefficient invertible modulo $p^m$.

`Blocks.Centered.exact` proves signed Chinese remainder reconstruction of a coefficient $c$ from a set $D$ of primes with product $P$. Its hypotheses include $8|c|\le P$ and a fixed-point denominator $2L$ with $L>0$ and $4|D|\le L$. `Blocks.count` proves recovery for any invertible coordinate, given the lifted filter identity, degree and nonvanishing conditions on the multipliers, root samples and a bound on the product coefficients.

The stronger [`Blocks.count_of_blocks`](Blocks.lean#L827) derives the coefficient bound and nonvanishing conditions from local reduced-basis certificates, the initial height and the block size conditions. The file also proves the determinant identity, the Gram–Schmidt estimate, averaging over shifts and CRT combination of roots. The [transcript](blocks-lean.txt) records the axiom and replay checks. Constructing the LLL certificates and estimating the asymptotic supply of primes are part of the paper proof.

### Interpolation and whole-polynomial reconstruction

```sh
lake env python3 verification/check_lifted.py
```

[`check_lifted.py`](check_lifted.py) compiles all four modules with warnings treated as errors and replays them in a temporary directory. The [original transcript](single-root-lean.txt) records 49 axiom checks for the three modules below. The fourth is [Blocks](blocks-lean.txt) with 19 checks.

| Module | Scope |
| --- | --- |
| [Extension](Extension.lean) | A lift to characteristic $p^m$, the geometric filter in the quotient ring, digit polynomials, coefficient bounds and recovery using interpolation. See [the separate checks](extension-lean.txt). |
| [RootCRT](RootCRT.lean) | Resultant bounds, uniqueness from evaluations at one root per prime and counting shifts. [`RootCRT.decode_from_roots`](RootCRT.lean#L416) proves nearest-plane recovery given hypotheses on the basis, projections and coset. See [the separate checks](root-crt-lean.txt). |
| [SingleRoot](SingleRoot.lean) | [`SingleRoot.count`](SingleRoot.lean#L26) turns the coefficient bounds and evaluation tests for a supplied candidate polynomial into an exact affine count. |

The last two modules concern reconstruction of a whole remainder polynomial. The extension-field files leave the assembly and bit complexity of the full solver to the paper.
