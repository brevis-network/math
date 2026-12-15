# Contents

[Family 001 · General finite fields](#family-001) · [Family 002 · Binary fields](#family-002) · [Family 003 · Elliptic curves](#family-003)

## Family 001

### [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/)

`dlog` · 16 December 2026 · [Version 2.4](https://github.com/kzoacn/math/tree/dlog-v2.4) · [Release](https://github.com/kzoacn/math/releases/tag/dlog-v2.4)

[PDF](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) · [Short proof guide](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/short-proof.md) · [中文导读](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/GUIDE.zh.md) · [TeX](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/) · [Citation](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/CITATION.cff) · [Formalization](lean/dlog/) · [Experiments](experiments/dlog/)

The polynomial-space result is Theorem 1.1. Start with [the least-exponent statement](lean/dlog/DLog/Polyspace/DiscreteLog.lean#L51), [polynomial divisibility](lean/dlog/DLog/Polyspace/DiscreteLog.lean#L59) or [the weighted work theorem](lean/dlog/DLog/Polyspace/DiscreteLog.lean#L91).

| Paper | Argument | Verification material |
| --- | --- | --- |
| [§1](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/introduction.tex) | Bound and relation to earlier work | [Bibliography](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/references.tex) |
| [§2](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/search.tex) | Prefix counts and the characteristic-$q$ lift | [Raw field input](lean/dlog/DLog/Polyspace/FieldInput.lean) · [Digit polynomials](lean/dlog/DLog/Polyspace/PrefixBlocks.lean) |
| [§3](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/reconstruction.tex) | Short block multipliers and signed CRT | [Prime supply](lean/dlog/DLog/Polyspace/PrimeSupply.lean) · [Block plan](lean/dlog/DLog/Polyspace/BlockPlan.lean) · [Stream](lean/dlog/DLog/Polyspace/BlockStream.lean) |
| [§4](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/fourier.tex) | Weighted Fourier inversion | [Arithmetic](lean/dlog/DLog/Polyspace/StreamTransform.lean) · [Auxiliary residues](experiments/dlog/dlog.py) |
| [§5](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/windows.tex) | Continuous digit windows and a joint grid budget | [Convolution](lean/dlog/DLog/Polyspace/ContinuousWindow.lean) · [Cell traversal](lean/dlog/DLog/Polyspace/Subdivision.lean) |
| [§6](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/lattice.tex) | Partial Poisson summation, HKZ and one common ball | [Shared frame](lean/dlog/DLog/Polyspace/MovingPoisson.lean) · [Tail](lean/dlog/DLog/Polyspace/UniformTail.lean) |
| [§7](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/integration.tex) | Cube moments, modular recovery and rounding | [Recurrences](lean/dlog/DLog/Polyspace/FaceMoments.lean) · [Modular integral](lean/dlog/DLog/Polyspace/ModularIntegral.lean) · [Finite sum](lean/dlog/DLog/Polyspace/FiniteTransform.lean) |
| [§8](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/cost.tex) | Bit time and working space | [Weighted work](lean/dlog/DLog/Polyspace/ContinuousCost.lean) · [Storage inequalities](lean/dlog/DLog/Polyspace/Resources.lean) |
| [§9](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/evidence.tex) | Formal scope, checks and limitations | [Reproduction](lean/dlog/verification/) · [Reference solver](experiments/dlog/CONTINUOUS_PREFIX.md) · [Comparisons](experiments/dlog/benchmarks/) |
| [Appendix A](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/build/reduction.tex) | Exact lattice reduction and intermediate bit lengths | [Kannan reduction](lean/dlog/DLog/Kannan.lean) · [Realization](lean/dlog/DLog/Realization.lean) |

#### New in version 2.3

- [Adaptive solver and correctness](lean/dlog/DLog/Polyspace/MomentTransform.lean) · [Unscaled moments](lean/dlog/DLog/Polyspace/MomentTable.lean) · [Binary splitting](lean/dlog/DLog/Polyspace/MomentSplit.lean) · [Local storage](lean/dlog/DLog/Polyspace/MomentStorage.lean)
- [Numerical results and reproduction](experiments/dlog/MOMENTS.md) · [Centered remainder](lean/dlog/DLog/Polyspace/MomentError.lean) · [Exact Lean and Python comparisons](lean/dlog/verification/moments.txt)

[Earlier versions](history.md) retain their original code and paper snapshots.

## Family 002

### [A deterministic polynomial-time algorithm for discrete logarithms in binary fields](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/)

`binary-dlog` · 16 December 2026 · [Version 1.3](https://github.com/kzoacn/math/tree/binary-dlog-v1.3) · [Release](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.3)

[PDF](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/paper.pdf) · [Short proof guide](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/short-proof.md) · [TeX](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/main.tex) · [Citation](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/CITATION.cff) · [中文导读](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/GUIDE.zh.md) · [Formalization](lean/binary-dlog/) · [Experiments](experiments/binary-dlog/)

The manuscript gives a deterministic polynomial-time algorithm for the order and least logarithm or a nonmembership witness in a binary field. The argument in §§2–7 proves the basic result. Later sections give refinements. See §29 for the exact scope of machine checking and disclosure of AI use.

| Paper | Question | Where to look |
| --- | --- | --- |
| [§2](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/interpolation.tex) | Can one decode a common power despite an unknown multiplier? | [Interpolation code](experiments/binary-dlog/reference/interpolate.py) |
| [§§3–5](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/secants.tex) | Why do the [curve equations](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/circles.tex) determine the required coordinates up to a common unit? | [Lean comparison](lean/binary-dlog/formal/BinarySecant/Comparison.lean) · [Circle equations](experiments/binary-dlog/reference/circles.py) |
| [§§6–7](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/solution.tex) | How are composite moduli and proper subgroups handled? | [Correctness](lean/binary-dlog/formal/BinaryCM/Main.lean) · [Elementary bit costs](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/cost.tex) |
| [§§8–13](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/folding.tex) | What changes with randomization or a reusable table? | [Table](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/online.tex) · [Signed sums](lean/binary-dlog/extra/pauli.md) |
| [§§14–21](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/adaptive.tex) | Where do the faster deterministic bounds come from? | [Time](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/budget.tex) · [Space](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/projector.tex) · [Supplementary Lean results](lean/binary-dlog/extra/) |
| [§§22–28](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/stationary.tex) | Which smaller examples and alternative representations are covered? | [Singular grids](experiments/binary-dlog/tests/check_singular.py) · [Numerical checks](experiments/binary-dlog/tests/) · [Opaque labels](lean/binary-dlog/oracle/) |
| [§29](preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/checks.tex) | What exactly is proved in Lean? | [Single-tape problem](lean/binary-dlog/formal/BinaryPT/PublicStatement.lean) · [Bit-level problem](lean/binary-dlog/bare/BitDLPStatement.lean) · [Numerical exponent](lean/binary-dlog/priced/SingleStatement.lean) |

## Family 003

### [Elliptic Curve Discrete Logarithms in L[1/2] Time](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/)

`ec-dlog-sqrt12` · 16 December 2026 · [Version 1](https://github.com/kzoacn/math/releases/tag/ec-dlog-sqrt12-v1) · [PDF](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/paper.pdf) · [TeX](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/) · [Proof guide](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/proof-guide.md) · [中文导读](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/GUIDE.zh.md) · [Citation](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/CITATION.cff)

Theorem 1.1 cites the independent machine-checked existence proof. Theorem 1.2 derives the explicit constant $\sqrt{12}$ for a sphere search with a single tape head. The new Lean checks are conditional. See the [verification scope](lean/ec-dlog-sqrt12/) and [reproduction instructions](scripts/ec-dlog-sqrt12/).

| Paper | Argument | Checks |
| --- | --- | --- |
| [§§1–2](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/formal.tex) | Quantifiers, input, answer and clock | [Specification comparison](lean/ec-dlog-sqrt12/AgainstV1.lean) |
| [§§3–4](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/search.tex) | Weights that vanish off the solution set and isolation on a sphere | [Nets](experiments/ec-dlog-sqrt12/check_net.py) · [Spheres](experiments/ec-dlog-sqrt12/check_spheres.py) |
| [§§5–7](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/lifting.tex) | Tate deformation, signed cones and the order of interpolation and division | [Tate](experiments/ec-dlog-sqrt12/check_tate.py) · [Cones](experiments/ec-dlog-sqrt12/check_cones.py) · [Lifts](experiments/ec-dlog-sqrt12/check_lift.py) |
| [§§8–9](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/windows.tex) and [Appendix A](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/gaussian.tex) | Recovery of exact integers, interval sums and Gaussian recursion | [Numerical comparisons](experiments/ec-dlog-sqrt12/check_gaussian.py) |
| [§10](preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/cost.tex) | Local evaluation at a node, tape movement and the leading constant | [Node tests](experiments/ec-dlog-sqrt12/check_locality.py) · [Tape lemma](lean/ec-dlog-sqrt12/LocalTape.lean) · [Clock](lean/ec-dlog-sqrt12/RateSqrtTwelve.lean) |

### [A machine-checked subexponential algorithm for elliptic curve discrete logarithms](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/)

`ec-dlog-lean` · 16 December 2026 · [Version 1](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1) · [PDF](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/paper.pdf) · [TeX](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/build/) · [中文导读](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/GUIDE.zh.md) · [Citation](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/CITATION.cff)

The formal companion proves the existence of a single-tape machine with worst-case bit time $L_q[1/2,c]$ for a fixed positive $c$. The [proof guide](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/proof-guide.md) links each section to the corresponding Lean modules.

| Paper | What to inspect | Sources |
| --- | --- | --- |
| [§§1–2](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/build/specification.tex) | Raw input, output and bit-clock predicates | [Specification](lean/ec-dlog-lean/certified/ECSolve/Specification.lean) · [Seven examples](experiments/ec-dlog-lean/) |
| [§§3–7](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/build/primary.tex) | Annihilator, exact search, reconstruction and phase sums | [Algorithm](lean/ec-dlog-lean/certified/ECSolve/Algorithm.lean) · [Phase solver](lean/ec-dlog-lean/certified/ECSolve/Gauss.lean) |
| [§§8–9](preprints/A-machine-checked-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-16-2026/build/time.tex) | Actual machine time and kernel verification | [Theorems](lean/ec-dlog-lean/certified/ECSolve/Verification.lean) · [Records](lean/ec-dlog-lean/checks/) · [Reproduction](scripts/ec-dlog-lean/) |

### [A deterministic subexponential algorithm for elliptic curve discrete logarithms](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/)

`ec-dlog` · 15 December 2026 · Version 1 · [Claims and limitations](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/results.md)

[PDF](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/paper.pdf) · [Short proof guide](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/short-proof.md) · [TeX](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/main.tex) · [Citation](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/CITATION.cff) · [中文导读](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/GUIDE.zh.md) · [Lean checks](lean/ec-dlog/) · [Experiments](experiments/ec-dlog/) · [Build guide](scripts/ec-dlog/)

Theorem 1.1 proposes a bound for the least nonnegative logarithm or a correct no-solution decision. Theorem 1.2 concerns membership, order testing and quotient evaluation in characteristic at least five. The latter tasks have different outputs. See §13 for the scope of verification and AI disclosure.

| Paper | Argument | Verification material |
| --- | --- | --- |
| [§§2–3](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/nets.tex) | Regular quotients, telescoping and [balanced search](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/search.tex) | [Telescoping](lean/ec-dlog/formal/ECIdentity/Telescope.lean) · [Net identities](experiments/ec-dlog/checks/net_identities.py) |
| [§§4–5](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/tate.tex) | Common formal branch and [weights on redundant digits](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/shells.tex) | [Tate identities](experiments/ec-dlog/checks/tate_identities.py) · [Shell examples](experiments/ec-dlog/checks/residue_shell.py) |
| [§§6–7](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/arithmetic.tex) | Auxiliary primes and [joint interval evaluation](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/windows.tex) | [Short intervals](lean/ec-dlog/research/ShortWindow.lean) · [Half grid](lean/ec-dlog/research/HalfGrid.lean) |
| [§§8–9](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/storage.tex) | Scalar recomputation and [bit bounds](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/cost.tex) | [Streaming projections](experiments/ec-dlog/checks/stream_projection.py) · [Conditional cost arithmetic](lean/ec-dlog/research/WindowCost.lean) |
| [§§10–12](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/membership.tex) | Subgroup membership, [kernel evaluation](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/kernel.tex) and [order testing](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/order.tex) | [Quotient identities](lean/ec-dlog/research/GluedQuotient.lean) · [Order examples](experiments/ec-dlog/research/test_order_reflection.log) |
| [§13](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/verification.tex) | Verification limits and provenance | [Audit](lean/ec-dlog/formal/Audit.lean) · [Fixed checks](experiments/ec-dlog/) |
| [Appendix A](preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/build/gaussian.tex) | Normalized Gaussian recursion and closest vectors | [Gram identities](lean/ec-dlog/formal/ECIdentity/Gram.lean) · [Gaussian tests](experiments/ec-dlog/checks/gaussian_identities.py) |
