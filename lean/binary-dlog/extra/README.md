# Supplementary Lean checks

These files are separate from the all-input single-tape proofs. The algebraic results quantify over the objects stated in each file. In particular, when a theorem assumes the geometric pairing identities, those identities remain hypotheses of that lemma.

Build the [formal project](../formal/README.md) with its pinned dependencies. From the project root run

```bash
bash extra/deterministic.sh
bash extra/pauli.sh
```

The first script checks seven modules, treating warnings as errors, prints the source hashes and axiom dependencies, and replays the compiled modules. See the [transcript](deterministic.log). The [second family](pauli.md) concerns signed projections in the randomized algorithm.

| Module | Main statements and limits |
|---|---|
| [DiagonalShift](DiagonalShift.lean) | A square matrix over a finite commutative ring in which two is a unit admits an invertible diagonal shift whose sum with the original matrix is invertible. Includes odd residue rings. |
| [Stationary](Stationary.lean) | Pairing with the true vector, independence of lifts, correction in kernel directions, cancellation at precision $L^2$, the dual row identities and divisibility of the anchor coordinate. Assumes the stated pairing and truth identities. |
| [Adaptive](Adaptive.lean) | For $D\mid L$, failure of the indicated minor of two differences forces a residual on at least one of three grids. Also checks the right inverse of a batch, the image of the update on redundant columns, and two noncommutative correction identities. |
| [Resolvent](Resolvent.lean) | In an arbitrary algebra, clearing the common denominator of the shifted inverses gives precisely the span of the consecutive powers. Distinct shifts and two-sided inverses are assumed. The triangular specialization for the interval construction is in [the paper](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/compact.tex). |
| [RankLoss](RankLoss.lean) | Over any field, a nonzero polynomial minor of order $r$ and entry degrees at most $d$ bound the sum of positive losses below rank $r$ on any finite set by $rd$. At least one of $J>0$ distinct points loses at most $\lfloor rd/J\rfloor$. |
| [Condenser](Condenser.lean) | For a normalized basis with distinct initial powers, the folded determinant is nonzero. The sum of window losses is bounded. Combining row and column losses gives a measurement of at least half rank. Detection on the annihilator of a fixed matrix lifts from a field to all powers of the prime. The lemmas `repair` and `selected` justify the corrected kernel projection and the extraction of a basis. Each step states its own hypotheses. |
| [Budget](Budget.lean) | Checks the specified rational arithmetic for rectangular products, block sizes, trial counts, work space and time charges, including the panel construction and the space schedules for folded evaluation and the two extractions. Theorems `fixed_96618` and `fixed_tight` use fixed rational parameters. |

The final module checks numerical inequalities. The derivation of the operation counts, validity of the matrix multiplication bound, scheduling and total complexity still require the arguments in the manuscript on [time](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/budget.tex), [folded evaluation](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/condense.tex) and [the kernel projection](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/projector.tex). Neither script proves the running time of a Python implementation. The unconditional numerical single-tape statement has its own [derivation and export](../priced/README.md).
