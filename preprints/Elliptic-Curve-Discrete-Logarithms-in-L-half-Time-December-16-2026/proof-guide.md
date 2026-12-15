# A guide to the proof of Theorem 1.2

[Preprint](paper.pdf) · [Overview](README.md) · [中文导读](GUIDE.zh.md) · [Reproduction](../../scripts/ec-dlog-sqrt12/)

The paper measures time in transitions of a single deterministic Turing machine, including preprocessing and cleanup. Theorem 1.1 cites a different algorithm whose correctness and time bound are formalized in Lean. The explicit constant in Theorem 1.2 comes from tracking which data the head needs at each stage.

## Where the exponent comes from

Put $n=3+\lceil\log_2 q\rceil$ and $X_n=\sqrt{n\log_2 n}$. The rounding rules in [equation (4.1)](build/search.tex) group about $\sqrt n$ digits into $d$ blocks of radix $Y$. Write $D_*=2^{O(\sqrt n)}$ for factors whose logarithms are $o(X_n)$. The table suppresses these factors.

| Stage | Count | Cost per item in transitions | Source |
| --- | ---: | ---: | --- |
| Operations that can reach the long arrays | $Y^8$ | $Y^2$ | Lemmas 10.1 and 10.4 |
| Local evaluations of a complete node | $Y^2$ | $Y^4 n^{d/2}$ | Lemmas 10.2–10.4 |

[Section 10](build/cost.tex) charges both preparation and transfer of the result to the first row. The second row includes all auxiliary primes, interpolation points, Fourier frequencies, scales and numerical work at the current node. The head can do this work in $D_*$ bits after copying exactly the needed values. The space bound for the entire tape is still $D_*Y^2$.

Equation (10.5) gives

$$
T \le D_*\big(Y^{10}+Y^6 n^{d/2}\big).
$$

For $d\sim\alpha\sqrt{n/\log_2 n}$ we have $\log_2 Y/X_n\to1/\alpha$. The time bound thus gives the larger of $10/\alpha$ and $6/\alpha+\alpha/2$. The second expression exceeds $\sqrt{12}$ by $(\alpha-\sqrt{12})^2/(2\alpha)$. At $\alpha=\sqrt{12}$ the first expression is strictly smaller. This optimizes the displayed bound only.

## Why the algorithm recovers a logarithm

1. [Section 3](build/nets.tex) constructs the weight in (3.9). An elliptic net vanishes on relations. A regularized multiplication quotient and a telescoping identity give a weight with the opposite support. Proposition 3.2 covers zeros of intermediate factors.
2. [Section 4](build/search.tex) separates the primary components at 2 and the characteristic. On the remaining component, balanced digits give the unique shortest representation near a chosen center. Varying the center and radius isolates the first positive return of the base and then a solution, when one exists. A nonzero sum can be restricted one digit at a time.
3. [Section 5](build/tate.tex) moves all points along one family and projects back to the specified ordinates. The common Tate parameter gives theta expansions with quadratic exponents. The zero slice in (5.9) must be paired before truncation.
4. [Section 6](build/shells.tex) uses rational weights shared across a digit level and a partition by slope. The degree estimate must cover all redundant representations admitted by the constraints. It cannot use just the indices of the required low coefficients.
5. [Section 7](build/lifting.tex) treats denominators divisible by the characteristic. Choose lifts consistently, evaluate both truncated representatives separately and interpolate before dividing the low coefficients. In the [finite test](../../experiments/ec-dlog-sqrt12/check_lift.py) with two levels, 217 of 218 node values cannot be divided early.
6. [Section 8](build/arithmetic.tex) reduces integer reconstruction to damped congruences and quadratic phases. The joint frequency count costs $D_*Y^4$. [Section 9](build/windows.tex) handles at most $d$ interval restrictions at a cost of $D_* n^{d/2}$ per tuple. [Appendix A](build/gaussian.tex) controls absolute errors and uses one recursive child at each level.

## Where the formal checks stop

[LocalTape.lean](../../lean/ec-dlog-sqrt12/LocalTape.lean) assumes a bound on the addresses visited in a given run. [RateSqrtTwelve.lean](../../lean/ec-dlog-sqrt12/RateSqrtTwelve.lean) assumes the scan inequality and stage costs. [AgainstV1.lean](../../lean/ec-dlog-sqrt12/AgainstV1.lean) compares the clock and halting predicate with the specification used in Theorem 1.1. The mathematical proof supplies the hypotheses about this particular algorithm.
