# Modular moments and mixed-box experiments

[Exact recurrence](modular_faces.py) · [Long boxes](audit_moments.py) · [Weighted recovery](audit_moment_solver.py) · [Full-degree cell](audit_full_cell.py) · [Lean proofs](../../lean/dlog/README.md#deferred-scalar-evaluation)

These checks extend the [version 2.2 experiments](CONTINUOUS_PREFIX.md). The reference solver now integrates the unscaled quadratic before applying its dyadic approximation to $\pi$. The scalar, Taylor degree and rounding grids in [`contribution`](accelerated.py) stay the same. Separate audit programs use centered Taylor expansions, ball arithmetic and smaller, explicitly bounded tails.

## Results

| Check | Computation | Independent comparison |
| --- | --- | --- |
| [Shifted fine cell](verification/moment-cell.txt) | Degree 9,215, 9,216 working bits and 4,608 output bits per component | Both components agree with the nearest grid point of a closed form |
| [Length 257](verification/moment-boxes.txt) | 201,537 cells visited, 3,540 integrated terms, 84,531 exact moments | Direct exponential sum, absolute discrepancy below $2^{-280}$ |
| [Length 2,147,483,647](verification/moment-boxes.txt) | 678,445 cells visited, 15,661 integrated terms, 1,834,809 exact moments | One full period cancels, absolute discrepancy below $2^{-1240}$ |
| [Two long axes](verification/moment-coupled.txt) | 32 four-dimensional cells from lengths 257 and 263 | Separate series in the cross term, absolute discrepancy below $2^{-280}$ on every cell |
| [Weighted box](verification/moment-recovery.txt) | Length 257, auxiliary prime 7, three positive frequencies and their conjugates | The residue is 4. The sum of the least positive representatives is 900. |
| [Forced moving axis](verification/moment-recovery.txt) | Every nonzero ordered pair in $\mathbb F_3$ and $\mathbb F_4$ | 576 scalar residues, 35 nonempty prefixes and 13 answers checked |
| [Lean and Python](../../lean/dlog/verification/moments.txt) | 10 cells, 53 complex moments and the scalar $-5/24$ | Exact equality of the rational components, extremizers and bounds |

The two long examples cover whole bilinear sums with one moving axis. The weighted example covers one complete auxiliary-prime inversion. The small-field runs exercise the remaining reconstruction and search, using a modified branch selection. A full default-schedule discrete logarithm with naturally long digits remains unmeasured. The paper's timing tables still refer to the original short-axis solves.

## Reproduction

Run the following in `experiments/dlog` with the [pinned dependencies](requirements.txt). Worker count affects independent jobs. Their results are combined in input order.

```bash
python3 -B -m unittest -v test_moments
python3 -B audit_moments.py --jobs 4 --compare-cells
python3 -B audit_moments.py --large --jobs 4 --compare-cells
python3 -B audit_moment_solver.py --jobs 4
python3 -B audit_moment_solver.py --fields 3 4 --jobs 4
python3 -B audit_full_cell.py
python3 -B audit_coupled.py
```

From the repository root, `make check-moments MOMENT_WORKERS=4` reruns the numerical checks and compares their output with the saved records. Use `python3 -B scripts/dlog/check_moment_runs.py --only boxes --jobs 4` to limit a run to the two long sums. For the cross-language check, build the Lean library, then run `lake env python3 -B verification/check_moments.py` from `lean/dlog`.

## Recover the rows once

Write $q$ for the Gaussian rational quadratic on the unit cube and

$$
I_j=\int_{[0,1]^s}q(x)^j/j!\,dx,\qquad 0\le j\le N.
$$

In [`moment_rows`](modular_faces.py), $S$ clears the homogeneous coefficients and the required binary denominators in the local face recurrence. Let $h$ be the sum of the additional binary shifts across dimensions and let $U=\operatorname{lcm}(1,\ldots,2N+1)$. The root vector contains $2^h S^j j! I_j$ modulo $2^K$. Multiplication by $U^s$ makes both components integral since each variable has degree at most $2N$. Centering these residues gives the exact integer pair $z_j=D_j I_j$, with

$$
D_j=U^s 2^h S^j j!.
$$

Every $D_j$ divides $D_N$. Let $C$ be the ceiling of the sum of the absolute real and imaginary entries in the homogeneous matrices, counting both copies of each off-diagonal coefficient. For $j\le N$,

$$
|I_j|\le C^j/j!\le\min((1+C)^N,e^C)\le 2^G,\qquad
G=\min\big(N\lceil\log_2(C+1)\rceil,2C\big).
$$

Thus `bit_length(D_N) + G + 2` bits suffice even when some terms are much larger than their sum. The [Lean denominator proof](../../lean/dlog/DLog/Polyspace/MomentDenominator.lean), [magnitude bound](../../lean/dlog/DLog/Polyspace/MomentTable.lean) and [signed recovery](../../lean/dlog/verification/MomentRows.lean) cover these identities. Lean uses a matrix traversal with a common local shift. Python acts directly on vectors and chooses shifts by dimension. The cross-check compares the resulting rational rows.

### Apply the scalar

For a scalar $a/b$, `integrate_scaled` evaluates $\sum_{j=0}^N (a/b)^j I_j$ in exact arithmetic. A segment $[l,r)$ has numerator $P$ on denominator $D_{r-1}b^{r-1-l}$ for the polynomial with exponents $j-l$. A single row has numerator $z_l$. At a split $m$, the two numerators combine as

$$
P=P_L \prod_{j=m}^{r-1}(jSb) + a^{m-l} P_R.
$$

[Binary splitting](../../lean/dlog/DLog/Polyspace/MomentSplit.lean) proves agreement with Horner evaluation. [MomentStorage](../../lean/dlog/DLog/Polyspace/MomentStorage.lean) bounds all contiguous segments. The large denominator of $a/b$ enters the final integer calculation once per order. It does not enter the face modulus.

### Stream orders in two layers

For $s\le4$, the default rational scalar evaluator emits root orders in increasing order directly into the binary split. At time $k$, a face of dimension $d$ computes order $j=k-d$. The regular recurrence uses its own previous order and order $j$ of each child. Both are in layer $k-1$. A singular edge needs order $j+1$ of a child of dimension $d-1$, which is already in layer $k$ because the program visits lower dimensions first. The [scheduling proof](../../lean/dlog/verification/MomentLayers.lean) covers both cases, including order zero. Two layers have at most $2\cdot 3^4=162$ complex residue slots, independent of $N$. A larger cube uses the original middle-face split. The separate descending-order interface for interval Horner checks still materializes the root vector.

The [memory comparison](verification/moment-memory.txt) uses two fresh processes for the full-degree cell below. Peak RSS was 4,125,932 KiB with complete face vectors and 363,924 KiB with the two layers. The output bytes agreed. This single sample measures the whole Python process, including large-integer temporaries. Memory varies with the allocator and platform.

~~~bash
/usr/bin/time -v python3 -B audit_full_cell.py --vectors
/usr/bin/time -v python3 -B audit_full_cell.py
~~~

### Check a full-degree cell

[`audit_full_cell.py`](audit_full_cell.py) selects the left endpoint at level six of the length-257 example, with $s=257/64$, $t\in[0,3]$ and $v\in[3,6]$. Its unscaled exponent has real part $-s^2/9-(t+v)^2/3$ and imaginary part $2st/3$. The external phase is $1/30$ turns. The prescribed `proof_degree` is 9,215 at $\lambda=36$. The modulus exponent changes from 85,212,246 with the dyadic scalar in the coefficients to 301,253 with deferred scaling. Both sizes come from the actual modulus selector. Only the latter traversal is run.

The independent reference integrates $v$ first. With $a=\sqrt{\pi/3}$ and $w=2\pi s/3$, a primitive of $e^{iwt}\operatorname{erf}(a(t+c))$ is

$$
\frac{e^{iwt}\operatorname{erf}(a(t+c))-
e^{-iwc-w^2/(4a^2)}\operatorname{erf}(a(t+c)-iw/(2a))}{iw}.
$$

The script encloses the result with Acb at 4,864 bits. The distances to the solver's two grid integers are below 0.430 and 0.386 units of the last place. The record includes a digest of the two signed decimal numerators, each followed by a newline.

## Check complete mixed sums

The samples are $\sum_{0\le x<L}e^{2\pi i(\alpha x+\beta)}$ with the second coordinate fixed at one. The first has $(L,\alpha,\beta,b)=(257,1/3,1/5,14)$. The second has $L=2^{31}-1$, $\alpha=1/(L-1)$, $\beta=3/(L-1)$ and $b=62$.

[`retained_terms`](audit_mixed.py) shares the solver's exact lattice and cell traversal with the independent quadrature experiment. It checks the cell count against a generating polynomial. Four positive bounds cover the indicator errors, omitted half-line cells, lattice tails and terms bounded directly by their minimum energy. The [tail argument](CONTINUOUS_PREFIX.md#independent-checks) applies with the cut, radius and minimum energy printed in each record. The recorded discrepancy includes all four bounds.

For each remaining term the energy is convex in the first variable and nondecreasing in the second. Let $l,h$ be its exact minimum and maximum. Center the real part at $-(l+h)/2$ and the affine phase at its midpoint. The centered imaginary part is $s(2u-1)$, so the centered quadratic has norm at most

$$
H=\sqrt{((h-l)/2)^2+s^2}.
$$

The original exponent and the center both have real part at most $-\pi l$. The same holds on the joining segment. The [centered remainder theorem](../../lean/dlog/DLog/Polyspace/MomentError.lean) bounds the error through degree $k-1$ by

$$
e^{-\pi l}(\pi H)^k/k!.
$$

The audit selects $k$ by ball comparisons and evaluates the exact moment rows at $\pi$ with Acb. Before restoring the external phase and amplitude, it checks that the enclosure plus the remainder is within one unit of each returned integer on a grid of $20b+\lceil\log_2 L\rceil+32$ fractional bits. Equal and conjugate centered kernels share a row calculation. The saved dictionary is specific to this experiment. The ordinary solver streams contributions. The `--compare-cells` option also compares each integrated term with the separate error-function quadrature before cancellation.

The independent reference enclosures overlap the modular enclosures on all 19,201 integrated terms across the two boxes. Before multiplication by the external amplitude, the maximum absolute discrepancy is below $5.35\times10^{-58}$ in the first box and $3.40\times10^{-58}$ in the second.

## Check a coupling between two long axes

[The coupled-cell experiment](audit_coupled.py) uses lengths 257 and 263, $\alpha=1/3$, $\beta=1/5$ and $b=14$. Both sides exceed the ordinary short-axis threshold of 256. Level seven gives four choices per axis, indexed by left or right endpoint and then positive or negative direction. For each of the sixteen pairs, use two choices of the auxiliary interval, $[0,3]$ and $[3,6]$, on both sides. The two moving variables use $[0,3]$. The selected lattice term maximizes the constant real coefficient among the points enumerated at squared radius four. This test covers individual terms of a two-long-axis box.

The transformed four-variable polynomial has a real part that separates by axis and a nonzero imaginary cross term $2icu t$ in unit coordinates. The modular routine integrates the Taylor polynomial of the whole exponent with 480 working bits and 320 output bits. For a separate reference, center just the cross term at $u=t=1/2$. The remaining phase splits into a constant and two linear functions. At every series order $j$, the integral factors into two moments with weights $(u-1/2)^j$ and $(t-1/2)^j$. Each factor uses the error function for the auxiliary coordinate and Acb quadrature for the moving coordinate.

The code checks the nonpositivity of the real exponent by rational maximization. For a cross series through order $k-1$, [Coupled.error](../../lean/dlog/verification/Coupled.lean) bounds the discarded integral by $(\pi|c|/2)^k/k!$ before the external amplitude. The [record](verification/moment-coupled.txt) includes both signs of the amplitude and cross coefficient. No complete sum over all cells of this two-long-axis box is claimed.

## Check weighted recovery and the complete search

The length-257 weighted example supplies $3^{xy}2^y$ at $y=1$ modulo seven. The original [`prime_residue`](dlog.py) handles the negative transform, conjugate pairing and final rounding. All three positive-frequency enclosures are checked independently before the final residue is compared with the direct sum.

For the two small fields the normal threshold selects short intervals. [`ForcedBoxes`](audit_moment_solver.py) instead treats a length-two first exponent digit as continuous. It fixes the remaining short coordinates, separates the constant phase and evaluates the one-dimensional varying factor with the same mixed-box routine. It caches the sums by precision and slope for these finite checks. A singleton exponent digit uses the original fixed-point branch.

The solve runs the original root selection, short multipliers, streamed CRT and bisection. A direct scalar calculation checks each residue before CRT. A separate power table checks every prefix and the least exponent or nonmembership. In $\mathbb F_4$ with $Y^2=Y+1$, one positive prefix count is divisible by the characteristic. The complete checks include identity targets, proper subgroups and nonmembers. The numerical experiments do not certify Python, FLINT, machine-level memory consumption or the full bit-time analysis.
