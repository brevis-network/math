# Which bound applies?

[English paper](paper.pdf) · [中文导读](GUIDE.zh.md) · [Original index of research notes](supplement/research/README.md)

This page separates the claims of the English preprint from additional arguments in the working notes. Every candidate bound still calls for independent mathematical review. The counts of programs and Lean declarations describe the evidence, without grading the strength of the proofs.

## General search and the two decision problems

The objective is the least $i\ge0$ satisfying $[i]P=Q$ or a correct answer that no solution exists. For an explicit field of size $q$ write $n=3+\lceil\log_2 q\rceil$ and $X_n=\sqrt{n\log_2 n}$. The time constant $c$ means $\log_2 T\le(c+o(1))X_n$. These statements include preprocessing, precision and recovery where recovery is requested.

| Output | Proposed bound | Essential distinction |
| --- | --- | --- |
| [General search](build/introduction.tex) | $c=\sqrt{12}$, $2^{O(\sqrt n)}$ working bits | All characteristics, long Weierstrass equations and arbitrary rational inputs. Includes finding the order. |
| [Membership](build/membership.tex) | $c=2$ when $p\ge5$ | No supplied order. The answer is a Boolean. |
| [Test a proposed order](build/order.tex) | $c=2$ when $p\ge5$ | An incorrect multiple may be rejected without identifying a proper divisor. |
| [Evaluate a quotient](build/kernel.tex) | $c=2$ when $p\ge5$ | The true order $M$ is supplied. Computes the normalized curve and the image of a specified point, plus a kernel-polynomial evaluation or a fixed number of coefficients. |
| [One system of equations](supplement/research/joint-membership.md) | $2\sqrt h$ on the scale of $M$, $p\ge5$ | Supplement only. Fixed row count and $h$ integer unknowns. All points killed by the given odd $M\le4q$, prime to $p$. Decides the existence of a common solution. |

The sharper scale in the last row is $b=3+\lceil\log_2 M\rceil$ with $n^{O(1)}2^{(2\sqrt h+o(1))\sqrt{b\log_2 b}}$ bit time and $n^{O(1)}2^{O(\sqrt b)}$ working bits. In particular, the case $h=2$ has constant $2\sqrt2$ for this **decision** task. The order supplied in the evaluation row can contain factors of $p$ and of two. A [separate note](supplement/research/kernel-primary.md) gives polynomial time for the quotient curve, a map value and a kernel-polynomial value when the true order is a power of the characteristic. It does not supply the local expansions at that cost.

## Selected results outside the English theorems

All rows below are companion arguments. The first four concern deterministic search on restricted input families. The random and counting statements have their own quantifiers.

| Conditions | Candidate result | What to consult |
| --- | --- | --- |
| Characteristic three | $c\le\sqrt6$ | [Simultaneous rational lift](supplement/research/ternary.md), including the conditions at both ends of the deformation |
| Characteristic two | $c\le\sqrt6$ | [Substitution](supplement/research/closing.tex) uses a [separate binary elliptic manuscript](external-sources.md#binary-elliptic-curves) |
| $p\ge5$ with a subfield of bit length $\Theta(\sqrt n)$ | $c\le\sqrt6$ with $2^{O(\sqrt n)}$ working bits | [Subfield and label fields](supplement/research/exterior-labels.md) also gives a wider range using more space |
| Ordinary curves with $p\ge5$ and $D_K\le B=2^{C\lceil\sqrt n\rceil}$, with $B$-smooth endomorphism-ring conductor | $c\le\sqrt6$ | [Ascending isogenies](supplement/research/cm-ascent.md), where $-D_K$ is the fundamental discriminant and $C$ is fixed |
| Supersingular binary curves | Polynomial-time generator construction. Search in polynomial time conditional on the binary multiplicative result | [Generators](supplement/research/modular-generators.md) and [external input](external-sources.md#binary-fields) |
| $p\ge5$ and $\log_2 p=O(\sqrt n)$ | Zero-error **expected** time with $c\le\sqrt6$ | [Common square roots](supplement/research/overlap-fibres.md) |
| A counted family of ordinary classes in each sufficiently large field | $\sqrt3$ as a limiting upper bound on the stated quantile | [Two applications of the counting bound](supplement/research/nested-blocks.md). A fixed acceptance test gives any fixed constant above $\sqrt3$ for the specified count, without GRH. The count leaves other classes uncovered. |

These rows do not reduce the deterministic worst-case constant for arbitrary fields and curves. The [working index](supplement/research/README.md) contains other special cases and conditional results. Its references to earlier plans are historical.

## What would suffice to lower the general constant?

For $d\sim t\sqrt{n/\log_2 n}$ and $\log_2 Y\sim X_n/t$, a useful upper-bound model is

$$
T\le 2^{o(X_n)} \left(Y^{A+o(1)}n^{(v+o(1))d}+Y^{R+o(1)}\right).
$$

The terms are the cost of all constrained sums and the separate cost of preprocessing and recomputation. The leading constant in this model is $\max(A/t+vt,R/t)$. The following rows after the first are **targets only**.

| Stage | $c$ | One sufficient tuple $(A,v,R,t)$ |
| --- | --- | --- |
| Current argument | $\sqrt{12}$ | $(6,1/2,12,\sqrt{12})$ |
| First target | $\sqrt{10}$ | $(5,1/2,10,\sqrt{10})$ |
| Primary target | $3$ | $(4,1/2,12,4)$ |
| Further target | $2\sqrt2$ | $(4,1/2,8,\sqrt8)$ |
| Further target | $\sqrt6$ | $(3,1/2,6,\sqrt6)$ |

With $R=12$, writing $A=6-\delta$ and $v=1/2-\varepsilon$, reaching 3 in this model is equivalent to $\delta+16\varepsilon\ge2$. This is an optimization of a cost estimate. It places no lower bound on other algorithms. See the [derivation](supplement/roadmap/constants.md) and [conditional Lean arithmetic](../../lean/ec-dlog/roadmap/ConstantTargets.lean).

The [periodic reduction](supplement/research/cubic-convolution.md) still needs a faster sum with cubic phase. The [common-energy analysis](supplement/research/common-energy.md) shows why shortening a single expansion can fail when signs and degrees are coupled. The [weight tables](supplement/research/shell-cutoff.md) have exact finite certificates. Their finite lengths do not establish a new asymptotic exponent.
