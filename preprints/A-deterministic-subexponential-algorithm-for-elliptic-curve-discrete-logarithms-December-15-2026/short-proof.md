# Proof guide

[Paper](paper.pdf) · [Claims by input and output](results.md) · [中文导读](GUIDE.zh.md)

The search problem asks for the least $i\ge0$ with $[i]P=Q$, or proof of nonmembership. This guide follows the proposed mathematical argument. Each heading identifies a point where an unguarded simplification could change the answer or the time bound.

## 1. Separate the primary components

[Section 3](build/search.tex) computes the group order by point counting and splits off its powers of two and of the characteristic. Compatible projections solve the full problem by CRT even when the rational point group is noncyclic. In the characteristic-primary component a logarithmic differential supplies the prime-order digit map. The remaining odd component has a known annihilator $M$ prime to the characteristic. The actual order of the projected base point is still unknown.

## 2. Keep the value at a zero of a net

For the elliptic net in [Section 2](build/nets.tex), $W_v$ vanishes precisely when the represented point is the identity. The formal quotient $W_{Mv}/W_v$ vanishes away from solutions. At a solution both its displayed numerator and denominator vanish. Homogenizing the odd division polynomial defines a regular quotient $C_{M,v}$ there, with value $M X_v^{(M^2-1)/2}$ and $X_v\ne0$. A telescoping identity on a chain from $0$ to $M$ converts the long quotient into a sum of short products. Cancelling a partial product after specialization would lose valid cases. The table in Example 2.3 includes such a zero.

## 3. Isolate one solution in small characteristic

The weight is nonzero exactly at solutions, but different solutions on one sphere can cancel. Use signed base-$B$ digits on a fixed squared norm. The balanced representation uniquely minimizes that norm for integers in the balanced range. For the order search, at one center the interval of represented integers lies inside $(0,2r)$ and contains $r=\operatorname{ord}(P)$. The shortest sphere for $r$ has exactly one surviving contribution. Use the least recovered witness to obtain $r$. In the logarithm search take intervals of width less than $r$. Fixing digits in nonzero subsums recovers a witness, which is reduced modulo $r$ and checked.

## 4. Deform the whole product together

Large multiples use a short list of columns after a net change of variables. [Section 4](build/tate.tex) connects the input equation to a nodal one. Clear denominators in the universal coordinate ring, interpolate in the ordinate of each column and use the same choice of branch in every occurrence. The common Tate parameter turns each ordinary net into a theta series times powers of units. A quotient contributes a signed difference of two half-lines. Pair the zero-slope terms before truncating.

## 5. Pay for digit levels jointly

[Section 5](build/shells.tex) represents each angular integer using redundant digits. A modular-form argument supplies one table of weights per level, valid simultaneously across all active digits. The first proof obligation is that the functional assigning one to every residue vector is well defined modulo the input characteristic. The second is that one can find it by linear algebra on a small span. Only the first uses the change of cusp. The rational version of the identity is used later, solely in the analytic computation.

## 6. Recover integers with an explicit error margin

In [Section 6](build/arithmetic.tex), absorb the long coefficients of integer-valued quadratic exponents into fixed bases. Evaluate the resulting polynomial at nonzero field nodes. Only at this point can the two indicators of a signed difference be evaluated separately. Lift the scalar sum to an integer polynomial, then use small auxiliary primes. All discrete logarithm tables in these auxiliary computations are built by enumeration within the small factor of the budget. Damped congruences and finite Fourier inversion leave Gaussian sums with rational quadratic phase and at most $d$ affine intervals. The approximation is rounded at the auxiliary integer stage.

## 7. Keep short quadrature variables inside the sum

[Section 7](build/windows.tex) uses dyadic scales and one damping parameter shared by the intervals. Half-integer frequencies remove the zero denominator. A second shared interpolation turns all reciprocals into finite geometric sums. The frequency and geometric indices stay as short integer variables. Common rational weights shrink the short intervals in $O(\log\log n)$ layers. [Appendix A](build/gaussian.tex) treats the unrestricted Gaussian. For a quadratic phase its Gram recursion computes only one recursive child. Parity classes, lattice preprocessing and precision are accounted for.

## 8. Include recomputation before optimizing

[Section 8](build/storage.tex) uses geometric interpolation, finite residues at implicit roots and scalar evaluation of the transposed recovery weights. In [Section 9](build/cost.tex) this contributes $Y^{12}$ in addition to $Y^6 n^{(1/2+o(1))d}$, up to $2^{O(\sqrt n)}$ factors. The first term is independent of the number of Gaussian calls. Taking $d\sim\sqrt{12n/\log_2 n}$ balances the exponents. This yields the current general candidate.

## A separate route for decision

[Sections 10](build/membership.tex), [11](build/kernel.tex) and [12](build/order.tex) use complete translation sums of ordinary nets. With an annihilator one obtains coordinates on a quotient of a product, allowing membership testing. With the true order this quotient splits, enabling calibrated evaluation of the kernel polynomial. Testing a proposed order uses the action of an involution on four-torsion, the quadrics of the fourth-power embedding, and a bound on short orthogonal vectors. The small-order check is essential. None of these constructions chooses the integer labeling a specified point of the kernel.

[Section 13](build/verification.tex) lists the scope of the Lean audits and fixed checks. The [small example script](../../experiments/ec-dlog/paper_examples.py) can be run without a computer algebra system.
