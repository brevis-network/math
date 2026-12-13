# A short proof for prime fields

**Kaiyi Zhang · Tsinghua University · 13 December 2026**

[Main preprint](paper.pdf) · [One-dimensional numerical check](../../experiments/audit_short.py) · [Formalization guide](../../lean/README.md)

This companion note isolates the $L_p[1/2,O(1)]$ time bound. We use ordinary rectangular digit boxes on both sides of the sum. This costs a larger constant in the exponent but dispenses with the signed search, paired windows, sparse quadrature, shell interpolation and extension-field reconstruction. The only lattice result we use is [Theorem 7.1 of the preprint](build/theta.tex).

**Claim.** Given a prime $p$ and nonzero $g,h\in\mathbb F_p$, a classical deterministic algorithm finds the least nonnegative $x$ satisfying $g^x=h$, or decides that no such $x$ exists, in

$$
\exp\!\big(O(\sqrt{\ln p\,\ln\ln p})\big)
$$

bit operations. It uses no smoothness test or group order factorization. This proof allows the working space to be as large as the running time.

## 1. Count a prefix

Handle $p=2$ directly. Set $M=p-1$. For $0\le U\le M$ the geometric sum gives

$$
C(U)=\#\{0\le i<U:g^i=h\}
\equiv -\sum_{i=0}^{U-1}\sum_{j=0}^{M-1}(g^i h^{-1})^j\pmod p.
$$

A match contributes $M=-1$ in the field, and any other ratio gives zero. Since $C(U)<p$, we recover the integer count. If $C(M)=0$ there is no solution. Otherwise bisect to find the first $U$ with a positive count and return $U-1$. This is the restricted count from [Sulmone and Jarvis, Lemma 2.1](https://hexagonmath.org/pdf/2612.00587v1#page=5), with the ratio inverted.

Take $n=\lceil\log_2 p\rceil$,

$$
d=\left\lceil\sqrt{n/\lceil\log_2 n\rceil}\right\rceil,\qquad B=2^{\lceil n/d\rceil}.
$$

Write $i=\sum_{a<d}B^a x_a$ and $j=\sum_{b<d}B^b y_b$. For $[u]_p$ the least nonnegative residue, form the individual integer bases

$$
u_{ab}=[g^{B^{a+b}}]_p,\qquad v_b=[h^{-B^b}]_p.
$$

Use ordinary integer arithmetic to define

$$
Z=\sum_{i<U,\,j<M}\prod_{a,b}u_{ab}^{x_a y_b}\prod_b v_b^{y_b}.
$$

Then $C(U)=[-Z]_p$ and $0\le Z<2^H$ with

$$
H=1+2n+n(d^2B^2+dB).
$$

There are fewer than $p^2$ summands, every base is smaller than $p$, and the total exponent in any summand is bounded by $d^2B^2+dB$. This accounts for the size of $Z$ without computing its exponentially many terms.

### A hand calculation

For $(p,g,h,U)=(7,2,4,3)$ we have $d=2$ and $B=4$. All six lifted bases equal two. Since $x=(i,0)$, each product is $2^{(i+1)(y_0+y_1)}$.

| $i$ | $j=0$ | $1$ | $2$ | $3$ | $4$ | $5$ | Row sum |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 2 | 4 | 8 | 2 | 4 | 21 |
| 1 | 1 | 4 | 16 | 64 | 4 | 16 | 105 |
| 2 | 1 | 8 | 64 | 512 | 8 | 64 | 657 |

In column $j=4$ the digits change to $(0,1)$, so the column coincides with $j=1$. The powers still give the intended residues modulo seven. The sum is $783$, with residues $(0,3,2,3)$ modulo $(3,5,11,13)$. Thus $[-783]_7=1$. The first two rows sum to $126$, so $C(2)=0$ and the least solution is two. The algorithm below obtains the residues without filling the table.

## 2. Recover an integer by Fourier inversion

Choose $H+1$ odd primes $r$ distinct from $p$ and dividing none of the bases. At most $n(d^2+d)+1$ primes are excluded for these reasons. The elementary estimate $\pi(R)\gg R/\log R$ gives $r\le H\,\operatorname{poly}(n)$. Trial division suffices. Knowing $Z\bmod r$ at all these primes determines $Z$ by the Chinese remainder theorem.

At a fixed prime put $q=r-1$. Find a generator $w$ of $\mathbb F_r^\times$ by trying each nonzero residue and repeatedly multiplying until its first return to one. A separate traversal finds the exponents of the bases to $w$. This takes polynomial time in $r,n$ without factoring $q$. The product in a summand now equals $w^{P(x,y)}$ modulo $r$, where $P(x,y)=x^\top Ay+c^\top y$ is integral.

Split each prefix at the most significant digit in which its elements differ from its upper endpoint. We obtain at most $d^2$ disjoint boxes $\mathcal B$ of dimension $D=2d$. Put $e(u)=\exp(2\pi\mathrm i u)$ and $f_s=[w^s]_r$. In each box, orthogonality gives an integer identity

$$
\sum_{(x,y)\in\mathcal B}f_{[P(x,y)]_q}
=\frac1q\sum_{t=0}^{q-1}
\left(\sum_{s=0}^{q-1}f_s e(-ts/q)\right)
\left(\sum_{(x,y)\in\mathcal B}e(tP(x,y)/q)\right).
$$

Let $b=n+\lceil\log_2 r\rceil$. Each parenthesis has modulus at most $2^{2b}$. Computing each with absolute error $2^{-20b}$ suffices to recover the integer by rounding the real part after exact dyadic multiplication, summation and division by $q$. The first parenthesis is a direct sum, for which phase error $2^{-24b}$ is sufficient. What remains is the second parenthesis with rational phase coefficients $A_0=tA/q$ and $c_0=tc/q$.

## 3. Replace one interval by a sum of Gaussians

Set $m=64b$ and $\Phi(z)=\int_{-\infty}^z e^{-\pi u^2}\,du$. Write a nonempty side of the box as $I=\mathbb Z\cap(\alpha,\alpha+L)$ with a half-integer $\alpha$ and an integer $1\le L\le B$. Use

$$
E_s(y)=\Phi((y-\alpha)/s)-\Phi((y-\alpha-L)/s).
$$

Take $s_j=L/2^j$, and stop at the first $J$ with $4m s_J^2\le1$. Since the integers are at least half a unit away from either endpoint and $\Phi(-t)\le e^{-\pi t^2}/2$ for $t\ge0$,

$$
\|E_{s_J}-\mathbf1_I\|_{\ell^1(\mathbb Z)}
\le 2\sum_{k\ge0}e^{-\pi(k+1/2)^2/s_J^2}\le 8 e^{-\pi m}.
$$

Expand $E_{s_J}=E_L+\sum_{j=1}^J(E_{s_j}-E_{2s_j})$. With $z$ the signed distance from an endpoint divided by the width at that level, the coarse term and the finer single-endpoint contributions are respectively

$$
\int_0^1 e^{-\pi(z-u)^2}\,du,\qquad
\int_{1/2}^1 z e^{-\pi u^2 z^2}\,du.
$$

The coarse term uses the left endpoint. Each finer increment takes the difference between the left and right contributions.

### Quadrature

Divide each integration interval into segments of length $1/64$. On each segment interpolate at the midpoints of $m$ equal cells and integrate the polynomial exactly. In a complex disk of radius $1/16$ about any real point of the respective interval, each integrand is bounded by $2^{10}e^{-\pi z^2/16}$. For the first use $\operatorname{Re}(z-u)^2\ge z^2/2-2$. For the second use $\operatorname{Re}(u^2)>1/8$. The Cauchy derivative bound and real interpolation remainder give a total quadrature error at most $2^{10-2m}e^{-\pi z^2/16}$ per integral.

Scaling a segment to $[0,1]$ bounds each Lagrange numerator by one. The absolute denominators are $j!(m-1-j)!/m^{m-1}$. The absolute weight sum over a full integral is therefore at most $(2m)^{m-1}/(m-1)!\le2^{3m}$. The weights can be computed as exact rationals in polynomial time by scaling to odd integer nodes on $[0,2m]$ and integrating monomials.

### A central difference removes the polynomial factor

Set $\eta=2^{-6m}$. At the fine nodes use

$$
 z e^{-\pi u^2 z^2}\ \simeq\
 \frac{e^{-\pi(uz-\eta)^2}-e^{-\pi(uz+\eta)^2}}{4\pi u\eta}.
$$

For $\phi(v)=e^{-\pi v^2}$, the numerator approximates $-2\eta\phi'(uz)$. When $|v-uz|\le\eta$, we have $v^2\ge z^2/8-1$ and

$$
|\phi''(v)|\le (4\pi^2v^2+2\pi)e^{-\pi v^2}
\le 2^8 e^{-\pi z^2/16}.
$$

The mean value theorem bounds the error of the replacement by $2^8\eta e^{-\pi z^2/16}$. Replacing $1/\pi$ by a dyadic approximation of absolute error $2^{-12m}$ adds at most $2^{8-6m}e^{-\pi z^2/16}$. The weights amplify these errors by at most $2^{3m}$. Every term is now a Gaussian with rational center and width, multiplied by a rational number.

### Summing the error

For every width $s\le L$ we have $\sum_{y\in\mathbb Z}\exp(-\pi((y-\alpha)/s)^2/16)\le1+4L$, by integrating the lengths of superlevel intervals plus one. With $L\le B\le2^{m/64}$, $J\le m$ and $m\ge256$, the total one-axis error in $\ell^1$ is at most

$$
8e^{-\pi m}+(1+2J)(1+4L)2^{11-2m}<2^{-m}.
$$

There are at most $64m(1+2J)$ terms on an axis, counting the two Gaussians at each fine node on $[1/2,1]$. The absolute coefficient sum is at most $(1+2J)2^{9m}\le 2^{12m}$. Each width is at most $2B$.

Now multiply the $D$ one-axis approximations. By telescoping, the product error in $\ell^1$ is at most $D(B+1)^{D-1}2^{-m}<2^{-40b}$, since $D\le 2n$ and $D\log_2 B\le4n$. The phase has modulus one. The expanded sum has $n^{O(d)}$ terms with parameters of polynomial bit length. A check of the rational rule and finite difference on a singleton is available in [audit_short.py](../../experiments/audit_short.py).

## 4. Each product becomes a single lattice sum

Let $S,T$ be diagonal matrices of widths on the two sides, with centers $\alpha,\beta$. A term with coefficient removed is

$$
\sum_{x,y\in\mathbb Z^d}
\exp\!\left[-\pi\left(\|S^{-1}(x-\alpha)\|^2+\|T^{-1}(y-\beta)\|^2\right)\right]
e(x^\top A_0 y+c_0^\top y).
$$

Poisson summation in $y$ gives

$$
\det(T)\sum_{x,\ell\in\mathbb Z^d}
\exp\!\left[-\pi\left(\|S^{-1}(x-\alpha)\|^2+\|Tr'\|^2\right)\right]
e(-\beta^\top r'),\qquad
r'=\ell-A_0^\top x-c_0 .
$$

The norm here is a rational positive definite quadratic form about the rational center $(\alpha,A_0^\top\alpha+c_0)$. The phase is linear in the translated variables. [Theorem 7.1](build/theta.tex) evaluates the lattice sum excluding its prefactor to absolute error $2^{-t}$ in $2^{O(D)}\operatorname{poly}(n,t)$ bit operations. The proof normalizes the mass of each shifted lattice by its minimum and uses a duplication formula with a positive divisor. The [closest-vector appendix](build/closest.tex) explains how to find all starting minimizers.

Take $t=64mD$. Since $\det(T)\le(2B)^d$ and the product coefficient mass is at most $2^{12mD}$, the error after also rounding each weighted term to $t$ fractional bits and adding exactly is bounded by

$$
2^{-40b}+2^{-t}\big((2B)^d2^{12mD}+2^{mD}\big)<2^{-20b}.
$$

This meets the target in step 2. The common dyadic grid keeps the accumulator length polynomial. Each complex output can be rounded componentwise using three guard bits.

## 5. The exponent

Auxiliary prime searches, direct Fourier transforms, scalar arithmetic and full CRT reconstruction cost at most a polynomial in $H,n$. Each frequency uses $n^{O(d)}$ lattice sums of cost $2^{O(d)}\operatorname{poly}(n)$. The prefix search costs $O(n)$ calls. Hence

$$
\log_2 T_{\rm total}=O(n/d+d\log_2 n)=O(\sqrt{n\log_2 n}),
$$

which proves the claim. The [full paper](paper.pdf) reduces the leading constant, avoids storing large CRT products, and handles extension fields.

Copyright © 2026 Kaiyi Zhang. Licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [AI assistance statement](build/evidence.tex) applies to this note as well.
