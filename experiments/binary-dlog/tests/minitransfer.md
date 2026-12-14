# Full linear-factor tables from a 16-element base field

[The accompanying program](minitransfer.py) constructs complete tables and solves finite logarithm instances of degrees 40, 56 and 64. From the workspace root run
```sh
python3 -BS tests/minitransfer.py
python3 -BS tests/minitransfer.py --tables-only
python3 -BS tests/minitransfer.py --n 64
```
The first command runs every check. The others restrict the calculation. Python 3.10 or later suffices. The program uses only the standard library and the local source modules in [reference](../reference). It takes no cached table or target logarithm as input. All arithmetic is exact.

These are finite examples. The transfer and interpolation identities below are proved algebraically. The existence of enough split relations and the ranks of the resulting small systems are established by the finite computations. No asymptotic rank assertion is made.

## 1. The field and the marked orbit

Write $s=16$, $q=s^2=256$, $d=n/8$, $F=\mathbf F_{2^n}$, $k=\mathbf F_s$ and $K=\mathbf F_q$. The binary basis for $F$ uses the first irreducible binary polynomial of degree $n$ in increasing integer order, with the constant coefficient in the low bit. Use $k=\mathbf F_2[t]/(t^4+t+1)$ and $K=k[w]/(w^2+w+8)$ in the same encoding, writing $a+16b$ for $a+bw$. The program embeds the two fields successively in $F$. Conjugation over $k$ is denoted by a bar.

On $E/k$ with equation $Y^2+XY=X^3+A X^2+B$, take an order-$2d$ point and its cyclic quotient. The routine [Quotient](../reference/curves.py) constructs a polynomial of degree $2d$ over $k$ for the horizontal coordinate $\alpha$ of a lift $P$ of a marked quotient point. After choosing a root in $F$, the program computes the actual shift $R=P^{(s)}-P$ and checks $R\in E(k)$, $\operatorname{ord}R=2d$, and the full orbit length of $\alpha$. Here $P^{(s)}$ means applying the $s$th power to both coordinates. In particular $\alpha$ has degree $d$ over $K$. The polynomial $f(T)=\prod_{i<d}(T+\alpha^{q^i})$ over $K$ is constructed in the program.

| $n$ | Binary modulus of $F$ | $(A,B)$ | $R$ | Coefficients of $f$, low to high |
|---|---:|---|---|---|
| 40 | 1099511627833 | $(8,6)$ | $(2,7)$ | 32, 7, 224, 1, 32, 1 |
| 56 | 72057594037928085 | $(8,8)$ | $(1,7)$ | 17, 10, 153, 15, 204, 4, 17, 1 |
| 64 | 18446744073709551643 | $(0,1)$ | $(8,15)$ | 1, 143, 1, 0, 1, 0, 1, 143, 1 |

Write $M=2^n-1$. Remove the full prime powers of $M$ at primes up to $512$. For these examples the remaining factors are the distinct primes in the table of Section 3. Trial division suffices to find and verify them. Fix one of these primes $p$ and any surjective logarithm $\Lambda:F^\times\to\mathbf F_p$. As $p>255$, it kills $K^\times$.

## 2. Transfer with conjugated labels

For every $x\in K$ set $v_x=\Lambda(\alpha+x)$ and $v_\infty=0$. The operation used here retains both members of a conjugate pair. The $s$th power acts on the label as well as on $\alpha$.

Put $a=x(R)$, $b=x(2R)$, $h=ab$ and $H=\alpha\alpha^s+h$. One row is indexed by each $y\in\mathbf P^1(K)$. Define
$$
 (e_y,t_y,c_y)=
 \begin{cases}
  (y\bar y+h,\ a(a\bar y+b y),\ B+h y\bar y),&y\in K,\\
  (1,0,h),&y=\infty .
 \end{cases}
$$
Let $A_{yx}$ denote the multiplicity of $x$ in the roots of
$$
               e_y X^{s+1}+t_y X+\bar t_y X^s+c_y
$$
homogenized to degree $s+1$. Completing the norm or solving the trace equation gives all $s+1$ roots over $K$, including multiplicity at a tangent and at infinity.

At $X=\alpha$ the value of this polynomial for finite $y$ equals
$$
       H(\alpha^{s^{2d-1}}+y)(\alpha^{s^2}+\bar y).
       \tag{1}
$$
For $y=\infty$ the value is $H$. One derivation is the explicit horizontal addition formula in [the transfer formula](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/fast.tex), applied to $P$, where $x(P-R)=\alpha^{s^{2d-1}}$ and $x(P+2R)=\alpha^{s^2}$. Independently, the program checks $H\ne0$ and checks for **every** row that the product of its finite linear factors at $\alpha$, divided by the right side, belongs to $K^\times$. This is sufficient even without a prescribed leading coefficient.

Taking logarithms of (1) gives
$$
    \sum_x A_{yx} v_x=\Lambda(H)+(s^{-1}+s^2)v_{\bar y}.
$$
Indeed $(\alpha^{s^{2d-1}}+y)^s=\alpha+\bar y$ and $\alpha^{s^2}+\bar y=(\alpha+\bar y)^{s^2}$. The same identity holds for infinity. Subtracting that row yields the integer constraints
$$
     s\sum_x(A_{yx}-A_{\infty x})v_x=(s^3+1)v_{\bar y}.
     \tag{2}
$$

Let $C=\sqrt B$. The point $dR$ is the unique nonidentity geometric point of order two, so $\alpha^{s^d}=C/\alpha$, also checked directly. Write $\epsilon=s^d\bmod p\in\{1,-1\}$ and let $J$ be $x\mapsto C/x$, interchanging zero and infinity. Put $I=J\circ\mathrm{bar}^{d}$. For nonzero finite $x$,
$$
       \alpha+I(x)=\frac{\alpha}{x^{s^d}}(\alpha+x)^{s^d},
       \qquad v_{I(x)}=v_0+\epsilon v_x.
$$
The logarithmic equality extends to $x=0,\infty$, since $(1+\epsilon)v_0=\Lambda(C)=0$. If $\epsilon=1$, set $p_x=v_x$ and fix $p_\infty=p_0=0$. If $\epsilon=-1$, set $p_x=v_x-v_0/2$. In both cases $p_{I(x)}=\epsilon p_x$ and $v_x=p_x-p_\infty$. Thus one column per free signed orbit suffices, with the negative-sign fixed points set to zero. The program imposes (2) after this substitution.

## 3. Resolving the remaining dimensions

Let $r=\lfloor(d-1)/2\rfloor$. In order of the two field codes $j,k'$ try $G(T)=(T+j)^r(T+k')$. Divide $f=G H_1+H_2$ over $K$. Retain only nonzero $H_1,H_2$ each splitting into linear factors over $K$, allowing multiplicities. The code divides out the roots and checks the polynomial identity. If $U$ is the list of roots of $G H_1$ and $V$ the list of roots of $H_2$, then
$$
                        \sum_{x\in U}v_x=\sum_{x\in V}v_x .
                        \tag{3}
$$
This follows by evaluation at $\alpha$ and the vanishing of $\Lambda$ on nonzero leading coefficients. Repetitions in the lists matter.

The code adds an equation only if it increases the rank. All ranks are computed by elimination over the indicated prime field. The line obtained by back substitution is checked against the initial rows and the added constraints. The following data identify the entire finite calculation.

| $n$ | $p$ | Columns | Rank of (2) | Additional equations | Final rank |
|---|---:|---:|---:|---|---:|
| 40 | 61681 | 120 | 118 | A | 119 |
| 56 | 15790321 | 120 | 118 | B | 119 |
| 64 | 641 | 128 | 126 | C | 127 |
| 64 | 65537 | 128 | 125 | C, D | 127 |
| 64 | 6700417 | 128 | 126 | C | 127 |

| Equation | $U$ | $V$ |
|---|---|---|
| A | 0, 0, 1, 1, 32 | 25, 59 |
| B | 3, 3, 3, 51, 61, 75, 87 | 111, 153, 249 |
| C | 0, 0, 0, 28, 91, 136, 188, 252 | 9, 78, 124 |
| D | 3, 3, 3, 32, 54, 158, 243, 247 | 85, 202, 242 |

After the solve, write $b_x$ for the computed differences and $E_p=M/p$. For some nonzero $b_j$, the program computes $B_p=(\alpha+j)^{E_p/b_j}$, where $1/b_j$ is interpreted modulo $p$. It checks $B_p\ne1$, $B_p^p=1$ and
$$
                    (\alpha+x)^{E_p}=B_p^{b_x}
                    \qquad(x\in K).
                    \tag{4}
$$
This verifies all 256 labels in each component by ordinary powers. In particular the labels have a single nonzero scale for this $p$.

## 4. Full-grid decoding for all exponents in these components

The input to the decoder is $R(z)=\lambda(\alpha+z)^x$ at every $z\in K$, with $\lambda\ne0$ and $x=E_p c$ for $0\le c<p$. At least two of $(\alpha+z)^{E_p}$ are different in each example, as checked by the decoder. Their ratio has order $p$. Thus constant data mean $c=0$, and a single ratio identifies at most one valid $c$.

Assume $0<x<M$ and write $x=\sum_{i<d}(16a_i+b_i)256^i$ with $0\le a_i,b_i<16$. Here the $b_i$ are digits. Multiplication by $16$ modulo $M$ rotates the $2d$ hexadecimal digits. We have $16^k=-1\bmod p$ with $k=d$ except at $p=65537$, where $k=4$. Rotation by $k$ therefore complements every digit. For odd $d$ it exchanges the two lists of digits, and for $d=8$ each list is separately balanced. It follows that
$$
    H=\sum_i(a_i+1)=\sum_i(16-b_i).
$$
Since $255\mid E_p$, one has $0=x=15H\bmod255$, so $17\mid H$. For odd $d$ try both $R$ and its reciprocal. The two budgets add to $17d$, hence one of them is at most $17\lfloor d/2\rfloor$. For $d=8$ both sums are 68. Thus the possible budgets needed are $17,34$ at 40 bits, $17,34,51$ at 56 bits, and $68$ at 64 bits.

For a fixed sign, seek nonzero pairs with $\deg D,\deg A\le H$ satisfying
$$
               D(z^{16})=R(z)A(z)\qquad(z\in K).
$$
The reciprocal case is obtained by moving $R$ to the other side. The code solves once at the largest budget and uses [the two degree filtrations](../reference/packed.py) to select each smaller space. With $f_i(T)=T+\alpha^{256^i}$ and $g_i(T)=T+\alpha^{16\cdot256^i}$ the true pair is
$$
      D=\prod_i g_i^{a_i+1},\qquad
      A=\lambda^{-1}\prod_i f_i^{16-b_i}.
$$
For any pair in its budget, form
$$
     W=D\prod_i g_i^{16-a_i},\qquad
     G=\lambda A\prod_i f_i^{b_i+1}.
$$
Both degrees are at most $17d$ and $W(z^{16})=G(z)$ on $K$. This uses $\prod_i f_i(z)^{256}=\prod_i f_i(z)$. Both components of a nonzero pair are nonzero, since each has degree less than 256 and all samples are nonzero.

Write a monomial exponent as $i+16j$ with $0\le i,j<16$. On all of $K$ the substitution $T\mapsto T^{16}$ interchanges the two digits, giving the exponent $j+16i$. This permutation includes zero. The resulting polynomials have degree at most 255 and agree on 256 points, so coefficients match. Since $17d\le136$, every exponent of $W$ and $G$ has low digit at most $d$. The same holds after translating the argument, by $(T+\xi)^{i+16j}=(T+\xi)^i(T^{16}+\xi^{16})^j$. Thus all root orders of $W,G$ have residue modulo 16 at most $d$.

At a root of $g_i$ compute the attainable positive orders $j\le16$ for $D$ on this budget. An order is attainable precisely when the corresponding Taylor row is independent of the earlier Taylor rows on a kernel basis. Use the analogous test for $A$ at roots of $f_i$. The true order $c_i$ of the canonical component is among the attainable ones. For every attainable $j$ it satisfies
$$
                   [j+1-c_i]_{16}\le d .
$$
Indeed the corresponding root order of $W$ or $G$ is $j+17-c_i$. If two distinct candidates survive then their difference $u$ satisfies both $[1+u]_{16},[1-u]_{16}\le8$. This forces $u=\pm1\bmod16$, so at most two candidates survive per root. The code enumerates those with the prescribed degree sums and tests the exact division of $\sum_i(16c_i-c'_{i})256^i$ by $E_p$. It undoes the sign, tests the primitive ratio, recovers the multiplier and checks every sample. The argument covers every projected exponent, independently of the finite list of test inputs.

## 5. Input answers

For each $w\in F^\times$ apply the decoder to $(w^{E_p})^{b_z}$, with an additional nonzero multiplier in the tests. By (4) the coordinate returned is the logarithm of $w$ modulo $p$ up to a common unit. Combining the coordinates for different primes by CRT gives a logarithm up to one unit modulo their product. The program then uses [the component solver](../reference/solve.py) to handle the small factors, subgroup membership, the order of the base and the least nonnegative solution.

Each test set includes a verified primitive generator, the identity, powers lying in proper subgroups, and general field elements. All ordered pairs are tested. The program verifies the primitive-base outputs by powering. It independently recomputes the expected order and the solution or failure of every pair using a linear congruence in those primitive-base outputs.

| $n$ | $\log_2(3)$ in the binary field | $\log_2(540673)$ | Successful pairs | Nonmembers |
|---|---:|---:|---:|---:|
| 40 | 5290992207 | 77465632428 | 69 | 75 |
| 56 | 36126906666394426 | 11780565492170879 | 83 | 61 |
| 64 | 9686038906114705801 | 12416887075485895982 | 99 | 126 |

The base and targets in this table are polynomial-basis encodings of field elements.

The [independence proof](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/research/faster_spectrum_lift.md) shows that two solutions necessarily survive even if every shift by a multiple of $R$ is used. The extra polynomial equations distinguish these two orientations of the marked orbit.
