# A 200-bit example with two 512-column systems

[The 200-bit entry point](binary200.py) and [shared implementation](binary_transfer32.py) run under Python 3.10 or later with the standard library and the [reference modules](../reference). From the workspace root run

```sh
python3 -BS tests/binary200.py
python3 -BS tests/binary200.py --tables-only
python3 -BS tests/binary200.py --pair 2 3
python3 -BS tests/binary200.py --pair 0x8 64
python3 -BS tests/binary200.py --pair 0x8 0x2
```

No previously computed labels or target logarithms are read. The first command constructs the table and runs 49 ordered-pair tests. The second stops after certifying all table entries. The remaining examples specify a single base and target. The two arguments are parsed by `int(text, 0)`. Their allowed range is $1$ through $2^{200}-1$, with bit $i$ the coefficient of $T^i$ in
$$
                F=\mathbf F_2[T]/(T^{200}+T^5+T^3+T^2+1).
$$

The underlying transfer and interpolation constructions are proved in [the 160-bit calculation](binary160.md). The parameters, finite certificates and changed order bound for this larger instance follow below. The proof covers all nonzero input pairs for this presentation. It makes no prediction about ranks or suitable polynomial constraints in other fields.

## Field and marked point

Use $s=32$, $q=s^2=1024$, $d=20$, $k=\mathbf F_s$ and $K=\mathbf F_q$. Use the field codes of [Section 1 of the 160-bit calculation](binary160.md#1-presentation), with $k=\mathbf F_2[t]/(t^5+t^2+1)$, $K=k[w]/(w^2+w+1)$ and code $i+32j$ for $i+jw$. The program constructs both embeddings in $F$.

On $E/k$ with equation $Y^2+XY=X^3+9$, the point $R=(3,21)$ has order $40=\#E(k)$. The coefficient 9 is a field code and its square root $C$ is 18. The program constructs the quotient by $\langle R\rangle$, takes a root $\alpha$ of the horizontal fiber polynomial and lifts it to a point $P$. It checks $P^{(s)}=P+R$, $\alpha^{s^{20}}=C/\alpha$, and the length 40 of the $s$-power orbit. The computed encoding is
$$
          \alpha=318496015272963085763144384571303282407813622711182794522866 .
$$
The polynomial of $t_0=\alpha+C/\alpha$ over $K$ has degree ten, since $t_0$ is fixed under $s^{20}$ and $\alpha$ has degree 20 over $K$. Its coefficient list in ascending order of degree is
$$
               g=[28,874,17,775,14,588,22,686,11,109,1].
$$

Write $M=2^{200}-1=S_0 L$. Remove the prime powers of $M$ at primes up to 8192, giving
$$
 \begin{aligned}
 S_0 &= 3\cdot5^3\cdot11\cdot17\cdot31\cdot41\cdot101\cdot251
             \cdot401\cdot601\cdot1801\cdot4051\cdot8101 \\
     &=32184513807232896078610603875,\\
 L_+ &=268501,\\
 L_- &=61681\cdot340801\cdot2787601\cdot3173389601
        =185954320115627020903139681,\\
 L &= L_+L_-=49928920905365970739513907488181 .
 \end{aligned}
$$
The code checks the product and primality of the remaining factors. The two signs satisfy $s^{20}\equiv\pm1\bmod L_\pm$.

## Transfer and finite rank certificates

For $m=L_+,L_-$ use a logarithm $\Lambda$ modulo $m$ and put $v_x=\Lambda(\alpha+x)$ for $x\in K$, with $v_\infty=0$. The signed orbit reduction and the 1,025 rows use [Section 2 of the 160-bit calculation](binary160.md#2-the-two-matrices), replacing the curve coefficient 2 by 9 and $d=16$ by 20. In particular $X_-=\alpha^{s^{39}}$, $X_+=\alpha^{s^2}$. The three product identities are checked directly. For $a=x(R)$, $b=x(2R)$, $h=ab$ the finite plane coefficients become
$$
                 (y\bar y+h,\ a(a\bar y+b y),\ 9+h y\bar y).
$$
Use $(1,0,h)$ for infinity. Let $A_{yx}$ denote the resulting root multiplicities. The transfer equation is
$$
             s\sum_x(A_{yx}-A_{\infty x})v_x=(s^3+1)v_{\bar y}.
$$
The involution $Jx=C/x$ gives the positive or negative signed orbit substitution, leaving 512 columns in each case.

For the positive sign put $r_j=j+C/j$. Divide $g(T)$ by
$$
              (T+r_{463})^2(T+r_{914})^2(T+r_{524}).
$$
The program factors the quotient and remainder. Lifting the factors through $j\mapsto r_j$ gives
$$
 \begin{aligned}
    U&=(463,463,914,914,524,741,301,958,1015,649),\\
    V&=(840,557,987,778).
 \end{aligned}
$$
The ratio $\prod_{j\in U}(t_0+r_j)/\prod_{j\in V}(t_0+r_j)$ belongs to $K^\times$. Append the equality of the sums of $v_j+v_{Jj}-v_0$ on these two lists.

For the negative sign use the sequence $v_i'=\alpha^i+(C/\alpha)^i$ from [Section 3 of the 160-bit calculation](binary160.md#3-two-verifiable-constraints). At $j=1508408$ solve for a monic polynomial $P(T)=\sum_{i=0}^{10} c_iT^i$ satisfying $\sum_i c_i v_{j+i}'=0$. Its roots are
$$
                U'=(61,98,124,232,356,493,809,812,939,949).
$$
This gives $\alpha^j P(\alpha)\in\mathbf F_{2^{100}}^\times$. Its logarithm is zero modulo $L_-$ since $s^{20}-1$ is a unit there. Append $jv_0+\sum_{x\in U'}v_x=0$. Both extra identities are independently checked by powering. As in the 160-bit case, the fixed search parameters describe polynomial constraints. The program constructs the factors and verifies the constraints before using them.

In each calculation 971 inspected rows including the extra row provide 511 unit pivots. Back substitution gives a primitive vector, which is checked against every equation. As explained in [Section 4 of the 160-bit calculation](binary160.md#4-rank-and-certification-of-the-table), this proves the kernel is the free line spanned by that vector even over the composite modulus. The combined labels $b_x$ satisfy
$$
                     (\alpha+x)^{M/L}=B^{b_x}\quad (x\in K)
$$
for an element $B$ of exact order $L$. The program constructs $B$ from index 1 after solving and checks its order and all 1,024 equations. Its code is
$$
                 546634516476397728920746418517543251828265394121488928473486 .
$$

## Common-power recovery at degree 20

Use the following groups of prime factors. In this order the interpolation kernels for elements 2 and 3 have the indicated dimensions. A zero coordinate is detected separately by a constant sample table.

| $m$ | Shift $k_0$ in base 1024 | Kernel for 2 | Kernel for 3 |
|---|---:|---:|---:|
| 268501 | 5 | 3 | 23 |
| 61681 | 2 | 1 | 26 |
| $340801\cdot2787601\cdot3173389601$ | 10 | 4 | 17 |

For each row $32^{2k_0}=-1\bmod m$. The samples at $z\in K$ for a target $w$ are $R(z)=(w^{M/m})^{b_z}$. Since $B^{L/m}$ generates the order-$m$ subgroup, $R(z)=(\alpha+z)^x$ with $x=(M/m)c$ for an unknown $0\le c<m$. A verified primitive ratio distinguishes the coordinates. For $c\ne0$ write $x=\sum_{i<20}(32a_i+b_i)1024^i$ with $0\le a_i,b_i<32$. Complementation gives $a_{i+k_0}+a_i=b_{i+k_0}+b_i=31$ and both degree sums $\sum_i(a_i+1)$ and $\sum_i(32-b_i)$ equal $330$.

Use $D(z^{32})=R(z)A(z)$ with both degrees at most 330. Eliminate $D$ using Lagrange interpolation on 331 nodes as in [Section 5 of the 160-bit calculation](binary160.md#5-decoding-an-arbitrary-nonzero-field-element). The remaining matrix has 693 rows and 331 columns. The two comparison polynomials have degree at most $20\cdot33=660$. The base-32 digit interchange on all 1,024 sample points implies every possible order of a nonzero comparison polynomial is at most $20$ modulo 32.

The number of choices per root changes here. For an attainable positive order $c_i\le32$ to be retained, it must satisfy $[j+1-c_i]_{32}\le20$ for every attainable positive order $j\le32$. The canonical order always satisfies this test. Two distinct retained values have a difference $u$ with $[1+u]_{32},[1-u]_{32}\le20$. Thus each cyclic gap between successive candidates is either 1 or at least 13. Two consecutive gaps of 1 are impossible since a difference of 2 is excluded. Five or more candidates would require at least three gaps of size 13 or larger on a circle of length 32. There are therefore at most **four** retained orders per root.

Completing by the shift $k_0$ determines all remaining positions from at most ten independent ones on each side. There are at most $4^{10}$ entries in each of the two lists. The program precomputes the contribution of each independent position to the exponent and witness power, then matches the lists simultaneously by the residue modulo $M/m$ and the ratio, as in the 160-bit case. This includes the true coordinate and the primitive ratio makes it unique. The final coordinate is independently verified by $(B^{L/m})^c=w^{M/m}$.

## Results

The component solver joins the three scaled coordinates by CRT and handles the small factors. The program uses a separate bit-by-bit multiplier to check the exact order, least nonnegative exponent or nonmembership witness for every answer. In the indicated field basis the element 2 is primitive and
$$
          \log_2(3)=1067253840498955209004639593639918831941489064589554676176948 .
$$
The reverse problem has no solution. The order of 3 is $48695092250272432592180669464883715227945545266145237433375$. The default target set is $2,3,2^L,2^{3L},2^{M/25},2^{M/5},1$. All 49 ordered pairs were checked, with 26 successes and 23 nonmembers.

The [independence proof](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/research/faster_spectrum_lift.md) also gives the exact initial nullity two at every retained prime, with independent solutions coming from $\alpha$ and $\alpha^s$. A single additional constraint then suffices in each sign calculation.
