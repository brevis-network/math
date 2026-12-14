# Two independent logarithm tables in the small-field transfer kernel

The additional polynomial constraints in [minitransfer.md](../../../experiments/binary-dlog/tests/minitransfer.md), [binary160.md](../../../experiments/binary-dlog/tests/binary160.md) and [binary200.md](../../../experiments/binary-dlog/tests/binary200.md) separate solutions that the translation equations alone necessarily leave indistinguishable. The following lower bound also identifies the entire kernel before imposing the last equation in the 160- and 200-bit examples.

## Independence modulo constants

Let $s$ be a power of two, $q=s^2$, $K=\mathbf F_q$ and $F=\mathbf F_{q^d}$, $d\ge2$. Put $M=q^d-1$. Let $\ell>s$ be a prime dividing $M$ and let $\Lambda:F^\times\to\mathbf F_\ell$ be a surjective logarithm. Take $r$ elements $\beta_1,\ldots,\beta_r\in F$ of degree $d$ over $K$ lying in pairwise distinct $q$-power orbits. Define
$$
              v_j(z)=\Lambda(\beta_j+z),\qquad z\in K .
$$

**Proposition.** The $v_j$ are linearly independent modulo the constant vectors under either of the following hypotheses.

* $rd\le s-2$.
* There exists $k$ with $q^k=-1\bmod\ell$ and
  $\lfloor rd(s+1)/(2s)\rfloor\le s-2$.

Equivalently, subtracting the value at any fixed $z_0\in K$ from each table still gives $r$ linearly independent columns. No assertion is needed about the basis in which $F$ is implemented.

**Proof.** Assume that $\sum c_j v_j$ is constant and at least one $c_j$ is nonzero. Discard terms with zero coefficient, decreasing $r$ if necessary. For every $u\in\mathbf F_\ell^\times$ put
$$
              X_j=\frac M\ell [u c_j]_\ell
                       =\sum_{i<d}(s a_{ji}+b_{ji})q^i ,
               \qquad 0\le a_{ji},b_{ji}<s.
$$
The product $\prod_j(\beta_j+z)^{X_j}$ is a nonzero constant $\lambda$ on $K$. Indeed the $M/\ell$th power and $\Lambda$ have the same kernel, the unique subgroup of order $M/\ell$.

Write $f_{ji}(T)=T+\beta_j^{q^i}$ and $g_{ji}(T)=T+\beta_j^{s q^i}$. On $K$ one has $g_{ji}(z^s)=f_{ji}(z)^s$ and $f_{ji}(z)^q=f_{j,i+1}(z)$ with the second index cyclic. Hence the two polynomials
$$
       W(T)=\prod_{j,i} g_{ji}(T)^{s-a_{ji}},\qquad
       G(T)=\lambda^{-1}\prod_{j,i} f_{ji}(T)^{b_{ji}+1}
$$
satisfy $W(z^s)=G(z)$ for every $z\in K$. In the first case both degrees are at most $B=rds$. In the second case multiplication of each $X_j$ by $q^k$ modulo $M$ rotates the base-$q$ digits and also sends $X_j$ to $M-X_j$. These are nonzero proper residues. The high and low digits are therefore complemented separately, with $a_{j,i+k}=s-1-a_{ji}$ and $b_{j,i+k}=s-1-b_{ji}$. Both degrees are $B=rd(s+1)/2$.

In either case $e=\lfloor B/s\rfloor\le s-2$, so $B<q-1$. On $K$ the substitution $T\mapsto T^s$ exchanges the two base-$s$ digits of any exponent in $[0,q-1]$, including zero. The polynomials after this permutation have degree at most $q-1$ and agree on $q$ points. Consequently every monomial of $G$ has low digit at most $e$. The same is true of $G(T+\xi)$ at any $\xi\in F$, because $(T+\xi)^{i+s j}=(T+\xi)^i(T^s+\xi^s)^j$ for $0\le i,j<s$. Thus the order of any root of $G$ is at most $e$ modulo $s$.

Now fix a nonzero coefficient $c_j$. Since $\ell>s$ and $M/\ell$ is odd, varying $u$ allows the least digit $b_{j0}=[X_j]_s$ to take the value $e$. The corresponding root $\beta_j$ of $G$ has exact order $e+1$, since the $f_{ji}$ are all distinct. This is in $[1,s-1]$ and contradicts the order bound. This proves the proposition.

For a composite modulus $L\mid M$, suppose every prime factor satisfies one of the two hypotheses. A surjective logarithm modulo $L$ gives a surjective logarithm after reduction at each prime. Hence the matrix of difference columns has a left inverse over $\mathbf Z/L\mathbf Z$. In fact at each prime an invertible minor over its residue field stays invertible over its full prime power. Assemble the left inverses by CRT. This is an existence argument and does not require factoring in the table algorithm.

## Translation equations

Let $E$ be ordinary over $k=\mathbf F_s$ with the normalized equation $Y^2+XY=X^3+A X^2+B$. Put $G=E(k)$, $m=|G|$, and suppose $R\in G$ has order $2d>4$. Take $P$ with $P^{(s)}=P+R$. For $V\in G$ define
$$
                   \beta_V=x(P+V).
$$
The $q$-power orbits of these elements are parametrized by $G/\langle2R\rangle$ and each has length $d$. Indeed $x(P+V+2iR)=x(P+V')$ with the same sign is precisely $V'=V+2iR$. Opposite signs would force $2P\in G$ and therefore $2R=O$. In particular there are $m/d$ distinct orbits and one can always take $\beta_O,\beta_R=\beta_O^s$ as a pair.

Fix a prime $\ell\mid M$ satisfying $\ell>s$ and $\ell\nmid q-1$. Normalize each table by $v_V(\infty)=0$. For any integer $j$, the $s$-field transfer with translations $jR,-(j+1)R$ gives an integer plane matrix $A^{(j)}$ of row sums $s+1$ as in the proof of [the transfer formula](../build/fast.tex). Here the horizontal pencil is on $E$ and the quartic is $U\mapsto(x(U),x(U+R))$. One has
$$
   \sum_x (A^{(j)}_{yx}-A^{(j)}_{\infty x})v_V(x)
         =(s^{-j}+s^{j+1})v_V(\mathrm{bar}^j y),\qquad
         \mathrm{bar}(y)=y^s .
         \tag{1}
$$
Indeed the translated plane on the curve factors, up to a function independent of $y$ and a scalar in $K^\times$, as
$$
     L_y(x(U-jR))L_{\bar y}(x(U+(j+1)R)),
     \quad L_y(X)=X+y,\quad L_\infty(X)=1 .
$$
To check this, divide the plane by the one indexed by infinity. Its divisor is the difference of the two translated fiber divisors, exactly the divisor of the product above. The equality is defined over $K$, so the scalar is killed by the logarithm. Evaluation at $U=P+V$ turns the two horizontal arguments into the $s^{-j}$ and $s^{j+1}$ Frobenius iterates of $\beta_V$. Applying the logarithm gives (1). All factors are nonzero and finite since the $s$-orbit of the horizontal coordinate has length $2d$.

Let $Jx=\sqrt B/x$, interchanging zero and infinity. Then $\beta_V^{s^d}=\sqrt B/\beta_V$ for every $V$, since $dR$ is the unique nonzero point of order two. For the sign $\epsilon=s^d\bmod\ell$ this gives
$$
       v_V(J\mathrm{bar}^d x)=v_V(0)+\epsilon v_V(x).
$$
Thus all the normalized tables also satisfy the signed orbit substitutions of the finite examples. The substitution is injective on normalized values. For the positive sign it fixes $v_0=v_\infty=0$. For the negative sign write $p_x=v_x-v_0/2$, so the inverse is $v_x=p_x-p_\infty$.

Consequently the kernel of the signed transfer system, even using **all** multiples $jR$ in (1), contains $r$ independent tables whenever $r\le m/d$ and the proposition's size condition holds. For example, if $s\ge16$ and $q^k=-1\bmod\ell$, the second condition permits $r=m/d$. Indeed Hasse gives $m\le s+1+2\sqrt s$, and $(s+1+2\sqrt s)(s+1)/(2s)<s-1$ for $s\ge16$. For the inequality divide by $s$ to compare $(1+1/\sqrt s)^2(1+1/s)/2$ with $1-1/s$.

This also explains why more shift rows alone cannot select the table for one fixed $K$-orbit of $\alpha$. A constraint constructed from the chosen degree-$d$ polynomial over $K$ can distinguish the orbits.

## Finite consequences

In the following cases $m=2d$. Thus two independent tables, for $\alpha$ and $\alpha^s$, survive all the shift equations.

| Field degree | $s$ | $d$ | Reason for independence |
|---:|---:|---:|---|
| 40 | 16 | 5 | $2d\le s-2$ |
| 56 | 16 | 7 | $2d\le s-2$ |
| 64 | 16 | 8 | $q^k=-1$ at the retained primes and $e=8$ |
| 160 | 32 | 16 | $q^k=-1$ at the retained primes and $e=16$ |
| 200 | 32 | 20 | $q^k=-1$ at the retained primes and $e=20$ |

In the last two cases the retained primes use [the specified decoding groups at 160 bits](../../../experiments/binary-dlog/tests/binary160.md#5-decoding-an-arbitrary-nonzero-field-element) and [at 200 bits](../../../experiments/binary-dlog/tests/binary200.md#common-power-recovery-at-degree-20). Their pre-constraint transfer system has **exactly** the two-dimensional span above at every retained prime, even with just $j=1$. To see the upper bound, one extra row brings a 512-column system to 511 unit pivots over the full sign modulus. Removing one row leaves rank at least 510 over each residue field. The two independent tables give the matching lower bound on the nullity. The same description holds over the sign modulus by a unit minor and CRT. The [smaller examples](../../../experiments/binary-dlog/tests/minitransfer.md#3-resolving-the-remaining-dimensions) also have nullity two, except for the 64-bit example at $65537$, where the single-shift nullity is three. The argument gives no general upper bound on further accidental nullity.
