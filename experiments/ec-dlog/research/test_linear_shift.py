"""Fixed symbolic checks of the two-polynomial linear equation.
The small matrices explicitly list all coefficients and are for verification only.
"""
from collections import Counter
from sage.all import EllipticCurve, GF, PolynomialRing, matrix, set_random_seed
from test_shift_norm import pieces


def test(P, M, stats):
    E = P.curve()
    k = E.base_field()
    L = PolynomialRing(k,"x")
    x = L.gen()
    a1,a2,a3,a4,a6 = E.a_invariants()
    cubic = x**3+a2*x**2+a4*x+a6
    lin = a1*x+a3
    # The pair (a,b) denotes a(x) + b(x) y.
    one = (L.one(),L.zero())
    def mul(f,g):
        a,b = f
        c,d = g
        return a*c+b*d*cubic, a*d+b*c-b*d*lin
    def scale(f,g):
        return (f[0]*g,f[1]*g)
    def chord(S,T):
        if not S or not T:
            return one,L.one()
        if S == -T:
            return (x-S[0],L.zero()),L.one()
        u,v = S.xy()
        if S == T:
            lam = (3*u*u+2*a2*u+a4-a1*v)/(2*v+a1*u+a3)
        else:
            lam = (T[1]-v)/(T[0]-u)
        # Use a leading coefficient +1 with parameter -x/y.
        return (lam*(x-u)+v,L(-1)), x-(S+T)[0]
    # Use a binary addition chain. Do not cancel even if an intermediate
    # point is the origin, so that the polynomial comparison is independent
    # of the queried horizontal coordinate.
    num,den,S = one,L.one(),P
    for c in bin(M)[3:]:
        f,g = chord(S,S)
        num,den,S = mul(mul(num,num),f), den**2*g, S+S
        if c=='1':
            f,g = chord(S,P)
            num,den,S = mul(num,f),den*g,S+P
    assert not S
    t = (M-1)//2
    a,b = t//2,(t+1)//2
    den *= (x-P[0])**t
    def tr(T):
        u,v = T.xy()
        return (cubic+v*v-a1*v*(x-u)-(x-u)**2*(a2+x+u), L(-2*v-a1*u-a3))
    columns = []
    for vector_value,d,T in [((den,L.zero()),a,P),(scale(num,L(-1)),b,-P)]:
        f = tr(T)
        for j in range(d+1):
            columns.append(scale(vector_value,(x-P[0])**(2*(b-j))))
            vector_value = mul(vector_value,f)
    width = 1+max(c.degree() for col in columns for c in col)
    mat = matrix(k,[[f[i] for f in col for i in range(width)] for col in columns])
    rows = mat.left_kernel().basis()
    r = int(P.order())
    assert len(rows)==1+(M//r-1)//4
    A0, B0 = pieces(P,r,x)
    factors = []
    for row in rows:
        A,B = L(row[:a+1].list()), L(row[a+1:].list())
        assert A and B
        assert (A*B0).monic() == (B*A0).monic()
        factors.append((A,B))
    assert max(A.degree() for A,B in factors)==A0.degree()+(M//r-1)//2*((r-1)//2)+(M//r-1)//4
    for A,B in factors[1:]:
        assert A*factors[0][1]==B*factors[0][0]
    def jet(F,V):
        if not V:
            return min(2, int(b-F.degree()))
        if F(V[0]):
            return 0
        return 1 if F.derivative()(V[0]) else 2
    for i in range(1,r):
        V = (2*i-1)*P
        eA = min(jet(A,V) for A,B in factors)
        eB = min(jet(B,V) for A,B in factors)
        if V:
            assert eA == (M//r//2)%2+int(i%2==0)
            assert eB == (M//r//2)%2+int(i%2==1)
        else:
            assert eA-eB == r%4//2
            stats['infinity']+=1
        assert (eA>eB)==(i%2==0)
        stats['joint_zero']+=int(eA>0 and eB>0)
        stats['queries']+=1
    stats['matrices']+=1
    stats['large_kernel']+=int(len(rows)>1)
    stats['divisible']+=int(M%k.characteristic()==0)
    stats['max_cols']=max(stats['max_cols'],len(columns))


def main():
    set_random_seed(12014)
    stats = Counter()
    cases = [(4,[0,0,1,0,0]),(8,[1,0,0,0,1]),(9,[0,1,0,1,1]),
             (16,[1,1,0,0,1]),(7,[0,0,0,0,2]),(11,[2,1,3,0,10]),
             (13,[0,0,0,0,4]),(17,[0,0,0,2,2]),(19,[0,0,0,1,2]),
             (23,[0,0,0,1,9]),(27,[0,2,0,0,1]),(29,[0,0,0,1,8])]
    included = set()
    for q,coeff in cases:
        E = EllipticCurve(GF(q,name='u'),coeff)
        used = set()
        for P in E.points():
            r = int(P.order())
            if r%2==0 or r==1 or r in used or r>23:
                continue
            used.add(r)
            included.add(int(E.base_field().characteristic()))
            for s in (1,3,5,7,9):
                test(P,r*s,stats)
    assert {2,3} < included and min(stats['divisible'],stats['joint_zero'],stats['large_kernel'])>0
    print('Characteristics:',sorted(included))
    print('Cleared polynomial matrices: {matrices}, at most {max_cols} columns. Kernel dimension >1: {large_kernel}. Characteristic divides M: {divisible}.'.format(**stats))
    print('Queries: {queries}, at infinity: {infinity}, both homogeneous values zero: {joint_zero}.'.format(**stats))
    print("PASS")


if __name__ == '__main__':
    main()
