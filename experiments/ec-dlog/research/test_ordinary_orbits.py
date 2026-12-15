"""Fixed checks for ordinary-orbits.md. No queries or logarithms.
A prefix of the theoretical table is certified by finite-group identities.
"""
from sage.all import GF, EllipticCurve, matrix, vector, ZZ, set_random_seed
from math import gcd,lcm
from itertools import combinations

B=GF(2)


def check(M,s,method,twisted):
    d=2*M//gcd(2*M,s)
    degree=s*d
    K=GF(2**degree,name='w',modulus='minimal_weight')
    basis=[K.gen()**i for i in range(degree)]
    to_bits=lambda x:vector(B,x._vector_())
    from_bits=lambda v:sum((z for x,z in zip(v,basis) if x),K.zero())
    def op(fun):
        return matrix(B,[to_bits(fun(x)) for x in basis]).transpose()
    def subfield(j):
        assert degree%j==0
        out=[from_bits(v) for v in op(lambda x:x**(2**j)+x).right_kernel().basis()]
        assert len(out)==j
        return out
    def element(vec,j):
        return sum((a for i,a in enumerate(vec) if j>>i&1),K.zero())
    kb=subfield(s)
    fb=subfield(M)
    sigma=lambda x:x**(2**s)
    def field_trace(x):
        return sum((x**(2**j) for j in range(M)),K.zero())
    b=next(x for x in fb if field_trace(x)) if twisted else K(0)
    assert field_trace(b)==int(twisted)
    AS=op(lambda x:x*x+x)
    shift=from_bits(AS.solve_right(to_bits(b)))
    assert shift*shift+shift==b
    if method=='full':
        c=next(x for x in fb if x.minpoly().degree()==M)
        # Count on the small model with b=0 and twist by the field trace.
        F=GF(2**M,name='c',modulus=c.minpoly())
        N=int(EllipticCurve(F,[1,0,0,0,F.gen()**2]).cardinality())
        if twisted:N=2*(2**M+1)-N
        alpha=K(1)
    else:
        c=K(1)
        a0,a1=2,-1
        for j in range(M):a0,a1=a1,-a1-2*a0
        N=2**M+1-(-1)**twisted*a0
        q=d
        while q%2==0:q//=2
        if q==1:
            zeta=K.one()
        else:
            # The roots in these tiny cases have degree dividing s.
            from sage.all import PolynomialRing
            R=PolynomialRing(K,'U')
            zeta=min((x for x in (R.gen()**q-1).roots(multiplicities=False)
                      if all(x**i!=1 for i in range(1,q))),key=lambda x:tuple(to_bits(x)))
        assert sigma(zeta)==zeta
        theta=from_bits(op(lambda x:sigma(x)+zeta*x).right_kernel().basis()[0])
        assert theta and sigma(theta)==zeta*theta
        j=d//q
        eta=K.one() if j==1 else next(x for x in subfield(s*j) if x**(2**(s*j//2))!=x)
        alpha=theta*eta
    E=EllipticCurve(K,[1,b,0,0,c**2])
    assert E.j_invariant()==1/c**2
    O=E(0)
    beta=c/alpha
    def orbit(x):
        v=[x]
        for j in range(1,d):v.append(sigma(v[-1]))
        assert sigma(v[-1])==x
        return v
    pairs=list(zip(orbit(alpha),orbit(beta)))
    assert len(set(pairs))==d
    L=matrix(B,[to_bits(x).concatenate(to_bits(y)) for x,y in pairs])
    rho=L.rank()
    assert s>=2*rho+10
    if method!='full':
        u=1
        while (2**u-1)%q:u+=1
        assert rho<=2*(d//q)*u
    genus=sum(1 for v in L.row_space() if any(v[:degree]) and any(v[degree:]))
    assert d<=genus<=2**rho-1
    assert 2**s+1>(8*genus-2)*2**(s/2)+2**(rho+2)
    for i,j in combinations(range(d),2):
        vec=L.matrix_from_rows([i,j]).solve_right(vector(B,[1,0]))
        assert L[i]*vec==1 and L[j]*vec==0
    # Halving on the intended field, independently of the odd-part samples.
    A=E(K(0),c)
    assert A and not 2*A
    r2=2
    Frob=lambda P:P if not P else E(P[0]**(2**M),P[1]**(2**M))
    from sage.all import PolynomialRing
    R=PolynomialRing(K,'x')
    x=R.gen()
    while True:
        candidates=[]
        for a in (x**4+A[0]*x*x+c*c).roots(multiplicities=False):
            candidates.extend(Q for Q in E.lift_x(a,all=True) if Frob(Q)==Q and 2*Q==A)
        if not candidates:break
        A=candidates[0]
        r2*=2
    assert N%r2==0 and N//r2%2 and not r2*A
    odd=N//r2
    pf=[int(a) for a,_ in ZZ(odd).factor()]
    def order(P,n):
        assert not n*P
        for l in pf:
            while n%l==0 and not (n//l)*P:n//=l
        return n
    points=[]
    exp=1
    width=1
    count=0
    coherent=0
    relations=L.left_kernel().basis()
    for i in range(1,min(2**s,500)):
        X=element(kb,i)
        val=alpha*X+beta/X
        try:z=from_bits(AS.solve_right(to_bits(val)))
        except ValueError:continue
        assert z*z+z==val
        P=E(alpha*X,(z+shift)*alpha*X+c)
        assert E(alpha*X,(z+1+shift)*alpha*X+c)==-P
        orb=orbit(z)
        if all(not sum((a for h,a in zip(row,orb) if h),K(0)) for row in relations):
            coherent+=1
            for (a,b0),y in zip(pairs,orb):assert y*y+y==a*X+b0/X
        Q=O
        for _ in range(degree//M):Q=Frob(Q)+P
        assert Frob(Q)==Q and not N*Q
        count+=1
        P=r2*Q
        if odd==1 and coherent>0:break
        if not P:continue
        exp=lcm(exp,order(P,odd))
        points.append(P)
        width=1
        for U,Q in combinations(points,2):
            if exp*width==odd:break
            h=U.weil_pairing(Q,ZZ(exp),algorithm='sage')
            assert h**exp==1
            y=exp
            for l0 in pf:
                while y%l0==0 and h**(y//l0)==1:y//=l0
            width=lcm(width,y)
        if exp*width==odd and coherent>0:break
    assert exp*width==odd and coherent
    print('M=%2d s=%2d d=%d rank=%d genus=%d twist=%s samples=%d order=%d * %d * %d'%
          (M,s,d,rho,genus,int(twisted),count,r2,exp,width),flush=True)


def main():
    set_random_seed(44292)
    for case in [(6,12,'full',False),(12,16,'full',True),(24,16,'full',False),
                 (14,14,'kummer',False),(21,14,'kummer',True),
                 (25,20,'kummer',False),(54,18,'kummer',True),(28,24,'kummer',False)]:
        check(*case)
    print('PASS')


if __name__=='__main__':main()
