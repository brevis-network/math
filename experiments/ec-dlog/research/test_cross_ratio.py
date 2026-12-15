"""The anti-invariant cross-ratio construction and its character-cover data."""
from sage.all import GF, PolynomialRing, EllipticCurve, matrix, vector, set_random_seed


def check(k,h,J):
    assert h%J==0
    q=k**(h//J)
    F=GF(k**(2*h),name='g')
    gen=F.multiplicative_generator()
    rho=gen**((k**h+1)//2)
    assert rho**(k**h)==-rho
    c=gen**(k**h+1)
    base=gen**((F.order()-1)//(k-1))
    ls=[F.zero()]+[base**i for i in range(k-1)]
    D=matrix(F,[[-1,0],[0,1]])
    if J==1:
        a=F.one()
        lam=c
    else:
        a=c
        lam=a**(q-1)
    assert lam!=0 and lam!=1 and lam**(k**h)==lam
    count=0
    for i in range(min(k**h-1,90)):
        u=rho*c**i
        us=[u**(k**j) for j in range(2*h)]
        if len(set(us))!=2*h:continue
        ell=[us[(j+1)%(2*h)]-us[j] for j in range(2*h)]
        def mat(j):
            r=ell[j%(2*h)]
            l=lam**(k**j)
            return matrix(F,[[l*r,-l*r*r],[1-l,l*r]])
        def rel(j):
            v=ell[(j+1)%(2*h)]
            x=ell[j]
            r=ell[j-1]
            return -v*r/((x+v)*(r+x))
        eta=gen**((F.order()-1)//(2*(k-1)))
        assert eta**k==-eta
        A=eta*D
        for j in reversed(range(h)):
            A=A*mat(j)
        assert mat(h)==-D*mat(0)*D
        assert A.apply_map(lambda x:x**k)==mat(0)*A*mat(0).inverse()
        disc=A.trace()**2-4*A.det()
        assert disc**k==disc
        if not disc or disc**((k-1)//2)!=1 or not A[1,0]:continue
        if J==2:
            if lam*rel(h//2)==lam**q*rel(0) or rel(0)*lam**q==rel(h//2):continue
        for sign in (-1,1):
            eig=(A.trace()+sign*disc.sqrt())/2
            assert eig**k==eig
            y=(eig-A[1,1])/A[1,0]
            w=vector(F,[y,1])
            assert A*w==eig*w
            w1=mat(0)*w
            assert y**k==w1[0]/w1[1]
            v=u+y
            assert v**(k**h)==-v
            if not v or v in us:continue
            assert (v-u)*(v**k-u**k)==lam*(v-u**k)*(v**k-u)
            T=(-u)**(k**(2*h-1))
            G=1+(T**k-T)**(k-1)
            C=-(v-u)/(v-u**k)
            R=(1-G**k)/G**(k+1)
            assert R==rel(0)
            B=(C*G)**k
            assert B not in (F.zero(),-F.one())
            delta=1/(1+B)
            assert C*(C**k-B)==(1+B)*lam
            if J==2:
                assert delta**q!=delta
                y0=C*G/(1+C*G)
                lam1=R**q*y0**(q*(k+1))/(1-y0**q)
                assert lam1==lam**q
                assert R*y0**(q*(k+1))/(1-y0**q)!=1
            # One cycle of branch supports. Some v_j can repeat outside the cycle.
            vs=[v**(k**j) for j in range(2*h)]
            br=[{us[j],us[(j+1)%(2*h)],vs[j],vs[(j+1)%(2*h)]}
                for j in range(2*h)]
            assert all(len(sup)==4 for sup in br)
            inc=matrix(GF(2),[[int(x in sup) for x in us+list(set(vs))]
                              for sup in br])
            assert inc.rank()==2*h-1
            # Traces on two quadratic twists. The three roots are 0,-a,-a*lambda.
            nonzero=[]
            for scale in (F.one(),gen**((F.order()-1)//(q-1))):
                aa=a*scale
                E=EllipticCurve(F,[0,aa*(1+lam),0,aa**2*lam,0])
                assert all(x**q==x for x in E.a_invariants())
                S=aa*(aa*delta).sqrt()
                total=0
                for t in ls+[None]:
                    x=C if t is None else C*(t-u**k)/(t-u)
                    assert x**(k+1)-B*x==(1+B)*lam
                    assert x==C*(1 if t is None else (T**k+t)**(k-1))
                    P=E(aa*x,S*x*(x+1)**((k+1)//2))
                    RR=sum((E(P[0]**(q**j),P[1]**(q**j)) for j in range(2*J)),E(0))
                    assert all(z**q==z for z in RR)
                    total+=int(not RR.is_zero())
                nonzero.append(total)
            count+=1
            if count>=4:
                print('k=%d h=%d J=%d roots=%d rank=%d nonzero_traces=%s'%
                      (k,h,J,count,inc.rank(),nonzero))
                return
    raise AssertionError((k,h,J,count))


def symbolic(k,h):
    K=GF(k)
    R=PolynomialRing(K,'l',h)
    V=R.gens()
    A=matrix(R,[[-1,0],[0,1]])
    for i in reversed(range(h)):
        u=V[i]
        b=K(2+i%(k-2))
        A=A*matrix(R,[[b*u,-b*u**2],[1-b,b*u]])
    P=A.trace()
    det=A.det()
    assert len(det.monomials())==1
    for i in range(h):
        for j in range(h):
            if i!=j:
                ex=tuple(0 if a==i else 2 if a==j else 1 for a in range(h))
                assert P[ex]
    delta=P**2-4*det
    # Select a line by truncating the square root over K.
    W=PolynomialRing(K,'t')
    t=W.gen()
    vals=[]
    for i in range(h):
        for a in K:
            if delta(*([*vals,R(a)]+list(V[i+1:]))):
                vals.append(a)
                break
        else:raise AssertionError
    assert delta(*vals)
    for idx in range(100):
        vec=[K(((idx+3)*(i+1)+idx**(i+1)+i*i+1)%k) for i in range(h)]
        f=delta(*[a+t*b for a,b in zip(vals,vec)])
        ff=f/f[0]
        g=W.one()
        for j in range(1,h+1):
            g+=((ff[j]-(g*g)[j])/2)*t**j
        if g*g!=ff:
            assert not W(ff).is_square()
            break
    assert g*g!=ff
    print('monomials k=%d h=%d trace=%d degree=%d line_degree=%d'%
          (k,h,len(P.monomials()),delta.degree(),f.degree()))


if __name__=='__main__':
    set_random_seed(9241)
    for row in ((5,5),(7,6),(11,7)):
        symbolic(*row)
    for row in ((5,5,1),(7,6,1),(11,5,1),(5,10,2),(7,10,2)):
        check(*row)
    print('PASS')
