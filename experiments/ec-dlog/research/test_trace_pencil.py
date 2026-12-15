"""Finite checks of the trace-zero condition for a cyclically permuted cubic."""
from sage.all import GF, matrix, PolynomialRing, EllipticCurve, set_random_seed


def act(M,z):
    a,b,c,d=M.list()
    if z is None:return a/c if c else None
    return (a*z+b)/(c*z+d) if c*z+d else None


def norm_frame(F,x0,x1,xi):
    return matrix(F,[[x1-xi,-x0*(x1-xi)],[x1-x0,-xi*(x1-x0)]])


def trial(k,h):
    q=k**h
    F=GF(q**6,name='a')
    g=F.multiplicative_generator()
    u=g**(q**3+1)
    b=g**((F.order()-1)//(q-1))
    base=g**((F.order()-1)//(k-1))
    J=[F.zero()]+[base**i for i in range(k-1)]+[None]
    U=matrix(F,[[0,1],[-1,1]])
    D=matrix(F,[[-1,0],[0,1]])
    def conj(M,n):return M.apply_map(lambda x:x**n)
    H=norm_frame(F,u,u**q,u**(q*q))
    def Zmat(a,w):
        den=w*a*a-(1-a)**2
        return matrix(F,[[w*a*a,a*a*den-2*w*a**3],[den,-w*a*a]])
    count=0
    for curve in (u,u**2,u+u**2):
        roots=[curve**(q**i) for i in range(3)]
        lam=(roots[0]-roots[2])/(roots[1]-roots[2])
        S={F.zero(),F.one(),None}
        for j in range(min(q-1,130)):
            a=act(H,b**j)
            if a is None or a**k==a:continue
            den=lam*a*a-(1-a)**2
            if not den:continue
            A=lam*a*a/den
            l=a-A
            if A**k==A or not l:continue
            W=matrix(F,[[1,-A+l],[1,-A-l]])
            N=Zmat(a,lam)/(l*den)
            assert N==-W.inverse()*D*W and N.det()==-1
            assert conj(N,q)==U.inverse()*N*U
            assert act(U,act(U,act(U,a)))==a
            Ys=[act(W,z) for z in (F.zero(),F.one(),None)]
            L=(roots[1]-roots[2])/(Ys[1]**2-1)
            V=roots[2]-L
            assert all(V+L*x*x==y for x,y in zip(Ys,roots))
            assert V**q==V and L**q==L*Ys[0]**2
            M=[conj(N,k**a0) for a0 in range(2*h+1)]
            P=U
            for i in range(h,0,-1):P=P*M[i]
            assert P.det()==(-1)**h
            assert conj(P,k)==M[1]*P*M[1].inverse()
            if P.trace():continue
            assert P*P==(-P.det())*matrix.identity(F,2)
            G=matrix.identity(F,2)
            sets=[]
            for i in range(2*h):
                sets.append({act(G.inverse(),t) for t in S})
                G=M[i+1]*G
            if len(set.union(*sets))!=6*h:continue
            cycle=set.union(*sets)
            br=[sets[i]|sets[i-1] for i in range(2*h)]
            inc=matrix(GF(2),[[int(x in r) for x in cycle] for r in br])
            assert inc.rank()==2*h-1
            R=PolynomialRing(F,'z')
            z=R.gen()
            pts=((z**k-A**k)*(z-A**k)-l**(2*k)).roots(multiplicities=False)
            assert len(pts)==k+1
            frame=norm_frame(F,*pts[:3]).inverse()
            assert set(act(frame,i) for i in J)==set(pts)
            C=frame.inverse()*P*frame
            pi={i:act(C,i) for i in J}
            assert set(pi.values())==set(J)
            assert all(pi[pi[i]]==i for i in J)
            assert sum(pi[i]==i for i in J)==2
            aa=W*frame
            X={}
            for i in J:
                Z=act(frame,i)
                Y=act(W,Z)
                assert Y is not None and Z not in cycle
                assert act(U,Z**q)==act(P,Z)
                X[i]=V+L*Y*Y
                assert X[i]**(q*q)==X[i]
            # Check every square root in precisely the prescribed quadratic field.
            good=[]
            for twist in (F.one(),b):
                es=[twist*x for x in roots]
                E=EllipticCurve(F,[0,-sum(es),0,es[0]*es[1]+es[1]*es[2]+es[0]*es[2],
                                    -es[0]*es[1]*es[2]])
                n=0
                for i in J:
                    assert X[i]**q==X[pi[i]]
                    y2=(twist*X[i]-es[0])*(twist*X[i]-es[1])*(twist*X[i]-es[2])
                    assert y2 and y2**((q*q-1)//2)==1
                    yy=y2.sqrt()
                    B=E(twist*X[i],yy)
                    Bq=E(twist*X[i]**q,yy**q)
                    R0=2*(B+Bq)
                    assert all(t**q==t for t in R0)
                    n+=int(not R0.is_zero())
                good.append(n)
            count+=1
            print('k=%d h=%d fixed=2 branches=%d rank=%d traces=%s'%
                  (k,h,len(cycle),inc.rank(),good))
            if count>=2:return
    assert count


if __name__=='__main__':
    set_random_seed(4322)
    for test in ((5,3),(7,3),(5,4),(5,5),(7,5)):
        trial(*test)
    print('PASS')
