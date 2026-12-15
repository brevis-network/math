"""Check the short residue against direct lifting on a fixed split-nodal family."""
import sys
from pathlib import Path
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'checks'))
from sage.all import GF, PolynomialRing, PowerSeriesRing, divisors, set_random_seed
from integral_tate import solve_change, formal_branch, tate_coefficients
from tate_identities import theta, invariants, same, triangular, sign


def cutoff_power(F,n,precision):
    x=F.parent().one()
    for digit in bin(n)[2:]:
        x=(x*x).truncate(precision)
        if digit=='1':
            x=(x*F).truncate(precision)
    return x


def short_power(F,m,p,K,precision):
    # Global truncations only for these small verification instances.
    R=F.parent()
    T=R.base_ring()
    result=R.one()
    step=1
    while m:
        j=m%p
        trunc=K//step
        H=R([T([z[i] for i in range(trunc+1)]) for z in F.list()])
        if j:
            result=(result*cutoff_power(H,j*step,precision)).truncate(precision)
        m//=p
        step*=p
    return result


def check_zero(f,K):
    assert all(x.valuation()>K for x in f.list())


def calc(q,K):
    k=GF(q,name='a')
    p=int(k.characteristic())
    P=1
    while P<=K:
        P*=p
    T=PowerSeriesRing(k,'t',default_prec=K+1)
    t=T.gen().add_bigoh(K+1)
    R=PolynomialRing(T,'V')
    V=R.gen()
    short=P//p
    assert short<=K
    # The preceding prime power does not suffice in general.
    assert (V**short*(V-R(t))**(short-1))[short-1]==0 and t**short!=0
    a=k.multiplicative_generator()
    # The family y^2+xy=x^3+S has c4=1 and Delta=-S-432*S^2.
    coeffs=(1+t*0,t*0,t*0,t*0,t)
    change=solve_change(T,coeffs,K)
    t_of_s=change[-1]
    S=-t
    for r in range(2,K+1):
        S=S+(t_of_s(S)-t)[r]*t**r
    same(t_of_s(S),t,K)
    A4,A6=tate_coefficients(t,K)
    *_,c4,c6,dt=invariants((1+0*t,0*t,0*t,A4,A6))
    same(-S-432*S**2,dt/c4**3,K)
    guesses=[S]
    if p>3:
        guesses.append(-1/k(432)-S)
    init=(a,a**2)
    xs=tuple(u/(1-u)**2 for u in init)
    x,y=xs
    branches=[formal_branch(coeffs,T(x0),u,change,K) for u,x0 in zip(init,xs)]
    test=lift=weight=0
    for kind,i,j in [(0,0,0),(0,1,0),(1,0,0),(1,0,1),(1,1,0),(1,1,1)]:
        U=branches[0][i][0](S)
        if kind:
            U*=branches[1][j][0](S)
        w=U[0]
        assert w not in (0,1,-1)
        z=V+w
        D=z**K*(1-z)**2
        Xnum=z**(K+1)
        for h in range(1,K+1):
            for l in divisors(h):
                Xnum+=R(t**h*l)*(z**(K+l)+z**(K-l)-2*z**K)*(1-z)**2
        J=R.one()
        for s in guesses:
            if p==2:
                scale,r=T.one(),T.zero()
            elif p==3:
                scale,r=T.one(),2*A4
            else:
                scale=(-1-864*s)*c4/c6
                r=(scale-1)/12
            X=Xnum*R(scale)+D*R(r)
            if kind:
                h=(x-y)**2*X**2-R(2*x*y*(x+y)+x*y+4*s)*X*D+R(x*x*y*y-4*s*(x+y)-s)*D**2
            else:h=X-x*D
            J=(J*h).truncate(P+1)
        # This is the resultant of the monic normalized equation in S
        # with the denominator-cleared one-point or two-point equation.
        Jp=J.derivative()
        c=Jp[0][0]
        assert c!=0,(q,K,kind,i,j)
        same(J(U-w),0,K)
        Uinv=(w**(-1))*(z/w)**(P-1)
        check_zero((Uinv*z-1).truncate(P),K)
        theta_poly=R.zero()
        for l in range(-K,K+2):
            if triangular(l)<=K:
                theta_poly+=R(sign(l)*t**triangular(l))*(z**l if l>=0 else cutoff_power(Uinv,-l,P))
        theta_poly=theta_poly.truncate(P)
        ker=(Jp*short_power(J,P-1,p,K,P)).truncate(P)
        check_zero((ker-Jp*cutoff_power(J,P-1,P)).truncate(P),K)
        theta_at_u=theta(U,t,K)
        for b in (-P**2-5,-K-1,-1,0,1,K+2,2*P**2+3):
            for F,base,exact in ((z,w,U),(theta_poly,1-w,theta_at_u)):
                result=base**b*short_power(F/base,b%P,p,K,P)
                val=(result*ker)[P-1]/(c**P)
                same(val,exact**b,K)
                test+=1
        lift+=1
    # Direct evaluation of the two branch weights with the derivative removed.
    for h in (0,1):
        v0=xs[h]
        for b in (0,1):
            Y=branches[h][b][1]
            Yother=branches[h][1-b][1]
            w=Y[0]
            c=2*w+v0
            f=(V+w)**2+v0*(V+w)-v0**3-R(t)
            for u in (k(0),k(1),a):
                for m in (2*K,P-1):
                    if m==P-1:
                        res=(R(u+v0+w)+V)*short_power(f,m,p,K,P)
                        v=res[m]/(c**P)
                    else:
                        res=(R(u+v0+w)+V)*sum((V**(m-l)*(V-f/c)**l for l in range(m+1)),R.zero())
                        v=res[m]/c
                    same(v,(u-Yother)/(Y-Yother),K)
                    weight+=1
    # Use an independent parameter to recover t(S), and combine a Lagrange
    # basis value with the analytic output coefficient.
    F=(R(-t-432*t**2)*R([T(u) for u in (c4**3).list()])-R([T(u) for u in dt.list()])).truncate(P+1)
    c=F[1][0]
    assert c!=0
    kernel=(F.derivative()*short_power(F,P-1,p,K,P)).truncate(P)
    nodes=[a**r for r in range(K+2)]
    assert len(set(nodes))==len(nodes)
    out=0
    for h in range(len(nodes)):
        L=R.one()
        for i,u in enumerate(nodes):
            if i!=h:L*=((V-u)/(nodes[h]-u))
        got=(L*kernel)[P-1]/(c**P)
        same(got,L(t_of_s),K)
        out+=1
    print('q=%4d p=%2d K=%2d P=%2d roots=%d signed_powers=%d branch_weights=%d output=%d'%
        (q,p,K,P,lift,test,weight,out))


def bound_test():
    seen=0
    for p in (2,3,5,7,11,13,17):
        for K in range(1,68):
            P=p
            while P<=K:P*=p
            for i in range(P):
                a,m=i,1
                deg_t=deg_v=0
                while a:
                    deg_t+=m*(a%p)*(K//m)
                    deg_v+=m*(a%p)*(K//m+2)
                    a//=p
                    m*=p
                assert deg_t<=K*(p-1)*K.bit_length()
                assert deg_v==deg_t+2*i
                seen+=1
    print('Digit degree bounds:',seen)


if __name__=='__main__':
    set_random_seed(5127)
    bound_test()
    for field,N in ((64,7),(81,6),(125,5),(343,5),(121,5),(169,5),(289,5)):
        calc(field,N)
    print('PASS')
