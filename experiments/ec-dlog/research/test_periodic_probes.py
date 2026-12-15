"""Small fixed curves and formal sequences for periodic-probes.md."""
from functools import lru_cache
from math import gcd
from test_divisor_probes import check, sizes


def sequence(A, B, x, y, N):
    @lru_cache(None)
    def W(i):
        if i<0: return -W(-i)%N
        if i<2: return i
        if i==2: return 2*y%N
        if i==3: return (3*x**4+6*A*x*x+12*B*x-A*A)%N
        if i==4:
            return 4*y*(x**6+5*A*x**4+20*B*x**3-5*A*A*x*x
                        -4*A*B*x-8*B*B-A**3)%N
        k = i//2
        if i%2:
            return (W(k+2)*W(k)**3-W(k-1)*W(k+1)**3)%N
        return (W(k)*pow(W(2),-1,N)*(W(k+2)*W(k-1)**2-W(k-2)*W(k+1)**2))%N
    return W


def lift(A,B,x,y,p,M,R):
    old = p
    assert (y*y-x**3-A*x-B)%old==0
    assert sequence(A,B,x,y,p)(M)==0
    prec = 1
    while prec<R:
        new = p**min(R,2*prec)
        # The formula is valid for the two arguments x, x+old as
        # the square of the correction vanishes modulo new.
        def step(z):
            w = (y-(y*y-z**3-A*z-B)*pow(2*y,-1,new))%new
            return sequence(A,B,z,w,new)(M),w
        f = step(x)[0]
        der = (step(x+old)[0]-f)//old
        x = (x-f*pow(der,-1,new))%new
        f,y = step(x)
        assert f == 0 and (y*y-x**3-A*x-B)%new==0
        old,prec = new,2*prec
    return sequence(A,B,x,y,old)


def unit_lift(z,M,u,p,R):
    prec = 1
    while prec<R:
        N = p**min(R,prec*2)
        z = (z-(pow(z,M,N)-u)*pow(M*pow(z,M-1,N),-1,N))%N
        prec *= 2
    assert pow(z,M,p**R)==u%(p**R)
    return z


def tests(a,r,p,M,D,verbose=False):
    n,_,R = sizes(M,p,D)
    N = p**R
    assert a[0]==0 and a[1]%p
    assert all((a[i]+a[-i])%N==0 for i in range(M))
    first = [sum(a[(i*j+1)%M] for j in range(M))%N for i in range(M)]
    second = [sum(a[(i*j+1)%M]*a[(i*j-1)%M] for j in range(M))%N for i in range(M)]
    assert first[1]==0 and first[0]==a[1]*M%N
    flags = []
    for F in (first,second):
        targets,out,w = check(F,p,D)
        flags.append(bool(targets-{1,M}))
        assert not flags[-1] or bool(out-{1,M})
        if verbose:
            print("  values mod p at divisors",[(i,F[i%M]%p) for i in range(1,M+1) if M%i==0],
                  "detectable proper divisors",sorted(targets-{1,M}))
    if r<M:assert any(flags)
    return flags


def add(U,V,A,p):
    if U is None:return V
    if V is None:return U
    x,y = U
    v,w = V
    if x==v and (y+w)%p==0:return None
    k = ((3*x*x+A)*pow(2*y,-1,p) if x==v else (w-y)*pow(v-x,-1,p))
    z = (k*k-x-v)%p
    return z,(k*(x-z)-y)%p


def curve(p,A,B,x,y,M,r):
    D = 1+sum(M%d==0 for d in range(1,M+1))
    n,_,R = sizes(M,p,D)
    N = p**R
    assert (4*A**3+27*B*B)%p and r>2 and M%r==0
    group = [None]
    for j in range(1,r):
        group.append(add(group[-1],(x,y),A,p))
        assert group[-1] is not None
    assert len(set(group))==r and add(group[-1],(x,y),A,p) is None
    W = lift(A,B,x,y,p,M,R)
    assert W(r)==0
    def gamma(m):
        u = W(m+2)*pow(W(2)*W(m+1),-1,N)%N
        b = W(m+1)*pow(u,-1,N)%N
        assert b*b%N==pow(u,m,N)
        return b*pow(u,-((m-1)//2),N)%N
    gm,gr = gamma(M),gamma(r)
    assert gm==pow(gr,M//r,N)
    for z in range(-2*M,2*M+1):
        assert W(z+r)==pow(gr,2*z+r,N)*W(z)%N
    J = p-1 if gcd(p-1,M)==1 else (p-1)//M
    assert gcd(J,M)==1 and (J==p-1 or J*M==p-1)
    if pow(gm,J,p)!=1:
        e = next(k for k in range(1,M+1) if pow(gm,J*k,p)==1)
        assert e>1 and r%e==0
        print("curve",p,A,B,"r",r,"M",M,"residual order of multiplier",e)
        return 0,0,0
    c = unit_lift(pow(gm,-pow(M,-1,J),p) if J!=1 else 1,M,pow(gm,-1,N),p,R)
    xi = gr*pow(c,r,N)%N
    ell = next(j for j in range(1,M//r+1) if pow(xi,j,N)==1)
    print("curve",p,A,B,"r",r,"M",M,"ord(xi)",ell,"precision",R)
    a = [pow(c,z*z,N)*W(z)%N for z in range(M)]
    for z in range(-M,M):
        assert a[(z+r)%M]==a[z%M]*pow(xi,2*z+r,N)%N
        assert a[z%M]==pow(c,z*z,N)*W(z)%N
    f1,f2 = tests(a,r,p,M,D,True)
    if gcd(M,p-1)==1:
        assert ell==1
        phi = {None:0}
        for pt in group[1:]:
            V = sequence(A,B,*pt,p)
            phi[pt] = pow(V(p-1)*pow(V(p-1+M),-1,p),pow(M*M,-1,p-1),p)
        assert [phi[pt] for pt in group]==[u%p for u in a[:r]]
        if r==M and not f1:
            count = 0
            for j0 in range(M):
                ans = 0
                for i in range(M):
                    ans = (ans+sum(phi[group[(i*j+1-j*j0)%M]] for j in range(M)))%p
                    assert ans==(M*c*int(j0<=i))%p
                    count += 1
            return count,0,1
    return 0,int(r<M and f2 and not f1),1


def formal():
    total,special = 0,0
    for r,delta,p in [(3,3,19),(5,5,101),(9,3,7),(5,3,7),(3,5,11),
                      (9,9,19),(15,3,7),(3,9,19),(7,7,29),(7,3,13)]:
        M = r*delta
        D = sum(M%d==0 for d in range(1,M+1))
        R = sizes(M,p,D)[2]
        N = p**R
        for z in range(1,p):
            if pow(z,delta,p)!=1:continue
            xi = unit_lift(z,delta,1,p,R)
            def val(i):
                k = (i+(r-1)//2)//r
                t = i-k*r
                return t*pow(xi,2*t*k+r*k*k,N)%N
            a = [val(i) for i in range(M)]
            assert all(val(i+M)==val(i) for i in range(-2*M,2*M))
            f1,f2 = tests(a,r,p,M,D)
            special += int(f2 and not f1)
            total += 1
    print("synthetic sequences",total,"requiring second sum",special)
    assert special


def main():
    checks,needed,lifts = 0,0,0
    for data in [(101,1,0,4,13,25,5),(19,1,6,12,6,9,3),(19,1,6,3,6,9,9),
                 (59,0,1,18,13,15,5),(59,0,1,3,21,15,15),(23,1,12,5,2,15,15),
                 (41,0,1,1,17,21,21),(61,1,11,31,2,15,5),(113,3,6,39,2,5,5),(41,0,1,7,4,7,7),
                 (163,1,17,30,57,81,9),(31,2,25,0,5,37,37),(43,1,9,0,3,19,19),
                 (53,1,1,0,1,29,29),(59,2,25,0,5,61,61),(67,1,25,0,5,41,41)]:
        assert data[-1]!=data[0]
        h,b,m = curve(*data)
        checks += h
        needed += b
        lifts += m
    print("prefix checks",checks,"requiring second sum",needed,"normalized lifts",lifts)
    assert checks and needed
    formal()
    print("PASS")


if __name__=='__main__':
    main()
