"""Small exact integer checks and high precision Poisson identities. No user inputs."""
from collections import Counter
from itertools import product, combinations
from math import gcd, factorial, comb
import mpmath as mp


def ex(t):
    return mp.expj(2*mp.pi*t)


def theta(x):
    return mp.exp(-mp.pi*x*x)


def test_poisson(st):
    mp.mp.dps=45
    F=lambda a,b: mp.mpf(a)/b
    # Three-dimensional triangular basis. The middle coordinate couples
    # to the enumerated suffix and to the dual of the first coordinate.
    h,k,l=F(9,10),F(11,10),F(7,5)
    p,q,r=F(1,3),F(-1,4),F(-2,7)
    a,b,c=F(1,9),F(2,9),F(-2,11)
    u,v,w=F(3,10),F(-1,8),F(4,13)
    ran=range(-10,11)
    left=right=wrong=mp.mpc(0)
    for j,m in product(ran,repeat=2):
        x0=a+p*j+q*m
        y=b+k*j+r*m
        z=c+l*m
        common=theta(y)*theta(z)*ex(v*y+w*z)
        left+=common*sum(theta(x0+h*i)*ex(u*(x0+h*i)) for i in ran)
        right+=common/h*sum(theta(i/h-u)*ex((i/h)*x0) for i in ran)
        wrong+=common/h*sum(theta(i/h-u)*ex((i/h-u)*x0) for i in ran)
    assert abs(left-right)<mp.mpf('1e-37') and abs(left-wrong)>mp.mpf('0.001')
    st['partial']+=1
    for U,V,A,L in [(1,2,3,17),(2,4,6,10),(2,5,3,12)]:
        for f in range(L):
            slope=F(f*A,L)
            g=gcd(f,L)
            t=f//g
            mod=L//g
            xx=range(-7*U,7*U+1)
            yy=range(-7*V,7*V+1)
            old=new=double=mp.mpc(0)
            for x in xx:
                w0=theta((x-a)/U)*ex(u*x)
                old+=w0*sum(theta((y-b)/V)*ex((slope*x+v)*y) for y in yy)
                j=int(mp.nint(slope*x+v))
                new+=w0*V*sum(theta(V*(z-slope*x-v))*ex(-b*(z-slope*x-v))
                              for z in range(j-7,j+8))
            # No truncation to just one residue in these small examples.
            for j in range(-8*mod,8*mod+1):
                T=F(j,mod)-v
                classes=[x for x in range(mod) if (t*A*x+j)%mod==0]
                if not classes or abs(T*V)>7:continue
                v0=mp.mpc(0)
                for i in range(-8*mod,8*mod+1):
                    w1=F(i,mod)-u
                    if abs(U*w1)>7:continue
                    cn=sum(ex(F(i*x,mod)) for x in classes)
                    assert min(abs(cn),abs(cn-ex(F(i*classes[0],mod))*len(classes)))<mp.mpf('1e-40')
                    v0+=theta(U*w1)*ex(-w1*a)*cn
                double+=F(V*U,mod)*theta(V*T)*ex(-b*T)*v0
            assert abs(old-new)<mp.mpf('1e-37') and abs(old-double)<mp.mpf('1e-37')
            st['double']+=1


def test_hankel(st):
    for d,L in [(2,4),(2,6),(2,8),(2,12),(3,4)]:
        mats=list(product(range(L),repeat=2*d-1))
        total=0
        for x in product(range(L),repeat=d):
            g=gcd(L,*x)
            observed=Counter(tuple(sum(h[i+j]*x[j] for j in range(d))%L for i in range(d))
                             for h in mats)
            assert len(observed)==(L//g)**d
            assert all(gcd(g,*v)==g for v in observed)
            assert len(set(observed.values()))==1
            total+=observed[(0,)*d]
            st['vectors']+=1
            st['images']+=len(mats)
        assert total<=len(mats)*sum(L%v==0 for v in range(1,L+1))
        st['nonscalar']+=1


def dot(x,y):return sum(a*b for a,b in zip(x,y))
def S(x):return tuple(a+b for a,b in zip(x[1:]+(0,),(0,)+x[:-1]))
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**i*a*det([row[:i]+row[i+1:] for row in M[1:]]) for i,a in enumerate(M[0]))


def seq(x,r):
    out=[x]
    for i in range(r-1):out.append(S(out[-1]))
    return out


def minors(X):
    return tuple(det([[row[i] for row in X] for i in inds])
                 for inds in combinations(range(len(X[0])),len(X)))


def test_wedge(st):
    for r,d in [(2,6),(3,8),(4,9)]:
        h=tuple(((i*i+7*i+5)%31)-15 for i in range(2*d-1))
        A=lambda x:tuple(dot(H,x) for H in (h[i:i+d] for i in range(d)))
        for i in range(r):
            X=seq((1,)+(0,)*(d-1),r)
            for j in range(d):
                v=tuple(int(a==j) for a in range(d))
                if dot(X[i],A(v))!=dot(A(X[0]),seq(v,r)[i]):st['boundary']+=1
        def shifts(x):return seq((0,)*(r-1)+x+(0,)*(r-1),r)
        interior=d-2*r+2
        Xs=[shifts(tuple(int(k==j) for k in range(interior))) for j in range(interior)]
        Xs.extend(shifts(tuple(1+(k+3*j+k*j)%4 for k in range(interior))) for j in range(4))
        for idx,X in enumerate(Xs):
            px=minors(X)
            assert len(px)==comb(d,r) and dot(px,px)>0
            for idy,Y in enumerate(Xs):
                py=minors(Y)
                for i in range(r):
                    assert dot(X[i],A(Y[0]))==dot(Y[i],A(X[0]))
                    st['comm']+=1
                M=[[dot(x,y) for y in Y] for x in X]
                assert det(M)==dot(px,py)
                a=det(M)
                K=max(map(abs,sum(M,[])))
                assert abs(a)<=factorial(r)*K**r
                st['nonsing' if a else 'sing']+=1
                t=tuple(idx*(i+1)+i**2 for i in range(r))
                u=tuple(idy*(i+2)+2*i for i in range(r))
                def moved(t,X):
                    return tuple(z+dot(t,v) for z,v in zip(A(X[0]),zip(*X)))
                ax,ay=moved(t,X),moved(u,Y)
                for i in range(r):
                    assert dot(Y[i],ax)-dot(X[i],ay)==sum(M[i][j]*(t[j]-u[j]) for j in range(r))
                for k in [13,35,1000003]:
                    norm=lambda i:min(i%k,(-i)%k)
                    delta=max(norm(q) for q in ax+ay)
                    B=max(sum(map(abs,v)) for v in X+Y)
                    assert max(norm(a*(t[j]-u[j])) for j in range(r))<=factorial(r)*K**(r-1)*2*B*delta
                    st['residue']+=1


def test_kernel(st):
    for d,r in [(4,2),(7,3),(9,4)]:
        n=2*r-1
        for h in range(4):
            columns=[tuple((i==j)+h*int(i==j+1)+int(i==d-1 and j==0)
                           for i in range(d)) for j in range(n)]
            # Select independent coordinates of the left and right boundaries.
            rows=[[v[i] for v in columns] for i in list(range(r-1))+list(range(d-r+1,d))]
            co=None
            for rank in range(n-1,-1,-1):
                for ids in combinations(range(n-1),rank):
                    for sub in combinations(range(n),rank+1):
                        base=[[rows[i][j] for j in sub] for i in ids]
                        cof=[(-1)**j*det([line[:j]+line[j+1:] for line in base]) if rank else 1
                             for j in range(rank+1)]
                        if any(cof):
                            co=[cof[sub.index(i)] if i in sub else 0 for i in range(n)]
                            break
                    if co is not None:break
                if co is not None:break
            assert any(co) and all(dot(row,co)==0 for row in rows)
            assert max(map(abs,co))<=factorial(n-1)*(h+2)**(n-1)
            st['combine']+=1


def main():
    st=Counter()
    test_poisson(st)
    test_hankel(st)
    test_wedge(st)
    test_kernel(st)
    assert st['boundary'] and st['sing'] and st['nonsing']
    print('Partial Poisson examples={partial}, two-step Poisson comparisons={double}.'.format(**st))
    print('Composite-modulus Hankel vectors={vectors}, outputs={images}, kernel bounds={nonscalar}.'.format(**st))
    print('Boundary combinations={combine}, commutator equalities={comm}, failures without boundary restriction={boundary}.'.format(**st))
    print('Singular wedge pairs={sing}, nonsingular={nonsing}, adjugate inequalities={residue}.'.format(**st))
    print('PASS')


if __name__=='__main__':main()
