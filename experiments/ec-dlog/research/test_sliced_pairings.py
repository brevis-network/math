"""Fixed coordinate and trace identities for sliced-pairings.md."""
from collections import Counter
from itertools import product
from sage.all import EllipticCurve, GF, PolynomialRing, ZZ, matrix, prod, set_random_seed, vector

B=GF(2)


def vertical(b,l,st):
    K=GF(2**b,'w',modulus='minimal_weight')
    sig=lambda x:x**(2**l)
    d=b//l
    k=[x for x in K if sig(x)==x]
    assert len(k)==2**l and b==l*d
    bits=lambda x:vector(B,x._vector_())
    for alpha,beta in [(1,K.gen()),(K.gen(),1),(K.gen(),K.gen()**2),(1,1)]:
        a,b0=K(alpha),K(beta)
        rows=[]
        for i in range(d+1):
            rows.append(bits(a).concatenate(bits(b0)))
            if matrix(B,rows).rank()<len(rows):break
            a,b0=sig(a),sig(b0)
        h=len(rows)-1
        rel=matrix(B,rows).left_kernel().basis()[0]
        assert rel[-1]==1
        def D(x):
            y=K(0)
            for j in reversed(rel):y=sig(y)+K(j)*x
            return y
        assert not D(K(alpha)) and not D(K(beta))
        fiber=[[],[]]
        AS={}
        for z in K:
            w=D(z)
            if w in [0,1]:fiber[int(w==1)].append(z)
            AS.setdefault(z*z+z,[]).append(z)
        assert len(fiber[0])==2**(l*h)
        assert not fiber[1] or len(fiber[1])==len(fiber[0])
        if h<d:st['proper']+=1
        st['spaces']+=1
        for X in k:
            if X==0:continue
            for Z in AS.get(alpha*X+beta/X,[]):
                assert Z in fiber[0] or Z in fiber[1]
                st['covered']+=1
                st['other']+=int(Z in fiber[1])


def trace(F,E,c,G,b,st):
    K=GF(2**b,'w',modulus='minimal_weight')
    u=min(F.modulus().change_ring(K).roots(multiplicities=False),key=lambda x:tuple(x._vector_()))
    f=lambda x:F(x).polynomial().change_ring(K)(u)
    inv={f(x):x for x in F}
    EK=EllipticCurve(K,[1,0,0,0,f(c)**2])
    A=EK(f(G[0]),f(G[1]))
    seen=False
    for i in range(2,14):
        for T in EK.lift_x(K.from_integer(i),all=True):
            tr=EK(0)
            R=T
            for j in range(b//4):
                tr+=R
                R=EK(R[0]**16,R[1]**16)
            assert R==T
            t=E(inv[tr[0]],inv[tr[1]]) if tr else E(0)
            a=A.tate_pairing(T,ZZ(5),1,q=ZZ(2**b))
            h=G.tate_pairing(t,ZZ(5),1,q=ZZ(16)) if t else F.one()
            assert inv[a]==h
            seen|=(a!=1)
            st['traces']+=1
            if b==20 and a!=1:st['common']+=1
    assert seen


def slice(F,E,c,G,st):
    # Compute a small example directly in the quotient by W_i^4-W_i.
    # This is a second check, independent of the carry matrices.
    k=[x for x in F if x**4==x]
    a=F.gen()
    assert len(k)==4 and a not in k
    R=PolynomialRing(F,names=('u','v','r','s'))
    u,v,r,s=R.gens()
    x=u+a*v
    z=r+a*s
    y=x*z+c
    eq=x*(z*z+z)+x*x+c
    def reduce(A):
        d={}
        for w,b in A.dict().items():
            e=tuple(0 if j==0 else 1+(j-1)%3 for j in w)
            d[e]=d.get(e,F.zero())+b
        return R(d)
    def power(f,e):
        t=R.one()
        while e:
            if e%2:t=reduce(t*f)
            e//=2
            if e:f=reduce(f*f)
        return t
    L=[]
    U=G
    for j in range(2):
        L=[(f,2*e) for f,e in L]
        slope=U[0]+U[1]/U[0]
        L.extend([(y+U[1]+slope*(x+U[0]),1),(x+(2*U)[0],-1)])
        U=2*U
    assert U==-G
    L.append((x+U[0],1))
    vals=list(product(k,repeat=4))
    def point(w):return E(x(*w),y(*w))
    safe=[w for w in vals if not eq(*w) and all(f(*w) for f,e in L)]
    tau=lambda T:G.tate_pairing(T,ZZ(5),1,q=ZZ(16)) if T else F.one()
    anchor=next(w for w in safe if tau(point(w))==1)
    norm=prod(f(*anchor)**e for f,e in L)**3
    indicator=R.one()+power(eq,15)
    value=R(1/norm)
    for f,e in L:
        indicator=reduce(indicator*power(f,15))
        value=reduce(value*power(f,1+(3*e-1)%15))
    Z=reduce(indicator*(value+1))
    for w in vals:
        assert Z(*w)==(tau(point(w))+1 if w in safe else 0)
        st['checked']+=1
    # Compute a moment of the remaining variables after fixing a prefix.
    def tail(A,t,pre):
        ans=F.zero()
        for e,b0 in A.dict().items():
            if all(a0+b1 and (a0+b1)%3==0 for a0,b1 in zip(e[len(pre):],t[len(pre):])):
                ans+=b0*prod(x0**j for x0,j in zip(pre,e))
        return ans
    for count in (1,2,3,4):
        A=reduce(Z*power(x+a+F(count%2),count))
        t=next(t for t in product(range(4),repeat=4) if tail(A,t,()))
        current=tail(A,t,())
        pre=()
        for j in range(4):
            terms=[(w,w**t[j]*tail(A,t,pre+(w,))) for w in k]
            assert sum(v for w,v in terms)==current
            w=next(w for w,v in terms if v)
            pre+=(w,)
            current=tail(A,t,pre)
            st['steps']+=1
        assert A(*pre)==current and Z(*pre) and pre in safe and tau(point(pre))!=1
        st['points']+=1


def main():
    set_random_seed(88741)
    st=Counter()
    for b,l in [(4,2),(6,2),(8,2),(8,4),(12,4)]:vertical(b,l,st)
    F=GF(16,'a')
    c=F.from_integer(8)
    E=EllipticCurve(F,[1,0,0,0,c*c])
    G=E(F.gen()**2,0)
    assert G and not 5*G and E.cardinality()==20
    for b in (8,20):trace(F,E,c,G,b,st)
    slice(F,E,c,G,st)
    print('Vertical systems={spaces}, lower dimension={proper}, covered roots={covered}, second branch={other}.'.format(**st))
    print('Trace comparisons={traces}, nontrivial with extension degree 5={common}.'.format(**st))
    print('Checked parameters={checked}, moment slices={steps}, witnesses={points}.'.format(**st))
    print('PASS')


if __name__=='__main__':main()
