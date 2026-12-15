"""Small exact tests of the shared D-th root in hermitian-lifting.md."""
from sage.all import GF, matrix, vector, PolynomialRing, set_random_seed


def herm(p,r,m,rank):
    k=p**r
    D=k+1
    F=GF(p**m,name='x')
    gen=F.multiplicative_generator()
    pts=[]
    c=[]
    d=0
    for j in range(1,4096):
        u=gen**j
        z=1-u**D
        if not z or z**((p**m-1)//D)!=1:continue
        v=z.nth_root(D)
        h=(1-u)/v
        elem=2/h**D
        M=matrix(F,[[y**(k**t) for t in range(rank)] for y in c+[elem]])
        if M.rank()>d:
            d+=1
            c.append(elem)
            pts.append((u,v,h))
        if d==rank:break
    assert d==rank
    pts.extend([pts[0],pts[-1]])
    c.extend([c[0],c[-1]])
    def invsigma(y,j):return y**(p**((-r*j)%m))
    mat=matrix(F,[[invsigma(z,j) for j in range(d+1)] for z in c])
    kernel=mat.right_kernel()
    assert kernel.dimension()==1
    x=kernel.basis()[0]
    a=[((-1)**j*x[j])**(k**j) for j in range(d+1)]
    assert a[0]*a[-1]!=0
    R=PolynomialRing(F,'t')
    T=R.gen()
    L=sum(v*T**(k**j) for j,v in enumerate(a))
    G=[]
    for z in c:
        coeff=[z*a[0]]
        for j in range(1,d):coeff.append(z*a[j]-coeff[-1]**k)
        B=sum(v*T**(k**j) for j,v in enumerate(coeff))
        assert B**k+B==z*L
        G.append(B)
    # Solve for beta as a vector over the prime field.
    field,v_to_f,f_to_v=F.vector_space(map=True)
    basis=list(field.basis())
    A=matrix(GF(p),[f_to_v(L(v_to_f(b))) for b in basis]).transpose()
    beta=v_to_f(A.solve_right(f_to_v(F.one())))
    assert L(beta)==1
    ff=L(beta*T**D)
    W,rem=ff.quo_rem(T**D)
    assert not rem and W[0]==a[0]*beta and W(1)==1
    for B,(u,v,h),z in zip(G,pts,c):
        xstar=(1+u)/(1-u)
        assert xstar**k+xstar==z
        X=xstar-B(beta)+B(beta*T**D)
        b=(X-1)*(h/2)
        a0=(X+1)*(h/2)
        assert a0(1)==1/v and b(1)==u/v
        assert a0**D-b**D==ff
        assert a0[0]*b[0]!=0 and ff.valuation()==D
        assert (b[0]/a0[0])**D==1
    print('p=%d r=%d m=%d points=%d rank=%d common_degree=%d root_degree=%d'%
          (p,r,m,len(pts),rank,W.degree(),D))


def primitive():
    # Two sets of simple roots. Check polynomial division weights even at
    # equal endpoint values and recover the primitive-basis coordinates.
    K=GF(1009)
    R=PolynomialRing(K,'t')
    T=R.gen()
    data=[[(x,y) for x in range(1,8) for y in (2,-2)],
          [(x,y) for x in range(4,11) for y in (3,-3)]]
    v=next(c for c in K if all(len({x+c*y for x,y in row})==len(row) for row in data))
    count=0
    for pts in data:
        zz=[x+v*y for x,y in pts]
        f=R.one()
        for w in zz:f*=T-w
        A=matrix(K,[[z**j for j in range(len(zz))] for z in zz])
        for n in range(5):
            values=vector(K,[x**(n+1)*y**(4-n)+y for x,y in pts])
            poly=R(list((A.transpose()*A).solve_right(A.transpose()*values)))
            for w in zz+[K(321),K(80)]:
                h=K.zero()
                for z,t in zip(zz,values):
                    q,rem=(f-f(z)).quo_rem(T-z)
                    assert rem==0
                    h+=t*q(w)/f.derivative()(z)
                assert h==poly(w)
                count+=1
    print('Primitive-basis trace systems and divided-difference projections:',count)


if __name__=='__main__':
    set_random_seed(912)
    for row in ((5,1,8,4),(7,1,6,3),(3,2,12,3),(5,2,12,2)):
        herm(*row)
    primitive()
    print('PASS')
