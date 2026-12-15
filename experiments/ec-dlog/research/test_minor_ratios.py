"""Divisor cross ratios for small configurations, including arbitrary local weights."""
from collections import Counter
from itertools import combinations, product
from math import prod as iprod
from sage.all import GF, EllipticCurve, matrix, prod, set_random_seed


def row(E,T,R,d):
    k = E.base_field()
    a1,a2,a3,a4,_ = E.a_invariants()
    x,y = R.xy()
    if R == T:
        Z = 2*y+a1*x+a3
        if not Z: Z = 3*x*x+2*a2*x+a4-a1*y
        return [k.zero()]*(d-1)+[Z]
    h = d-int(bool(T))
    entries = [x**i for i in range(h//2+1)]
    entries += [y*x**i for i in range((h-1)//2)]
    if not T: return entries
    if R == -T:
        slope = (3*x*x+2*a2*x+a4-a1*y)/(2*y+a1*x+a3)
    else:
        slope = (y-(-T)[1])/(x-T[0])
    return entries+[slope]


def line_value(E,A,B,H):
    # Value or first nonzero local coefficient at an affine test point.
    k = E.base_field()
    assert A != B and H and H != A and H != B
    x,y = H.xy()
    if not A or not B:
        return (0, x-(B if not A else A)[0]) if x != (B if not A else A)[0] else (1,k.one())
    if A == -B:
        return 0,x-A[0]
    m = (A[1]-B[1])/(A[0]-B[0])
    val = y-A[1]-m*(x-A[0])
    if val: return 0,val
    a1,a2,a3,a4,_ = E.a_invariants()
    Z = 2*y+a1*x+a3
    if Z:
        return 1,(3*x*x+2*a2*x+a4-a1*y)/Z-m
    return 1,k.one()


def secants(E,T,parents,H,st):
    k = E.base_field()
    A = T-sum((P[0] for P in parents),E(0))
    diffs = [Q-P for P,Q in parents]
    U,V = diffs[:2]
    val = k.one()
    for bits in product(range(2),repeat=len(parents)-2):
        Z = A-sum((b*R for b,R in zip(bits,diffs[2:])),E(0))
        n,a = line_value(E,Z,Z-U-V,H)
        m,b = line_value(E,Z-U,Z-V,H)
        assert n==m and a and b
        st['common_third'] += n
        val *= (a/b)**((-1)**sum(bits))
        st['secants'] += 1
    return val


def run(E,P,d,ell,st):
    k = E.base_field()
    p = int(k.characteristic())
    q = int(k.cardinality())
    O = E(0)
    bases = [3]*d
    assert int(P.order()) > 2*iprod(bases)
    pairs = [[(a*3**i)*P for a in (1,2)] for i in range(d)]
    labels = {R:(2*i+j) for i,S in enumerate(pairs) for j,R in enumerate(S)}
    # Fixed scrambled table order (also changes signs of odd powers).
    order = {R:(7*t+3)%(2*d+1) for R,t in labels.items()}
    assert len(set(order.values())) == 2*d
    def local(J):
        s = sum((t+3)**(i+1) for i,t in enumerate(sorted(labels[R] for R in J)))
        return k.multiplicative_generator()**(s%(q-1))
    ca = pairs[:ell]
    subset_terms = list(product(*pairs[ell:]))
    corners = list(product((0,1),repeat=ell))
    fixed = {eps:tuple(c[e] for c,e in zip(ca,eps)) for eps in corners}
    zero_target = sum((S[0] for S in pairs), O)
    H0 = sum(subset_terms[0],O)
    part = sum((L[0] for L in ca),O)
    diff = (ca[0][1]-ca[0][0])+(ca[1][1]-ca[1][0])
    # Choose T making the two secants through the common third point H0.
    hits = [T for T in E.points() if 2*(T-part) == diff-H0]
    targets = [O,P,-P,zero_target,11*P]+hits[:1]
    for T in targets:
        val_rows = {R:row(E,T,R,d) for R in labels}
        by_input = {}
        for Y in subset_terms:
            data = {}
            for e in corners:
                I = fixed[e]+Y
                mat = matrix(k,[val_rows[R] for R in sorted(I,key=lambda R:order[R])])
                val = mat.det()
                assert bool(val) == (sum(I,O)!=T)
                weight = prod([local(J) for j in range(1,ell+1)
                               for J in combinations(I,j)],k.one())
                data[e] = val,weight
                st['dets'] += 1
            if not all(a for a,b in data.values()):
                st['missing'] += 1
                continue
            by_input[Y] = data,secants(E,T,ca,sum(Y,O),st)
        assert len(by_input) >= len(subset_terms)-1
        for h in (1,2,p,3*p):
            h0 = h
            while h0%p==0: h0 //= p
            constants = set()
            histogram = Counter()
            values = set()
            for Y,(data,F) in by_input.items():
                V = {e:a**h*b for e,(a,b) in data.items()}
                values.update(V.values())
                ratio = prod([V[e]**((-1)**sum(e)) for e in corners],k.one())
                constants.add(ratio/(F**h))
                histogram[ratio] += 1
                st['ratios'] += 1
                st['triple'] += (ell==3)
            assert len(constants)==1
            assert max(histogram.values()) <= 2**(ell-1)*h0
            assert len(subset_terms)-1 <= len(values)**(2**ell)*2**(ell-1)*h0
            st['families'] += 1
    st['tables'] += 1


def main():
    set_random_seed(64329)
    st = Counter()
    for q in (173,193,211,491,509,729,1024):
        k = GF(q,name='a')
        a = k.gen()
        u = {509:k(2),729:a+1,1024:a}.get(q,k.one())
        E = EllipticCurve(k,[1,0,0,u,1])
        d = 4 if q<300 else 5
        P = next(R for R in E.points() if int(R.order())>2*3**d)
        for ell in (2,3):
            run(E,P,d,ell,st)
    assert min(st['common_third'],st['missing'],st['triple'])>0
    print('Tables={tables}, determinants={dets}, excluded singular groups={missing}.'.format(**st))
    print('Secant pairs={secants}, removable common third points={common_third}.'.format(**st))
    print('Families with constant quotient={families}, ratios={ratios}, with three-position weights={triple}.'.format(**st))
    print('PASS')


if __name__ == '__main__':
    main()
