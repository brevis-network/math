"""Fixed finite checks of the coordinate and mixed-minor formulas."""
from collections import Counter
from itertools import combinations, product
from sage.all import EllipticCurve, GF, PolynomialRing, matrix, prod, set_random_seed


def basis_entries(x, y, d):
    return [x**0]+[x**(j//2) if j % 2 == 0 else -y*x**((j-3)//2) for j in range(2,d+1)]


def D(k, points):
    return matrix(k, [basis_entries(x,y,len(points)) for x,y in points]).det()


def reduced(k, points, v, z):
    d = len(points)
    cols = [[(x-v)*x**j for j in range((d+1)//2)]+
            [(-y+z)*x**j for j in range(d//2)] for x,y in points]
    swaps = sum((j-2)//2 for j in range(2,d+2,2))
    # For even exponent 2a there are exactly a-1 earlier odd exponents.
    return (-1)**(d+swaps)*matrix(k,cols).det()


def direct_norm(k, pts, x0, y0, poly):
    T = poly.parent()
    z = T.gen()
    A = T.quotient(poly, names='r')
    x,y = (A(x0),A.gen()) if x0 is not None else (A.gen(),A(y0))
    H = reduced(A, [(A(a),A(b)) for a,b in pts], x, y)
    H2 = D(A, [(A(a),A(b)) for a,b in pts]+[(x,y)])
    assert H == H2
    C = matrix(k,[[(H*A.gen()**j).lift()[i] for i in range(poly.degree())]
                  for j in range(poly.degree())])
    return C.det()


def run(E, st):
    k = E.base_field()
    a1,a2,a3,a4,a6=E.a_invariants()
    pts = [P for P in E.points() if P][:7]
    order2 = [P for P in E.points() if P and P==-P]
    if order2 and len(pts)>4:
        pts = [P for P in pts if P != order2[0]]
    a = next(t for t in k if all(P[0]!=t for P in pts))
    if order2 and order2[0] not in pts:
        a = order2[0][0]
    b = next(t for t in k if all(-P[1]!=t for P in pts))
    T = PolynomialRing(k, 'x')
    z = T.gen()
    f2 = z**2+(a1*a+a3)*z-(a**3+a2*a**2+a4*a+a6)
    f3 = z**3+a2*z**2+(a4+b*a1)*z+(a6-b*b+b*a3)
    st['quadratic_repeat'] += (f2.gcd(f2.derivative()).degree()>0)
    st['cubic_repeat'] += (f3.gcd(f3.derivative()).degree()>0)
    # Include a horizontal tangent if available away from the point table.
    for t in k:
        p = z**3+a2*z**2+(a4+t*a1)*z+(a6-t*t+t*a3)
        if p.gcd(p.derivative()).degree() and all(-P[1]!=t for P in pts):
            if not f3.gcd(f3.derivative()).degree(): st['cubic_repeat'] += 1
            f3,b = p,t
            break
    st['nonsplit'] += any(sum(n for _, n in f.roots()) < f.degree() for f in (f2,f3))
    for d in (1,2,3,4,5):
        for I in combinations(pts,d):
            pair = [P.xy() for P in I]
            delta = D(k,pair)
            R = -sum(I,E(0))
            assert bool(delta) == bool(R)
            if not R:
                full = [basis_entries(x,y,d+1) for x,y in pair]
                C = -matrix(k,[row[:d-1]+[row[-1]] for row in full]).det()
                assert C
                st['origin'] += 1
            else:
                C = k.zero()
            ux = direct_norm(k,pair,a,None,f2) / prod([P[0]-a for P in I])
            uy = direct_norm(k,pair,None,-b,f3) / prod([-P[1]-b for P in I])
            uy *= (-1)**(3*(d+1))
            assert ux == (delta**2*(R[0]-a) if R else C**2)
            assert uy == (delta**3*(-R[1]-b) if R else -C**3)
            U = delta**2
            V = ux+a*U
            assert V == (U*R[0] if R else C**2)
            st['pairs'] += 1
            st['zero_x'] += ux==0
            st['zero_y'] += uy==0
            st['opposite'] += any(P in I for P in (-Q for Q in I))
            for h in (2,3,4,5,6):
                for i,j in product(range(4),range(2)):
                    degree = 2*i+3*j
                    if degree>h: continue
                    formula = delta**(h-degree)*ux**i*uy**j
                    ref = (delta**h*(R[0]-a)**i*(-R[1]-b)**j if R else
                           (-C)**h*int(degree==h))
                    assert formula==ref
                    st['moments'] += 1
    st['models'] += 1


def main():
    set_random_seed(712873)
    st = Counter()
    for q,coeff in [(13,[0,0,0,1,1]),(17,[0,0,0,2,2]),(19,[0,0,0,1,2]),
                    (23,[1,1,0,2,1]),(29,[1,0,1,2,3]),(16,[1,1,0,0,1]),
                    (32,[0,0,1,0,0]),(27,[0,2,0,0,1]),(25,[1,0,0,1,1])]:
        k = GF(q,name='a')
        E = EllipticCurve(k,coeff)
        run(E,st)
    for f in ['quadratic_repeat','cubic_repeat','nonsplit','origin','zero_x','zero_y','opposite']:
        assert st[f] > 0
    print('Models={models}, subsets={pairs}, origin sums={origin}, containing opposites or order two={opposite}.'.format(**st))
    print('Nonsplit fibers in models={nonsplit}, repeated quadratic fibers={quadratic_repeat}, repeated cubic fibers={cubic_repeat}.'.format(**st))
    print('Vanishing x shifts={zero_x}, vanishing y shifts={zero_y}, homogeneous comparisons={moments}.'.format(**st))
    print('PASS')


if __name__=='__main__':
    main()
