"""Fixed small arithmetic checks for shift-norm.md. Run with SageMath.

All products are expanded by listing the entire small cyclic subgroup.
This checks the identities and the readout. It does not implement fast
evaluation of a solution of the norm equation.
"""
from collections import Counter
from sage.all import GF, EllipticCurve, PolynomialRing, prod, set_random_seed


def product_transform(E, P, X, coefficients):
    """(X-u)^(2d) f(x(R+P)) f(x(R-P)), using only addition formulas."""
    R = X.parent()
    a1, a2, a3, a4, a6 = E.a_invariants()
    u, v = P.xy()
    z = 2*v+a1*u+a3
    vp = -v-a1*u-a3
    g = X**3+a2*X**2+a4*X+a6
    a = (X-u)**2
    def aux(t):
        return g+t*t-a1*t*(X-u)-a*(a2+X+u)
    b = aux(v)+aux(vp)
    d, rem = (aux(v)*aux(vp)-z*z*g).quo_rem(a)
    assert not rem and b.degree() <= 2 and d.degree() <= 2
    # b/a, d/a are the sum and product of the two shifted coordinates.
    degree = len(coefficients)-1
    power = [R(2), b]
    for _ in range(2, degree+1):
        power.append(b*power[-1]-a*d*power[-2])
    res = R.zero()
    for i, ci in enumerate(coefficients):
        res += ci**2 * a**(degree-i)*d**i
        for j in range(i):
            res += ci*coefficients[j]*d**j*a**(degree-i)*power[i-j]
    return res


def pieces(P, r, X):
    s, eps = r//4, (r%4)//2
    def part(offset, count):
        return prod((X-((4*i+offset)*P)[0] for i in range(count)),
                    X.parent().one())
    return part(3, s), part(1, s+eps)


def check_one(P, r, points, totals):
    E = P.curve()
    field = E.base_field()
    R = PolynomialRing(field, 'X')
    X = R.gen()
    u, v = P.xy()
    z = 2*v+E.a1()*u+E.a3()
    assert z
    A, B = pieces(P, r, X)
    D = (r+1)//4
    eps = (r%4)//2
    assert (A.degree(), B.degree()) == (D-eps, D)
    assert A.gcd(B) == 1 and not B(u) and A(u)
    H = [i*P for i in range(r)]
    G = prod((X-H[i][0] for i in range(1, (r+1)//2)), R.one())
    assert A*B == G and G.gcd(G.derivative()) == 1
    c = -(A(u)/(z*B.derivative()(u)))**2
    NA = product_transform(E, P, X, A.list())
    NB = product_transform(E, P, X, B.list())
    assert NA * (X-u)**(2*eps) == c*(X-u)*NB
    assert NA * (X-u)**eps == A(u)**2*G
    assert NB * (X-u)**(1-eps) == -(z*B.derivative()(u))**2*G
    totals['norm'] += 1
    totals['p_div'] += int(r % field.characteristic() == 0)
    totals['composite'] += int(any(r % t == 0 for t in range(2, int(r**0.5)+1)))
    totals['proper'] += int(r < len(points))
    totals['eps'+str(eps)] += 1

    def order(T):
        if not T:
            return 2*(B.degree()-A.degree())
        return int(not A(T[0]))-int(not B(T[0]))

    def is_zero(T):
        return A.degree() < D if not T else not A(T[0])

    for i in range(r):
        U = H[i]
        assert order(U+P)+order(U-P) == (int(U==P)+int(U==-P)-2*int(not U))
        if i:
            T = 2*U-P
            assert order(T) == (-1)**i + int(not T)
            assert is_zero(T) == (i%2 == 0)
            totals['at_infinity'] += int(not T)
            totals['inside'] += 1
    for U in points:
        if U not in H:
            assert not order(U)
            totals['outside'] += 1

    # Read the binary digits via doubling only. The bound does not use r.
    bound = 4*int(field.cardinality())
    L = 2*bound.bit_length()+1
    def prefix(S):
        y = 0
        for _ in range(L):
            S = 2*S
            y = 2*y + int(not is_zero(2*S-P))
        return y
    first = prefix(P)
    assert first > 0
    lo = (1<<L)//(first+1)+1
    hi = (1<<L)//first
    assert lo == hi == r
    for i in range(1, r):
        value = prefix(H[i])
        assert (value*r + (1<<L)-1) >> L == i
        totals['recovered'] += 1


def run():
    set_random_seed(16711)
    totals = Counter()
    for q in [2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49,53,59,61]:
        k = GF(q, name="a")
        a = k.gen() if k.degree() > 1 else k(2)
        rows = [[0,0,1,0,0],[1,a,0,0,1],[a,1,1,1,a],[1,1,a,a,1],
                [0,0,0,1,1],[0,0,0,a,1],[0,0,0,-1,0]]
        for row in rows:
            try:
                E = EllipticCurve(k, row)
            except ArithmeticError:
                continue
            totals['models'] += 1
            points = list(E.points())
            used = set()
            for P in points:
                if not P:
                    continue
                r = int(P.order())
                if r % 2 == 0 or r in used:
                    continue
                used.add(r)
                check_one(P, r, points, totals)
                totals['char'+str(min(5,int(k.characteristic())))] += 1
    for key in ['p_div','char2','char3','char5','proper','composite','eps0','eps1']:
        assert totals[key]
    print("Models: {models}. Odd-order subgroups: {norm} (characteristics 2, 3, >3: {char2}, {char3}, {char5}).".format(**totals))
    print("Order 1, 3 modulo 4: {eps0}, {eps1}. Composite: {composite}. Divisible by p: {p_div}. Proper: {proper}.".format(**totals))
    print("Nonzero orbit positions: {inside}, including {at_infinity} queries at infinity. Outside points: {outside}.".format(**totals))
    print("Exact norm, two polynomial transforms, valuations and {recovered} binary reconstructions checked.".format(**totals))
    print('PASS')


if __name__ == "__main__":
    run()
