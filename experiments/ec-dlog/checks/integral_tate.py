"""Formal coordinate change and net values at a nodal cubic in small characteristics.

Run with sage -python. All fields, branches, equations and indices are fixed.
The input nodal parameters satisfy u2 = u1^2. In particular, extending a
regularized quotient by dividing the specialized theta functions would fail.
"""

from itertools import product
from sage.all import GF, EllipticCurve, PowerSeriesRing, divisors
from tate_identities import (
    same, invariants, net_at_node, lambda_series, x_and_derivative,
)


def tate_coefficients(t, order):
    a4, a6 = t.parent().zero(), t.parent().zero()
    for a in range(1, order + 1):
        num = a**3 * (5 + 7*a**2)
        assert num % 12 == 0
        term = t**a / (1 - t**a)
        a4 -= 5*a**3 * term
        a6 -= (num // 12) * term
    return a4, a6


def residuals(a, z, order):
    a1, a2, a3, a4, a6 = a
    gamma, slope, r, w, t = z
    A4, A6 = tate_coefficients(t, order)
    return (
        a1 + 2*slope - gamma,
        a2 - slope*a1 + 3*r - slope**2,
        a3 + r*a1 + 2*w,
        a4 - slope*a3 + 2*r*a2 - (w + r*slope)*a1 + 3*r**2
        - 2*slope*w - gamma**4*A4,
        a6 + r*a4 + r**2*a2 + r**3 - w*a3 - r*w*a1 - w**2 - gamma**6*A6,
    )


def solve_change(R, a, order):
    z = (R(1), R(0), R(0), R(0), R(0))
    for j in range(1, order + 1):
        e1, e2, e3, e4, e6 = (x[j] for x in residuals(a, z, j))
        dt = -e6
        dw = e4 + 5*dt
        dr = -e3 - 2*dw
        ds = e2 + 3*dr
        dg = e1 + 2*ds
        z = tuple(x + R(c) * R.gen()**j for x,c in zip(z, (dg, ds, dr, dw, dt)))
    z = tuple(x.add_bigoh(order+1) for x in z)
    assert z[-1][1] == -1
    for value in residuals(a, z, order):
        same(value, 0, order)
    return z


def tate_y(u, t, order):
    # Pair positive and negative powers in the integral Tate Y coordinate.
    z = u**2 / (1-u)**3
    winv = 1/u
    for j in range(1, order+1):
        z += t**j * sum((int(k)*(int(k)-1)//2)*u**k -
                        (int(k)*(int(k)+1)//2)*winv**k + k for k in divisors(j))
    return z


def formal_branch(a, x, u0, change, order):
    gamma, slope, r, w, t = change
    u = t.parent()(u0)
    target = (x-r) / gamma**2
    b = 1
    while b <= order:
        X, Z = x_and_derivative(u, t, order)
        u = (u + (target-X)*u/Z).add_bigoh(order+1)
        b *= 2
    X, Z = x_and_derivative(u, t, order)
    Y = tate_y(u,t,order)
    A4,A6 = tate_coefficients(t, order)
    same(X, target, order)
    same(2*Y+X, Z, order)
    same(Y**2 + X*Y, X**3 + A4*X + A6, order)
    y = gamma**3 * Y + gamma**2*slope*X + w
    a1,a2,a3,a4,a6 = a
    same(y**2+(a1*x+a3)*y, x**3+a2*x**2+a4*x+a6, order)
    assert y[0] == u0**2/(1-u0)**3
    # Compute the other branch independently by replacing U with 1/U.
    y2 = gamma**3*tate_y(1/u,t,order) + gamma**2*slope*X + w
    same(y2, -y-a1*x-a3, order)
    return ((u,y), (1/u,y2))


def data(q, order):
    field = GF(q, name="u0")
    u0 = field.multiplicative_generator()
    assert u0**2 not in (u0,1/u0,1,-1)
    u1,u2 = u0,u0**2
    xi = [w/(1-w)**2 for w in (u1,u2)]
    assert xi[0] != xi[1]
    # A fixed smooth curve in each characteristic. Choose two affine
    # non-2-torsion points with distinct x coordinates in a fixed order.
    coeff = [0,0,1,1,1] if field.characteristic() == 2 else [0,0,0,1,1]
    E = EllipticCurve(field, coeff)
    P = Q = None
    for x0 in field:
        for v in E.lift_x(x0, all=True):
            if not 2*v:
                continue
            if P is None:
                P = v
            elif P[0] != v[0]:
                Q = v
                break
        if Q is not None:
            break
    assert P is not None and Q is not None
    R = PowerSeriesRing(field, 's', default_prec=order+1)
    s = R.gen().add_bigoh(order+1)
    a1,a2,a3,a4,a6 = E.a_invariants()
    a = (1+(a1-1)*s, a2*s, a3*s, a4*s, s+(a6-1)*s**2)
    xs = tuple(x + (V[0]-x)*s for x,V in zip(xi, (P,Q)))
    assert invariants(a)[-1][1] == -1
    change = solve_change(R,a,order)
    branches = [formal_branch(a,x,w,change,order) for x,w in zip(xs,(u1,u2))]
    return E, P, Q, a, xs, branches, change


def check_coefficients(q, order):
    E, P, Q, a, xs, branches, change = data(q,order)
    u1,u2 = xs
    a1,a2,a3,_,_ = a
    b2,b4,b6,b8,*_ = invariants(a)
    gamma, _, _, _, t = change
    lam = lambda_series(t,order)
    recombined = t.parent().zero()
    hits = 0
    for i,j in product((0,1), repeat=2):
        U,y = branches[0][i]
        V,h = branches[1][j]
        y2,h2 = branches[0][1-i][1],branches[1][1-j][1]

        def net(v,b=None):
            return net_at_node(v,(U,V),t,gamma,lam,order,b)

        slope = (h-y)/(u2-u1)
        X = slope**2 + a1*slope - a2 - u1 - u2
        same(net((2,0)), 2*y+a1*u1+a3, order)
        same(net((1,-1)), u2-u1, order)
        same(net((2,1)), u1-X, order)
        same(net((1,1),3), 3*X**4+b2*X**3+3*b4*X**2+3*b6*X+b8,order)
        # At two branches the initial value Z_v=1 forces W_v(0)=0.
        v = (2,-1)
        W = net(v)
        phi = u1*W**2-net((3,-1))*net((1,-1))
        same(net(v,3), 3*phi**4+b2*phi**3*W**2+3*b4*phi**2*W**4+
             3*b6*phi*W**6+b8*W**8, order)
        if i == j:
            assert (U**2/V)[0] == 1 and W[0] == 0 and phi[0] != 0
            assert net(v,3)[0] == 3*phi[0]**4
            hits += 1
        value = (u2-u1)**10*net((1,1),3)*net((2,1))*net((2,0))
        recombined += value*(P[1]-y2)/(y-y2)*(Q[1]-h2)/(h-h2)
    assert hits == 2 and recombined.prec() > order
    # After reducing the powers of both y-coordinates to multilinear form,
    # this particular expression is a polynomial in S of degree <= 22.
    assert recombined.polynomial().degree() <= 22 < order
    direct = ((Q[0]-P[0])**10 * E.division_polynomial(3)((P+Q)[0]) *
              (P[0]-(P+Q)[0]) * (2*P[1]+E.a1()*P[0]+E.a3()))
    assert recombined.polynomial()(1) == direct
    print(f"GF({q}): integral change, four branches, {hits} nodal zeros, "
          f"degree {recombined.polynomial().degree()}, value {direct}")
    return bool(direct)


if __name__ == "__main__":
    nonzero = [check_coefficients(q, 26) for q in (8,9,16,25,27,49)]
    assert sum(nonzero) >= 3
    print("PASS: 6 small-characteristic families, 24 branches, 12 removable nodal zeros")

