"""Rational windows, paired quadrature, and the real Poisson lattice.

The phase and energies are exact. F and Window.value are used only by
the audit for an independent comparison with the error function.
"""

from dataclasses import dataclass
from itertools import product
from math import factorial

from flint import arb, fmpq as Q, fmpq_mat, fmpq_poly


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def F(x):
    """The odd, centered normal integral with density exp(-pi*x**2)."""
    return (arb.pi().sqrt()*x).erf()/2


@dataclass(frozen=True)
class Window:
    endpoint: Q
    width: Q
    fine: bool
    sign: int = 1

    def __post_init__(self):
        object.__setattr__(self, "width", Q(self.width))
        object.__setattr__(self, "endpoint", Q(self.endpoint))
        if self.width <= 0 or self.sign not in (-1, 1):
            raise ValueError("expected positive width and a unit sign")

    def z(self, y):
        return (y-self.endpoint)/self.width

    def argument(self, z, side):
        if side == 1:
            return z
        return z/2 if self.fine else z-1

    def value(self, y):
        z = self.z(y)
        return self.sign*(F(z) - F(self.argument(z, -1)))


def windows(start, length, levels):
    """Signed coarse and endpoint terms for [start,start+length)."""
    left = Q(2*start-1, 2)
    yield Window(left, Q(length), False)
    for j in range(1, levels+1):
        width = Q(length, 1 << j)
        yield Window(left, width, True)
        yield Window(left+length, width, True, -1)


def AB(v):
    q = 1+v*v
    return 2*v/q, (1-v*v)/q


def midpoint_rule(order, panels):
    """Integrate each local Lagrange polynomial exactly over its panel."""
    if min(order, panels) < 1:
        raise ValueError("positive order and panel count required")
    nodes = [Q(2*i+1, 2*order) for i in range(order)]
    weights = []
    for x in nodes:
        p = fmpq_poly([1])
        for y in nodes:
            if x != y:
                p = p * fmpq_poly([-y, 1]) / (x-y)
        weights.append(p.integral()(Q(1))/panels)
    return tuple(((j+x)/panels, w) for j in range(panels)
                 for x, w in zip(nodes, weights))


def interpolation(start, step, degree, imaginary):
    """Return equidistant rational nodes and exact weights at i or 0."""
    if degree < 1 or step <= 0:
        raise ValueError("positive interpolation degree and spacing required")
    nodes = [start+j*step for j in range(degree+1)]
    y = int(imaginary)
    a, b = Q(1), Q(0)
    for x in nodes:
        a, b = -a*x-b*y, a*y-b*x
    result = []
    for j, x in enumerate(nodes):
        divisor = (step**degree * (-1)**(degree-j) * factorial(j) *
                   factorial(degree-j) * (x*x+y*y))
        if not divisor:
            raise ValueError("the target must be distinct from the nodes")
        result.append((x, ((-a*x+b*y)/divisor, (-b*x-a*y)/divisor)))
    return tuple(result)


@dataclass(frozen=True)
class PairTerm:
    node: Q
    left: int
    right: int
    sigma: int

    def __post_init__(self):
        object.__setattr__(self, "node", Q(self.node))
        if (not 0 < self.node <= 1
                or any(a not in (-1, 1) for a in (self.left, self.right, self.sigma))):
            raise ValueError("expected a nonzero node in [0,1] and three unit signs")


def pair_energy(windows, terms, y, epsilon, tau):
    """Uncompleted H_tau at a rational point for comparison with the Gram form."""
    z = tuple(w.z(t) for w, t in zip(windows, y, strict=True))
    total = epsilon*dot(z, z)
    for j, term in enumerate(terms):
        i = 2*j
        x = windows[i].argument(z[i], term.left)
        y1 = windows[i+1].argument(z[i+1], term.right)
        a, b = AB(term.node)
        total += a*a*(x*x+y1*y1) - 2*tau*term.sigma*a*b*x*y1
    return total


@dataclass(frozen=True)
class Form:
    gram: fmpq_mat
    center: tuple
    delta: Q

    def energy(self, y):
        v = tuple(t-a for t, a in zip(y, self.center, strict=True))
        return dot(v, action(self.gram, v)) + self.delta


def action(matrix, vector):
    return tuple(dot(row, vector) for row in matrix.tolist())


def complete_square(axes, terms, epsilon, tau):
    """Complete the real pair polynomial with rational block operations."""
    d = len(axes)
    epsilon, tau = Q(epsilon), Q(tau)
    if not d or d != 2*len(terms) or epsilon < 2 or not 0 <= tau <= Q(1, 4):
        raise ValueError("expected pairs and real interpolation nodes")
    gram = fmpq_mat(d, d)
    linear, constant = [Q(0)]*d, Q(0)
    # Use r_i = y_i - endpoint_i. The selected argument is p_i*r_i+t_i.
    for j, term in enumerate(terms):
        a, b = AB(term.node)
        cross = -tau*term.sigma*a*b
        c = ((a*a, cross), (cross, a*a))
        p, t = [], []
        for i, side in enumerate((term.left, term.right), 2*j):
            w = axes[i]
            offset = w.argument(Q(0), side)
            t.append(offset)
            p.append((w.argument(Q(1), side)-offset)/w.width)
            gram[i, i] = epsilon/(w.width*w.width)
        for i, k in product(range(2), repeat=2):
            gram[2*j+i, 2*j+k] += p[i]*c[i][k]*p[k]
            linear[2*j+i] += p[i]*c[i][k]*t[k]
            constant += t[i]*c[i][k]*t[k]
    displacement = action(gram.inv(), linear)
    beta = tuple(w.endpoint-u for w, u in zip(axes, displacement))
    return Form(gram, beta, constant-dot(linear, displacement))


def rational_square_rows(gram):
    """Construct R with R.T*R = gram.inv() via exact LDL and binary squares."""
    inverse = gram.inv()
    rest = fmpq_mat(inverse)
    d = rest.ncols()
    rows = []
    for i in range(d):
        pivot = rest[i, i]
        if pivot <= 0:
            raise ArithmeticError("positive definite precision matrix required")
        u = [rest[i, j]/pivot for j in range(d)]
        for j in range(i+1, d):
            for k in range(i+1, d):
                rest[j, k] -= pivot*u[j]*u[k]
        numerator = int(pivot.p)*int(pivot.q)
        for bit in range(numerator.bit_length()):
            if numerator >> bit & 1:
                r = Q(1 << (bit//2), int(pivot.q))
                rows.extend([tuple(r*u[j] if j >= i else Q(0) for j in range(d))]
                            * (1+(bit & 1)))
    r = fmpq_mat(rows)
    if r.transpose()*r != inverse:
        raise ArithmeticError("incorrect rational square decomposition")
    return tuple(rows)


def lattice_inputs(form, matrix, linear, rate):
    """Columns of the rectangular Poisson matrix, supplied as basis rows."""
    k, d = len(matrix), len(linear)
    if d != len(form.center) or any(len(row) != d for row in matrix) or rate <= 0:
        raise ValueError("inconsistent lattice dimensions or nonpositive scale")
    rows = rational_square_rows(form.gram)
    zeros = (Q(0),)*k
    basis = []
    for i, vector in enumerate(matrix):
        head = tuple(rate if i == j else Q(0) for j in range(k))
        basis.append(head + tuple(-dot(row, vector) for row in rows))
    for j in range(d):
        basis.append(zeros + tuple(row[j] for row in rows))
    shift = zeros + tuple(-dot(row, linear) for row in rows)
    image = action(form.gram, form.center)
    frequency = zeros + tuple(-dot(row, image) for row in rows)
    return tuple(basis), shift, frequency
