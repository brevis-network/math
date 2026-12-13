"""Small, independent checks of the paired Plackett construction.

The following experiments are kept separate.

* A finite set in four y coordinates exercises two simultaneous pairs,
  rational midpoint Lagrange quadrature, one shared tau and one shared
  epsilon. Cauchy bounds here apply to these finite sums and these nodes.
  The actual quadrature discrepancy on this set is measured against erf.
* A real paired Gaussian is completed over the rationals. Its rectangular
  Poisson lattice is evaluated by duplication, then two real shell samples
  extract the x-ball {-1,0,1}. Both omitted tails have explicit bounds.
* Actual infinite y sums are also checked at a single damped lattice
  node and in a separate common-epsilon continuation of two coarse windows.

These tests cover specific inputs. The general complexity claim and
uniform infinite-sum estimates require the mathematical proof.
"""

from dataclasses import dataclass
from itertools import product
from math import isqrt, prod

from flint import acb, arb, ctx, fmpq as Q

from duplication import theta_interval
from pair_geometry import (
    AB, F, PairTerm, Window, action, complete_square, dot, interpolation, lattice_inputs,
    midpoint_rule, pair_energy, windows,
)


def phase(t):
    return acb(2*t).exp_pi_i()


def decay(t):
    return (-arb.pi()*t).exp()


def integrand(x, y, v):
    """The signed density including 1/(2*pi*v), extended at v=0."""
    # sinc(t) is sin(t)/t. Writing A(v)/v directly removes the singularity.
    denominator = 1+v*v
    ratio = 2/denominator
    a, b = v*ratio, (1-v*v)/denominator
    z = 2*arb.pi()*a*b*x*y
    return (-arb.pi()*a*a*(x*x+y*y)).exp() * ratio*b*x*y * z.sinc()


def plackett(x, y):
    """Interval integration independently of the real-node expansion."""
    def callback(v, analytic):
        if analytic and (1+v*v).contains(0):
            return acb("nan")
        return integrand(x, y, v)
    value = acb.integral(callback, 0, 1)
    if not value.is_finite():
        raise ArithmeticError("Plackett integration did not give a finite interval")
    return value


def sample(form, matrix, linear, rate, bits):
    inputs = lattice_inputs(form, matrix, linear, rate)
    prefactor = decay(arb(form.delta)) / arb(form.gram.det()).sqrt()
    return prefactor * theta_interval(*inputs, bits=bits)


def _inflate(value, error):
    radius = arb(0, error.upper())
    return value + acb(radius, radius)


def shell(axes, terms, epsilon, tau, matrix, linear, *, start=2, bits=112):
    """Recover the ball |x| <= 1 in one dimension from two real samples."""
    if len(matrix) != 1 or start < 1:
        raise ValueError("the shell experiment uses one x coordinate")
    form = complete_square(axes, terms, epsilon, tau)
    rates = Q(start), Q(start+1)
    q0, q1 = (decay(arb(rate*rate)) for rate in rates)
    weights = (1-q1)/(q0-q1), (q0-1)/(q0-q1)
    # For these nodes |tau| <= 1/4 gives H >= sum(z_i^2) - d/4.
    # Each real y-axis has normalized Gaussian mass at most 1+width.
    mass = decay(arb(-Q(len(axes), 4))) * prod(1+w.width for w in axes)
    answer, error = acb(0), arb(0)
    for q, w, t in zip((q0, q1), weights, rates):
        answer += w*sample(form, matrix, linear, t, bits)
        # For |x| >= 2 start with q^4. Consecutive exponents differ by >= 5.
        error += abs(w)*mass*2*q**4/(1-q**5)
    return _inflate(answer, error)


def direct_ball(axes, terms, epsilon, tau, matrix, linear, *, radius=8):
    """Original ball and y-series, including a separate Gaussian tail."""
    if (len(matrix) != 1 or epsilon < 2 or not 0 <= tau <= Q(1, 4)
            or len(axes) != 2*len(terms) or radius <= 0):
        raise ValueError("the direct check requires one x coordinate and real nodes")
    ranges = [range(int((w.endpoint-radius*w.width).ceil()),
                    int((w.endpoint+radius*w.width).floor())+1) for w in axes]
    total = acb(0)
    for y in product(*ranges):
        value = pair_energy(axes, terms, y, epsilon, tau)
        character = sum((phase(x*dot(matrix[0], y) + dot(linear, y))
                         for x in (-1, 0, 1)), acb(0))
        total += character*decay(arb(value))
    # Outside the box at least one |z_i| > radius. Reserve half the
    # isotropic Gaussian for that coordinate and sum the rest on Z**d.
    error = 3*decay(arb(Q(radius**2, 2)-Q(len(axes), 4)))
    error *= prod(1+arb(2).sqrt()*w.width for w in axes)
    return _inflate(total, error)


def real_pair_grid(axes, point, rule, degree, radius):
    """One pair at all real tau nodes, and independent direct sine sums.

    The eight signed exponentials for a quadrature node are evaluated by
    geometric progressions. Return the modulus majorant on |tau|=radius.
    The common positive epsilon is applied after pairing.
    """
    left, right = axes
    x, y = left.z(point[0]), right.z(point[1])
    pi = arb.pi()
    raw = [arb(0) for _ in range(degree+1)]
    sine, majorant = arb(0), arb(0)
    for v, weight in rule:
        a, b = AB(v)
        for i, j in product((1, -1), repeat=2):
            p, q = left.argument(x, i), right.argument(y, j)
            sign = left.sign*right.sign*i*j
            amplitude = sign*weight * decay(arb(a*a*(p*p+q*q))) / (4*pi*v)
            slope = 2*pi*a*b*p*q
            sine += 2*amplitude*slope.sin()
            majorant += 2*abs(amplitude)*(radius*abs(slope)).exp()
            for sigma in (-1, 1):
                value = sigma*amplitude
                ratio = (sigma*slope/(4*degree)).exp()
                for k in range(degree+1):
                    raw[k] += value
                    value *= ratio
    # The signed coefficient is sigma/(4*pi*i*v).
    return tuple(acb(0, -x) for x in raw), sine, majorant


@dataclass(frozen=True)
class JointResult:
    interpolated: acb
    direct_rule: acb
    local_cdf: acb
    tau_error: arb
    tau_bound: arb
    joint_error: arb
    joint_bound: arb
    epsilon_error: arb
    epsilon_bound: arb
    quadrature_error: arb


def finite_example(order=10, panels=8, tau_degree=44, epsilon_degree=56):
    """Check both continuations on one finite four-coordinate example.

    The larger contour radii below are valid only because this test has
    finitely many coordinates y. There is no assertion about convergence
    of any infinite series on those contours.
    """
    axes = (Window(Q(-1, 2), Q(2), False),
            Window(Q(3, 2), Q(2), True, -1),
            Window(Q(1, 2), Q(3), False),
            Window(Q(-1, 2), Q(3, 2), True))
    points = ((0, 1, 1, 0), (0, 0, 2, -1), (1, 1, 1, 0),
              (1, 0, 2, 0), (1, 1, 2, -1))
    matrix = (Q(1, 3), Q(2, 7), Q(1, 5), Q(-2, 9))
    linear = (Q(1, 7), Q(-2, 5), Q(1, 13), Q(1, 6))
    rule = midpoint_rule(order, panels)
    tau = interpolation(Q(0), Q(1, 4*tau_degree), tau_degree, True)
    epsilon = interpolation(Q(2), Q(1, 64*epsilon_degree), epsilon_degree, False)
    tau_r, eps_r = Q(9), Q(10)
    with ctx.workprec(5*tau_degree+10*epsilon_degree+200):
        # Cauchy interpolation residual factors. The farthest tau node
        # from i has distance sqrt(17)/4. Epsilon is centered at 2.
        t_factor = (tau_r/(tau_r-1) *
                    (arb(17).sqrt()/(4*tau_r-1))**(tau_degree+1))
        e_factor = (eps_r/(eps_r-2) *
                    (Q(129)/(64*eps_r-1))**(epsilon_degree+1))
        tau_tail, joint_tail, eps_tail = arb(0), arb(0), arb(0)
        first, direct, cdf = acb(0), acb(0), acb(0)
        rows = []
        for y in points:
            ph = sum((phase(x*dot(matrix, y)+dot(linear, y))
                      for x in (-1, 0, 1)), acb(0))
            r2 = sum(w.z(t)**2 for w, t in zip(axes, y))
            damping = [decay(arb(e*r2)) for e, _ in epsilon]
            local = prod(w.value(t) for w, t in zip(axes, y))
            pairs = [real_pair_grid(axes[i:i+2], y[i:i+2], rule,
                                   tau_degree, tau_r) for i in (0, 2)]
            grid = [ph*prod(p[0][k] for p in pairs) for k in range(len(tau))]
            node_sines = prod(p[1] for p in pairs)
            first += ph*node_sines*damping[0]
            direct += ph*node_sines
            cdf += ph*local
            rows.append((damping, grid, ph*local))

            # On this finite sample each y has the separable form D_y(eps)
            # times P_y(tau), where P_y already contains both pairs.
            # Interpolation is linear, so for the error estimate only we
            # bound (Dhat-1)*P + Dhat*(Phat-P) separately at each y.
            dt = t_factor*prod(p[2] for p in pairs)
            de = e_factor*decay(arb((2-eps_r)*r2))
            tau_tail += abs(ph)*dt*damping[0]
            joint_tail += abs(ph)*(dt*(1+de)+abs(node_sines)*de)
            eps_tail += abs(ph*local)*de

        outer, eps_only = acb(0), acb(0)
        for j, (_, ew) in enumerate(epsilon):
            # Form the whole finite y sum at the SAME positive epsilon
            # and at the SAME real tau for both pairs, then continue to i.
            inner = acb(0)
            for k, (_, tw) in enumerate(tau):
                sample_value = sum((d[j]*grid[k] for d, grid, _ in rows), acb(0))
                inner += acb(*tw)*sample_value
            if j == 0:
                tau_error = abs(inner-first).upper()
            outer += acb(*ew)*inner
            # Also extrapolate the complete local CDF products, with no
            # quadrature or tau interpolation in this second route.
            eps_only += acb(*ew)*sum((d[j]*f for d, _, f in rows), acb(0))
        return JointResult(outer, direct, cdf, tau_error, tau_tail.upper(),
                           abs(outer-direct).upper(),
                           joint_tail.upper(), abs(eps_only-cdf).upper(),
                           eps_tail.upper(), abs(direct-cdf).upper())


def shell_example():
    axes = (Window(Q(-1, 2), Q(1), False),
            Window(Q(3, 2), Q(3, 2), False))
    terms = (PairTerm(Q(1, 3), -1, 1, -1),)
    matrix = ((Q(1, 3), Q(-1, 4)),)
    linear = (Q(1, 7), Q(2, 5))
    data = axes, terms, Q(2), Q(1, 4), matrix, linear
    with ctx.workprec(200):
        return shell(*data), direct_ball(*data)


def infinite_epsilon(degree=224):
    """Extrapolate two complete coarse windows on Z**2 with explicit tails.

    Here x ranges over {-1,0,1}. The windows have unit widths and left
    endpoints -1/2 and +1/2. Their integer coordinates are m and m+1,
    so the same normalized grid z=m+1/2 works for both.
    """
    matrix = (Q(1, 3), Q(-2, 7))
    linear = (Q(-1, 5), Q(1, 6))
    grid = interpolation(Q(2), Q(1, 64*degree), degree, False)
    # The absolute weight sum is <= 2**(10*degree). Pick a cutoff whose
    # propagated node truncation is negligible even with that amplification.
    cutoff = 1+isqrt(2*degree+20)
    with ctx.workprec(10*degree+192):
        pi = arb.pi()
        coordinates = range(-cutoff, cutoff)
        z = [Q(2*m+1, 2) for m in coordinates]
        window = [F(t)-F(t-1) for t in z]
        vectors = []
        for x in (-1, 0, 1):
            for i in (0, 1):
                freq = x*matrix[i]+linear[i]
                vectors.append([v*phase((m+i)*freq) for m, v in zip(coordinates, window)])

        def pair_sum(weights):
            # All x and both y axes share the same epsilon before extrapolation.
            axes = [sum((v*w for v, w in zip(row, weights)), acb(0)) for row in vectors]
            return sum((axes[i]*axes[i+1] for i in (0, 2, 4)), acb(0))

        direct = pair_sum([1]*len(z))
        damp = [decay(2*t*t) for t in z]
        step = [decay(t*t/(64*degree)) for t in z]
        outer = acb(0)
        weight_sum = Q(0)
        for _, (w, wi) in grid:
            if wi:
                raise ArithmeticError("unexpected imaginary extrapolation weight")
            weight_sum += abs(w)
            outer += w*pair_sum(damp)
            damp = [a*b for a, b in zip(damp, step)]

        # For 0 <= u <= 1, (z-u)^2 >= 3*z^2/4 - 3. On the disk
        # |eps-2| <= 21/8 the two complete coarse factors retain a
        # Gaussian of rate 1/8, and are analytic on a neighborhood.
        common = 3*(6*pi).exp()
        mass = common*(1+arb(8).sqrt())**2
        cauchy = Q(21, 5)*mass * Q(129, 167)**(degree+1)
        # At every positive node set aside exp(-2*pi*cutoff^2).
        # At the target set aside exp(-3*pi*cutoff^2/8).
        node_tail = common*(1+arb(Q(4, 3)).sqrt())**2 * decay(2*cutoff**2)
        zero_tail = common*(1+arb(Q(8, 3)).sqrt())**2 * decay(Q(3*cutoff**2, 8))
        result = _inflate(outer, cauchy+weight_sum*node_tail)
        return result, _inflate(direct, zero_tail), cauchy.upper(), (weight_sum*node_tail).upper()


def lattice_pair(degree=20):
    """One full damped pair at a fixed rational quadrature node.

    The x-ball has just its origin. All eight signed terms use the actual
    rectangular lattice evaluator at each real tau. The reference is the
    original infinite y sum at tau=i, with a separate Gaussian tail.
    """
    axes = (Window(Q(-1, 2), 1, False), Window(Q(3, 2), 1, True, -1))
    linear = Q(1, 7), Q(2, 5)
    v, epsilon = Q(1, 16), Q(2)
    a, b = AB(v)
    radius = Q(8)
    # One coarse and one fine argument: sum u^2 <= 3/2 sum z^2 + 3.
    # Since R*a*b < 1, throughout this particular disk and a neighborhood
    # the real energy is at least (sum z^2)/2 - 3, uniformly on Z**2.
    if not radius*a*b < 1:
        raise ArithmeticError("insufficient analytic margin")
    grid = interpolation(Q(0), Q(1, 4*degree), degree, True)
    with ctx.workprec(5*degree+176):
        pi = arb.pi()
        total = acb(0)
        for tau, weight in grid:
            node = acb(0)
            for i, j, sigma in product((-1, 1), repeat=3):
                pair = (PairTerm(v, i, j, sigma),)
                form = complete_square(axes, pair, epsilon, tau)
                sign = axes[0].sign*axes[1].sign*i*j*sigma
                node += sign * sample(form, (), linear, Q(1), 5*degree+112)
            total += acb(*weight)*node/(4*pi*acb(0, 1)*v)
        mass = 2/(pi*v) * (3*pi).exp() * (1+arb(2).sqrt())**2
        tail = radius/(radius-1)*mass*(arb(17).sqrt()/(4*radius-1))**(degree+1)

        reference = acb(0)
        cutoff = 6
        ranges = [range(int((w.endpoint-cutoff).ceil()),
                        int((w.endpoint+cutoff).floor())+1) for w in axes]
        for y in product(*ranges):
            z = tuple(w.z(t) for w, t in zip(axes, y))
            signed = acb(0)
            for i, j in product((-1, 1), repeat=2):
                sign = axes[0].sign*axes[1].sign*i*j
                signed += sign * integrand(axes[0].argument(z[0], i),
                                           axes[1].argument(z[1], j), acb(v))
            reference += phase(dot(linear, y))*decay(epsilon*dot(z, z))*signed
        # Four sine terms have combined magnitude <= 2/(pi*v).
        # Outside the cutoff retain half of exp(-2*pi*sum z^2), and sum
        # the rest with both widths equal to one.
        omitted = 2/(pi*v) * decay(cutoff*cutoff) * 4
        return _inflate(total, tail), _inflate(reference, omitted), tail.upper()


def main(*, with_lattice=False):
    with ctx.workprec(200):
        for x, y in ((Q(-2, 3), Q(1, 4)), (Q(-1, 2), Q(-11, 7)), (Q(0), Q(3))):
            observed = plackett(x, y)
            if not abs(observed-F(x)*F(y)) < Q(1, 1 << 155):
                raise ArithmeticError("Plackett integral disagrees with erf")
        joint = finite_example()
        if not (joint.tau_error < joint.tau_bound and
                joint.joint_error < joint.joint_bound and
                joint.epsilon_error < joint.epsilon_bound):
            raise ArithmeticError("continuation check failed")
        if not joint.quadrature_error < Q(1, 1 << 40):
            raise ArithmeticError("inadequate experimental quadrature")
        recovered, direct = shell_example()
        if not recovered.overlaps(direct) or not abs(recovered-direct) < Q(1, 1 << 40):
            raise ArithmeticError("real shell extraction failed")
        print("Finite four-coordinate local sum:", joint.local_cdf.str(14))
        print("Tau at epsilon=2, measured and bounded:",
              joint.tau_error.str(6), joint.tau_bound.str(6))
        print("Two continuations, measured and bounded:",
              joint.joint_error.str(6), joint.joint_bound.str(6))
        print("Epsilon only, measured and bounded:",
              joint.epsilon_error.str(6), joint.epsilon_bound.str(6))
        print("Finite quadrature versus erf:", joint.quadrature_error.str(6))
        print("Two-node ball, interval and direct:", recovered.str(14), direct.str(14))
        if with_lattice:
            pair, original, bound = lattice_pair()
            if not pair.overlaps(original) or not abs(pair-original) < Q(1, 1 << 34):
                raise ArithmeticError("paired lattice continuation failed")
            print("Damped lattice pair and explicit series:", pair.str(11), original.str(11))
            print("Single-node tau remainder bound:", bound.str(6))
            outer, direct, bound, tail = infinite_epsilon()
            if not outer.overlaps(direct) or not abs(outer-direct) < Q(1, 1 << 40):
                raise ArithmeticError("infinite coarse-window extrapolation failed")
            print("Common epsilon and direct coarse sum:", outer.str(11), direct.str(11))
            print("Epsilon residual and propagated node tail:", bound.str(6), tail.str(6))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lattice-pair", action="store_true",
                        help="also check the infinite damped pair and common epsilon")
    main(with_lattice=parser.parse_args().lattice_pair)
