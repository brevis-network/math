"""Small exact checks of the elliptic and integer moment identities."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import prod as iprod
from sage.all import GF, Zmod, EllipticCurve, PolynomialRing, matrix, prod, set_random_seed


def sign(perm):
    return (-1)**sum(perm[i] > perm[j] for i, j in combinations(range(len(perm)), 2))


def row_types(counts):
    return [(c, a) for c, r in enumerate(counts) for a in range(r)]


def determinant_sum(k, xs, fs, counts, weights, m, b):
    d = sum(counts)
    rows = row_types(counts)
    A = [[f[c]*x**j for f, x in zip(fs, xs)] for c, j in rows]
    out = k.zero()
    for indices in combinations(range(len(xs)), d):
        det = matrix(k, [[row[i] for i in indices] for row in A]).det()
        delta = prod([xs[j]-xs[i] for i, j in combinations(indices, 2)], k.one())
        out += prod([weights[i] for i in indices])*det**m*delta**b
    return out


def compressed(k, xs, fs, counts, weights, m, b):
    d = sum(counts)
    mu = defaultdict(k.zero)
    for x, (f0, f1, f2), w in zip(xs, fs, weights):
        for c1 in range(m+1):
            for c2 in range(m-c1+1):
                c0 = m-c1-c2
                t = w*f0**c0*f1**c1*f2**c2
                for j in range((m+b)*(d-1)+1):
                    mu[c1, c2, j] += t
                    t *= x
    return mu


def tensor_formula(mu, counts, m, b, zero, one):
    d = sum(counts)
    rows = row_types(counts)
    perms = list(permutations(range(d)))
    out = zero
    for rest in product(perms, repeat=m+b-1):
        pp = (tuple(range(d)),) + rest
        term = one*iprod(sign(t) for t in rest)
        for i in range(d):
            ix = [rows[pp[l][i]] for l in range(m)]
            c1 = sum(c == 1 for c, j in ix)
            c2 = sum(c == 2 for c, j in ix)
            j = sum(j for c, j in ix) + sum(pp[l][i] for l in range(m, m+b))
            term *= mu[c1, c2, j]
        out += term
    return out


def color_expansion(k, xs, fs, counts, weights, m, b, st):
    # Direct expansion of every colored factor, with a deliberately different
    # order from the one used in the independent determinant calculation.
    d = sum(counts)
    groups = defaultdict(list)
    for i, x in enumerate(xs):
        groups[x].append(i)
    order = [j for G in reversed(list(groups.values())) for j in reversed(G)]
    colors = sorted(set(permutations([c for c, j in row_types(counts)])))
    out = k.zero()
    for sub in combinations(order, d):
        for layers in product(colors, repeat=m):
            site = {}
            for j, i in enumerate(sub):
                c = tuple(t[j] for t in layers)
                term = weights[i]*prod([fs[i][a] for a in c])
                site[i] = (c, term)
            factor = k.one()
            bins = []
            for g in reversed(list(groups.values())):
                J = [j for j in reversed(g) if j in site]
                if not J: continue
                stats = tuple(tuple(sum(site[i][0][l] == a for i in J)
                                    for a in range(3)) for l in range(m))
                # Any nonorthogonal coincidence kills the term.
                if (b and len(J)>1) or any(max(rr)>1 for rr in stats):
                    factor = k.zero()
                    st['collisions'] += 1
                    break
                if len(J)>1: st['same_x'] += 1
                local = sum(site[i][0][l] > site[j][0][l]
                            for i, j in combinations(J, 2) for l in range(m))
                factor *= prod([site[i][1] for i in J])*(-1)**local
                bins.append((xs[J[0]], stats, len(J)))
            if not factor: continue
            for (x, s, u), (y, t, v) in combinations(bins, 2):
                n = b*u*v + sum(s[l][a]*t[l][a] for l in range(m) for a in range(3))
                inv = sum(s[l][a]*t[l][a2] for l in range(m)
                          for a in range(3) for a2 in range(a))
                factor *= (y-x)**n * (-1)**inv
                st['sign'] += (inv % 2 == 1 and k.characteristic() != 2)
            out += factor
            st['color'] += 1
    return out


def elliptic_data(E, pts, T, d, st):
    k = E.base_field()
    a1, a2, a3, a4, a6 = E.a_invariants()
    h = d-int(bool(T))
    counts = (h//2+1, h-h//2-1, d-h)
    fs = []
    for R in pts:
        x, y = R.xy()
        if not T:
            fs.append((k.one(), y, k.zero()))
        elif T == R:
            Z = 2*y+a1*x+a3
            if Z:
                val = Z
                st['section'] += 1
            else:
                # Local parameter y-y(T).
                val = 3*x*x+2*a2*x+a4-a1*y
                assert val
                st['two'] += 1
            fs.append((k.zero(), k.zero(), val))
        elif -T == R:
            slope = (3*x*x+2*a2*x+a4-a1*y)/(2*y+a1*x+a3)
            fs.append((k.one(), y, slope))
            st['minus'] += 1
        else:
            fs.append((k.one(), y, (y-(-T)[1])/(x-T[0])))
    rows = row_types(counts)
    for I in combinations(range(len(pts)), d):
        M = matrix(k, [[fs[i][c]*pts[i][0]**j for i in I] for c,j in rows])
        assert M.rank() == d-int(sum((pts[i] for i in I), E(0)) == T)
        st['minors'] += 1
    return counts, fs


def test_fields(st):
    for q, coeff in [(16,[1,1,0,0,1]), (13,[0,0,0,1,1]),
                     (17,[0,0,0,2,2]), (19,[0,0,0,1,2]), (25,[0,0,0,1,1])]:
        k = GF(q, name='a')
        E = EllipticCurve(k, coeff)
        unique = {}
        for R in E.points():
            if R:
                unique[R[0]] = R
        pts = sorted(unique.values(), key=lambda z: int(z != -z))[:5]
        assert len(pts) == 5
        xs = [R[0] for R in pts]
        weights = [k.gen() + x*x for x in xs]
        for T in [E(0), pts[0], pts[-1], -pts[-1]]:
            for d, m, b in [(3,1,1), (3,2,0), (3,3,1), (3,4,0), (4,2,0)]:
                counts, fs = elliptic_data(E, pts, T, d, st)
                ref = determinant_sum(k, xs, fs, counts, weights, m, b)
                mu = compressed(k, xs, fs, counts, weights, m, b)
                assert tensor_formula(mu, counts, m, b, k.zero(), k.one()) == ref
                st['tensor'] += 1
                if m <= 2 or T == E(0):
                    assert color_expansion(k, xs, fs, counts, weights, m, b, st) == ref
                    st['color_tests'] += 1
        xx = xs[:2]+xs[:2]+xs[-1:]
        ff = [(k.one(), y, k.gen()+y*y) for y in xs]
        for m,b in [(2,0),(1,1),(2,2)]:
            c = (1,1,1)
            ref = determinant_sum(k, xx, ff, c, weights, m, b)
            assert color_expansion(k, xx, ff, c, weights, m, b, st) == ref
            st['color_tests'] += 1


def inverse_vander(points, inv, k):
    # Rows of the inverse of the matrix with powers in rows.
    R = PolynomialRing(k, 'w')
    w = R.gen()
    out = []
    for x in points:
        f = prod([w-y for y in points if x != y], R.one())
        f *= inv(f(x))
        out.append([f[i] for i in range(len(points))])
    return out


def interpolate_grid(k, xs, tags, mu, inv, m):
    # Fill the unneeded entries by zero. Solve one axis at a time.
    hh = len(tags)
    sx = len(xs)
    grid = {(i,j,l):mu.get((i,j,l), k.zero())
            for i,j,l in product(range(hh), range(hh), range(sx))}
    for axis, points in enumerate([tags, tags, xs]):
        C = inverse_vander(points, inv, k)
        nxt = {}
        for idx in grid:
            src = list(idx)
            s = k.zero()
            for a, t in enumerate(C[idx[axis]]):
                src[axis] = a
                s += t*grid[tuple(src)]
            nxt[idx] = s
        grid = nxt
    return ([xs[l] for i,j,l in grid],
            [(k.one(),tags[i],tags[j]) for i,j,l in grid], list(grid.values()))


def small_ring(p, P):
    # p=3 or 5, 2 is a nonsquare.
    C = PolynomialRing(Zmod(p**P), 'x')
    k = C.quotient(C.gen()**2-2, name='b')
    els = [k(i)+j*k.gen() for i in range(p) for j in range(p)]
    def inv(x):
        v = x**((p*p-1)*p**(P-1)-1)
        assert x*v == 1
        return v
    return k, els, inv


def test_grid(st):
    for p, P in [(3,3), (5,2)]:
        k, els, inv = small_ring(p, P)
        m = 2
        counts = (1,1,1)
        D = m*(sum(counts)-1)
        mu = {(i,j,l): k(5+i*j+3*l) + k.gen()*(i+2*j+l*l)
              for i in range(m+1) for j in range(m+1-i) for l in range(D+1)}
        xx, ff, ww = interpolate_grid(k, els[:D+1], els[:m+1], mu, inv, m)
        rebuilt = compressed(k, xx, ff, counts, ww, m, 0)
        assert dict(rebuilt) == mu
        st['grid'] += 1
        st['mu'] += len(mu)
        assert tensor_formula(rebuilt, counts, m, 0, k.zero(), k.one()) == tensor_formula(
            mu, counts, m, 0, k.zero(), k.one())


def main():
    set_random_seed(50167)
    st = Counter()
    test_fields(st)
    test_grid(st)
    for key in ['minus', 'section', 'two', 'same_x', 'collisions', 'sign']:
        assert st[key] > 0
    print('Geometric minors={minors}, sections at target={section}, order two={two}, negative target={minus}.'.format(**st))
    print('Tensor identities={tensor}, color identities={color_tests}, nonzero colored terms={color}, odd-characteristic signs={sign}.'.format(**st))
    print('Orthogonal shared labels={same_x}, killed collisions={collisions}, prime-power grids={grid}, reconstructed entries={mu}.'.format(**st))
    print('PASS')


if __name__ == '__main__':
    main()
