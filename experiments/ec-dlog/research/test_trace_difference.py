"""Finite identities in trace-difference.md. Fixed tests, no input arguments."""
from collections import Counter, defaultdict
from itertools import combinations, product
from sage.all import GF, PolynomialRing, prod, set_random_seed


def power(f, n, mod):
    r = f.parent().one()
    if n < 0:
        f = f.inverse_mod(mod)
        n = -n
    while n:
        if n & 1:
            r = r * f % mod
        f = f * f % mod
        n //= 2
    return r


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def series_product(L, u, J, terms):
    result = L.one()
    for f, n in terms:
        if n:
            result = (result * power(L(f), n, u**J)).truncate(J)
    return result


def signed_lists(xs, labels, choices):
    s = len(choices[0])
    out = defaultdict(list)
    for x, c, v in zip(xs, labels, choices):
        for j, m in enumerate(v):
            if m:
                out[j, c, 1 if m > 0 else -1].extend([x]*abs(m))
    return out


def check_trace(p, e, m, options, st):
    k = GF(p**e, name='a')
    Q = p**e
    L = PolynomialRing(k, 'u')
    u = L.gen()
    T = sum(u**(p**i) for i in range(e))
    H = T // u
    assert H(-u) == H(u)
    # Pick non-consecutive labels, including zero.
    xs = [list(k)[(i*7+2) % Q] for i in range(m)]
    assert len(set(xs)) == m
    h = len(options[0])
    tables = []
    for i, x in enumerate(xs):
        if p == 2 or all(dot(a, b) % 2 == 0 for a, b in product(options, repeat=2)):
            table = options
        else:
            table = [tuple((z + (i+j) % 2) for j, z in enumerate(a)) for a in options]
            assert len({tuple(y % 2 for y in a) for a in table}) == 1
        tables.append([(a, (x+k.gen())**(r+1)+1) for r, a in enumerate(table)])
    pts = [t for t in k if t != 0]
    groups = defaultdict(list)
    for choices in product(*tables):
        v = tuple(a for a, w in choices)
        w = prod([w for a, w in choices], k.one())
        mp = tuple(sum(max(a[j], 0) for a in v) for j in range(h))
        mn = tuple(sum(max(-a[j], 0) for a in v) for j in range(h))
        U = sum(dot(a, a) for a in v)
        groups[mp, mn, U].append((v, w))
    diffs = {(i, j): (T((xs[i]-xs[j])*u) // u)
             for i, j in combinations(range(m), 2)}
    for f in diffs.values():
        assert f[0] and len(f.roots(multiplicities=False)) == Q//p-1
    nodes = []
    for t in pts:
        labs = [int(T(x*t)) for x in xs]
        if max(Counter(labs).values()) * 4 <= 3*m:
            nodes.append((t, labs))
    assert 2*len(nodes) >= Q
    for (mp, mn, U), members in groups.items():
        V = tuple(a-b for a, b in zip(mp, mn))
        E = (dot(V, V)-U)//2
        b = (2*E-(p-1)*U)//(2*p)
        D = (Q//p-1)*E-(Q-1)*b
        J = 2*(U+1)+1
        assert 0 <= D <= Q*(U+1) < J*len(nodes)
        st['bneg'] += b < 0
        st['bpos'] += b > 0
        F = L.zero()
        ref = k.zero()
        pairs = list(combinations(range(m), 2))
        for v, w in members:
            r = {ij:dot(v[ij[0]], v[ij[1]]) for ij in pairs}
            assert sum(r.values()) == E
            ref += w * prod([(xs[i]-xs[j])**r[i, j] for i, j in pairs], k.one())
            top = prod([diffs[ij]**max(r[ij], 0) for ij in pairs], L.one())
            bot = prod([diffs[ij]**max(-r[ij], 0) for ij in pairs], L.one())
            top *= (1-u**(Q-1))**max(-b, 0)
            bot *= (1-u**(Q-1))**max(b, 0)
            f, rem = top.quo_rem(bot)
            assert not rem and f.degree() == D
            F += w*f
            st['terms'] += 1
        assert F[0] == ref
        crt, modulus = L.zero(), L.one()
        for t, labs in nodes:
            unit = (1-(t+u)**(Q-1)) // u
            common = series_product(L, u, J, [(unit, -b), (t+u, -E)])
            jet = L.zero()
            for v, w in members:
                Vc = [tuple(sum(a[j] for c, a in zip(labs, v) if c == cc)
                            for j in range(h)) for cc in range(p)]
                Et = (sum(dot(a, a) for a in Vc)-U)//2
                assert Et >= b
                st['gap'] += Et > b
                st['bound'] += Et == b
                st['negative_order'] += Et < 0
                if Et-b >= J:
                    continue
                const = w
                for i, j in pairs:
                    if labs[i] == labs[j]:
                        const *= (xs[i]-xs[j])**dot(v[i], v[j])
                    if labs[i] > labs[j] and dot(v[i], v[j]) % 2:
                        const = -const
                        st['sign'] += p != 2
                for c, cc in combinations(range(p), 2):
                    const *= k(c-cc)**dot(Vc[c], Vc[cc])
                letters = signed_lists(xs, labs, v)
                # One root list for each populated color, direction and sign.
                factors = []
                for (j, c, sg), A in sorted(letters.items()):
                    for x, y in combinations(A, 2):
                        factors.append((H((x-y)*u), 1))
                    for (jj, cc, ss), B in sorted(letters.items()):
                        if jj != j or (cc, ss) <= (c, sg):
                            continue
                        for x, y in product(A, B):
                            g = (H((x-y)*u) if c == cc else 1+T((x-y)*u)/k(c-cc))
                            factors.append((g, sg*ss))
                corr = series_product(L, u, J-(Et-b), factors)
                jet += const*u**(Et-b)*corr
                st['local_terms'] += 1
            jet = (jet*common).truncate(J)
            assert jet == F(t+u).truncate(J)
            # Reconstruct a full polynomial from node jets to test multiplicities.
            if modulus.degree() <= D:
                mod = (u-t)**J
                crt += modulus * ((jet(u-t)-crt)*modulus.inverse_mod(mod) % mod)
                modulus *= mod
            st['jets'] += 1
        assert crt == F and crt[0] == ref
        st['classes'] += 1
    st['examples'] += 1


def test_formal_square(p, st):
    k = GF(p**2, name='a')
    A = PolynomialRing(k, names=('e1', 'e2', 'e3'))
    e1, e2, e3 = A.gens()
    R = PolynomialRing(A, 'X')
    X = R.gen()
    # Roots in an independent polynomial ring avoid accidental equalities.
    B = PolynomialRing(k, names=('x', 'y', 'z'))
    x, y, z = B.gens()
    images = (x+y+z, x*y+x*z+y*z, x*y*z)
    f = X**3-e1*X**2+e2*X-e3
    S = PolynomialRing(R, 'Y')
    Y = S.gen()
    g = Y**3-e1*Y**2+e2*Y-e3
    C = 1+(S(X)-Y)**(p-1)+(S(X)-Y)**(p**2-1)
    res = f.resultant(R(g.resultant(C)))
    direct = prod([1+(r-s)**(p-1)+(r-s)**(p**2-1)
                   for r, s in combinations((x, y, z), 2)])
    assert B(res(*images)) == direct**2
    if p == 2:
        root = A.zero()
        for ks, c in res.dict().items():
            assert all(t % 2 == 0 for t in ks)
            root += c**2 * prod([v**(int(r)//2) for v, r in zip(A.gens(), ks)])
        assert root**2 == res and B(root(*images)) == direct
        st['square'] += len(res.dict())
    st['res'] += 1


def test_tate(p, e, st):
    k = GF(p**e, name='a')
    L = PolynomialRing(k, 't')
    t = L.gen()
    K = 7
    trunc = lambda f: L(f).truncate(K+1)
    powk = lambda f, m: power(L(f), m, t**(K+1))
    mul = lambda args: series_product(L, t, K+1, args)
    def theta(Z):
        return trunc(sum((-1)**(j % 2)*t**(j*(j-1)//2)*powk(Z, j)
                         for j in range(-K, K+1)))
    def TateX(Z):
        return trunc(Z*powk(1-Z, -2)+sum(
            j*t**(a*j)*(powk(Z, j)+powk(Z, -j)-2)
            for a in range(1, K+1) for j in range(1, K//a+1)))
    labels = []
    for x in k:
        if x and x*x != 1 and 1/x not in labels:
            labels.append(x)
        if len(labels) == 4: break
    assert len(labels) == 4
    Zs = [x + (1+x*x)*t + (k.gen()+x)*t**3 for x in labels]
    Xs = [TateX(v) for v in Zs]
    ths = [theta(v) for v in Zs]
    La = mul([(1-t**i, 3) for i in range(1, K+1)])
    pairs = list(combinations(range(len(Zs)), 2))
    thij = {(i, j): theta(trunc(Zs[i]*Zs[j])) for i, j in pairs}
    for v in product([-1, 0, 2], repeat=4):
        U = dot(v, v)
        V = sum(v)
        E = (V*V-U)//2
        Z = mul(zip(Zs, v))
        single = [(theta(Z), 1)]+[(z, b*(b-1)//2) for z, b in zip(Zs, v)]
        lhs = single + [(La, U-E-1)]
        lhs.extend((h, b*V-2*b*b) for h, b in zip(ths, v))
        rhs = single + [(La, U+E-1)]
        rhs.extend((h, -b*V) for h, b in zip(ths, v))
        for i, j in pairs:
            a = v[i]*v[j]
            lhs.extend([(thij[i, j], -a), (Xs[j]-Xs[i], a)])
            rhs.append((Zs[j]-Zs[i], a))
        for h in range(1, K+1):
            rhs.append((1-t**h, E-U))
            for i, j in product(range(len(v)), repeat=2):
                rhs.append((1-t**h*Zs[i]*powk(Zs[j], -1), v[i]*v[j]))
        assert mul(lhs) == mul(rhs)
        st['theta'] += 1


def main():
    set_random_seed(244616)
    st = Counter()
    check_trace(2, 3, 6, [(-1,), (1,)], st)
    check_trace(2, 4, 5, [(0, 1), (1, -1), (1, 0)], st)
    check_trace(3, 2, 5, [(-1,), (1,)], st)
    check_trace(3, 2, 5, [(1, 1), (-1, -1)], st)
    check_trace(5, 2, 4, [(-1,), (1,)], st)
    for p in [2, 3]:
        test_formal_square(p, st)
    for p, e in [(2, 4), (3, 3), (5, 2)]:
        test_tate(p, e, st)
    for key in ['bneg', 'bpos', 'bound', 'gap', 'negative_order', 'sign', 'square']:
        assert st[key] > 0
    print('Models={examples}, classes={classes}, terms={terms}, negative common orders={bneg}, positive common orders={bpos}.'.format(**st))
    print('Jets={jets}, local terms={local_terms}, equal to bound={bound}, above bound={gap}, negative collision orders={negative_order}, odd-characteristic sign flips={sign}.'.format(**st))
    print('Formal resultant identities={res}, binary square terms={square}, Tate identities through degree 7={theta}.'.format(**st))
    print('PASS')


if __name__ == '__main__':
    main()
