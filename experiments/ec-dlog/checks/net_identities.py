"""固定小域上的椭圆网恒等式检查。

从项目根目录运行 sage -python checks/net_identities.py 即可。
若主目录只读，可先设 DOT_SAGE=/tmp/sage-net-identity。
样本、指标和割点均写在本文件内。检查不读入曲线、点或其他外部数据。

W 直接按 notes/net-lift.md 式 (3) 的合流行列式计算。
独立对照使用 Sage 的长 Weierstrass 群律和内置除法多项式。
所有相等性都在有限域中精确判定，计数只反映下面的有限样本。
"""

from collections import Counter
from functools import cache
from itertools import product
from math import comb

from sage.all import EllipticCurve, GF, matrix


def fixed_curves():
    """依次给出曲线、点 P、P 的已知阶，以及可选的独立三阶点。"""
    k = GF(8, name="u", modulus=[1, 1, 0, 1])
    u = k.gen()
    curve = EllipticCurve(k, [0, 0, 1, u, 1])
    yield curve, curve(1, u**2), 9, None

    k = GF(9, name="u", modulus=[2, 2, 1])
    u = k.gen()
    curve = EllipticCurve(k, [1, u, 1, 1, 1])
    yield curve, curve(0, u + 2), 9, None

    k = GF(27, name="u", modulus=[1, 2, 0, 1])
    u = k.gen()
    curve = EllipticCurve(k, [1, u, 1, 1, 1])
    yield curve, curve(u + 1, u**2 + 2 * u + 1), 13, None

    curve = EllipticCurve(GF(13), [1, 1])
    yield curve, curve(4, 2), 9, None

    curve = EllipticCurve(GF(19), [1, 1])
    yield curve, curve(0, 1), 21, None

    k = GF(25, name="u", modulus=[2, 4, 1])
    u = k.gen()
    curve = EllipticCurve(k, [1, 1])
    yield curve, curve(u, 2), 9, curve(1, 2 * u + 4)

    curve = EllipticCurve(GF(7), [0, 2])
    yield curve, curve(0, 3), 3, curve(3, 1)


def add(v, w):
    return tuple(a + b for a, b in zip(v, w, strict=True))


def scale(n, v):
    return tuple(n * a for a in v)


def apply_columns(columns, v):
    """T 以列向量组表示。"""
    return tuple(sum(a * b for a, b in zip(row, v, strict=True))
                 for row in zip(*columns, strict=True))


class ConfluentNet:
    def __init__(self, curve, points):
        self.curve = curve
        self.k = curve.base_field()
        self.points = points
        self.a1, self.a2, self.a3, self.a4, _ = curve.a_invariants()
        if any(not P or not 2 * P for P in points):
            raise AssertionError("基点必须为非零且非二扭的点")
        if len({P[0] for P in points}) != len(points):
            raise AssertionError("横坐标必须两两不同")

    @cache
    def point(self, v):
        return sum((a * P for a, P in zip(v, self.points, strict=True)),
                   self.curve(0))

    def _rows(self, P, m, size):
        """在 P 处用 u=x−x(P) 作局部参数，返回 m 行 Hasse 系数。"""
        x, y = P[0], P[1]
        zero, one = self.k.zero(), self.k.one()
        z = 2 * y + self.a1 * x + self.a3
        rhs = (zero, 3 * x**2 + 2 * self.a2 * x + self.a4, 3 * x + self.a2, one)
        jet = [y]
        for h in range(1, m):
            conv = sum((jet[j] * jet[h - j] for j in range(1, h)), zero)
            target = rhs[h] if h < len(rhs) else zero
            jet.append((target - self.a1 * jet[-1] - conv) / z)

        # 列的极阶为 0,2,3,4,5,...，分别对应 1,x,y,x²,xy,...。
        cols = [[one] + [zero] * (m - 1)]
        for degree in range(2, size + 1):
            if degree == 3:
                cols.append(jet)
            else:
                prev = cols[0] if degree == 2 else cols[-2]
                cols.append([x * prev[h] + (prev[h - 1] if h else zero)
                             for h in range(m)])
        return list(zip(*cols, strict=True))

    @cache
    def W(self, v):
        if len(v) != len(self.points):
            raise ValueError("指标与基点数不同")
        m = tuple(map(abs, v))
        size = sum(m)
        if not size:
            return self.k.zero()
        signs = tuple(-1 if a < 0 else 1 for a in v)
        rows = []
        factor = self.k.one()
        for i, P in enumerate(self.points):
            if not m[i]:
                continue
            eps = signs[i]
            rows.extend(self._rows(P if eps > 0 else -P, m[i], size))
            z = 2 * P[1] + self.a1 * P[0] + self.a3
            pairs = comb(m[i], 2)
            factor *= (-1)**pairs * eps**(m[i] * (size + sum(m[i + 1:])))
            factor *= (-eps * z)**pairs
            for j in range(i + 1, len(m)):
                if m[j] and eps == signs[j]:
                    factor /= (self.points[j][0] - P[0])**(m[i] * m[j])
        return factor * matrix(self.k, rows).det()

    @cache
    def X(self, v, slot=0):
        e = tuple(int(i == slot) for i in range(len(v)))
        return (self.points[slot][0] * self.W(v)**2
                - self.W(add(v, e)) * self.W(add(v, scale(-1, e))))

    @cache
    def C(self, b, v):
        """直接齐次化 Sage 的奇数除法多项式，整个计算不除以 W(v)。"""
        if b < 1 or b % 2 == 0:
            raise ValueError("只检查正奇数倍")
        f = self.curve.division_polynomial(b)
        # 若特征整除 b，特化后 f 的实际次数可能下降。
        degree = (b * b - 1) // 2
        if f.degree() > degree or f[degree] != self.k(b):
            raise AssertionError(("形式次数或首项不符", b, f))
        X, w2 = self.X(v), self.W(v)**2
        value, power = f[degree], self.k.one()
        for j in reversed(range(degree)):
            power *= w2
            value = value * X + f[j] * power
        return value


def sage_psi(curve, P, n):
    if not n:
        return curve.base_field().zero()
    value = curve.division_polynomial(
        abs(n), (P[0], P[1]), two_torsion_multiplicity=1, force_evaluate=0
    )
    return value if n > 0 else -value


class Checks:
    def __init__(self, curve):
        self.curve = curve
        self.k = curve.base_field()
        self.counts = Counter()

    def equal(self, name, lhs, rhs, *where):
        if lhs != rhs:
            raise AssertionError((name, self.curve, where, lhs, rhs))
        self.counts[name] += 1

    def cyclic_comparison(self, P):
        """直接使用单变量 Sage 多项式作参照，含负指标和混合重数。"""
        single = ConfluentNet(self.curve, (P,))
        for a in range(-9, 10):
            self.equal("sage_single", single.W((a,)), sage_psi(self.curve, P, a), a)
        if P.order() == 3:
            return
        multiples = (1, 2, 3)
        net = ConfluentNet(self.curve, tuple(i * P for i in multiples))
        psi = {a: sage_psi(self.curve, P, a) for a in range(-12, 13)}
        for v in product(range(-2, 3), repeat=3):
            total = sum(v)
            correction = self.k.one()
            for i, a in enumerate(v):
                correction *= psi[multiples[i]]**(2 * a * a - a * total)
                for j in range(i + 1, 3):
                    correction *= psi[multiples[i] + multiples[j]]**(a * v[j])
            n = sum(a * c for a, c in zip(v, multiples, strict=True))
            self.equal("sage_three", net.W(v) * correction, psi[n], v)
            self.check_coordinates(net, v)

    def check_coordinates(self, net, v):
        S = net.point(v)
        w, X = net.W(v), net.X(v)
        self.equal("zero_divisor", w == 0, not S, v)
        self.equal("oddness", net.W(scale(-1, v)), -w, v)
        for slot in range(1, len(v)):
            self.equal("X_slot", X, net.X(v, slot), v, slot)
        if S:
            self.equal("X_affine", X, S[0] * w**2, v)
        else:
            self.equal("X_at_zero", X != 0, True, v)

    def change_basis(self, old, columns):
        """逐项检查 W(Tv)=J W'(v) 及 X、C 的二次缩放，包括 Tv=0。"""
        u, w = columns
        new = ConfluentNet(self.curve, (old.point(u), old.point(w)))
        bases = (old.W(u), old.W(w), old.W(add(u, w)))
        self.equal("nonzero_bases", all(bases), True, columns)
        indices = list(product(range(-2, 3), repeat=2))
        indices.extend(((3, -2), (-3, 1), (3, -3), (3, 3)))
        for v in indices:
            a, b = v
            Tv = apply_columns(columns, v)
            J = bases[0]**(a * a - a * b) * bases[1]**(b * b - a * b) * bases[2]**(a * b)
            self.check_coordinates(new, v)
            self.equal("T_points", old.point(Tv), new.point(v), columns, v)
            self.equal("T_W", old.W(Tv), J * new.W(v), columns, v)
            self.equal("T_X", old.X(Tv), J**2 * new.X(v), columns, v)
            relation = not new.point(v) and any(v)
            if relation:
                self.counts["T_zero_image" if not any(Tv) else "T_relation"] += 1
            for r in (1, 3, 5, 7, 9):
                left, right = old.C(r, Tv), new.C(r, v)
                self.equal("T_C_relation" if relation else "T_C",
                           left, J**(r * r - 1) * right, columns, v, r)
                if relation and left != right:
                    self.counts["T_C_distinct_at_zero"] += 1
                if r <= 5 and sum(map(abs, v)) <= 3:
                    self.equal("C_product", new.W(scale(r, v)), new.W(v) * right, v, r)
                if new.point(v):
                    self.equal("C_affine", right,
                               sage_psi(self.curve, new.point(v), r) * new.W(v)**(r * r - 1),
                               v, r)

    def telescope(self, net, v, cuts):
        """不作周期归一化，也不消去可能为零的因子。"""
        e = (1, 0)
        two_e = (2, 0)
        M = cuts[-1]
        relation = not net.point(v) and any(v)
        weights = [net.W(add(scale(a, v), e))**2 for a in cuts]
        second = [net.W(add(scale(a, v), two_e)) * net.W(scale(a, v)) for a in cuts]
        if not all(weights[1:-1]):
            self.counts["zero_interior_weight"] += 1
        lhs = self.k.zero()
        for j, (a, b) in enumerate(zip(cuts[:-1], cuts[1:], strict=True)):
            middle = net.W(add(scale(a + b, v), two_e))
            det = weights[j + 1] * second[j] - weights[j] * second[j + 1]
            self.equal("determinant", det, -net.W(scale(b - a, v)) * middle,
                       v, cuts, j)
            term = net.C(b - a, v) * middle
            for i, weight in enumerate(weights):
                if i not in (j, j + 1):
                    term *= weight
            lhs += term
        terminal = net.C(M, v) * net.W(add(scale(M, v), two_e))
        for weight in weights[1:-1]:
            terminal *= weight
        self.equal("telescope_relation" if relation else "telescope",
                   lhs, terminal, v, cuts)
        if not net.point(v):
            for r in range(1, M + 1, 2):
                self.equal("C_at_zero", net.C(r, v),
                           self.k(r) * net.X(v, 1)**((r * r - 1) // 2), v, r)
            if relation:
                self.counts["terminal_nonzero" if terminal else "terminal_zero"] += 1
                self.equal("terminal_characteristic", terminal == 0, self.k(M) == 0,
                           v, cuts)

    def run(self, P, order, independent):
        self.equal("sample_order", P.order(), order, P)
        self.cyclic_comparison(P)
        if self.k.order() == 13:
            # The four rows printed in the manuscript. At i=8 an internal
            # coordinate vanishes, and at i=0,9 the two weights differ.
            net = ConfluentNet(self.curve, (P,))
            points = (0, 1, 4, 9)
            table = {0: (4, 12, 7), 1: (12, 9, 5), 8: (9, 4, 0), 9: (12, 10, 8)}
            for n, row in table.items():
                for j, (a, b) in enumerate(zip(points, points[1:])):
                    r = net.C(b-a, (n,)) * net.W(((a+b)*n+2,))
                    for c in points:
                        if c not in (a,b):
                            r *= net.W((c*n+1,))**2
                    self.equal("printed_example", r, self.k(row[j]), n, j)
        cuts = {3: (0, 1, 2, 3), 9: (0, 1, 4, 9),
                13: (0, 3, 8, 13), 21: (0, 5, 12, 21)}[order]
        pairs = []
        if order > 3:
            pairs.append((P, 2 * P))
            triple = ConfluentNet(self.curve, (P, 2 * P, 3 * P))
            self.change_basis(triple, ((-1, 0, 1), (-1, 2, 0)))
            self.change_basis(triple, ((-1, 0, 1), (-2, 0, 2)))
        if independent is not None:
            self.equal("order_three", independent.order(), 3, independent)
            self.equal("independent", independent in [i * P for i in range(order)],
                       False, independent)
            pairs.append((P, independent))
        for pair in pairs:
            net = ConfluentNet(self.curve, pair)
            self.change_basis(net, ((1, -1), (1, 1)))
            for v in ((0, 0), (1, 0), (-1, 0), (0, 1), (1, -1),
                      (-2, 1), (2, -1), (0, 3)):
                self.check_coordinates(net, v)
                self.telescope(net, v, cuts)
                self.telescope(net, v, (0, 1, 2, 5))
        return self.counts


def main():
    totals = Counter()
    for curve, P, order, independent in fixed_curves():
        counts = Checks(curve).run(P, order, independent)
        totals.update(counts)
        print(f"F_{curve.base_field().order()}  ord(P)={order}  "
              f"nonzero relation vectors={counts['T_relation']}  OK")
    # 若样本变化，不能悄悄丢失关键分支。
    for key in ("T_zero_image", "T_relation", "T_C_distinct_at_zero",
                "terminal_nonzero", "terminal_zero", "zero_interior_weight",
                "independent", "telescope_relation"):
        if not totals[key]:
            raise AssertionError(("未覆盖的分支", key))
    print(" ".join(f"{key}={totals[key]}" for key in sorted(totals)))
    print("PASS")


if __name__ == "__main__":
    main()
