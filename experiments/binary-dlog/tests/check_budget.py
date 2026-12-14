"""Check the analytic exponents, rank allowances and storage for the adaptive construction.

All asserted inequalities use exact rationals, including the bracketing of sqrt(13).
No floating point quantity enters the tests. Run python3 -BS tests/check_budget.py.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt


def mm(a, b, c):
    a, b, c = sorted(map(Q, (a, b, c)), reverse=True)
    assert c > 0
    return a + b + max(0, (a+b)*c-a*b)**2 / (4*a*b*c)


def per_column(w, delta, x, y, z):
    w, delta, x, y, z = map(Q, (w, delta, x, y, z))
    assert x+y+z == 1 and min(x, y, z) > 0 and 3*x/2 < w
    dims = w-3*x/2, y, z+delta
    total = 3*x/2 + mm(*dims)
    assert total >= max(1+x/2+delta, w+y, w+z+delta)
    return total-delta


def interval_costs(a):
    eta = Q(".774")
    d = a/2
    assert Q(".6764") <= a <= Q(".67648")
    assert 2*a < 2 and a*(3-eta) < 2 and a*(1+eta) < 2
    assert a/3 <= 4-a and 5*a/4 <= 1
    assert 6+7*a/2 < Q("8.37")
    assert mm(2, 2, 1) == 4
    # Independent counts from b=c/t, U=t^eta, sum lambda<=n^.5 and
    # sum lambda*w<=t on compact branches. Suppress logarithms.
    b, u = 4-a, a*eta
    local = (a-u) + (b+u)*Q(9, 4) + 2*u/3 + Q(1, 2)
    tests = (a-u) + b*Q(9, 4) + 2*u + a
    top = b*Q(9, 4) + a + (2*a-u) + a
    extension = 9+Q(5, 6)*a
    assert local == Q("9.5")+a*(Q(23, 12)*eta-Q(5, 4)) < Q("9.658")
    assert tests == 9+a*(eta-Q(1, 4)) < Q("9.355")
    assert top == 9+a*(Q(7, 4)-eta) < Q("9.6603")
    assert extension < Q("9.564")
    assert max(local, tests, top, extension) < 10-d
    memory = [2*(b+u)+2*u/3+Q(1, 2), 2*(b+u)+a,
              8+a, 8+Q(2, 3)*a+d, 8+Q(1, 2)]
    assert max(memory) < Q('8.8')
    assert (2*b+a)+(2+d) == 10-d
    assert 2*(4-d) == 2*b+a
    return local, tests, top, extension, max(memory)


def verify_constants():
    assert mm(8, 8, 7) == 16+Q(9, 7)
    assert mm(4, 4, "3.5")+1 == 9+4*Q(9, 56) == Q(135, 14)
    assert mm(4, 4, 4) == 9
    high = Q("2.15")+Q(".5")+mm("3.5", "3.5", "1.85")
    assert high == Q("9.65")+Q(".1")**2/Q("1.85") < Q("9.656")
    low = per_column("1.34", ".25", ".80", ".19", ".01")
    assert low == Q(60804, 43225) > Q("1.34")+Q(1, 16)
    assert 4+4*low < Q("9.627")
    assert 4*low+2 < 9
    d = Q(".3382")
    assert Q(".4154") < (2-d)/4
    e = per_column(1, ".4154", ".459", ".478", ".063")
    assert e == Q(8877880545249, 7123232480000)
    assert 4+4*e+2*d < Q("9.661712") < 10-d
    print("Explicit branches", high, 4+4*low)
    print("Mixed products", 4+4*e+2*d, "overall", 10-d)
    for a in (Q(".6764"), Q(".67648")):
        times = interval_costs(a)
        print("a =", a, "local, tests, top, extension, space =", " ".join(map(str, times)))


def verify_panels():
    sigma, gamma = Q(1, 40), Q(".519")
    r, h = 4-sigma, 3+gamma
    rho, w = 4/r, h/r
    eps = mm(rho, 1, w)-rho-1
    assert sigma < gamma and h+sigma < r and 0 < w < 1 < rho and eps > 0
    assert 1+gamma+(4-gamma)*Q(9, 4) < Q("9.36")
    assert 9+gamma+sigma == Q("9.544")
    product = 1+2*sigma+mm(4, r, 4-gamma)
    elimination = 1+sigma+mm(4, r, h)
    assert product < Q("9.66045") and elimination == 9+r*eps < Q("9.66112")
    assert 5+(h+sigma)*Q(5, 4) < Q("9.44")
    assert 8+gamma < Q("8.8") and 9-gamma < Q("8.8")
    assert 4+r+1 == 8+1-sigma == Q("8.975")
    assert Q("9.66112") < Q("9.6617")
    print("Panel expansion, elimination and storage", product, elimination, 4+r+1)

    alpha = Q(".33823636519666258943")
    delta, u = (2-alpha)/4, Q(".31150891423856")
    x = 2*(1-u)/3
    y = (1-x+delta)/2
    z = y-delta
    time = 4+4*per_column(1, delta, x, y, z)+2*alpha
    assert time < 10-alpha == Q("9.66176363480333741057")
    print("Fixed rational near the limit", 10-alpha)


def verify_condensed():
    omega, eta = Q(9, 4), Q(".774")
    gain = 10*omega-mm(10, 10, 9)
    r, short, split = Q(18, 31), Q(7, 15), Q(4, 15)
    assert gain == Q(13, 18) and r == 1-r*gain
    assert 0 < short < Q(1, 2) < r < 1 and (2+r)*eta < 2
    peak = 1-split
    slower = 1-short*gain+split
    assert peak == short+split == Q(11, 15) and slower == Q(251, 270)
    assert Q(135, 14) == mm(4, 4, Q(7, 2))+1 < Q("9.6617")
    assert 4+Q(7, 2)+2 == 4+4*(omega-2)+Q(9, 2) == Q("9.5")
    assert 4+Q(7, 2)+1 == 8+Q(1, 2) == Q("8.5")
    assert 4*Q(60804, 43225)+2 < Q("8.5")
    for a in (Q(".6764"), Q(".67648")):
        b, u = 4-a, a*eta
        assert 10*r*a < 4 and 10*r*u < b+u
        local = 2*(b+u)+r*u+Q(1, 2)
        right = 8+a*r
        extension = 8+a*peak
        assert max(local, right, extension) < Q("8.5")
        assert 9+slower*a < Q("9.63")
        print("Condensed a =", a, "local, right, extension space and merge time",
              local, right, extension, 9+slower*a)
    alpha = Q(".33823636519666258943")
    delta, u = (2-alpha)/4, Q(".31150891423856")
    x = 2*(1-u)/3
    y = (1-x+delta)/2
    e = per_column(1, delta, x, y, y-delta)
    assert 4*e+(2-alpha)+1 < Q("8.5")
    print("Condensed peak space", Q("8.5"))


def verify_projector():
    tau = Q(".486")
    gamma = 1-tau
    sigma = gamma-tau
    omega = Q(9, 4)
    assert sigma == Q(".028") and gamma-2*tau < -sigma
    assert 2*gamma-2*tau < tau and gamma-sigma == 1-gamma == tau
    for d, width, repeats in ((tau, 2*tau, 0), (gamma, Q(1), sigma)):
        assert 4+(4-d)+width <= 8+tau
        assert 4+4+d-repeats <= 8+tau
        assert 1+d+(4-d)*omega <= Q("9.3925")
        assert 9+d+repeats <= Q("9.542")
    a1 = 1+mm(4, 4, 4-tau)
    a2 = 1+sigma+mm(4, 4, 4-gamma)
    assert a1 < Q("9.65231") and a2 < Q("9.66145") < Q("9.6617")
    assert 9+tau+sigma == 9+gamma == Q("9.514")
    p = Q("1.864")
    theta = p/(4-tau)
    assert 0 < theta < 1 and 1+mm(1, 1, theta)-2-theta > 0
    high = 4-p+tau+mm(4-tau, 4-tau, p)
    assert high == 8-p+(4-tau)*(mm(1, 1, theta)-1) < Q("9.65615")
    w = Q("1.345")
    assert (4-tau+p)/4 < w
    e = per_column(w, ".25", ".8", ".19", ".01")
    assert w+Q(1, 16) < e == Q(16145609, 11460800)
    assert 4+4*e < Q("9.636") and 4*e+2 < 8+tau
    r, split = Q(".435"), Q(".282")
    a = Q(".67648")
    assert 0 < r < Q(1, 2) and 18*a/31 < tau
    assert max(1-split, split+r)*a == Q(".48571264") < tau
    merge = 9+a*(1+split-r*Q(13, 18))
    assert 9+a*(1-split) < merge < Q("9.655")
    print("Projector dense, grouped, explicit, merge costs and peak space",
          a1, a2, high, 4+4*e, merge, 8+tau)


def verify_limit():
    # Decreasing d as a function of sqrt(13), bracketed by adjacent rationals.
    scale = 10**48
    base = isqrt(13*scale**2)
    assert base**2 < 13*scale**2 < (base+1)**2
    values = []
    for r in (Q(base, scale), Q(base+1, scale)):
        d = (24+10*(5-r))/(108+3*(5-r))
        assert Q(".3382") < d < Q(".33824")
        delta = (2-d)/4
        u = (1+3*delta)/(2*r)
        x = 2*(1-u)/3
        y = (1-x+delta)/2
        z = y-delta
        assert Q(".311") < u < Q(".312") and Q(".478") < y < Q(".479")
        assert y/2 < u < y and z > 0
        e = Q(4, 3)-(5-r)*(1+3*delta)/36
        # Polynomial identity before taking r^2=13.
        assert per_column(1, delta, x, y, z)-e == (1+3*delta)*(13-r*r)/(72*r)
        assert 4+4*e+2*d == 10-d
        values.append(10-d)
    assert Q("9.66176363480333741056") < values[0] < values[1] < Q("9.66176363480333741057")
    print("Strict bracket for the limiting exponent (9.66176363480333741056, 9.66176363480333741057)")


def verify_trees():
    count = 0
    for size in [*range(1, 129), 255, 511, 1024, 2047, 8192]:
        for w in (1, 3, size, 2*size):
            b = 4*size**2+1
            # Round the number of trials up to an integer multiple of U*w.
            trials = 16*size*w*size.bit_length()

            @lru_cache(None)
            def allowance(length, b=b, trials=trials):
                if length == 1:
                    return 0
                left = length//2
                extra = 2*b*length*(length+1)//trials
                return 2*(allowance(left)+allowance(length-left)) + extra

            assert allowance(size)*w <= b*size
            count += 1
    prefixes = 0
    for bits in range(16):
        root = 1 << bits
        # Divide the budgets by b. Start at k=c with initial allowance b.
        h = [1]
        for j in range(1, root+1):
            step = j & -j
            g = root//step
            h.append(2*(h[j-step]+1)+g)
            assert h[j] <= j+1+3*root*j.bit_count()
            assert min(Q(root**2,g), g*Q(2**((4*bits+2)//3)))**6 <= 64*root**10
            prefixes += 1
    print(count, "binary trees and", prefixes, "extension prefixes checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    verify_constants()
    verify_panels()
    verify_condensed()
    verify_projector()
    verify_limit()
    verify_trees()
