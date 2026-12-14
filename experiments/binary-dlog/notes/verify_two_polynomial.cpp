// End-to-end finite test of the two-polynomial recovery theorem.
// g++ -O3 -std=c++17 -mpclmul notes/verify_two_polynomial.cpp -o /tmp/verify_two_polynomial
// /tmp/verify_two_polynomial
// Omitting -mpclmul selects portable binary multiplication.
//
// Add -DEXAMPLE4 to test d=4, s=256 with the exact two-system decoder.
// Add -DCHECK_MINIMUM to verify the paper's minimum-degree formulation.
// Add -DEXAMPLE8 for d=8, s=256 and parameters from the accompanying
// Sage verification of an elliptic orbit.  The test uses
// synthetic tables with an unknown common multiplier.  No Hecke step.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef __PCLMUL__
#include <wmmintrin.h>
#endif

#ifdef EXAMPLE8
using Field = __uint128_t;
using Wide = __uint128_t;
constexpr int d = 8, k = 8, s = 1 << k, q = s*s, m = d*2*k;
constexpr Field M = ~Field(0);
constexpr Field g = 2;  // a in F_2[a]/(a^128+a^7+a^2+a+1)
constexpr Field low = 135;
std::ostream &operator<<(std::ostream &os, Field a) {
    if (a >= 10) os << (a/10);
    return os << char('0'+a%10);
}
#elif defined(EXAMPLE4)
using Field = uint64_t;
using Wide = __uint128_t;
constexpr int d = 4, k = 8, s = 1 << k, q = s*s, m = d*2*k;
constexpr Field M = ~Field(0);
constexpr Field g = 2;  // a in F_2[a]/(a^64+a^4+a^3+a+1)
constexpr Field low = 27;
#else
using Field = uint32_t;
using Wide = uint64_t;
constexpr int d = 2, k = 7, s = 1 << k, q = s*s, m = d*2*k;
constexpr Field M = (Field(1) << m) - 1;
constexpr Field g = 7;  // a^2+a+1 in F_2[a]/(a^28+a+1)
constexpr Field low = 3;
#endif
constexpr int bound = d*s;
using Polynomial = std::array<Field,bound+1>;
constexpr int variables = 2*bound+1;
using Row = std::array<Field, variables+1>;

inline Field mul_portable(Field x, Field y) {
    Field out = 0;
    while (y) {
        if (y & 1) out ^= x;
        bool carry = x >> (m-1);
        x = (x << 1) & M;
        if (carry) x ^= low;
        y >>= 1;
    }
    return out;
}

inline Field mul(Field x, Field y) {
#ifdef __PCLMUL__
#ifdef EXAMPLE8
    __m128i a,b;
    __builtin_memcpy(&a,&x,sizeof(a));
    __builtin_memcpy(&b,&y,sizeof(b));
    const auto lo = _mm_clmulepi64_si128(a,b,0);
    const auto hi = _mm_clmulepi64_si128(a,b,17);
    const auto cross = _mm_xor_si128(_mm_clmulepi64_si128(a,b,1),
                                    _mm_clmulepi64_si128(a,b,16));
    const auto l = _mm_xor_si128(lo,_mm_slli_si128(cross,8));
    const auto h = _mm_xor_si128(hi,_mm_srli_si128(cross,8));
    const auto f = _mm_cvtsi64_si128(low);
    const auto c0 = _mm_clmulepi64_si128(h,f,0);
    const auto c1 = _mm_clmulepi64_si128(h,f,1);
    const auto c2 = _mm_clmulepi64_si128(c1,f,1);
    const auto out = _mm_xor_si128(_mm_xor_si128(l,c0),
                           _mm_xor_si128(_mm_slli_si128(c1,8),c2));
    Field value;
    __builtin_memcpy(&value,&out,sizeof(out));
    return value;
#elif defined(EXAMPLE4)
    auto w = _mm_clmulepi64_si128(_mm_cvtsi64_si128(x),_mm_cvtsi64_si128(y),0);
    auto l = _mm_cvtsi64_si128(low);
    auto u = _mm_clmulepi64_si128(w,l,1);
    auto v = _mm_clmulepi64_si128(u,l,1);
    return _mm_cvtsi128_si64(_mm_xor_si128(w,_mm_xor_si128(u,v)));
#else
    auto w = _mm_clmulepi64_si128(_mm_cvtsi32_si128(x),_mm_cvtsi32_si128(y),0);
    Wide v = static_cast<Wide>(_mm_cvtsi128_si64(w));
    const Wide h = v >> m;
    return (v ^ h ^ (h << 1)) & M;
#endif
#else
    return mul_portable(x,y);
#endif
}

Field power(Field x, Wide n) {
    Field y = 1;
    while (n) {
        if (n & 1) y = mul(x,y);
        x = mul(x,x);
        n >>= 1;
    }
    return y;
}

Field inverse(Field x) {
    assert(x);
    return power(x,M-1);
}

Field trace(Field x) {
    Field y = x;
    for (int i = 1; i < 2*k; ++i) y = mul(y,y)^x;
    assert(y <= 1);
    return y;
}

void field_checks() {
    // Showing that g has order M also verifies the field model.
    Field n = M;
#ifdef EXAMPLE8
    for (Field j : {3ULL,5ULL,17ULL,257ULL,641ULL,65537ULL,274177ULL,
                    6700417ULL,67280421310721ULL}) {
        assert(n%j == 0 && power(g,M/j) != 1);
        n /= j;
    }
    assert(n == 1);
#else
    for (Field j = 2; j <= n; ++j) {
        if (n % j) continue;
        assert(power(g,M/j) != 1);
        do { n /= j; } while (n % j == 0);
    }
#endif
    assert(power(g,M) == 1);
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            assert(mul(Field(1)<<i,Field(1)<<j) ==
                   mul_portable(Field(1)<<i,Field(1)<<j));
}

Field evaluate(const Polynomial &p, Field x) {
    Field y = 0;
    for (int j = bound; j >= 0; --j) y = mul(y,x)^p[j];
    return y;
}

int vanishing_order(Polynomial p, Field x) {
    assert(x && std::any_of(p.begin(),p.end(),[](Field a){return a!=0;}));
    int order = 0;
    while (true) {
        Field h = 0;
        for (int j = bound; j >= 0; --j) {
            Field next = mul(h,x)^p[j];
            p[j] = h;
            h = next;
        }
        if (h != 0) return order;
        ++order;
        assert(order <= bound);
    }
}

struct Point {
    Field z, zs, y;
};

struct Solution {
    Polynomial D{}, A{};
    bool fits(const Point &p) const {
        return evaluate(D,p.zs) == mul(p.y,evaluate(A,p.z));
    }
};

struct LinearSystem {
    std::vector<Row> pivots = std::vector<Row>(variables);
    int rank = 0;

    void insert(const Point &p) {
        Row r{};
        r[0] = p.zs;
        r[bound] = p.y;
        for (int j = 1; j < bound; ++j)
            r[j] = mul(r[j-1],p.zs);
        for (int j = 1; j <= bound; ++j)
            r[bound+j] = mul(r[bound+j-1],p.z);
        r[variables] = 1;
        for (int i = 0; i < variables; ++i) {
            Field c = r[i];
            if (!c) continue;
            auto &b = pivots[i];
            if (b[i]) {
                for (int j = i; j <= variables; ++j)
                    r[j] ^= mul(c,b[j]);
            } else {
                const Field u = inverse(c);
                for (int j = i; j <= variables; ++j) b[j] = mul(u,r[j]);
                ++rank;
                return;
            }
        }
        assert(!r[variables]);
    }

    Solution solve(Field free_seed, int one_free = -1) const {
        Row x{};
        x[variables] = 1;
        for (int i = variables-1; i >= 0; --i) {
            if (pivots[i][i]) {
                for (int j = i+1; j <= variables; ++j)
                    x[i] ^= mul(pivots[i][j],x[j]);
            } else {
                x[i] = (i == one_free ? 1 : free_seed);
                free_seed = mul(free_seed,g);
            }
        }
        Solution z;
        z.D[0] = 1;
        std::copy_n(x.begin(),bound,z.D.begin()+1);
        std::copy_n(x.begin()+bound,bound+1,z.A.begin());
        return z;
    }
};

// Return a particular solution and optionally a spanning family of
// affine solutions.  Each free direction is represented by its sum with
// the solution obtained by setting all free variables to zero.
std::vector<Solution> solve_table(const std::vector<Point> &tab, Field seed,
                                  bool whole_space, int &rank) {
    LinearSystem sys;
    const size_t first = std::min(tab.size(),size_t(variables+8));
    for (size_t i = 0; i < first; ++i) sys.insert(tab[i]);
    while (true) {
        std::vector<Solution> family{sys.solve(whole_space ? 0 : seed)};
        if (whole_space)
            for (int j = 0; j < variables; ++j)
                if (!sys.pivots[j][j]) family.push_back(sys.solve(0,j));
        int before = sys.rank;
        for (const auto &f : family) {
            auto it = std::find_if(tab.begin(), tab.end(),
                                   [&](const Point &p){return !f.fits(p);});
            if (it != tab.end()) {
                sys.insert(*it);
                assert(sys.rank == before+1);
                break;
            }
        }
        if (before == sys.rank) {
            rank = sys.rank;
            return family;
        }
    }
}

#ifdef CHECK_MINIMUM
// Minimize deg D over the affine space by eliminating coefficients
// in descending order.  This checks the alternative basis choice used
// in paper/interpolation.tex independently of the gcd rule below.
Solution minimum_D(const std::vector<Solution> &family) {
    Solution current = family.front();
    auto subtract = [](Solution &v, const Solution &w, Field a) {
        for (int i = 0; i <= bound; ++i) {
            v.D[i] ^= mul(w.D[i],a);
            v.A[i] ^= mul(w.A[i],a);
        }
    };
    std::vector<Solution> dirs(family.begin()+1,family.end());
    for (auto &v : dirs) subtract(v,current,1);
    for (int i = bound; i > 0 && !dirs.empty(); --i) {
        auto it = std::find_if(dirs.begin(),dirs.end(),
                               [&](const Solution &v){return v.D[i]!=0;});
        if (it == dirs.end()) continue;
        std::iter_swap(it,dirs.end()-1);
        Solution pivot = dirs.back();
        dirs.pop_back();
        Field a = inverse(pivot.D[i]);
        subtract(current,pivot,mul(a,current.D[i]));
        for (auto &v : dirs) subtract(v,pivot,mul(a,v.D[i]));
    }
    assert(dirs.empty() && current.D[0] == 1);
    return current;
}
#endif

// First solve for an arbitrary pair, then for the centered family.
// Taking minimum root orders among the spanning family is equivalent
// to evaluating the orders of the componentwise gcd.
Field exact_decode(Field beta, std::vector<Point> tab, Field seed,
                   int &first_rank, int &second_rank, Field &shift) {
    const auto f = solve_table(tab,seed,false,first_rank).front();
    Field z = beta;
    shift = 0;
    for (int i = 0; i < d; ++i) {
        const int nu = vanishing_order(f.D,inverse(power(z,s)));
        const int mu = vanishing_order(f.A,inverse(z));
        int r = (s/2 + s - nu%s)%s;
        int t = (s/2 + mu + 1)%s;
        shift |= Field(r*s+t) << (2*k*i);
        z = power(z,q);
    }
    for (auto &p : tab) p.y = mul(p.y,power(1 ^ mul(beta,p.z),shift));
    auto all = solve_table(tab,0,true,second_rank);
#ifdef CHECK_MINIMUM
    const auto minimal = minimum_D(all);
    for (const auto &p : tab) assert(minimal.fits(p));
#endif
    z = beta;
    Field value = 0;
    for (int i = 0; i < d; ++i) {
        int nu = bound+1, mu = bound+1;
        for (const auto &w : all) {
            nu = std::min(nu,vanishing_order(w.D,inverse(power(z,s))));
            mu = std::min(mu,vanishing_order(w.A,inverse(z)));
        }
#ifdef CHECK_MINIMUM
        assert(nu == vanishing_order(minimal.D,inverse(power(z,s))));
        assert(mu == vanishing_order(minimal.A,inverse(z)));
#endif
        int a = nu - 1;
        int b = s - mu;
        assert(s/2-4*d-4 <= a && a <= s/2+1);
        assert(s/2 <= b && b <= s/2+4*d+5);
        value |= Field(a*s+b) << (2*k*i);
        z = power(z,q);
    }
    return value>=shift ? value-shift : M-(shift-value);
}

#if !defined(EXAMPLE4) && !defined(EXAMPLE8)
struct Report {
    int min_rank = variables, max_rank = 0;
    std::array<int,m> estimates{};
};

Field decode(Field beta, std::vector<Point> tab, Field seed, Report &report) {
    // x and lambda are not parameters of this function.
    for (int j = 0; j < 2*k; ++j) {
        int rank;
        auto f = solve_table(tab,seed,false,rank).front();
        report.min_rank = std::min(report.min_rank,rank);
        report.max_rank = std::max(report.max_rank,rank);
        Field z = beta;
        for (int i = 0; i < d; ++i) {
            const int h = j+2*k*(d-1-i);
            int nu = vanishing_order(f.D,inverse(power(z,s)));
            report.estimates[h] = nu % s;
            z = power(z,q);
        }
        for (auto &p : tab) p.y = mul(p.y,p.y);
    }

    // Reconstruct a fraction on the circle and round to the nearest
    // multiple of 1/M.  The final multiplication uses 128-bit integers.
    Wide num = report.estimates[0], den = s;
    for (int h = m-1; h >= 0; --h) {
        Wide aim = report.estimates[h]*(2*den/s);
        auto distance = [&](Wide v) {
            Wide a = (v+2*den-aim)%(2*den);
            return std::min(a,2*den-a);
        };
        assert(distance(num) != distance(num+den));
        if (distance(num+den) < distance(num)) num += den;
        den *= 2;
    }
    return static_cast<Field>(((static_cast<__uint128_t>(num)*M+den/2)/den)%M);
}

#endif

void check(Field x, Field lambda, Field beta, Field c, Field eta, Field seed) {
    Field t = power(g,M/(q-1));
    assert(power(beta,Wide(1)<<(m/2)) != beta && power(c,q) == c);
    assert(lambda && x < M);
    std::vector<Point> tab;
    Field z = 1;
    for (int i = 0; i < q-1; ++i, z = mul(z,t)) {
        if (!(eta ^ trace(z ^ mul(c,inverse(z))))) continue;
        Field y = mul(lambda,power(1 ^ mul(beta,z),x));
        tab.push_back({z,power(z,s),y});
    }
    int rank1 = 0, rank2 = 0;
    Field shift;
    Field recovered = exact_decode(beta,tab,seed,rank1,rank2,shift);
    std::cout << "two systems, ranks=" << rank1 << "," << rank2
              << " shift=" << shift << " x=" << x
              << " recovered=" << recovered << std::endl;
    assert(recovered == x);
#if !defined(EXAMPLE4) && !defined(EXAMPLE8)
    Report report;
    Field y = decode(beta,tab,seed,report);
    int max_error = 0;
    for (int h = 0; h < m; ++h) {
        int top = (static_cast<Wide>(x) << h) % M / ((M+1)/s);
        int err = (report.estimates[h] + s - top) % s;
        max_error = std::max(max_error,err);
        assert(err <= 4*d+4);
    }
    std::cout << "eta=" << eta << " rows=" << tab.size()
              << " ranks=" << report.min_rank << ".." << report.max_rank
              << " max_error=" << max_error
              << " x=" << x << " recovered=" << y << std::endl;
    assert(x == y);
#else
    std::cout << "eta=" << eta << " rows=" << tab.size() << std::endl;
#endif
}

int main() {
    field_checks();
    std::cout << "s=" << s << " q=" << q << " d=" << d
              << " unknowns=" << variables << std::endl;
    const Field t = power(g,M/(q-1));
#ifdef EXAMPLE8
    // A genuine order-eight Lang orbit over F_65536. The input is the
    // norm exponent 7*(2^128-1)/(2^4-1), with a hidden multiplier.
    const Field beta = (Field(0xed189e72e31a85c3ULL)<<64) | 0x7983586ab1ac6bbdULL;
    const Field c = power(t,129);
    assert(mul(power(beta,Field(1)<<64),beta) == inverse(c));
    check((M/15)*7,0x3F8925DAULL,beta,c,0,0x134135);
#elif defined(EXAMPLE4)
    // This choice gives beta^(q^2+1)=t and c=t^(-1), as occurs for
    // alpha=1/beta with alpha^(q^2)=c/alpha.
    check(0xDCBA194720FC1234ULL,0x328547ULL,power(g,q+1),inverse(t),0,0x3435);
#else
    check(0x7345ABC,0x1067F21,g,power(t,7),1,0x3421);
    check(M-1,g,power(g,17),power(t,19),0,0x12451);
    check(0,0x501,g,power(t,19),0,0);
    check(1,1,power(g,9),1,1,0x14351);
    check((M-1)/2,0x54DCA,power(g,127),power(t,53),1,9);
#endif
    return 0;
}
