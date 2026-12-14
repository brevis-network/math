// Paired power interpolation over F_(2^256).  See paired256.md.
// g++ -O3 -std=c++17 -march=native tests/paired256.cpp -o /tmp/paired256
// /tmp/paired256 --selftest
// /tmp/paired256 < table.hex
#include "field256.hpp"
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <initializer_list>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace field256;
using K = uint16_t;
using Table = std::vector<F>;
using Clock = std::chrono::steady_clock;
constexpr int q = 256, sizeK = q*q, degree = 4080;
constexpr int reduced_factor = 93;
const F alpha0 = parse("3d9b94d975e657f68e9f0108af48ddf251f38dbece4cb6a565261f24ceb56707");
const F w = parse("212a7c5c74262937ec54475141cccca0e9c6cd40f44e828de69feb653a4d2e5c");
constexpr K tK = 16493;
const U prime1 = U("59649589127497217");
const U prime2 = U("5704689200685129054721");

void check(bool ok, const std::string& msg) {
    if (!ok) throw std::runtime_error(msg);
}
void check(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

// Quadratic descent to the fixed field of the 2^128 power map.
// This uses the polynomial basis modulo T^128+T^7+T^2+T+1.
namespace sub {
using H = Half;
inline H portable(H a, H b) {
    H c = 0;
    while (b) {
        if (b & 1) c ^= a;
        a = (a << 1) ^ ((a >> 127) ? 135 : 0);
        b >>= 1;
    }
    return c;
}

#ifdef __PCLMUL__
inline __m128i vec(H a) {
    __m128i v;
    std::memcpy(&v,&a,16);
    return v;
}
inline H scalar(__m128i a) {
    H v;
    std::memcpy(&v,&a,16);
    return v;
}
inline __m128i reduce_product(__m128i lo, __m128i hi, __m128i cross) {
    lo ^= _mm_slli_si128(cross,8);
    hi ^= _mm_srli_si128(cross,8);
    const auto p = _mm_cvtsi64_si128(135);
    const auto u = _mm_clmulepi64_si128(hi,p,1);
    return lo ^ _mm_clmulepi64_si128(hi,p,0) ^ _mm_slli_si128(u,8)
              ^ _mm_clmulepi64_si128(u,p,1);
}
inline H mul(H a, H b) {
    const auto x = vec(a), y = vec(b);
    return scalar(reduce_product(_mm_clmulepi64_si128(x,y,0),
                                 _mm_clmulepi64_si128(x,y,17),
                                 _mm_clmulepi64_si128(x,y,1) ^
                                 _mm_clmulepi64_si128(x,y,16)));
}
#else
inline H mul(H a, H b) { return portable(a,b); }
#endif

H power(H x, H n) {
    H y = 1;
    while (n) {
        if (n & 1) y = mul(y,x);
        x = mul(x,x);
        n >>= 1;
    }
    return y;
}

H inverse(H x) {
    if (!x) throw std::runtime_error("division by zero");
    return power(x,~H(0)-1);
}

// All vector operations are independent in each 128-bit lane.
inline void combine(H* dst, const H* base, H factor, const H* src, int len) {
    int i = 0;
#if defined(__PCLMUL__) && defined(__VPCLMULQDQ__) && defined(__AVX512BW__)
    const auto b = _mm512_broadcast_i32x4(vec(factor));
    const auto p = _mm512_broadcast_i32x4(_mm_cvtsi64_si128(135));
    for (; i + 4 <= len; i += 4) {
        const auto a = _mm512_loadu_si512(src+i);
        const auto cross = _mm512_clmulepi64_epi128(a,b,1) ^
                           _mm512_clmulepi64_epi128(a,b,16);
        const auto lo = _mm512_clmulepi64_epi128(a,b,0) ^ _mm512_bslli_epi128(cross,8);
        const auto hi = _mm512_clmulepi64_epi128(a,b,17) ^ _mm512_bsrli_epi128(cross,8);
        const auto u = _mm512_clmulepi64_epi128(hi,p,1);
        const auto v = lo ^ _mm512_clmulepi64_epi128(hi,p,0) ^ _mm512_bslli_epi128(u,8)
                          ^ _mm512_clmulepi64_epi128(u,p,1);
        _mm512_storeu_si512(dst+i,_mm512_loadu_si512(base+i) ^ v);
    }
#endif
    for (; i < len; ++i) dst[i] = base[i] ^ mul(factor,src[i]);
}

inline void add_scaled(H* dst, H factor, const H* src, int len) {
    combine(dst,dst,factor,src,len);
}

using Vec = std::vector<H>;
struct Pair {
    H a = 0, b = 0; // a + b*u, where u^2 + u = kappa
    Pair operator^(Pair t) const { return {a ^ t.a,b ^ t.b}; }
};
inline Pair times_variable(Pair t, H v, H kappa) {
    return {mul(t.a,v) ^ mul(t.b,kappa), t.a ^ mul(t.b,v^1)};
}
inline Pair times(Pair t, Pair s, H kappa) {
    H p = mul(t.a,s.a);
    return {p ^ mul(kappa,mul(t.b,s.b)),p ^ mul(t.a ^ t.b,s.a ^ s.b)};
}

// Split z in the binary basis {eta^i, u*eta^i : 0 <= i < 128}.
// Each byte contributes one precomputed binary-linear combination.
struct Basis {
    std::vector<F> table = std::vector<F>(32*256);
    static int leading(F x) {
        for (int j = 3; j >= 0; --j) {
            uint64_t v = uint64_t((j < 2 ? x.lo : x.hi) >> (64*(j&1)));
            if (v) return 64*j + 63 - __builtin_clzll(v);
        }
        return -1;
    }
    void build(F u) {
        const F eta = parse("85f1fa48a64056aace2d270004fea1142737bcf592f3634aed01859e7bcff6bb");
        check((field256::power(eta,128) ^ field256::power(eta,7) ^ square(eta) ^ eta ^ 1) == 0,
              "invalid subfield embedding");
        std::array<F,256> piv{}, code{};
        F g = 1;
        for (int i = 0; i < 256; ++i) {
            if (i == 128) g = u;
            F z = g, c = F(1) << i;
            while (z) {
                int j = leading(z);
                if (!piv[j]) { piv[j] = z; code[j] = c; break; }
                z ^= piv[j];
                c ^= code[j];
            }
            check(bool(z),"dependent quadratic basis");
            g = field256::mul(g,eta);
        }
        for (int i = 0; i < 256; ++i) {
            F z = F(1) << i, c;
            while (z) {
                int j = leading(z);
                z ^= piv[j];
                c ^= code[j];
            }
            int start = (i/8)*256, bit = 1 << (i&7);
            for (int j = 0; j < bit; ++j) table[start+bit+j] = table[start+j] ^ c;
        }
    }
    Pair split(F z) const {
        F c;
        for (int j = 0; j < 16; ++j) {
            c ^= table[256*j + int(z.lo & 255)];
            c ^= table[256*(j+16) + int(z.hi & 255)];
            z.lo >>= 8;
            z.hi >>= 8;
        }
        return {c.lo,c.hi};
    }
    H fixed(F z) const {
        Pair v = split(z);
        check(!v.b,"expected an element of the 128-bit subfield");
        return v.a;
    }
};
} // namespace sub
using sub::H;
using sub::Pair;
using sub::Vec;
using sub::combine;
using sub::add_scaled;
using sub::times_variable;
using sub::times;

// K is represented modulo X^16 + X^5 + X^3 + X^2 + 1.
K kmul(K a, K b) {
    unsigned c = 0, v = a;
    while (b) {
        if (b & 1) c ^= v;
        v <<= 1;
        if (v >> 16) v ^= 65581;
        b >>= 1;
    }
    return K(c);
}
K kpower(K v, unsigned n) {
    K r = 1;
    while (n) {
        if (n & 1) r = kmul(r,v);
        v = kmul(v,v);
        n >>= 1;
    }
    return r;
}
K ktrace(K v) {
    K r = 0;
    for (int i = 0; i < 16; ++i) {
        r ^= v;
        v = kmul(v,v);
    }
    return r;
}

// The linearized polynomial p has the 64-element kernel
// span_{F_2}{1,12,18,32,66,130} inside k, in the binary basis of k.
constexpr int width = 64;
using Block = std::array<H,width>;
constexpr int padded = ((degree + width) / width) * width;

struct Domain {
    Table field = Table(sizeK);
    std::vector<K> frob = std::vector<K>(sizeK);
    std::vector<K> p = std::vector<K>(sizeK);
    std::array<K,width+1> coeff{};
    std::vector<std::vector<K>> fibers = std::vector<std::vector<K>>(sizeK);
    std::vector<K> image;
    std::array<F,32> roots{};
    F alpha, x;
    K xK;
    std::vector<K> z = std::vector<K>(sizeK);
    Table base = Table(sizeK);
    std::vector<unsigned char> required = std::vector<unsigned char>(sizeK);
    sub::Basis basis;
    Vec small = Vec(sizeK);
    std::array<H,32> small_roots{};
    H kappa = 0, fiber_shift = 0;

    H point(K v) const { return small[p[v]] ^ fiber_shift; }

    K sigma(K v) const { return frob[v] ^ 1; }

    explicit Domain(F input_alpha) : alpha(input_alpha) {
        field[1] = 1;
        for (int j = 2; j < sizeK; ++j)
            field[j] = mul(field[j >> 1],w) ^ (j & 1);
        check(power(w,16) == field[45] && power(w,sizeK) == w, "invalid K embedding");
        const F t = parse("339e04c21fae26860eb3b7cc1d50ed45dc8056b7e94ca2c61d4c3ed88445ae2e");
        check(field[tK] == t && power(t,q) == t, "invalid k embedding");
        for (int j = 1; j < sizeK; j <<= 1) {
            K v = kpower(K(j),q);
            for (int i = 0; i < j; ++i) frob[j+i] = frob[i] ^ v;
        }
        F conjugate = alpha;
        for (int i = 0; i < 16; ++i) conjugate = power(conjugate,q);
        F a = mul(alpha,conjugate);
        check(a && alpha != conjugate && power(a,q) == a,
              "alpha must have degree 32 over k and alpha^(q^16+1) in k*");
        x = power(a,128);
        auto it = std::find(field.begin(),field.end(),x);
        check(it != field.end(), "missing x");
        xK = K(it - field.begin());
        F r = mul(x,inverse(alpha ^ x));
        for (F& ri : roots) {
            ri = r;
            r = power(r,q);
        }
        for (int i = 0; i < 16; ++i)
            check((roots[i] ^ 1) == roots[i+16], "incorrect reciprocal involution");
        check(prime1*prime2 == L && S0*L == N,"wrong decomposition");
        F generator = power(alpha,S0);
        check(power(generator,L) == 1 && power(generator,prime1) != 1 &&
              power(generator,prime2) != 1,"alpha projection has order below L");
        build_subspace();
        // The change W=V+u sends all 32 roots into the fixed field.
        F u = roots[0];
        basis.build(u);
        kappa = basis.fixed(square(u) ^ u);
        for (int i = 0; i < 32; ++i) small_roots[i] = basis.fixed(roots[i] ^ u);
        H ws = basis.fixed(w);
        for (int i = 1; i < sizeK; ++i) small[i] = sub::mul(small[i/2],ws) ^ (i&1);
        F pu;
        for (int i = width; i >= 0; --i) pu = mul(pu,u) ^ field[coeff[i]];
        fiber_shift = basis.fixed(pu);
        // Batch the inversions in K for z(v)=x+x/v^q.
        std::vector<K> prefix(sizeK);
        K product = 1;
        for (int j = 1; j < sizeK; ++j) {
            prefix[j] = product;
            product = kmul(product,frob[j]);
        }
        K suffix = kmul(xK,kpower(product,sizeK-2));
        base[0] = 1;   // z = infinity, value lambda
        for (int j = sizeK-1; j > 0; --j) {
            z[j] = xK ^ kmul(suffix,prefix[j]);
            suffix = kmul(suffix,frob[j]);
            base[j] = mul(alpha ^ field[z[j]],alpha ^ field[frob[z[j]]]);
        }
        // z(v+1) = a/z(v). The trace is a binary linear form.
        unsigned mask = 0;
        for (int i = 0; i < 16; ++i) mask |= unsigned(ktrace(K(1 << i))) << i;
        required[0] = required[xK] = 1;
        for (int j = 2; j < sizeK; ++j)
            required[z[j]] = static_cast<unsigned char>(__builtin_parity(mask & (z[j] ^ z[j^1])));
        check(std::count(required.begin(),required.end(),1) > 8224+2, "trace set too small");
    }

    bool omega(K y) const {
        return y && ktrace(y ^ kmul(kmul(xK,xK),kpower(y,sizeK-2))) == 1;
    }

    void build_subspace() {
        coeff[1] = 1;
        int d = 1;
        for (int b : {1,12,18,32,66,130}) {
            K s = 0;
            for (int i = 7; i >= 0; --i) s = kmul(s,tK) ^ ((b >> i) & 1);
            K a = 0;
            for (int i = d; i >= 0; --i) a = kmul(a,s) ^ coeff[i];
            check(a != 0,"dependent subspace basis");
            std::array<K,width+1> next{};
            for (int i = 1; i <= d; i <<= 1) {
                next[2*i] ^= kmul(coeff[i],coeff[i]);
                next[i] ^= kmul(a,coeff[i]);
            }
            coeff = next;
            d *= 2;
        }
        for (int j = 1; j < sizeK; j <<= 1) {
            K value = 0;
            for (int i = width; i >= 0; --i) value = kmul(value,K(j)) ^ coeff[i];
            for (int i = 0; i < j; ++i) p[j+i] = p[i] ^ value;
        }
        for (int v = 0; v < sizeK; ++v) {
            if (fibers[p[v]].empty()) image.push_back(p[v]);
            fibers[p[v]].push_back(K(v));
        }
        check(image.size() == sizeK/width, "wrong subspace image size");
    }
};

struct Data {
    const Domain& d;
    F lambda;
    Table ratio = Table(sizeK);
    Table twist = Table(sizeK);
    int count = 0, paired = 0;
    Data(const Domain& domain, const Table& table) : d(domain) {
        check(table.size() == sizeK,"wrong table size");
        for (int i = 0; i < sizeK; ++i) {
            if (d.required[i] && !table[i])
                throw std::runtime_error("missing required sample " + std::to_string(i));
            if (table[i] && table[d.frob[i]] && table[i] != table[d.frob[i]])
                throw std::runtime_error("mismatched conjugate samples");
        }
        lambda = mul(square(table[d.xK]),inverse(table[0]));
        const F norm = inverse(table[d.xK]);
        for (int v = 0; v < sizeK; ++v) {
            F value = v ? table[d.z[v]] : lambda;
            if (!value) continue;
            F normalized = mul(norm,value);
            Pair b = d.basis.split(normalized);
            H norm1 = sub::mul(b.a,b.a ^ b.b) ^ sub::mul(d.kappa,sub::mul(b.b,b.b));
            check(norm1 == 1,"sample ratio outside the order-L subgroup");
            F f = 1;
            for (F r : d.roots) f = mul(f,d.field[v] ^ r);
            twist[v] = power(f,q-1);
            ratio[v] = mul(normalized,twist[v]);
            ++count;
        }
        for (int v = 0; v < sizeK; ++v) {
            K u = d.sigma(K(v));
            if (ratio[v] && v != u && d.p[v] == d.p[u] && (v < u || !ratio[u])) ++paired;
            if (v <= u && ratio[v] && ratio[u] && mul(ratio[v],ratio[u]) != 1)
                throw std::runtime_error("inconsistent reciprocal samples");
            if (!(v&1) && ratio[v] && ratio[v^1]) {
                Pair b = coefficient(K(v)), c = coefficient(K(v^1));
                check((b.a ^ b.b) == c.a && b.b == c.b,"invalid conjugate ratios");
            }
        }
    }

    Pair coefficient(K v) const { return d.basis.split(ratio[v]); }

    void shift(const U& h) {
        // All shifted digits are at least 93. Remove M(X)^93 from the
        // shifted solution before interpolating the remaining degree 1104.
        const F denominator = inverse(square(d.alpha ^ d.x));
        for (int v = 0; v < sizeK; ++v) {
            if (!ratio[v]) continue;
            F change = power(mul(d.base[v],denominator),h);
            ratio[v] = mul(mul(ratio[v],change),power(twist[v],reduced_factor));
        }
    }
};

// Coefficient n = 64*m + r is the coefficient of p(X)^m X^r.
// These polynomials are monic of pairwise distinct degrees n.
struct Poly {
    Vec a = Vec(padded);
    int deg = -1;
};

Block at_fiber(const Poly& b, H y) {
    Block u{};
    int k = b.deg / width;
    std::copy_n(b.a.data() + k*width,width,u.data());
    while (k-- > 0) combine(u.data(),b.a.data()+k*width,y,u.data(),width);
    return u;
}

Pair evaluate(const Block& t, H v, H kappa) {
    Pair r{t.back(),0};
    for (int i = width-2; i >= 0; --i)
        r = times_variable(r,v,kappa) ^ Pair{t[i],0};
    return r;
}

Vec monomials(const Domain& d, const Poly& b) {
    Vec a(padded);
    int k = b.deg/width;
    std::copy_n(b.a.data() + k*width,width,a.data());
    int len = width;
    while (k-- > 0) {
        Vec u(padded);
        std::copy_n(b.a.data() + k*width,width,u.data());
        for (int j = 1; j <= width; j <<= 1)
            add_scaled(u.data()+j,d.small[d.coeff[j]],a.data(),len);
        a.swap(u);
        len += width;
    }
    return a;
}

std::array<int,32> orders(const Domain& d, const Poly& b) {
    Vec a = monomials(d,b);
    std::array<int,32> ord{};
    for (int i = 0; i < 32; ++i) {
        Vec u = a;
        H r = d.small_roots[i];
        // Taylor translation by r, using (X+r)^(2^j) = X^(2^j) + r^(2^j).
        for (int j = 1; j < padded; j *= 2) {
            for (int k = 0; k < padded; k += 2*j)
                add_scaled(u.data()+k,r,u.data()+k+j,j);
            r = sub::mul(r,r);
        }
        auto it = std::find_if(u.begin(),u.end(),[](H t){return t != 0;});
        check(it != u.end(),"zero polynomial");
        ord[i] = int(it-u.begin());
    }
    return ord;
}

// Kötter-style interpolation over the 128-bit subfield, Y=p(X).  A fiber that is
// stable under sigma gives ordinary linear equations on the 64 values.
struct Interpolation {
    const Data& data;
    const Domain& d;
    std::array<Poly,width> rows;
    std::array<Block,width> values{};
    const int bound;
    int dimension;
    int tested = 0;

    Interpolation(const Data& table, int degree_limit)
        : data(table), d(data.d), bound(degree_limit), dimension(bound+1) {
        for (int i = 0; i < width; ++i) {
            rows[i].a[i] = 1;
            rows[i].deg = i;
        }
    }

    void insert(const Block& linear, H y) {
        ++tested;
        int pivot = -1;
        Block delta{};
        for (int i = 0; i < width; ++i) {
            if (rows[i].deg > bound) continue;
            H t = 0;
            for (int j = 0; j < width; ++j) t ^= sub::mul(linear[j],values[i][j]);
            delta[i] = t;
            if (t && (pivot < 0 || rows[i].deg < rows[pivot].deg)) pivot = i;
        }
        if (pivot < 0) return;
        auto& row = rows[pivot];
        const H unit = sub::inverse(delta[pivot]);
        int len = (row.deg / width + 1)*width;
        for (int i = 0; i < width; ++i) {
            if (i == pivot || !delta[i]) continue;
            H r = sub::mul(unit,delta[i]);
            add_scaled(rows[i].a.data(),r,row.a.data(),len);
            add_scaled(values[i].data(),r,values[pivot].data(),width);
        }
        row.deg += width;
        if (row.deg <= bound) {
            // Replace the pivot by (Y+y) times itself.
            H* r = row.a.data();
            std::copy_backward(r,r+len,r+len+width);
            std::fill_n(r,width,H(0));
            add_scaled(r,y,r+width,len);
        }
        values[pivot].fill(0);
        --dimension;
    }

    void interpolate() {
        for (K y : d.image) {
            const auto& fiber = d.fibers[y];
            if (d.p[d.sigma(fiber.front())] != y) continue;
            H p = d.small[y] ^ d.fiber_shift;
            for (int j = 0; j < width; ++j)
                if (rows[j].deg <= bound) values[j] = at_fiber(rows[j],p);
            for (K v : fiber) {
                K u = d.sigma(v);
                if (!data.ratio[v] || v == u) continue;
                // v, v+1 and their sigma images give the same two
                // subfield constraints. Keep the first supplied point.
                if ((u < v && data.ratio[u]) || ((u^1) < v && data.ratio[u^1]) ||
                    ((v^1) < v && data.ratio[v^1])) continue;
                Block a{}, b{};
                Pair l{1,0}, r = data.coefficient(v);
                for (int i = 0; i < width; ++i) {
                    a[i] = l.a ^ r.a;
                    b[i] = l.b ^ r.b;
                    l = times_variable(l,d.small[v],d.kappa);
                    r = times_variable(r,d.small[u],d.kappa);
                }
                insert(a,p);
                if (dimension == 1) return;
                insert(b,p);
                if (dimension == 1) return;
            }
        }
    }

    int failed_row(const Poly& b, int& next) const {
        // A nonzero residue gives either of two scalar rows over the subfield.
        if (dimension > 1) {
            int probes = 0;
            while (next < sizeK && probes < 32) {
                K v = K(next++), u = d.sigma(v);
                if (!data.ratio[v] || d.p[v] == d.p[u]) continue;
                ++probes;
                Pair a = evaluate(at_fiber(b,d.point(v)),d.small[v],d.kappa);
                Pair c = evaluate(at_fiber(b,d.point(u)),d.small[u],d.kappa);
                Pair r = a ^ times(data.coefficient(v),c,d.kappa);
                if (r.a || r.b) return r.a ? int(v) : int(v)+sizeK;
            }
        }
        std::vector<Pair> z(sizeK);
        for (K y : d.image) {
            Block value = at_fiber(b,d.small[y] ^ d.fiber_shift);
            for (K v : d.fibers[y]) z[v] = evaluate(value,d.small[v],d.kappa);
        }
        for (int i = 0; i < sizeK; ++i) {
            K v = K(i);
            if (!data.ratio[v]) continue;
            Pair r = z[v] ^ times(data.coefficient(v),z[d.sigma(v)],d.kappa);
            if (r.a || r.b) return r.a ? i : i+sizeK;
        }
        return -1;
    }

    // Project a failed scalar equation onto the basis {Y^j * row_i}.
    Vec project(int failure) const {
        K v = K(failure), u = d.sigma(v);
        H y = d.point(v), z = d.point(u);
        Vec r;
        r.reserve(dimension);
        for (const auto& row : rows) {
            if (row.deg > bound) continue;
            Pair left = evaluate(at_fiber(row,y),d.small[v],d.kappa);
            Pair right = evaluate(at_fiber(row,z),d.small[u],d.kappa);
            right = times(data.coefficient(v),right,d.kappa);
            H a = failure < sizeK ? left.a : left.b;
            H b = failure < sizeK ? right.a : right.b;
            for (int k = row.deg; k <= bound; k += width) {
                r.push_back(a ^ b);
                a = sub::mul(a,y);
                b = sub::mul(b,z);
            }
        }
        return r;
    }

    Poly lift(const Vec& c) const {
        Poly b;
        int j = 0;
        for (const auto& row : rows) {
            for (int k = row.deg; k <= bound; k += width, ++j) {
                if (!c[j]) continue;
                add_scaled(b.a.data()+k-row.deg,c[j],row.a.data(),row.deg+1);
                b.deg = std::max(b.deg,k);
            }
        }
        check(j == dimension && b.deg >= 0,"invalid basis dimension");
        return b;
    }

    Poly solve() {
        interpolate();
        std::vector<Vec> pivots(dimension);
        int extra = 0, next = 0;
        for (;;) {
            int j = 0;
            while (j < dimension && !pivots[j].empty()) ++j;
            check(j < dimension, "no nonzero interpolant");
            Vec c(dimension);
            c[j] = 1;
            for (int k = j-1; k >= 0; --k)
                for (int i = k+1; i <= j; ++i) c[k] ^= sub::mul(c[i],pivots[k][i]);
            Poly b = lift(c);
            const int fail = failed_row(b,next);
            if (fail < 0) {
                std::cerr << "fiber_rows=" << tested << " fiber_nullity=" << dimension
                          << " extra_rows=" << extra << " degree=" << b.deg << '\n';
                return b;
            }
            Vec r = project(fail);
            int k = 0;
            for (; k < dimension; ++k) {
                if (!r[k]) continue;
                if (pivots[k].empty()) break;
                add_scaled(r.data()+k,r[k],pivots[k].data()+k,dimension-k);
            }
            check(k != dimension,"failed row did not reduce the kernel");
            H factor = sub::inverse(r[k]);
            for (int i = k; i < dimension; ++i) r[i] = sub::mul(r[i],factor);
            pivots[k].swap(r);
            ++extra;
        }
    }
};

struct Answer { U t; F lambda; };

bool verify(const Domain& d, const Table& table, const U& exponent, F lambda) {
    for (int v = 0; v < sizeK; ++v) {
        F value = table[v];
        if (!value) continue;
        F base = mul(d.alpha ^ d.field[v],d.alpha ^ d.field[d.frob[v]]);
        if (value != mul(lambda,power(base,exponent))) return false;
    }
    return true;
}

U subtract_mod_N(U a, U b) {
    return a >= b ? a-b : N-(b-a);
}

Answer decode(const Domain& d, const Table& table) {
    const auto started = Clock::now();
    Data data(d,table);
    std::cerr << "samples=" << data.count << " paired_rows=" << data.paired
              << " x=" << d.xK << '\n';
    if (table[0] == table[d.xK]) {
        check(verify(d,table,0,data.lambda),"inconsistent constant table");
        return {0,data.lambda};
    }

    U shift = 0;
    for (int round = 0; round < 2; ++round) {
        int removed = round ? reduced_factor : 0;
        auto b = Interpolation(data,degree-32*removed).solve();
        auto ord = orders(d,b);
        for (int& digit : ord) digit += removed;
        U shifted = 0;
        bool valid = true;
        for (int i = 0; i < 16; ++i) {
            if (ord[i] + ord[i+16] != 255) valid = false;
            shifted |= U(ord[i]) << (8*i);
            shifted |= U(ord[i+16]) << (8*i+128);
        }
        U e = subtract_mod_N(shifted,shift);
        if (valid && e && e < N && e % S0 == 0 && verify(d,table,e,data.lambda)) {
            std::cerr << "rounds=" << round+1 << " decode_seconds="
                      << std::chrono::duration<double>(Clock::now()-started).count() << '\n';
            return {e/S0,data.lambda};
        }
        if (round) break;
        for (int i = 0; i < 16; ++i) {
            unsigned digit = (160u - unsigned(ord[i])) & 255;
            shift |= U(digit) << (8*i);
            shift |= U(255-digit) << (8*i+128);
        }
        data.shift(shift);
    }
    throw std::runtime_error("no scalar matches all supplied samples");
}

Table synthetic(const Domain& d, U t, F lambda, bool partial) {
    const U e = S0 * t;
    Table r(sizeK);
    for (int i = 0; i < sizeK; ++i) {
        if (partial && i != 0 && i != d.xK && !d.omega(K(i))) continue;
        F a = d.alpha ^ d.field[i];
        F b = d.alpha ^ d.field[d.frob[i]];
        r[i] = mul(lambda,power(mul(a,b),e));
    }
    return r;
}

// Lucas primality certificates for the two prime factors of L.
// The largest candidate is 73 bits, so modular products fit in U.
void certify_prime(const U& p, unsigned witness, std::initializer_list<uint64_t> factors) {
    auto powmod = [p,witness](U e) {
        U a = witness, b = 1;
        while (e) {
            if ((e & 1) != 0) b = b*a % p;
            a = a*a % p;
            e >>= 1;
        }
        return b;
    };
    check(powmod(p-1) == 1, "failed primality witness");
    U remaining = p-1;
    for (uint64_t r : factors) {
        check(r >= 2 && remaining % r == 0,"bad factor in certificate");
        for (uint64_t d = 2; d*d <= r; ++d)
            check(r % d != 0,"certificate contains composite factor");
        check(powmod((p-1)/r) != 1,"non-primitive witness");
        do { remaining /= r; } while (remaining % r == 0);
    }
    check(remaining == 1,"incomplete certificate");
}

void check_arithmetic(const Domain& d) {
    certify_prime(prime1,3,{2,116503103764643ULL});
    certify_prime(prime2,21,{2,3,5,12497,733803839347ULL});
    for (int i = 0; i < 256; ++i) {
        F a = F(1) << i;
        check(square(a) == plain(a,a),"invalid squaring");
        for (int j = 0; j < 256; ++j)
            check(mul(a,F(1) << j) == plain(a,F(1) << j),"invalid outer field product");
    }
    // Rabin's criterion for the degree-256 binary modulus.
    F half = power(F(2),U(1) << 128);
    check(power(half,U(1) << 128) == 2 && mul(half ^ 2,inverse(half ^ 2)) == 1,
          "reducible outer field modulus");
    for (int i = 0; i < 128; ++i)
        for (int j = 0; j < 128; ++j)
            check(sub::mul(H(1)<<i,H(1)<<j) == sub::portable(H(1)<<i,H(1)<<j),
                  "invalid subfield product");
    Block a{}, b{}, c{};
    for (int i = 0; i < width; ++i) {
        a[i] = d.small_roots[i % 32] ^ H(i);
        b[i] = d.small[i] ^ d.kappa;
    }
    combine(c.data(),a.data(),d.kappa,b.data(),width);
    for (int i = 0; i < width; ++i)
        check(c[i] == (a[i] ^ sub::portable(d.kappa,b[i])),"bad vector multiplication");
    for (int i = 0; i < sizeK; ++i) {
        check(d.basis.fixed(d.field[i]) == d.small[i],"incorrect K embedding");
        check(bool(d.required[i]) == (i == 0 || i == d.xK || d.omega(K(i))),
              "incorrect trace indicator");
    }
    for (int i = 0; i < 256; ++i) {
        F axis = F(1) << i;
        Pair lhs = d.basis.split(mul(axis,d.alpha));
        Pair rhs = times(d.basis.split(axis),d.basis.split(d.alpha),d.kappa);
        check(lhs.a == rhs.a && lhs.b == rhs.b,"invalid quadratic multiplication");
    }
    if (d.alpha == alpha0)
        check(d.xK == 37061 && kmul(d.xK,d.xK) == 15374 &&
              std::count(d.required.begin(),d.required.end(),1) == 32994,
              "wrong default trace set");
}

void expect_failure(const Domain& d, const Table& table) {
    try { (void)decode(d,table); }
    catch (const std::runtime_error&) { return; }
    throw std::runtime_error("accepted a damaged table");
}

void selftest(const Domain& d) {
    check_arithmetic(d);
    F lambda = parse("eef1109e6d68fa3da076ce59a74e48770fe52eff91ab8cc7f1901701ebcc95b3");
    const U sample("113456789012345678901234567890123456789");
    const std::array<U,7> cases{sample,0,1,L-1,L/2,prime1,prime2};
    for (const U& t : cases) {
        bool partial = t != L/2;
        Table r = synthetic(d,t,lambda,partial);
        auto result = decode(d,r);
        check(result.t == t && result.lambda == lambda,"selftest failed");
        std::cerr << "selftest t=" << t << " ok\n";
        if (t == sample) {
            // Also test an inconsistent orbit whose four entries still
            // satisfy the norm and both conjugation checks.
            K v = 2;
            while (!r[d.z[v]]) ++v;
            K z = d.z[v], zz = d.z[v^1];
            F keep = r[z];
            r[z] = 0;
            expect_failure(d,r);
            r[z] = mul(keep,2);
            expect_failure(d,r);
            F factor = power(d.alpha,S0);
            r[z] = r[d.frob[z]] = mul(keep,factor);
            r[zz] = r[d.frob[zz]] = mul(r[zz],inverse(factor));
            expect_failure(d,r);
            std::cerr << "selftest damaged tables rejected\n";
        }
        lambda = mul(lambda,d.alpha);
    }
}
} // namespace

int main(int argc, char** argv) {
    try {
        bool test = false;
        F alpha = alpha0;
        for (int i = 1; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--selftest") test = true;
            else if (arg == "--alpha" && i+1 < argc) alpha = parse(argv[++i]);
            else throw std::runtime_error("usage: paired256 [--alpha HEX] [--selftest]");
        }
        Domain d(alpha);
        if (test) {
            selftest(d);
            return 0;
        }
        std::ios::sync_with_stdio(false);
        std::cin.tie(nullptr);
        Table table(sizeK);
        std::string line;
        for (int i = 0; i < sizeK; ++i) {
            check(bool(std::getline(std::cin,line)),"missing table row " + std::to_string(i));
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.size() != 64 || line[1] == 'x' || line[1] == 'X')
                throw std::runtime_error("expected 64 hex digits in row " + std::to_string(i));
            table[i] = parse(line);
        }
        check(!(std::cin >> line),"unexpected trailing input");
        const auto r = decode(d,table);
        std::cout << r.t << ' ' << hexout(r.lambda) << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "paired256: " << e.what() << '\n';
        return 1;
    }
}
