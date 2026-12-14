// Paired power interpolation over F_(2^128).  See paired128.md.
// g++ -O3 -std=c++17 -march=native tests/paired128.cpp -o /tmp/paired128
// /tmp/paired128 --selftest
// /tmp/paired128 < table.hex
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __PCLMUL__
#include <immintrin.h>
#endif

namespace {
using F = __uint128_t;
using K = uint16_t;
using Table = std::vector<F>;
using Clock = std::chrono::steady_clock;
constexpr F N = ~F(0);
constexpr uint64_t L = 67280421310721ULL;
constexpr F S0 = N / L;
constexpr int q = 256, sizeK = q*q, degree = 2040;
constexpr F alpha0 = (F(0x638d0e9e95b5bfaeULL) << 64) | 0x37ebeb55ac13fe7bULL;
constexpr F w = (F(0x5de72d989819fdbdULL) << 64) | 0x73b5e20fc14e6bcaULL;
constexpr K tK = 16493;
static_assert(N % L == 0 && (F(1) << 64) + 1 == F(274177) * L);

void check(bool ok, const std::string& msg) {
    if (!ok) throw std::runtime_error(msg);
}
void check(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

std::string hex(F v) {
    std::string s(32,'0');
    for (int i = 31; i >= 0; --i, v >>= 4)
        s[i] = "0123456789abcdef"[v & 15];
    return s;
}

F parse_hex(const std::string& s) {
    check(!s.empty() && s.size() <= 32, "expected a hexadecimal field element");
    F v = 0;
    for (char ch : s) {
        int digit = ch >= '0' && ch <= '9' ? ch - '0' :
                    ch >= 'a' && ch <= 'f' ? ch - 'a' + 10 :
                    ch >= 'A' && ch <= 'F' ? ch - 'A' + 10 : -1;
        check(digit >= 0, "invalid hex digit");
        v = (v << 4) | unsigned(digit);
    }
    return v;
}

inline F portable(F a, F b) {
    F c = 0;
    while (b) {
        if (b & 1) c ^= a;
        a = (a << 1) ^ ((a >> 127) ? 135 : 0);
        b >>= 1;
    }
    return c;
}

#ifdef __PCLMUL__
inline __m128i vec(F a) {
    __m128i v;
    std::memcpy(&v,&a,16);
    return v;
}
inline F scalar(__m128i a) {
    F v;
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
inline F mul(F a, F b) {
    const auto x = vec(a), y = vec(b);
    return scalar(reduce_product(_mm_clmulepi64_si128(x,y,0),
                                 _mm_clmulepi64_si128(x,y,17),
                                 _mm_clmulepi64_si128(x,y,1) ^
                                 _mm_clmulepi64_si128(x,y,16)));
}
#else
inline F mul(F a, F b) { return portable(a,b); }
#endif

F power(F x, F n) {
    F y = 1;
    while (n) {
        if (n & 1) y = mul(y,x);
        x = mul(x,x);
        n >>= 1;
    }
    return y;
}

F inverse(F x) {
    if (!x) throw std::runtime_error("division by zero");
    return power(x,N-1);
}

// All vector operations are independent in each 128-bit lane.
inline void combine(F* dst, const F* base, F factor, const F* src, int len) {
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

inline void add_scaled(F* dst, F factor, const F* src, int len) {
    combine(dst,dst,factor,src,len);
}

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

// The linearized polynomial p has the 32-element kernel
// span_{F_2}{140,3,6,12,24} inside k, in the binary basis of k.
constexpr int width = 32;
using Block = std::array<F,width>;
constexpr int padded = ((degree + width) / width) * width;

struct Domain {
    Table field = Table(sizeK);
    std::vector<K> frob = std::vector<K>(sizeK);
    std::vector<K> p = std::vector<K>(sizeK);
    std::array<K,width+1> coeff{};
    std::vector<std::vector<K>> fibers = std::vector<std::vector<K>>(sizeK);
    std::vector<K> image;
    std::array<F,16> roots{};
    F alpha, x;
    K xK;
    std::vector<K> z = std::vector<K>(sizeK);
    Table base = Table(sizeK);

    K sigma(K v) const { return frob[v] ^ 1; }

    explicit Domain(F input_alpha) : alpha(input_alpha) {
        field[1] = 1;
        for (int j = 2; j < sizeK; ++j)
            field[j] = mul(field[j >> 1],w) ^ (j & 1);
        check(power(w,16) == field[45] && power(w,sizeK) == w, "invalid K embedding");
        constexpr F t = (F(0x4cf4b7439cbfbb84ULL) << 64) | 0xec7759ca3488aee1ULL;
        check(field[tK] == t && power(t,q) == t, "invalid k embedding");
        for (int j = 1; j < sizeK; j <<= 1) {
            K v = kpower(K(j),q);
            for (int i = 0; i < j; ++i) frob[j+i] = frob[i] ^ v;
        }
        F conjugate = alpha;
        for (int i = 0; i < 8; ++i) conjugate = power(conjugate,q);
        F a = mul(alpha,conjugate);
        check(a && alpha != conjugate && power(a,q) == a,
              "alpha must have degree 16 over k and alpha^(q^8+1) in k*");
        x = power(a,128);
        auto it = std::find(field.begin(),field.end(),x);
        check(it != field.end(), "missing x");
        xK = K(it - field.begin());
        F r = mul(x,inverse(alpha ^ x));
        for (F& ri : roots) {
            ri = r;
            r = power(r,q);
        }
        for (int i = 0; i < 8; ++i)
            check((roots[i] ^ 1) == roots[i+8], "incorrect reciprocal involution");
        check(power(alpha,S0) != 1, "alpha has trivial L projection");
        build_subspace();
        for (int j = 0; j < sizeK; ++j) {
            if (!j) {
                base[j] = 1;   // z = infinity, value lambda
            } else {
                z[j] = xK ^ kmul(xK,kpower(frob[j],sizeK-2));
                base[j] = mul(alpha ^ field[z[j]],alpha ^ field[frob[z[j]]]);
            }
        }
    }

    bool omega(K y) const {
        return y && ktrace(y ^ kmul(kmul(xK,xK),kpower(y,sizeK-2))) == 1;
    }

    void build_subspace() {
        coeff[1] = 1;
        int d = 1;
        for (int b : {140,3,6,12,24}) {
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
    int count = 0, paired = 0;
    Data(const Domain& domain, const Table& table) : d(domain) {
        check(table[0] && table[d.xK], "missing 0 or x sample");
        lambda = mul(mul(table[d.xK],table[d.xK]),inverse(table[0]));
        const F norm = inverse(table[d.xK]);
        for (int v = 0; v < sizeK; ++v) {
            F value = v ? table[d.z[v]] : lambda;
            if (!value) continue;
            F f = 1;
            for (F r : d.roots) f = mul(f,d.field[v] ^ r);
            ratio[v] = mul(mul(norm,value),power(f,q-1));
            ++count;
        }
        for (int v = 0; v < sizeK; ++v) {
            K u = d.sigma(K(v));
            if (ratio[v] && v != u && d.p[v] == d.p[u] && (v < u || !ratio[u])) ++paired;
            if (v <= u && ratio[v] && ratio[u] && mul(ratio[v],ratio[u]) != 1)
                throw std::runtime_error("inconsistent reciprocal samples");
        }
    }

    void shift(F h) {
        const F denominator = inverse(mul(d.alpha ^ d.x,d.alpha ^ d.x));
        for (int v = 0; v < sizeK; ++v)
            if (ratio[v]) ratio[v] = mul(ratio[v],power(mul(d.base[v],denominator),h));
    }
};

// Coefficient n = 32*m + r is the coefficient of p(X)^m X^r.
// These polynomials are monic of pairwise distinct degrees n.
struct Poly {
    Table a = Table(padded);
    int deg = -1;
};

Block at_fiber(const Poly& b, F y) {
    Block u{};
    int k = b.deg / width;
    std::copy_n(b.a.data() + k*width,width,u.data());
    while (k-- > 0) combine(u.data(),b.a.data()+k*width,y,u.data(),width);
    return u;
}

F evaluate(const Block& t, F v) {
    F r = t.back();
    for (int i = width-2; i >= 0; --i) r = mul(v,r) ^ t[i];
    return r;
}

Table monomials(const Domain& d, const Poly& b) {
    Table a(padded);
    int k = b.deg/width;
    std::copy_n(b.a.data() + k*width,width,a.data());
    int len = width;
    while (k-- > 0) {
        Table u(padded);
        std::copy_n(b.a.data() + k*width,width,u.data());
        for (int j = 1; j <= width; j <<= 1)
            add_scaled(u.data()+j,d.field[d.coeff[j]],a.data(),len);
        a.swap(u);
        len += width;
    }
    return a;
}

std::array<int,16> orders(const Domain& d, const Poly& b) {
    Table a = monomials(d,b);
    std::array<int,16> ord{};
    for (int i = 0; i < 16; ++i) {
        Table u = a;
        F r = d.roots[i];
        // Taylor translation by r, using (X+r)^(2^j) = X^(2^j) + r^(2^j).
        for (int j = 1; j < padded; j *= 2) {
            for (int k = 0; k < padded; k += 2*j)
                add_scaled(u.data()+k,r,u.data()+k+j,j);
            r = mul(r,r);
        }
        auto it = std::find_if(u.begin(),u.end(),[](F t){return t != 0;});
        check(it != u.end(),"zero polynomial");
        ord[i] = int(it-u.begin());
    }
    return ord;
}

// Kötter-style interpolation over F[Y], Y=p(X).  A fiber that is
// stable under sigma gives ordinary linear equations on the 32 values.
struct Interpolation {
    const Data& data;
    const Domain& d;
    std::array<Poly,width> rows;
    std::array<Block,width> values{};
    int dimension = degree+1;
    int tested = 0;

    explicit Interpolation(const Data& table) : data(table), d(data.d) {
        for (int i = 0; i < width; ++i) {
            rows[i].a[i] = 1;
            rows[i].deg = i;
        }
    }

    void insert(K v, K w1, F y) {
        ++tested;
        Block linear{};
        F a = 1, b = data.ratio[v];
        for (int i = 0; i < width; ++i) {
            linear[i] = a ^ b;
            a = mul(a,d.field[v]);
            b = mul(b,d.field[w1]);
        }
        int pivot = -1;
        Block delta{};
        for (int i = 0; i < width; ++i) {
            if (rows[i].deg > degree) continue;
            F t = 0;
            for (int j = 0; j < width; ++j) t ^= mul(linear[j],values[i][j]);
            delta[i] = t;
            if (t && (pivot < 0 || rows[i].deg < rows[pivot].deg)) pivot = i;
        }
        if (pivot < 0) return;
        auto& row = rows[pivot];
        const F scale = inverse(delta[pivot]);
        int len = (row.deg / width + 1)*width;
        for (int i = 0; i < width; ++i) {
            if (i == pivot || !delta[i]) continue;
            F r = mul(scale,delta[i]);
            add_scaled(rows[i].a.data(),r,row.a.data(),len);
            add_scaled(values[i].data(),r,values[pivot].data(),width);
        }
        row.deg += width;
        if (row.deg <= degree) {
            // Replace the pivot by (Y+y) times itself.
            F* r = row.a.data();
            std::copy_backward(r,r+len,r+len+width);
            std::fill_n(r,width,F(0));
            add_scaled(r,y,r+width,len);
        }
        values[pivot].fill(0);
        --dimension;
    }

    void interpolate() {
        for (K y : d.image) {
            const auto& fiber = d.fibers[y];
            if (d.p[d.sigma(fiber.front())] != y) continue;
            for (int j = 0; j < width; ++j)
                if (rows[j].deg <= degree) values[j] = at_fiber(rows[j],d.field[y]);
            for (K v : fiber) {
                K u = d.sigma(v);
                if (!data.ratio[v] || v == u || (v > u && data.ratio[u])) continue;
                insert(v,u,d.field[y]);
                if (dimension == 1) return;
            }
        }
    }

    int failed_row(const Poly& b, int& next) const {
        // During completion a failed equation is usually found almost
        // immediately. Probe new rows before building all the evaluations.
        if (dimension > 1) {
            int probes = 0;
            while (next < sizeK && probes < 32) {
                int i = next++;
                K v = K(i), u = d.sigma(v);
                if (!data.ratio[v] || d.p[v] == d.p[u]) continue;
                ++probes;
                F a = evaluate(at_fiber(b,d.field[d.p[v]]),d.field[v]);
                F c = evaluate(at_fiber(b,d.field[d.p[u]]),d.field[u]);
                if (a != mul(data.ratio[v],c)) return i;
            }
        }
        Table z(sizeK);
        for (K y : d.image) {
            Block value = at_fiber(b,d.field[y]);
            for (K v : d.fibers[y]) z[v] = evaluate(value,d.field[v]);
        }
        for (int v = 0; v < sizeK; ++v) {
            if (data.ratio[v] && z[v] != mul(data.ratio[v],z[d.sigma(K(v))])) return v;
        }
        return -1;
    }

    // Project a new equation onto the remaining
    // basis {Y^j * row_i}.  Each failed check strictly lowers the dimension.
    Table project(K v) const {
        K u = d.sigma(v);
        F y = d.field[d.p[v]], z = d.field[d.p[u]];
        Table r;
        r.reserve(dimension);
        for (const auto& row : rows) {
            if (row.deg > degree) continue;
            F a = evaluate(at_fiber(row,y),d.field[v]);
            F b = mul(data.ratio[v],evaluate(at_fiber(row,z),d.field[u]));
            for (int k = row.deg; k <= degree; k += width) {
                r.push_back(a ^ b);
                a = mul(a,y);
                b = mul(b,z);
            }
        }
        return r;
    }

    Poly lift(const Table& c) const {
        Poly b;
        int j = 0;
        for (const auto& row : rows) {
            for (int k = row.deg; k <= degree; k += width, ++j) {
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
        std::vector<Table> pivots(dimension);
        int extra = 0, next = 0;
        for (;;) {
            int j = 0;
            while (j < dimension && !pivots[j].empty()) ++j;
            check(j < dimension, "no nonzero interpolant");
            Table c(dimension);
            c[j] = 1;
            for (int k = j-1; k >= 0; --k)
                for (int i = k+1; i <= j; ++i) c[k] ^= mul(c[i],pivots[k][i]);
            Poly b = lift(c);
            const int fail = failed_row(b,next);
            if (fail < 0) {
                std::cerr << "fiber_rows=" << tested << " fiber_nullity=" << dimension
                          << " extra_rows=" << extra << " degree=" << b.deg << '\n';
                return b;
            }
            Table r = project(K(fail));
            int k = 0;
            for (; k < dimension; ++k) {
                if (!r[k]) continue;
                if (pivots[k].empty()) break;
                add_scaled(r.data()+k,r[k],pivots[k].data()+k,dimension-k);
            }
            check(k != dimension,"failed row did not reduce the kernel");
            F scale = inverse(r[k]);
            for (int i = k; i < dimension; ++i) r[i] = mul(r[i],scale);
            pivots[k].swap(r);
            ++extra;
        }
    }
};

struct Answer { uint64_t t; F lambda; };

bool verify(const Domain& d, const Table& table, F exponent, F lambda) {
    for (int v = 0; v < sizeK; ++v) {
        F value = table[v];
        if (!value) continue;
        F base = mul(d.alpha ^ d.field[v],d.alpha ^ d.field[d.frob[v]]);
        if (value != mul(lambda,power(base,exponent))) return false;
    }
    return true;
}

F subtract_mod_N(F a, F b) {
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

    F shift = 0;
    for (int round = 0; round < 2; ++round) {
        auto b = Interpolation(data).solve();
        auto ord = orders(d,b);
        F shifted = 0;
        bool valid = true;
        for (int i = 0; i < 8; ++i) {
            if (ord[i] + ord[i+8] != 255) valid = false;
            shifted |= F(ord[i]) << (8*i);
            shifted |= F(ord[i+8]) << (8*i+64);
        }
        F e = subtract_mod_N(shifted,shift);
        if (valid && e && e < N && e % S0 == 0 && verify(d,table,e,data.lambda)) {
            std::cerr << "rounds=" << round+1 << " decode_seconds="
                      << std::chrono::duration<double>(Clock::now()-started).count() << '\n';
            return {uint64_t(e/S0),data.lambda};
        }
        if (round) break;
        for (int i = 0; i < 8; ++i) {
            unsigned digit = (128u - unsigned(ord[i])) & 255;
            shift |= F(digit) << (8*i);
            shift |= F(255-digit) << (8*i+64);
        }
        data.shift(shift);
    }
    throw std::runtime_error("no scalar matches all supplied samples");
}

Table synthetic(const Domain& d, uint64_t t, F lambda, bool partial) {
    const F e = S0 * t;
    Table r(sizeK);
    for (int i = 0; i < sizeK; ++i) {
        if (partial && i != 0 && i != d.xK && !d.omega(K(i))) continue;
        F a = d.alpha ^ d.field[i];
        F b = d.alpha ^ d.field[d.frob[i]];
        r[i] = mul(lambda,power(mul(a,b),e));
    }
    return r;
}

void selftest(const Domain& d) {
    for (int i = 0; i < 128; ++i)
        for (int j = 0; j < 128; ++j)
            check(mul(F(1)<<i,F(1)<<j) == portable(F(1)<<i,F(1)<<j),
                  "wrong carryless multiplication");
    for (uint64_t divisor = 2; divisor*divisor <= L; ++divisor)
        check(L % divisor != 0,"L is not prime");
    Block a{}, b{}, c{};
    for (int i = 0; i < width; ++i) {
        a[i] = d.roots[i % 16] ^ F(i);
        b[i] = d.field[i] ^ d.alpha;
    }
    combine(c.data(),a.data(),d.alpha,b.data(),width);
    for (int i = 0; i < width; ++i)
        check(c[i] == (a[i] ^ portable(d.alpha,b[i])),"bad vector multiplication");
    F lambda = parse_hex("0fe52eff91ab8cc7f1901701ebcc95b3");
    for (uint64_t t : std::array<uint64_t,7>{4567891234567,0,1,L-1,L/2,179835471985,2893993378728}) {
        bool partial = t != 2893993378728;
        Table r = synthetic(d,t,lambda,partial);
        if (partial && d.alpha == alpha0)
            check(d.xK == 789 && std::count(r.begin(),r.end(),F(0)) == sizeK-32658,
                  "unexpected trace set");
        auto result = decode(d,r);
        check(result.t == t && result.lambda == lambda,"selftest failed");
        std::cerr << "selftest t=" << t << " ok\n";
        if (!partial) {
            r[d.z[2]] = mul(r[d.z[2]],2);
            bool rejected = false;
            try { (void)decode(d,r); }
            catch (const std::runtime_error&) { rejected = true; }
            check(rejected,"accepted a damaged table");
            std::cerr << "selftest damaged table rejected\n";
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
            else if (arg == "--alpha" && i+1 < argc) {
                std::string value = argv[++i];
                if (value.substr(0,2) == "0x" || value.substr(0,2) == "0X") value.erase(0,2);
                alpha = parse_hex(value);
            } else throw std::runtime_error("usage: paired128 [--alpha HEX] [--selftest]");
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
            check(line.size() == 32, "expected 32 hex digits in row " + std::to_string(i));
            table[i] = parse_hex(line);
        }
        check(!(std::cin >> line),"unexpected trailing input");
        const auto r = decode(d,table);
        std::cout << r.t << ' ' << hex(r.lambda) << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "paired128: " << e.what() << '\n';
        return 1;
    }
}
