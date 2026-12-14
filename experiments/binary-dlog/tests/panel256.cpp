// Exact blocked elimination over Z/(2^128+1). See panel256.md.
// g++ -O3 -std=c++17 -march=native -fopenmp tests/panel256.cpp -o panel256
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
#include <omp.h>
#if defined(__AVX512IFMA__) && !defined(PANEL256_PORTABLE)
#include <immintrin.h>
#define USE_IFMA 1
#else
#define USE_IFMA 0
#endif

namespace {
using boost::multiprecision::cpp_int;
using I = __int128_t;
using U = uint64_t;
using Clock = std::chrono::steady_clock;
const cpp_int L = (cpp_int(1) << 128) + 1;
const cpp_int P("59649589127497217");
const cpp_int Q("5704689200685129054721");
constexpr U B = U(1) << 43, M = B - 1, H = B / 2, T = H - 1;
constexpr int panel = 128;

void require(bool condition, const char* text) {
    if (!condition) throw std::runtime_error(text);
}

struct Z {
    U a = 0, b = 0, c = 0;
    bool zero() const { return !(a | b | c); }
    bool operator==(Z y) const { return a == y.a && b == y.b && c == y.c; }
};
const Z minus_one{0, 0, H};

inline Z decode(U lo, U hi) {
    return {lo & M, (lo >> 43) | ((hi << 21) & M), hi >> 22};
}

cpp_int number(Z x) {
    return ((cpp_int(x.c) << 43) + x.b << 43) + x.a;
}

cpp_int mod(cpp_int x, const cpp_int& m) {
    x %= m;
    if (x < 0) x += m;
    return x;
}

Z encode(cpp_int x) {
    x = mod(x, L);
    return {static_cast<U>(x & M), static_cast<U>((x >> 43) & M),
            static_cast<U>(x >> 86)};
}

// A whole dot product fits in three signed 128-bit accumulators. Propagate
// carries twice, then canonicalize the possible representatives of -1.
inline Z normalize(I a, I b, I c) {
    for (int pass = 0; pass < 3; ++pass) {
        b += a >> 43;
        a &= M;
        c += b >> 43;
        b &= M;
        a -= c >> 42;
        c &= T;
    }
    if (a < 0 || a >= B) return minus_one;
    return {U(a), U(b), U(c)};
}

struct Dot {
    I a = 0, b = 0, c = 0;
    inline void add(Z x, Z y) {
        // B^3 = -2 in the coefficient ring.
        a += I(x.a)*y.a - 2*(I(x.b)*y.c + I(x.c)*y.b);
        b += I(x.a)*y.b + I(x.b)*y.a - 2*I(x.c)*y.c;
        c += I(x.a)*y.c + I(x.b)*y.b + I(x.c)*y.a;
    }
    inline Z subtract_from(Z x) const {
        return normalize(x.a - a, x.b - b, x.c - c);
    }
};

inline Z mul(Z x, Z y) {
    Dot r;
    r.add(x, y);
    return normalize(r.a, r.b, r.c);
}

cpp_int inverse(cpp_int a, const cpp_int& m) {
    cpp_int g = m, x = 0, y = 1;
    a %= m;
    while (a != 0) {
        cpp_int q = g / a;
        g -= q*a;
        x -= q*y;
        swap(a, g);
        swap(x, y);
    }
    return g == 1 ? mod(x, m) : cpp_int(0);
}

// Eight adjacent entries in structure-of-arrays order, also on scalar hosts.
struct alignas(64) Block {
    U a[8]{}, b[8]{}, c[8]{};
    Z get(int j) const { return {a[j], b[j], c[j]}; }
    void set(int j, Z x) { a[j] = x.a; b[j] = x.b; c[j] = x.c; }
};

inline Z get(const Block* row, int j) { return row[j/8].get(j%8); }
inline void set(Block* row, int j, Z x) { row[j/8].set(j%8, x); }

inline void scalar_update(Block& dst, const Z* left, const Block* top, int k) {
    Dot sums[8];
    for (int t = 0; t < k; ++t)
        for (int j = 0; j < 8; ++j) sums[j].add(left[t], top[t].get(j));
    for (int j = 0; j < 8; ++j)
        dst.set(j, sums[j].subtract_from(dst.get(j)));
}

#if USE_IFMA
using V = __m512i;
inline V fill(U a) { return _mm512_set1_epi64(a); }
inline V load(const U* a) { return _mm512_load_si512(a); }

struct Wide {
    V l0{}, l1{}, l2{}, l3{}, l4{}, h0{}, h1{}, h2{}, h3{}, h4{};
    inline void add(Z x, V a, V b, V c) {
        const V u = fill(x.a), v = fill(x.b), w = fill(x.c);
#define ACC(i, x, y) \
        l##i = _mm512_madd52lo_epu64(l##i, x, y); \
        h##i = _mm512_madd52hi_epu64(h##i, x, y)
        ACC(0, u, a); ACC(1, u, b); ACC(2, u, c);
        ACC(1, v, a); ACC(2, v, b); ACC(3, v, c);
        ACC(2, w, a); ACC(3, w, b); ACC(4, w, c);
#undef ACC
    }
    inline void subtract(Block& dst) const {
        // The high IFMA halves have weight 2^52 = 512 B. For k <= 128
        // even the signed, folded expressions below fit in 63 magnitude bits.
        V a = load(dst.a) - l0 + (l3 << 1) + (h2 << 10);
        V b = load(dst.b) - l1 + (l4 << 1) - (h0 << 9) + (h3 << 10);
        V c = load(dst.c) - l2 - (h1 << 9) + (h4 << 10);
        for (int pass = 0; pass < 2; ++pass) {
            b += _mm512_srai_epi64(a, 43);
            a &= fill(M);
            c += _mm512_srai_epi64(b, 43);
            b &= fill(M);
            a -= _mm512_srai_epi64(c, 42);
            c &= fill(T);
        }
        // A final carry can leave exactly -1 or 2^128.
        const auto special = _mm512_cmpgt_epu64_mask(a, fill(M));
        _mm512_store_si512(dst.a, _mm512_mask_mov_epi64(a, special, fill(0)));
        _mm512_store_si512(dst.b, _mm512_mask_mov_epi64(b, special, fill(0)));
        _mm512_store_si512(dst.c, _mm512_mask_mov_epi64(c, special, fill(H)));
    }
};
static_assert(panel <= 128);
#endif

inline void update(Block& dst, const Z* left, const Block* top, int k) {
#if USE_IFMA
    Wide sum;
    for (int t = 0; t < k; ++t)
        sum.add(left[t], load(top[t].a), load(top[t].b), load(top[t].c));
    sum.subtract(dst);
#else
    scalar_update(dst, left, top, k);
#endif
}

inline void update_pair(Block& x, Block& y, const Z* u, const Z* v,
                        const Block* top, int k) {
#if USE_IFMA
    Wide r, s;
    for (int t = 0; t < k; ++t) {
        const V a = load(top[t].a), b = load(top[t].b), c = load(top[t].c);
        r.add(u[t], a, b, c);
        s.add(v[t], a, b, c);
    }
    r.subtract(x);
    s.subtract(y);
#else
    scalar_update(x, u, top, k);
    scalar_update(y, v, top, k);
#endif
}

struct Matrix {
    int rows, cols, pitch;
    std::vector<Block> data;
    std::vector<int> perm;
    std::vector<int> pivots;
    std::vector<Z> inv;
    Matrix(int m, int n) : rows(m), cols(n), pitch((n+7)/8),
                           data(size_t(m)*pitch), perm(m) {
        std::iota(perm.begin(), perm.end(), 0);
    }
    Block* row(int i) { return data.data() + size_t(perm[i])*pitch; }
    int rank() const { return int(pivots.size()); }
};

struct Source {
    std::ifstream in;
    std::vector<U> raw;
    Source(const std::string& path, int m, int n) :
        in(path, std::ios::binary | std::ios::ate), raw(size_t(n)*2) {
        require(in.good(), "cannot open input matrix");
        require(in.tellg() == std::streamoff(16)*m*n, "wrong input matrix size");
        in.seekg(0);
    }
    void read() {
        in.read(reinterpret_cast<char*>(raw.data()), std::streamsize(raw.size()*8));
        require(in.good(), "short input row");
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
        for (U& x : raw) x = __builtin_bswap64(x);
#endif
    }
};

void read_matrix(Matrix& a, const std::string& path) {
    Source source(path, a.rows, a.cols);
    for (int i = 0; i < a.rows; ++i) {
        source.read();
        for (int j = 0; j < a.cols; ++j)
            set(a.row(i), j, decode(source.raw[2*j], source.raw[2*j+1]));
    }
}

// Factor the panel in place. Below each pivot retain the multiplier used
// in the row operation. Only the trailing columns still need that operation.
int factor(Matrix& a, int first, int end, const cpp_int& modulus) {
    const bool whole = modulus == L;
    for (int j = first; j < end && a.rank() < a.rows; ++j) {
        const int r = a.rank();
        bool nonunit = false;
        int selected = -1;
        cpp_int inv;
        for (int i = r; i < a.rows; ++i) {
            Z z = get(a.row(i), j);
            if (z.zero()) continue;
            cpp_int x = number(z);
            if (!whole && x % modulus == 0) continue;
            inv = inverse(x, modulus);
            if (inv != 0) { selected = i; break; }
            nonunit = true;
        }
        if (selected < 0) {
            if (nonunit) {
                require(whole, "nonunit in a prime component");
                return j;
            }
            continue;
        }
        std::swap(a.perm[r], a.perm[selected]);
        const Block* pivot = a.row(r);
        const Z scale = encode(inv);
        require(number(mul(get(pivot, j), scale)) % modulus == 1, "invalid inverse");
        a.pivots.push_back(j);
        a.inv.push_back(scale);

        // Previous multipliers share the first eight-column block.
        Block head = pivot[j/8];
        for (int t = 0; t <= j%8; ++t) head.set(t, {});
        const int stop = (end+7)/8;
#pragma omp parallel for schedule(static) if(a.rows-r > 128)
        for (int i = r+1; i < a.rows; ++i) {
            Block* dst = a.row(i);
            Z z = get(dst, j);
            if (z.zero()) continue;
            const Z f = mul(z, scale);
            update(dst[j/8], &f, &head, 1);
            set(dst, j, f);
            for (int t = j/8+1; t < stop; ++t) update(dst[t], &f, pivot+t, 1);
        }
    }
    return end;
}

void trailing(Matrix& a, int base, int end) {
    const int rank = a.rank(), k = rank-base;
    if (!k || end == a.cols) return;
    require(end%8 == 0 && k <= panel, "invalid panel boundary");
    std::vector<Z> left(size_t(a.rows-base)*k);
    auto coefficients = [&](int i) { return left.data() + size_t(i-base)*k; };
    for (int i = base; i < a.rows; ++i) {
        Z* v = coefficients(i);
        for (int t = 0; t < std::min(k, i-base); ++t)
            v[t] = get(a.row(i), a.pivots[base+t]);
    }
    // Keep a single packed right block in each worker's L1 cache.
#pragma omp parallel for schedule(dynamic, 2)
    for (int j = end/8; j < a.pitch; ++j) {
        Block top[panel];
        for (int t = 0; t < k; ++t) {
            Block& dst = a.row(base+t)[j];
            if (t) update(dst, coefficients(base+t), top, t);
            top[t] = dst;
        }
        int i = rank;
        for (; i+1 < a.rows; i += 2)
            update_pair(a.row(i)[j], a.row(i+1)[j], coefficients(i),
                        coefficients(i+1), top, k);
        if (i < a.rows) update(a.row(i)[j], coefficients(i), top, k);
    }
}

int eliminate(Matrix& a, int first, const cpp_int& m, bool report) {
    const auto start = Clock::now();
    while (first < a.cols && a.rank() < a.rows) {
        const int end = std::min(a.cols, (first/panel+1)*panel);
        const int base = a.rank();
        int next = factor(a, first, end, m);
        // Even on a split the panel itself has already been updated to end.
        trailing(a, base, end);
        if (report) {
            std::cerr << "cols " << next << '/' << a.cols << " rank " << a.rank()
                      << " elapsed " << std::chrono::duration<double>(Clock::now()-start).count()
                      << " s\n";
        }
        if (next < end) return next;
        first = end;
    }
    return a.cols;
}

using Vector = std::vector<Z>;
using Basis = std::vector<Vector>;

Basis backsolve(Matrix& a, const cpp_int& m, bool report) {
    std::vector<bool> used(a.cols);
    for (int j : a.pivots) used[j] = true;
    Basis kernel;
    for (int free = 0; free < a.cols; ++free) if (!used[free]) {
        Vector x(a.cols);
        x[free] = {1, 0, 0};
        for (int i = a.rank()-1; i >= 0; --i) {
            const int pivot = a.pivots[i];
            if (pivot > free) continue;
            Dot d;
            Block* row = a.row(i);
            for (int j = pivot+1; j <= free; ++j) d.add(get(row, j), x[j]);
            x[pivot] = mul(a.inv[i], d.subtract_from({}));
        }
        if (m != L) for (Z& z : x) z = encode(number(z) % m);
        if (report) std::cerr << "free column " << free << " (zero based)\n";
        kernel.push_back(std::move(x));
    }
    require(int(kernel.size()) + a.rank() == a.cols, "bad pivot count");
    return kernel;
}

struct Result {
    bool split = false;
    Basis full, p, q;
};

Result solve(Matrix& a, bool report) {
    Result result;
    const int stop = eliminate(a, 0, L, report);
    if (stop == a.cols) {
        result.full = backsolve(a, L, report);
        return result;
    }
    if (report) std::cerr << "split at column " << stop << " modulo " << P << " and " << Q << '\n';
    // Every operation in Z/L reduces to the corresponding operation in
    // either factor. Copy the completed prefix only when a split is needed.
    result.split = true;
    {
        Matrix copy = a;
        require(eliminate(copy, stop, P, report) == copy.cols, "failed P elimination");
        result.p = backsolve(copy, P, report);
    }
    require(eliminate(a, stop, Q, report) == a.cols, "failed Q elimination");
    result.q = backsolve(a, Q, report);
    const cpp_int ep = Q*inverse(Q, P), eq = P*inverse(P, Q);
    for (size_t h = 0; h < std::max(result.p.size(), result.q.size()); ++h) {
        Vector x(a.cols);
        for (int j = 0; j < a.cols; ++j) {
            cpp_int t = 0;
            if (h < result.p.size()) t += number(result.p[h][j])*ep;
            if (h < result.q.size()) t += number(result.q[h][j])*eq;
            x[j] = encode(t);
        }
        result.full.push_back(std::move(x));
    }
    return result;
}

// Read the original bytes again. Every equation is checked by a direct
// integer dot product, independent of the limb arithmetic and elimination.
void verify(const std::string& path, int m, int n, const Basis& basis, const cpp_int& d) {
    if (basis.empty()) return;
    Source source(path, m, n);
    std::vector<std::vector<cpp_int>> vectors;
    for (const Vector& x : basis) {
        require(int(x.size()) == n, "wrong output length");
        std::vector<cpp_int> v;
        for (Z z : x) {
            cpp_int t = number(z);
            require(t >= 0 && t < d, "noncanonical coefficient");
            v.push_back(t);
        }
        vectors.push_back(std::move(v));
    }
    for (int i = 0; i < m; ++i) {
        source.read();
        for (auto& v : vectors) {
            cpp_int acc = 0;
            for (int j = 0; j < n; ++j) {
                cpp_int t = source.raw[2*j+1];
                t <<= 64;
                t += source.raw[2*j];
                acc += t*v[j];
            }
            require(acc % d == 0, "kernel verification failed");
        }
    }
}

void save(const std::string& path, const Basis& basis) {
    std::ofstream out(path);
    require(out.good(), "cannot open output");
    for (const Vector& x : basis) {
        for (size_t j = 0; j < x.size(); ++j)
            out << (j ? " " : "") << number(x[j]);
        out << '\n';
    }
    out.close();
    require(out.good(), "cannot write output");
}

Z sample(std::mt19937_64& gen) {
    U lo = gen(), hi = gen();
    return decode(lo, hi);
}

void check_basis(Matrix& original, const Basis& basis, const cpp_int& d, int nullity) {
    require(int(basis.size()) == nullity, "wrong synthetic nullity");
    for (const Vector& x : basis) {
        for (int i = 0; i < original.rows; ++i) {
            cpp_int s = 0;
            for (int j = 0; j < original.cols; ++j)
                s += number(get(original.row(i), j))*number(x[j]);
            require(s % d == 0, "synthetic kernel verification failed");
        }
    }
}

void selftest() {
    std::mt19937_64 gen(4377101);
    std::array<Z, 8> edges{{{}, {1}, minus_one, {M,M,T}, {M,0,T},
                            {0,M,0}, {1,M,T}, {M,M,0}}};
    for (const Z x : edges) for (const Z y : edges) {
        require(encode(number(x)*number(y)) == mul(x,y), "boundary product");
        require(encode(number(x)) == x, "boundary encoding");
    }
    for (int k : {1, 2, 3, 17, 63, 127, panel}) for (int trial = 0; trial < 32; ++trial) {
        std::vector<Z> u(k), v(k);
        std::vector<Block> top(k);
        Block x, y;
        auto draw = [&]() { return trial % 2 ? sample(gen) : edges[gen()%8]; };
        for (int i = 0; i < k; ++i) {
            u[i] = draw();
            v[i] = trial == 0 ? edges[3] : draw();
            for (int j = 0; j < 8; ++j)
                top[i].set(j, trial == 0 ? edges[3] : draw());
        }
        for (int j = 0; j < 8; ++j) { x.set(j, draw()); y.set(j, draw()); }
        Block x0 = x, y0 = y, z = x;
        update_pair(x, y, u.data(), v.data(), top.data(), k);
        update(z, u.data(), top.data(), k);
        for (int j = 0; j < 8; ++j) {
            cpp_int a = number(x0.get(j)), b = number(y0.get(j));
            for (int i = 0; i < k; ++i) {
                cpp_int t = number(top[i].get(j));
                a -= number(u[i])*t;
                b -= number(v[i])*t;
            }
            require(encode(a) == x.get(j) && encode(b) == y.get(j) && x.get(j) == z.get(j),
                    "blocked product mismatch");
        }
    }
    for (auto [m,n,r] : std::vector<std::array<int,3>>{
            {1,1,0}, {2,3,1}, {7,2,2}, {9,21,9}, {137,155,131}, {297,269,263}}) {
        Matrix a(m,n);
        for (int i = 0; i < r; ++i) for (int j = 0; j < r; ++j)
            set(a.row(i), j, sample(gen));
        for (int i = 0; i < r; ++i) {
            if (r < n) {
                Z head = get(a.row(i), 0);
                set(a.row(i), r, head);
                set(a.row(i), 0, {});
            }
            if (r+1 < n) set(a.row(i), r+1, get(a.row(i), r));
        }
        if (m > 1) std::swap(a.perm[0], a.perm[m-1]);
        Matrix original = a;
        Result result = solve(a, false);
        require(!result.split, "unexpected split");
        check_basis(original, result.full, L, n-r);
    }
    {
        Matrix a(173,151);
        for (int i = 0; i < a.rows; ++i) for (int j = 0; j < a.cols; ++j) {
            Z x = sample(gen);
            if (j == 17 || j == 134) x = mul(x, encode(P));
            if (j == 149) x = mul(x, encode(Q));
            set(a.row(i), j, x);
        }
        Matrix original = a;
        Result result = solve(a, false);
        require(result.split, "missing split");
        check_basis(original, result.p, P, 2);
        check_basis(original, result.q, Q, 1);
        check_basis(original, result.full, L, 2);
    }
    std::cerr << "verified edge cases, 3584 exact dot products, six synthetic kernels"
                 " and a mid-panel split with nullities 2 and 1\n";
}
} // namespace

int main(int argc, char** argv) {
    try {
        require(P*Q == L && inverse(P,Q) != 0, "incorrect factors");
        const std::string command = argc > 1 ? argv[1] : "";
        const bool test = command == "--selftest", bench = command == "--bench";
        const bool file = command == "solve";
        const int required = test ? 2 : bench ? 4 : 6;
        require((test || bench || file) && (argc == required || argc == required+1),
                "usage: panel256 --selftest [threads] | --bench rows cols [threads] | "
                "solve rows cols input.bin output.txt [threads]");
        const int threads = argc > required ? std::stoi(argv[required]) : 6;
        require(threads >= 1 && threads <= 6, "expected 1 to 6 threads");
        omp_set_dynamic(0);
        omp_set_num_threads(threads);
        std::cerr << "backend " << (USE_IFMA ? "AVX512IFMA" : "scalar")
                  << ", threads " << threads << ", panel " << panel << '\n';
        if (test) { selftest(); return 0; }
        const int m = std::stoi(argv[2]), n = std::stoi(argv[3]);
        require(m > 0 && n > 0 && n < (1<<30), "invalid dimensions");
        const auto start = Clock::now();
        Matrix matrix(m,n);
        if (bench) {
            require(m >= n && n >= 2, "benchmark requires rows >= columns >= 2");
            std::mt19937_64 gen(122393);
            for (int i = 0; i < m; ++i) {
                for (int j = 0; j < n-1; ++j) set(matrix.row(i), j, sample(gen));
                set(matrix.row(i), n-1, get(matrix.row(i), 0));
            }
        } else read_matrix(matrix, argv[4]);
        auto result = solve(matrix, true);
        if (bench) {
            Vector target(n);
            target[0] = minus_one;
            target[n-1] = {1,0,0};
            require(result.full.size() == 1 && result.full[0] == target, "benchmark failure");
        } else {
            verify(argv[4], m, n, result.full, L);
            std::string output = argv[5];
            if (result.split) {
                verify(argv[4], m, n, result.p, P);
                verify(argv[4], m, n, result.q, Q);
                save(output+".p", result.p);
                save(output+".q", result.q);
            }
            save(output, result.full);
        }
        std::cerr << "verified " << result.full.size() << " generators, split " << result.split
                  << ", total " << std::chrono::duration<double>(Clock::now()-start).count()
                  << " s\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "error: " << e.what() << '\n';
        return 1;
    }
}
