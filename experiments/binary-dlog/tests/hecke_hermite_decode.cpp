// A small-parameter test of the Hermite recovery in notes/hermite-short.md.
// Input coordinates use Sage's default Conway model of GF(2^42).
// This program never takes the target exponent as input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __PCLMUL__
#include <wmmintrin.h>
#endif

namespace {
using E = std::uint64_t;
using Poly = std::vector<E>;
constexpr unsigned bits = 42;
constexpr E N = (E(1) << bits) - 1;
constexpr E modulus = 4399239010919ULL;
constexpr int q = 128;
constexpr int d = 6;
constexpr E L = 16513;
constexpr E small = 127;
constexpr E stride = N / L;

void require(bool value, const char* message) {
    if (!value) throw std::runtime_error(message);
}

#ifdef __PCLMUL__
using Wide = __uint128_t;
constexpr E reciprocal() {
    Wide remainder = Wide(1) << (2 * bits);
    E quotient = 0;
    for (int i = bits; i >= 0; --i) {
        if ((remainder >> (i + bits)) & 1) {
            remainder ^= Wide(modulus) << i;
            quotient |= E(1) << i;
        }
    }
    return quotient;
}
inline Wide raw_product(E a, E b) {
    __m128i x = _mm_cvtsi64_si128(a), y = _mm_cvtsi64_si128(b);
    __m128i z = _mm_clmulepi64_si128(x, y, 0);
    Wide out;
    __builtin_memcpy(&out, &z, sizeof(out));
    return out;
}
inline E mul(E a, E b) {
    Wide p = raw_product(a,b);
    E quotient = E(raw_product(E(p >> bits), reciprocal()) >> bits);
    return (E(p) ^ E(raw_product(quotient, modulus))) & N;
}
#else
inline E mul(E a, E b) {
    E p = 0;
    while (b) {
        if (b & 1) p ^= a;
        a <<= 1;
        if (a > N) a ^= modulus;
        b >>= 1;
    }
    return p;
}
#endif

E power(E a, E n) {
    E p = 1;
    for (; n; n >>= 1, a = mul(a,a))
        if (n & 1) p = mul(p,a);
    return p;
}
E inverse(E a) {
    require(a != 0, "division by zero");
    return power(a, N - 1);
}
void trim(Poly& f) {
    while (!f.empty() && !f.back()) f.pop_back();
}
E evaluate(const Poly& f, E x) {
    E y = 0;
    for (auto it = f.rbegin(); it != f.rend(); ++it) y = mul(y,x) ^ *it;
    return y;
}
void add_multiple(Poly& to, const Poly& from, E a) {
    if (!a) return;
    for (std::size_t i = 0; i < from.size(); ++i) to[i] ^= mul(a,from[i]);
}

// Extract and verify the six q-ary digits from the known linear factors.
bool read_exponent(Poly p, const std::array<E,d>& beta, E& result) {
    trim(p);
    if (p.empty()) return false;
    E value = 0, place = 1;
    for (E b : beta) {
        E root = inverse(b);
        int digit = 0;
        while (p.size() > 1 && evaluate(p,root) == 0) {
            // Divide by 1+bX, starting at the constant coefficient.
            for (std::size_t i = 1; i < p.size(); ++i) p[i] ^= mul(b,p[i-1]);
            require(p.back() == 0, "bad root division");
            p.pop_back();
            if (++digit >= q) return false;
        }
        value += digit * place;
        place *= q;
    }
    if (p.size() != 1 || !p[0] || value >= N) return false;
    result = value;
    return true;
}

struct Trial {
    Poly C;
    int rank = 0;
    int columns = 0;
};

class Hermite {
    int r, count;
    Poly z, invF;
    std::vector<Poly> lagrange;
public:
    Hermite(int order, const Poly& points, const std::array<E,d>& beta)
        : r(order), count(int(points.size())), z(points), invF(count),
          lagrange(count,Poly(count)) {
        require((q % r) == 0, "wrong jet order");
        Poly y(count);
        for (int i = 0; i < count; ++i) {
            E f = 1;
            for (E b : beta) f = mul(f,1 ^ mul(b,z[i]));
            invF[i] = inverse(f);
            y[i] = power(z[i],r);
        }
        for (int i = 0; i < count; ++i) {
            Poly& row = lagrange[i];
            E denominator = 1;
            row[0] = 1;
            int degree = 0;
            for (int j = 0; j < count; ++j) if (j != i) {
                denominator = mul(denominator,y[i]^y[j]);
                for (int k = ++degree; k > 0; --k)
                    row[k] = row[k-1] ^ mul(row[k],y[j]);
                row[0] = mul(row[0],y[j]);
            }
            E a = inverse(denominator);
            for (E& t : row) t = mul(t,a);
        }
    }
    Trial minimum(const Poly& table) const {
        // Interpolate the coefficients of the prescribed jets in the
        // basis 1,X,...,X^(r-1) over K[X^r]. For arbitrary A_j, the
        // unique representative of degree < count*r is determined by
        // its residues modulo (X-z)^r = X^r-z^r at the given points.
        Trial result;
        std::vector<Poly> pivot(count*r);
        Poly values = table;
        for (int j = 0; j < r; ++j) {
            std::vector<Poly> blocks(d*j+1,Poly(count));
            for (int i = 0; i < count; ++i) {
                E a = values[i];
                for (auto& block : blocks) {
                    add_multiple(block,lagrange[i],a);
                    a = mul(a,z[i]);
                }
                values[i] = mul(values[i],invF[i]);
            }
            for (int l = 0; l <= (d-1)*j; ++l) {
                Poly row(count*r);
                // A_j(z)=z^l contributes z^l (X-z)^j / F(z)^j
                // times the current table. Lucas gives the valid i.
                for (int i = 0; i <= j; ++i) if ((j & i) == i) {
                    auto const& block = blocks[l+j-i];
                    for (int k = 0; k < count; ++k) row[k*r+i] = block[k];
                }
                if (!j) {
                    result.C.swap(row);
                    continue;
                }
                ++result.columns;
                // Echelon form from highest degree down.
                trim(row);
                while (!row.empty()) {
                    Poly& p = pivot[row.size()-1];
                    if (p.empty()) {
                        E a = inverse(row.back());
                        for (E& y : row) y = mul(y,a);
                        p.swap(row);
                        ++result.rank;
                    } else {
                        add_multiple(row,p,row.back());
                        trim(row);
                    }
                }
            }
        }
        for (int i = count*r-1; i >= 0; --i)
            if (!pivot[i].empty()) add_multiple(result.C,pivot[i],result.C[i]);
        trim(result.C);
        for (int i = 0; i < count; ++i)
            require(evaluate(result.C,z[i]) == table[i], "interpolation failure");
        return result;
    }
    int degree(const Poly& table) const {
        return int(minimum(table).C.size()) - 1;
    }

    E adaptive(const Poly& original, const std::array<E,d>& beta,
               bool verbose, bool check_ties = true) const {
        const int Q = q / r;
        // The theorem applies to either sign of the exponent. In this
        // small test choose the sign having the smaller starting degree.
        Poly table = original, negative = original, trial(count);
        for (E& x : negative) x = inverse(x);
        int m0 = degree(table), mneg = degree(negative);
        bool tie = mneg == m0;
        bool invert = mneg < m0;
        if (invert) {
            table.swap(negative);
            m0 = mneg;
        }
        if (verbose) std::cerr << " initial=" << m0 << " invert=" << invert << " drops=";
        E shift = 0, place = 1;
        std::array<int,d> drops;
        for (int i = 0; i < d; ++i) {
            int lo = 0, hi = Q;
            if (i < d/2) {
                while (hi - lo > 1) {
                    int v = (hi + lo)/2;
                    for (int j = 0; j < count; ++j) {
                        E f = 1 ^ mul(beta[i],z[j]);
                        trial[j] = mul(table[j], power(f,r*v));
                    }
                    if (degree(trial) < m0 + r*v) hi = v;
                    else lo = v;
                }
            } else {
                // Table values are in GF(q^3), and z is in GF(q).
                // Raising every coefficient to q^3 exchanges queries
                // i and i+3, preserving the minimum degree.
                hi = drops[i-d/2];
            }
            drops[i] = hi;
            if (verbose) std::cerr << (i ? "," : "") << hi;
            // The proof also allows Q/4 in place of Q/2 because
            // h <= 4d and Q >= 256d in its sufficient hypotheses.
            int offset = (hi + Q/4) % Q;
            shift += place*r*offset;
            place *= q;
        }
        for (int j = 0; j < count; ++j) {
            E f = 1 ^ mul(beta[0],z[j]);
            trial[j] = mul(table[j], power(f,shift));
        }
        Trial final = minimum(trial);
        E result = 0;
        require(read_exponent(final.C,beta,result), "adaptive result does not split");
        result = (result + N - shift) % N;
        if (invert) result = (N - result) % N;
        require(result % stride == 0, "wrong adaptive exponent component");
        for (int j = 0; j < count; ++j)
            require(power(1 ^ mul(beta[0],z[j]),result) == original[j],
                    "adaptive power check failed");
        if (verbose) std::cerr << " final=" << int(final.C.size())-1 << " verified\n";
        // With unequal starting degrees, the original and inverse
        // tables select the same orientation. Test both on a tie.
        if (check_ties && tie)
            require((result + adaptive(negative,beta,false,false)) % N == 0,
                    "inverse adaptive trial disagrees");
        return result;
    }
};

E inverse_mod_L(int u) {
    int a = L, b = (u + int(L)) % int(L);
    int s = 0, t = 1;
    while (b) {
        int quot = a/b;
        int r = a-quot*b, z = s-quot*t;
        a = b;
        b = r;
        s = t;
        t = z;
    }
    require(a == 1, "test multiplier is not a unit");
    return E((s+int(L)) % int(L));
}

E recover(E target, const Poly& labels, const Poly& z, const std::array<E,d>& beta,
          const std::vector<Hermite>& solvers, bool verbose, bool adaptive) {
    require(target && target <= N && power(target,small*L) == 1, "not in GF(2^21)");
    Poly original;
    for (E a : labels) original.push_back(power(target,small*a));
    if (adaptive) {
        if (verbose) std::cerr << "target=" << target;
        return solvers.front().adaptive(original,beta,verbose);
    }
    for (std::size_t n = 0; n < solvers.size(); ++n) {
        auto const& solver = solvers[n];
        for (int sign : {1,-1,3,-3,5,-5,11,-11}) {
            Poly table = original;
            // A small fixed set of invertible multipliers for parameters
            // below the theorem's sufficient bound.
            for (E& a : table) a = power(a,(sign+int(L))%int(L));
            Trial trial = solver.minimum(table);
            if (verbose) std::cerr << "target=" << target << " r=" << (8 << n)
                << " multiplier=" << sign << " dimension=" << trial.rank << "/"
                << trial.columns << " minimum_degree=" << int(trial.C.size())-1;
            E value = 0;
            bool ok = read_exponent(trial.C,beta,value);
            ok = ok && value % stride == 0;
            if (ok) value = (value/stride * inverse_mod_L(sign) % L)*stride;
            for (std::size_t i = 0; ok && i < z.size(); ++i)
                ok = power(1 ^ mul(beta[0],z[i]),value) == original[i];
            if (verbose) std::cerr << (ok ? " verified" : " retry") << '\n';
            if (ok) return value;
        }
    }
    throw std::runtime_error("no verified exponent for this small test");
}
}  // namespace

int main(int argc, char** argv) try {
    bool verbose = false, adaptive = false;
    for (int i = 1; i < argc; ++i) {
        std::string option = argv[i];
        if (option == "--verbose") verbose = true;
        else if (option == "--adaptive") adaptive = true;
        else throw std::runtime_error("invalid option");
    }
    int m, count;
    E alpha;
    require(bool(std::cin >> m >> count >> alpha), "missing header");
    require(alpha && alpha <= N && m > 0 && m < q && count > 0, "bad header");
    Poly z(m), labels(m);
    for (int i = 0; i < m; ++i) {
        require(bool(std::cin >> z[i] >> labels[i]), "missing data");
        require(z[i] && z[i] <= N && power(z[i],q) == z[i], "not a nonzero base point");
        require(labels[i] < L, "bad label");
    }
    std::array<E,d> beta;
    beta[0] = inverse(alpha);
    for (int i = 1; i < d; ++i) {
        beta[i] = power(beta[i-1],q);
        require(beta[i] != beta[0], "wrong degree");
    }
    std::vector<Hermite> solvers;
    for (int r : {8,16}) solvers.emplace_back(r,z,beta);
    for (int t = 0; t < count; ++t) {
        E w;
        require(bool(std::cin >> w), "missing target");
        std::cout << recover(w,labels,z,beta,solvers,verbose,adaptive) << std::endl;
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
