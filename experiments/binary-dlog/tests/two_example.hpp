// Two-polynomial recovery on the reduced q=128, d=3 test.
// The decoder uses only the coordinates and 74 entries of the given table.
#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace two_example {
using E = std::uint32_t;
constexpr int q = 128, d = 3, low = 8, high = q / low;
constexpr int M = q*q*q - 1, m = 74, maxA = d*low, maxD = d*high;
constexpr E alpha = q;
using Table = std::array<E,m>;
using Poly = std::vector<E>;
using Digits = std::array<int,d>;

void check(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}
int residue(int v, int n) { return (v % n + n) % n; }

// Arithmetic in k[alpha]/(alpha^3+alpha^2+96 alpha+90), k=F2[t]/(t^7+t+1).
// These are tables of the 5*128^2 products (a*b)alpha^j with a,b in k.
E products[5][q][q];
E small_product(E a, E b) {
    E result = 0;
    while (b) {
        if (b&1) result ^= a;
        a <<= 1;
        if (a >= q) a ^= 131;
        b >>= 1;
    }
    return result;
}
void build_products() {
    for (int a = 0; a < q; ++a) for (int b = 0; b < q; ++b) {
        E ab = small_product(a,b);
        const E v = small_product(ab,90), w = small_product(ab,96);
        products[0][a][b] = ab;
        products[1][a][b] = ab << 7;
        products[2][a][b] = ab << 14;
        products[3][a][b] = v ^ (w << 7) ^ (ab << 14);
        products[4][a][b] = v ^ ((v^w) << 7) ^ ((ab^w) << 14);
    }
}
inline E scale(E a, E b) {  // b is in k
    return products[0][a&127][b] ^ products[1][(a>>7)&127][b] ^ products[2][a>>14][b];
}
inline E mul(E a, E b) {
    E u = a&127, v = (a>>7)&127, w = a>>14;
    E x = b&127, y = (b>>7)&127, z = b>>14;
    return products[0][u][x] ^ products[1][u][y] ^ products[1][v][x] ^
           products[2][u][z] ^ products[2][v][y] ^ products[2][w][x] ^
           products[3][v][z] ^ products[3][w][y] ^ products[4][w][z];
}
E power(E a, int n) {
    E b = 1;
    for (; n; n>>=1, a=mul(a,a)) if (n&1) b=mul(b,a);
    return b;
}
E inv(E a) {
    check(a != 0, "division by zero");
    return power(a,M-1);
}
void trim(Poly& p) {
    while (!p.empty() && !p.back()) p.pop_back();
}
E eval_small(const Poly& p, E x) {
    E r = 0;
    for (auto i = p.rbegin(); i != p.rend(); ++i) r = scale(r,x) ^ *i;
    return r;
}

// Keep independently selected rows in echelon form. A rejected equation
// leaves the system unchanged. All right-hand sides are in the last column.
using Row = std::array<E,maxA+2>;
struct System {
    std::array<Row,maxA+1> basis{};
    int rank = 0;
    bool extend(Row row) {
        for (int i = 0; i <= maxA; ++i) if (E t = row[i]) {
            Row& p = basis[i];
            if (p[i]) {
                for (int j = i+1; j <= maxA+1; ++j) row[j] ^= mul(t,p[j]);
            } else {
                E u = inv(t);
                for (int j = i; j <= maxA+1; ++j) p[j] = mul(u,row[j]);
                ++rank;
                return true;
            }
        }
        return !row.back();
    }
    Poly solution(E scale_free, int direction = -1) const {
        Poly a(maxA+1);
        for (int i = maxA; i >= 0; --i) {
            const Row& r = basis[i];
            if (!r[i]) {
                // For a homogeneous basis vector only one free entry is 1.
                // Otherwise use free entries (i+1)/R(z_0), or zero.
                a[i] = direction < 0 ? scale(scale_free,i+1) : E(i == direction);
                continue;
            }
            a[i] = direction < 0 ? r.back() : 0;
            for (int j = i+1; j <= maxA; ++j) a[i] ^= mul(r[j],a[j]);
        }
        trim(a);
        return a;
    }
};

int strip(Poly& p, E root) {
    check(!p.empty(), "zero polynomial");
    int count = 0;
    while (p.size() > 1) {
        Poly quotient(p.size()-1);
        E t = p.back();
        for (int j = int(p.size())-2; j >= 0; --j) {
            quotient[j] = t;
            t = mul(t,root) ^ p[j];
        }
        if (t) break;
        p.swap(quotient);
        ++count;
    }
    return count;
}

struct Orders {
    Digits nu{}, mu{};
    int rank = 0, degree = 0;
    bool split = false;
    bool digits() const {
        for (int i = 0; i < d; ++i) {
            if (nu[i] < 1 || nu[i] > high || mu[i] < 1 || mu[i] > low) return false;
        }
        return value() < M;
    }
    int shift(int center) const {
        int h = 0;
        for (int i = d-1; i >= 0; --i) {
            int u = residue(high/2-nu[i],high), v = residue(center+mu[i]+1,low);
            h = q*h + low*u + v;
        }
        return h;
    }
    int value() const {
        int t = 0;
        for (int i = d-1; i >= 0; --i) t = q*t + low*nu[i]-mu[i];
        return t;
    }
};

struct Trial {
    int x = -1, h = 0;
    E lambda = 0;
    Orders second;
    bool gcd_ok = false;
    bool strict() const { return lambda && second.split && second.digits(); }
};

struct Decoder {
    Table z{}, y{}, factor{};
    std::array<E,d> rootD{}, rootA{};
    std::array<Table,m> lagrange{};
    std::array<Table,q-1> weight{};
    E norm = 1;

    explicit Decoder(const Table& points) : z(points) {
        E beta = inv(alpha);
        rootA[0] = alpha;
        for (int i = 0; i < d; ++i) {
            if (i) rootA[i] = power(rootA[i-1],q);
            rootD[i] = power(rootA[i],low);
        }
        for (int i = 0; i < m; ++i) {
            check(z[i] && z[i] < q,"invalid point");
            y[i] = power(z[i],low);
            norm = mul(norm,y[i]);
            factor[i] = 1 ^ mul(beta,z[i]);
        }
        norm = inv(norm);
        for (int i = 0; i < m; ++i) {
            Table& l = lagrange[i];
            l[0] = 1;
            E den = 1;
            int degree = 0;
            for (int j = 0; j < m; ++j) if (i != j) {
                den = mul(den,y[i]^y[j]);
                for (int k = ++degree; k > 0; --k) l[k] = l[k-1] ^ mul(l[k],y[j]);
                l[0] = mul(l[0],y[j]);
            }
            E w = inv(den);
            for (E& v : l) v = mul(w,v);
            for (Table& row : weight) {
                row[i] = w;
                w = mul(w,z[i]);
            }
        }
    }

    Orders interpolate(const Table& r, bool minimize, Orders* gcd = nullptr) const {
        // Eliminate D by Lagrange interpolation on y=z^8. For any A the
        // unique representative D of degree < m has D(y_i)=r_i A(z_i).
        // Its top h+1 coefficients vanish iff the first h+1 moments
        // sum_i w_i y_i^k r_i A(z_i), 0<=k<=h, vanish.
        std::array<E,q-1> sums{};
        for (int j = 0; j < q-1; ++j)
            for (int i = 0; i < m; ++i) sums[j] ^= scale(r[i],weight[j][i]);
        auto equation = [&](int h) {
            Row row{};
            for (int j = 0; j <= maxA; ++j) row[j] = sums[residue(low*h+j,q-1)];
            if (h == -1) row.back() = norm;  // D(0)=1
            return row;
        };
        System system;
        for (int h = -1; h < m-1-maxD; ++h)
            check(system.extend(equation(h)), "inconsistent interpolation");
        System original = system;
        if (minimize) {
            for (int h = m-1-maxD; h < m-1 && system.rank < maxA+1; ++h)
                if (!system.extend(equation(h))) break;
        }
        Orders result = read(r, system.solution(minimize ? 0 : inv(r[0])), 1);
        result.rank = system.rank;
        // The notes' gcd version needs minima over a particular solution
        // and all directions of the ORIGINAL affine space, before trimming D.
        if (gcd) {
            *gcd = result;
            for (int j = 0; j <= maxA; ++j) if (!original.basis[j][j]) {
                Orders other = read(r, original.solution(0,j), 0);
                for (int i = 0; i < d; ++i) {
                    gcd->nu[i] = std::min(gcd->nu[i],other.nu[i]);
                    gcd->mu[i] = std::min(gcd->mu[i],other.mu[i]);
                }
            }
        }
        return result;
    }

    Orders read(const Table& r, Poly a, E constant) const {
        Poly b(m);
        for (int i = 0; i < m; ++i) {
            E t = mul(r[i],eval_small(a,z[i]));
            for (int j = 0; j < m; ++j) b[j] ^= scale(t,lagrange[i][j]);
        }
        trim(b);
        check(!b.empty() && b[0] == constant && b.size() <= maxD+1, "invalid D");
        for (int i = 0; i < m; ++i)
            check(eval_small(b,y[i]) == mul(r[i],eval_small(a,z[i])), "invalid solution");
        Orders result;
        result.degree = int(b.size())-1;
        for (int i = 0; i < d; ++i) {
            result.nu[i] = strip(b,rootD[i]);
            result.mu[i] = strip(a,rootA[i]);
        }
        result.split = b.size() == 1 && a.size() == 1;
        return result;
    }

    E verify(const Table& r, int x) const {
        E lambda = mul(r[0],inv(power(factor[0],x)));
        for (int i = 0; i < m; ++i)
            if (mul(lambda,power(factor[i],x)) != r[i]) return 0;
        return lambda;
    }

    Trial recover(const Table& r, const Orders& first, int center, bool test_gcd) const {
        Trial trial;
        trial.h = first.shift(center);
        Table shifted{};
        for (int i = 0; i < m; ++i)
            shifted[i] = mul(r[i],power(factor[i],trial.h));
        Orders gcd;
        trial.second = interpolate(shifted,true,test_gcd ? &gcd : nullptr);
        // The signed identity 8*nu - mu agrees with the canonical digits
        // when they are in range. Keep a separate flag for the latter.
        int candidate = residue(trial.second.value()-trial.h,M);
        trial.lambda = verify(r,candidate);
        if (trial.lambda) trial.x = candidate;
        if (test_gcd && gcd.digits()) {
            int value = residue(gcd.value()-trial.h,M);
            trial.gcd_ok = (value == trial.x || verify(r,value) != 0);
        }
        return trial;
    }
};
} // namespace two_example
