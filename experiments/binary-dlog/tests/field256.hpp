// Polynomial-basis field F_2[X]/(X^256 + X^10 + X^5 + X^2 + 1).
// Bit i is the coefficient of X^i. Exponents are ordinary integers.
#ifndef TESTS_FIELD256_HPP
#define TESTS_FIELD256_HPP
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <string>
#ifdef __PCLMUL__
#include <immintrin.h>
#endif

namespace field256 {
using U = boost::multiprecision::uint256_t;
using Half = __uint128_t;
inline const U N = ~U(0);
inline const U L = (U(1) << 128) + 1;
inline const U S0 = (U(1) << 128) - 1;

struct F {
    Half lo, hi;
    constexpr F(Half low = 0, Half high = 0) : lo(low), hi(high) {}
    constexpr explicit operator bool() const { return (lo | hi) != 0; }
    constexpr F& operator^=(F b) {
        lo ^= b.lo;
        hi ^= b.hi;
        return *this;
    }
};
static_assert(sizeof(F) == 32);
constexpr inline F operator^(F a, F b) { return F(a.lo ^ b.lo,a.hi ^ b.hi); }
constexpr inline bool operator==(F a, F b) { return a.lo == b.lo && a.hi == b.hi; }
constexpr inline bool operator!=(F a, F b) { return !(a == b); }
constexpr inline F operator<<(F a, unsigned n) {
    if (!n) return a;
    if (n < 128) return F(a.lo << n,(a.hi << n) ^ (a.lo >> (128-n)));
    if (n < 256) return F(0,a.lo << (n-128));
    return F();
}

inline F parse(const std::string& text) {
    size_t i = (text.size() >= 2 && text[0] == '0' &&
                (text[1] == 'x' || text[1] == 'X')) ? 2 : 0;
    if (text.size() == i || text.size()-i > 64)
        throw std::invalid_argument("expected 1 to 64 hexadecimal digits");
    F f;
    for (; i < text.size(); ++i) {
        const char ch = text[i];
        const int n = '0' <= ch && ch <= '9' ? ch - '0' :
                      'a' <= ch && ch <= 'f' ? ch - 'a' + 10 :
                      'A' <= ch && ch <= 'F' ? ch - 'A' + 10 : -1;
        if (n < 0) throw std::invalid_argument("invalid hexadecimal digit");
        f = (f << 4) ^ F(unsigned(n));
    }
    return f;
}

inline std::string hexout(F f) {
    std::string s(64,'0');
    for (int i = 0; i < 32; ++i) {
        s[63-i] = "0123456789abcdef"[f.lo & 15];
        s[31-i] = "0123456789abcdef"[f.hi & 15];
        f.lo >>= 4;
        f.hi >>= 4;
    }
    return s;
}

inline F plain(F a, F b) {
    F z;
    while (b) {
        if (b.lo & 1) z ^= a;
        a = (a << 1) ^ F(a.hi >> 127 ? 0x425 : 0);
        b.lo = (b.lo >> 1) ^ (b.hi << 127);
        b.hi >>= 1;
    }
    return z;
}

#ifdef __PCLMUL__
namespace detail {
inline __m128i vec(Half a) {
    __m128i v;
    std::memcpy(&v,&a,16);
    return v;
}
inline Half bits(__m128i a) {
    Half v;
    std::memcpy(&v,&a,16);
    return v;
}
struct Product { __m128i lo, hi; };
inline Product product(__m128i a, __m128i b) {
    const auto cross = _mm_clmulepi64_si128(a,b,1) ^ _mm_clmulepi64_si128(a,b,16);
    return {_mm_clmulepi64_si128(a,b,0) ^ _mm_slli_si128(cross,8),
            _mm_clmulepi64_si128(a,b,17) ^ _mm_srli_si128(cross,8)};
}
// Fold d2+d3*X^128 by X^256 = 0x425. The final carry has degree < 10.
inline F reduce(__m128i d0, __m128i d1, __m128i d2, __m128i d3) {
    const auto p = _mm_cvtsi64_si128(0x425);
    const auto u1 = _mm_clmulepi64_si128(d2,p,1);
    const auto u3 = _mm_clmulepi64_si128(d3,p,1);
    const auto lo = d0 ^ _mm_clmulepi64_si128(d2,p,0) ^ _mm_slli_si128(u1,8)
                       ^ _mm_clmulepi64_si128(u3,p,1);
    const auto hi = d1 ^ _mm_clmulepi64_si128(d3,p,0) ^ _mm_slli_si128(u3,8)
                       ^ _mm_srli_si128(u1,8);
    return F(bits(lo),bits(hi));
}
} // namespace detail

inline F mul(F a, F b) {
    const auto al = detail::vec(a.lo), ah = detail::vec(a.hi);
    const auto bl = detail::vec(b.lo), bh = detail::vec(b.hi);
    const auto l = detail::product(al,bl);
    const auto h = detail::product(ah,bh);
    const auto m = detail::product(al ^ ah,bl ^ bh);
    return detail::reduce(l.lo,l.hi ^ m.lo ^ l.lo ^ h.lo,
                          h.lo ^ m.hi ^ l.hi ^ h.hi,h.hi);
}

inline F square(F a) {
    const auto lo = detail::vec(a.lo), hi = detail::vec(a.hi);
    return detail::reduce(_mm_clmulepi64_si128(lo,lo,0),_mm_clmulepi64_si128(lo,lo,17),
                          _mm_clmulepi64_si128(hi,hi,0),_mm_clmulepi64_si128(hi,hi,17));
}
#else
inline F mul(F a, F b) { return plain(a,b); }
inline F square(F a) { return plain(a,a); }
#endif

inline F power(F x, U n) {
    F r = 1;
    Half lo = static_cast<Half>(n), hi = static_cast<Half>(n >> 128);
    while (lo || hi) {
        if (lo & 1) r = mul(r,x);
        x = square(x);
        lo = (lo >> 1) ^ (hi << 127);
        hi >>= 1;
    }
    return r;
}

inline F inverse(F x) {
    if (!x) throw std::invalid_argument("division by zero");
    return power(x,N-1);
}
} // namespace field256
#endif
