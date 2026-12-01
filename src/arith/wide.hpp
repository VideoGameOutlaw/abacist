// 64x64 -> 128 primitives. Uses the compiler's 128-bit type when present and a
// standard-C++ fallback otherwise (force it with -DABACIST_PORTABLE_WIDE).
#pragma once
#include <bit>
#include <cstddef>
#include <cstdint>

namespace ab {
using u8 = std::uint8_t;
using u16 = std::uint16_t;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i64 = std::int64_t;

#if defined(__SIZEOF_INT128__) && !defined(ABACIST_PORTABLE_WIDE)
#define ABACIST_HAS_U128 1
__extension__ typedef unsigned __int128 u128;
#endif

struct W2 {
    u64 hi, lo;
};

inline W2 mulw(u64 a, u64 b) {
#ifdef ABACIST_HAS_U128
    u128 t = static_cast<u128>(a) * b;
    return {static_cast<u64>(t >> 64), static_cast<u64>(t)};
#else
    u64 al = a & 0xffffffffu, ah = a >> 32, bl = b & 0xffffffffu, bh = b >> 32;
    u64 ll = al * bl, lh = al * bh, hl = ah * bl, hh = ah * bh;
    u64 mid = (ll >> 32) + (lh & 0xffffffffu) + (hl & 0xffffffffu);
    return {hh + (lh >> 32) + (hl >> 32) + (mid >> 32), (mid << 32) | (ll & 0xffffffffu)};
#endif
}

// a*b + c + d never overflows 128 bits.
inline W2 mulw2(u64 a, u64 b, u64 c, u64 d) {
#ifdef ABACIST_HAS_U128
    u128 t = static_cast<u128>(a) * b + c + d;
    return {static_cast<u64>(t >> 64), static_cast<u64>(t)};
#else
    W2 r = mulw(a, b);
    r.lo += c;
    r.hi += r.lo < c;
    r.lo += d;
    r.hi += r.lo < d;
    return r;
#endif
}

inline u64 addc(u64 a, u64 b, u64& carry) {
    u64 s = a + b;
    u64 c1 = s < a;
    u64 r = s + carry;
    carry = c1 | static_cast<u64>(r < s);
    return r;
}
inline u64 subb(u64 a, u64 b, u64& borrow) {
    u64 d = a - b;
    u64 b1 = a < b;
    u64 r = d - borrow;
    borrow = b1 | static_cast<u64>(d < borrow);
    return r;
}

// (hi:lo) / d with hi < d. Returns the quotient and stores the remainder.
inline u64 divw(u64 hi, u64 lo, u64 d, u64& rem) {
#if defined(ABACIST_HAS_U128) && defined(__x86_64__) && defined(__GNUC__)
    u64 q, r;
    __asm__("divq %4" : "=a"(q), "=d"(r) : "0"(lo), "1"(hi), "r"(d) : "cc");
    rem = r;
    return q;
#elif defined(ABACIST_HAS_U128)
    u128 n = (static_cast<u128>(hi) << 64) | lo;
    u64 q = static_cast<u64>(n / d);
    rem = lo - q * d;
    return q;
#else
    int s = std::countl_zero(d);
    if (s) {
        d <<= s;
        hi = (hi << s) | (lo >> (64 - s));
        lo <<= s;
    }
    u64 d1 = d >> 32, d0 = d & 0xffffffffu, u1 = lo >> 32, u0 = lo & 0xffffffffu;
    u64 q1 = hi / d1, r = hi - q1 * d1;
    while ((q1 >> 32) || q1 * d0 > ((r << 32) | u1)) {
        --q1;
        r += d1;
        if (r >> 32) break;
    }
    u64 un = ((hi << 32) | u1) - q1 * d;
    u64 q0 = un / d1;
    r = un - q0 * d1;
    while ((q0 >> 32) || q0 * d0 > ((r << 32) | u0)) {
        --q0;
        r += d1;
        if (r >> 32) break;
    }
    rem = (((un << 32) | u0) - q0 * d) >> s;
    return (q1 << 32) + q0;
#endif
}

inline u64 mulmod(u64 a, u64 b, u64 m) {
    W2 w = mulw(a, b);
    u64 r;
    divw(w.hi % m, w.lo, m, r);
    return r;
}
inline u64 addmod(u64 a, u64 b, u64 m) { return a >= m - b ? a - (m - b) : a + b; }
inline u64 submod(u64 a, u64 b, u64 m) { return a >= b ? a - b : a + (m - b); }
inline u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1 % m;
    a %= m;
    for (; e; e >>= 1) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
    }
    return r;
}
// Inverse of a modulo m, gcd(a, m) = 1.
inline u64 invmod(u64 a, u64 m) {
    i64 t0 = 0, t1 = 1;
    u64 r0 = m, r1 = a % m;
    while (r1) {
        u64 q = r0 / r1;
        u64 r = r0 - q * r1;
        r0 = r1;
        r1 = r;
        i64 t = t0 - static_cast<i64>(q) * t1;
        t0 = t1;
        t1 = t;
    }
    return t0 < 0 ? m - static_cast<u64>(-t0) : static_cast<u64>(t0);
}
// Montgomery arithmetic modulo an odd 64-bit number below 2^63.
struct Mont64 {
    u64 m = 1, ni = 1, r1 = 0, r2 = 0;
    Mont64() = default;
    explicit Mont64(u64 mod) : m(mod) {
        ni = m;
        for (int i = 0; i < 6; ++i) ni *= 2 - m * ni;
        ni = ~ni + 1;
        r1 = (~0ull % m + 1) % m;
        r2 = mulmod(r1, r1, m);
    }
    u64 mul(u64 a, u64 b) const {
        W2 t = mulw(a, b);
        u64 q = t.lo * ni;
        W2 s = mulw(q, m);
        u64 hi = t.hi + s.hi + (t.lo != 0);
        return hi >= m ? hi - m : hi;
    }
    u64 in(u64 a) const { return mul(a % m, r2); }
    u64 out(u64 a) const { return mul(a, 1); }
    u64 add(u64 a, u64 b) const {
        u64 s = a + b;
        return s >= m ? s - m : s;
    }
    u64 sub(u64 a, u64 b) const { return a >= b ? a - b : a + m - b; }
    u64 pow(u64 a, u64 e) const {
        u64 r = r1;
        for (; e; e >>= 1) {
            if (e & 1) r = mul(r, a);
            a = mul(a, a);
        }
        return r;
    }
};
}  // namespace ab
