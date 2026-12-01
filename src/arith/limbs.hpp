// Limb-array kernels (little endian, 64-bit limbs) and a small-buffer limb vector.
#pragma once
#include <algorithm>
#include <cstring>
#include <utility>

#include "arith/wide.hpp"

namespace ab {

class Limbs {
    static constexpr u32 INL = 2;
    u32 n_ = 0, cap_ = INL;
    union {
        u64 in_[INL];
        u64* p_;
    };

public:
    Limbs() { in_[0] = in_[1] = 0; }
    Limbs(const Limbs& o) : Limbs() { assign(o.data(), o.n_); }
    Limbs(Limbs&& o) noexcept : Limbs() { swap(o); }
    Limbs& operator=(const Limbs& o) {
        if (this != &o) assign(o.data(), o.n_);
        return *this;
    }
    Limbs& operator=(Limbs&& o) noexcept {
        swap(o);
        return *this;
    }
    ~Limbs() {
        if (cap_ > INL) delete[] p_;
    }
    void swap(Limbs& o) noexcept {
        std::swap(n_, o.n_);
        std::swap(cap_, o.cap_);
        u64 t[INL];
        std::memcpy(t, in_, sizeof t);
        std::memcpy(in_, o.in_, sizeof t);
        std::memcpy(o.in_, t, sizeof t);
    }
    u64* data() { return cap_ > INL ? p_ : in_; }
    const u64* data() const { return cap_ > INL ? p_ : in_; }
    std::size_t size() const { return n_; }
    bool empty() const { return n_ == 0; }
    u64& operator[](std::size_t i) { return data()[i]; }
    u64 operator[](std::size_t i) const { return data()[i]; }
    void reserve(std::size_t c) {
        if (c <= cap_) return;
        u64* q = new u64[c];
        std::memcpy(q, data(), n_ * sizeof(u64));
        if (cap_ > INL) delete[] p_;
        p_ = q;
        cap_ = static_cast<u32>(c);
    }
    void resize(std::size_t k) {
        if (k > cap_) reserve(std::max<std::size_t>(k, n_ ? cap_ * 3 / 2 : k));
        if (k > n_) std::memset(data() + n_, 0, (k - n_) * sizeof(u64));
        n_ = static_cast<u32>(k);
    }
    void assign(const u64* s, std::size_t k) {
        if (k > cap_) {
            n_ = 0;
            reserve(k);
        }
        if (k) std::memmove(data(), s, k * sizeof(u64));
        n_ = static_cast<u32>(k);
    }
    void push_back(u64 v) {
        resize(n_ + 1);
        data()[n_ - 1] = v;
    }
    u64 back() const { return data()[n_ - 1]; }
    void trim() {
        const u64* d = data();
        while (n_ && d[n_ - 1] == 0) --n_;
    }
};

namespace mp {
inline int cmp(const u64* a, std::size_t an, const u64* b, std::size_t bn) {
    if (an != bn) return an < bn ? -1 : 1;
    for (std::size_t i = an; i-- > 0;)
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}
// r = a + b, an >= bn; returns carry.
inline u64 add(u64* r, const u64* a, std::size_t an, const u64* b, std::size_t bn) {
    u64 c = 0;
    std::size_t i = 0;
    for (; i < bn; ++i) r[i] = addc(a[i], b[i], c);
    for (; i < an; ++i) {
        u64 s = a[i] + c;
        c = s < c;
        r[i] = s;
    }
    return c;
}
// r = a - b, an >= bn; returns borrow.
inline u64 sub(u64* r, const u64* a, std::size_t an, const u64* b, std::size_t bn) {
    u64 c = 0;
    std::size_t i = 0;
    for (; i < bn; ++i) r[i] = subb(a[i], b[i], c);
    for (; i < an; ++i) {
        u64 s = a[i] - c;
        c = a[i] < c;
        r[i] = s;
    }
    return c;
}
inline u64 mul1(u64* r, const u64* a, std::size_t n, u64 b, u64 c = 0) {
    for (std::size_t i = 0; i < n; ++i) {
        W2 w = mulw2(a[i], b, c, 0);
        r[i] = w.lo;
        c = w.hi;
    }
    return c;
}
inline u64 addmul1(u64* r, const u64* a, std::size_t n, u64 b) {
    u64 c = 0;
    for (std::size_t i = 0; i < n; ++i) {
        W2 w = mulw2(a[i], b, r[i], c);
        r[i] = w.lo;
        c = w.hi;
    }
    return c;
}
inline u64 submul1(u64* r, const u64* a, std::size_t n, u64 b) {
    u64 c = 0;
    for (std::size_t i = 0; i < n; ++i) {
        W2 w = mulw2(a[i], b, c, 0);
        u64 t = r[i] - w.lo;
        c = w.hi + (r[i] < w.lo);
        r[i] = t;
    }
    return c;
}
inline u64 divrem1(u64* q, const u64* a, std::size_t n, u64 d) {
    u64 r = 0;
    for (std::size_t i = n; i-- > 0;) q[i] = divw(r, a[i], d, r);
    return r;
}
inline void shl(u64* r, const u64* a, std::size_t n, int s) {  // r has n+1 limbs
    u64 c = 0;
    for (std::size_t i = 0; i < n; ++i) {
        u64 v = a[i];
        r[i] = (v << s) | c;
        c = s ? v >> (64 - s) : 0;
    }
    r[n] = c;
}
// r gets an+bn limbs and must not alias the inputs. an, bn >= 1.
void mul(u64* r, const u64* a, std::size_t an, const u64* b, std::size_t bn);
void mul_school(u64* r, const u64* a, std::size_t an, const u64* b, std::size_t bn);
void mul_ntt(u64* r, const u64* a, std::size_t an, const u64* b, std::size_t bn);

struct Thresholds {
    std::size_t karatsuba = 32, toom3 = 160, ntt = 2200, bz = 80, hgcd = 220;
};
extern Thresholds tuning;
}  // namespace mp
}  // namespace ab
