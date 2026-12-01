// Dense univariate polynomials over any exact coefficient type.
// Field-like coefficients need: default = 0, +,-,*,/, ==, is_zero(), construction from Rational or int.
#pragma once
#include <string>
#include <vector>

#include "arith/rational.hpp"

namespace ab {
template <class C>
struct UPoly {
    std::vector<C> c;  // c[i] is the coefficient of x^i; no trailing zeros
    UPoly() = default;
    UPoly(std::vector<C> v) : c(std::move(v)) { trim(); }
    UPoly(const C& k) {
        if (!k.is_zero()) c.push_back(k);
    }
    static UPoly mono(const C& k, std::size_t e) {
        UPoly r;
        if (!k.is_zero()) {
            r.c.resize(e + 1);
            r.c[e] = k;
        }
        return r;
    }
    void trim() {
        while (!c.empty() && c.back().is_zero()) c.pop_back();
    }
    bool is_zero() const { return c.empty(); }
    int deg() const { return static_cast<int>(c.size()) - 1; }
    const C& lc() const { return c.back(); }
    C at(int i) const { return i >= 0 && i < static_cast<int>(c.size()) ? c[static_cast<std::size_t>(i)] : C(); }
    bool operator==(const UPoly& o) const { return c == o.c; }
    UPoly operator-() const {
        UPoly r = *this;
        for (auto& x : r.c) x = -x;
        return r;
    }
    friend UPoly operator+(const UPoly& a, const UPoly& b) {
        UPoly r = a;
        if (r.c.size() < b.c.size()) r.c.resize(b.c.size());
        for (std::size_t i = 0; i < b.c.size(); ++i) r.c[i] = r.c[i] + b.c[i];
        r.trim();
        return r;
    }
    friend UPoly operator-(const UPoly& a, const UPoly& b) {
        UPoly r = a;
        if (r.c.size() < b.c.size()) r.c.resize(b.c.size());
        for (std::size_t i = 0; i < b.c.size(); ++i) r.c[i] = r.c[i] - b.c[i];
        r.trim();
        return r;
    }
    friend UPoly operator*(const UPoly& a, const UPoly& b) {
        UPoly r;
        if (a.is_zero() || b.is_zero()) return r;
        r.c.resize(a.c.size() + b.c.size() - 1);
        for (std::size_t i = 0; i < a.c.size(); ++i) {
            if (a.c[i].is_zero()) continue;
            for (std::size_t j = 0; j < b.c.size(); ++j)
                if (!b.c[j].is_zero()) r.c[i + j] = r.c[i + j] + a.c[i] * b.c[j];
        }
        r.trim();
        return r;
    }
    UPoly scale(const C& k) const {
        UPoly r = *this;
        for (auto& x : r.c) x = x * k;
        r.trim();
        return r;
    }
    UPoly shift(std::size_t k) const {
        UPoly r = *this;
        if (!r.is_zero()) r.c.insert(r.c.begin(), k, C());
        return r;
    }
    UPoly diff() const {
        UPoly r;
        for (std::size_t i = 1; i < c.size(); ++i) r.c.push_back(c[i] * C(static_cast<i64>(i)));
        r.trim();
        return r;
    }
    UPoly monic() const { return is_zero() ? *this : scale(C(1) / lc()); }
    C eval(const C& x) const {
        C r;
        for (std::size_t i = c.size(); i-- > 0;) r = r * x + c[i];
        return r;
    }
};
template <class C>
UPoly<C> pow(const UPoly<C>& a, unsigned e) {
    UPoly<C> r(C(1));
    for (unsigned i = 0; i < e; ++i) r = r * a;
    return r;
}
template <class C>
void divrem(const UPoly<C>& a, const UPoly<C>& b, UPoly<C>& q, UPoly<C>& r) {
    if (b.is_zero()) throw MathError("polynomial division by zero");
    UPoly<C> rr = a, qq;
    C inv = C(1) / b.lc();
    int db = b.deg();
    if (rr.deg() >= db) qq.c.resize(static_cast<std::size_t>(rr.deg() - db + 1));
    for (int i = rr.deg(); i >= db; --i) {
        C k = rr.c[static_cast<std::size_t>(i)];
        if (k.is_zero()) continue;
        k = k * inv;
        std::size_t off = static_cast<std::size_t>(i - db);
        qq.c[off] = k;
        for (std::size_t j = 0; j < b.c.size(); ++j)
            if (!b.c[j].is_zero()) rr.c[off + j] = rr.c[off + j] - k * b.c[j];
    }
    if (static_cast<int>(rr.c.size()) > db) rr.c.resize(static_cast<std::size_t>(db));
    rr.trim();
    qq.trim();
    q = std::move(qq);
    r = std::move(rr);
}
template <class C>
UPoly<C> operator/(const UPoly<C>& a, const UPoly<C>& b) {
    UPoly<C> q, r;
    divrem(a, b, q, r);
    return q;
}
template <class C>
UPoly<C> operator%(const UPoly<C>& a, const UPoly<C>& b) {
    UPoly<C> q, r;
    divrem(a, b, q, r);
    return r;
}
template <class C>
UPoly<C> gcd(UPoly<C> a, UPoly<C> b) {
    while (!b.is_zero()) {
        UPoly<C> r = a % b;
        a = std::move(b);
        b = r.monic();
    }
    return a.monic();
}
// s*a + t*b = g, g monic
template <class C>
UPoly<C> xgcd(const UPoly<C>& a, const UPoly<C>& b, UPoly<C>& s, UPoly<C>& t) {
    UPoly<C> r0 = a, r1 = b, s0(C(1)), s1, t0, t1(C(1));
    while (!r1.is_zero()) {
        UPoly<C> q, r;
        divrem(r0, r1, q, r);
        r0 = std::move(r1);
        r1 = std::move(r);
        UPoly<C> ns = s0 - q * s1, nt = t0 - q * t1;
        s0 = std::move(s1);
        s1 = std::move(ns);
        t0 = std::move(t1);
        t1 = std::move(nt);
    }
    if (r0.is_zero()) {
        s = s0;
        t = t0;
        return r0;
    }
    C k = C(1) / r0.lc();
    s = s0.scale(k);
    t = t0.scale(k);
    return r0.scale(k);
}
// s*a + t*b = c with deg s < deg b (needs gcd(a,b) | c)
template <class C>
void diophantine(const UPoly<C>& a, const UPoly<C>& b, const UPoly<C>& c, UPoly<C>& s, UPoly<C>& t) {
    UPoly<C> g = xgcd(a, b, s, t), q, r;
    divrem(c, g, q, r);
    if (!r.is_zero()) throw MathError("diophantine equation has no solution");
    s = s * q;
    t = t * q;
    if (!b.is_zero()) {
        UPoly<C> bb = b / g, aa = a / g;
        divrem(s, bb, q, r);
        s = r;
        t = t + q * aa;
    }
}
// Yun's square-free decomposition (characteristic zero): a = lc * prod r[i].first^r[i].second
template <class C>
std::vector<std::pair<UPoly<C>, int>> sqfree(const UPoly<C>& a0) {
    std::vector<std::pair<UPoly<C>, int>> out;
    if (a0.deg() < 1) return out;
    UPoly<C> a = a0.monic(), d = a.diff(), g = gcd(a, d), b = a / g, c = d / g, e = c - b.diff();
    for (int i = 1; b.deg() > 0; ++i) {
        UPoly<C> f = gcd(b, e);
        if (f.deg() > 0) out.emplace_back(f, i);
        b = b / f;
        c = e / f;
        e = c - b.diff();
    }
    return out;
}
// f(g(x))
template <class C>
UPoly<C> compose(const UPoly<C>& f, const UPoly<C>& g) {
    UPoly<C> r;
    for (std::size_t i = f.c.size(); i-- > 0;) r = r * g + UPoly<C>(f.c[i]);
    return r;
}
// Subresultant PRS over a domain: C needs operator/ to perform exact division.
// Returns the chain; chain.back() has the last nonzero remainder. res gets the resultant.
template <class C>
std::vector<UPoly<C>> subresultants(UPoly<C> a, UPoly<C> b, C& res) {
    std::vector<UPoly<C>> out;
    res = C();
    if (a.is_zero() || b.is_zero()) return out;
    int s = 1;
    if (a.deg() < b.deg()) {
        std::swap(a, b);
        if (a.deg() % 2 && b.deg() % 2) s = -s;
    }
    out.push_back(a);
    out.push_back(b);
    auto cpow = [](const C& x, int e) {
        C r(1);
        for (int i = 0; i < e; ++i) r = r * x;
        return r;
    };
    C g(1), h(1);
    while (b.deg() > 0) {
        int d = a.deg() - b.deg();
        if (a.deg() % 2 && b.deg() % 2) s = -s;
        // pseudo-remainder lc(b)^(d+1) a mod b
        UPoly<C> r = a;
        int e = d + 1;
        while (!r.is_zero() && r.deg() >= b.deg()) {
            C k = r.lc();
            std::size_t off = static_cast<std::size_t>(r.deg() - b.deg());
            r = r.scale(b.lc()) - b.scale(k).shift(off);
            --e;
        }
        if (e > 0) r = r.scale(cpow(b.lc(), e));
        a = b;
        if (r.is_zero()) return out;  // resultant 0
        C div = g * cpow(h, d);
        for (auto& x : r.c) x = x / div;
        b = r;
        out.push_back(b);
        g = a.lc();
        h = d == 0 ? h : d == 1 ? g : cpow(g, d) / cpow(h, d - 1);
    }
    int d = a.deg();
    C num = cpow(b.lc(), d);
    res = d == 0 ? C(1) : d == 1 ? num : num / cpow(h, d - 1);
    if (s < 0) res = -res;
    return out;
}
using QPoly = UPoly<Rational>;
using ZPoly = UPoly<BigInt>;  // only ring operations and exact division

inline ZPoly to_z(const QPoly& q, Rational* content = nullptr) {  // q = content * primitive
    ZPoly z;
    if (q.is_zero()) {
        if (content) *content = Rational(0);
        return z;
    }
    BigInt l(1), g;
    for (auto& x : q.c) l = lcm(l, x.den());
    for (auto& x : q.c) g = gcd(g, x.num() * (l / x.den()));
    if (q.lc().sign() < 0) g = -g;
    for (auto& x : q.c) z.c.push_back(x.num() * (l / x.den()) / g);
    if (content) *content = Rational(g, l);
    return z;
}
inline QPoly to_q(const ZPoly& z) {
    QPoly q;
    for (auto& x : z.c) q.c.push_back(Rational(x));
    return q;
}
ZPoly zmul(const ZPoly& a, const ZPoly& b);               // Kronecker substitution when large
bool zdivides(const ZPoly& a, const ZPoly& b, ZPoly& q);  // q = a / b when exact over Z
ZPoly primitive(const ZPoly& a, BigInt* content = nullptr);
ZPoly zgcd(const ZPoly& a, const ZPoly& b);               // modular gcd, primitive
std::vector<std::pair<ZPoly, int>> zsqfree(const ZPoly& a);
std::vector<ZPoly> zfactor_sqfree(const ZPoly& f);        // primitive square-free input
struct ZFactors {
    BigInt content{1};
    std::vector<std::pair<ZPoly, int>> f;
};
struct ZFactorStats {
    int van_hoeij = 0, local_factors = 0;
    u64 prime = 0;
};
extern thread_local ZFactorStats zfactor_stats;
ZFactors zfactor(const ZPoly& f);
// Degree-set irreducibility evidence: primes p whose factor degrees mod p leave only {0, n}.
std::vector<u64> irreducibility_primes(const ZPoly& f, int tries = 60);

// Certified real roots: disjoint dyadic intervals (a/2^k, b/2^k), or exact points, each with one root.
struct RootInterval {
    Rational lo, hi;
    int mult = 1;
    ZPoly factor;  // the square-free factor owning the root
};
std::vector<RootInterval> real_roots(const ZPoly& f);      // Vincent-Collins-Akritas
void refine(RootInterval& r, const Rational& width);
int sturm_count(const ZPoly& f, const Rational& a, const Rational& b);  // roots in (a, b]
}  // namespace ab
