// Sparse multivariate polynomials, distributed, sorted by descending lex order. At most 16 variables.
#pragma once
#include <algorithm>
#include <array>
#include <unordered_map>

#include "poly/upoly.hpp"

namespace ab {
constexpr int NVARS = 16;
struct Mono {
    std::array<u16, NVARS> e{};
    auto operator<=>(const Mono&) const = default;
    u32 deg() const {
        u32 s = 0;
        for (u16 x : e) s += x;
        return s;
    }
    bool is_one() const { return *this == Mono{}; }
    Mono operator*(const Mono& o) const {
        Mono r;
        for (std::size_t i = 0; i < NVARS; ++i) {
            u32 s = static_cast<u32>(e[i]) + o.e[i];
            if (s > 0xffff) throw MathError("exponent overflow");
            r.e[i] = static_cast<u16>(s);
        }
        return r;
    }
    bool divides(const Mono& o) const {
        for (std::size_t i = 0; i < NVARS; ++i)
            if (e[i] > o.e[i]) return false;
        return true;
    }
    Mono operator/(const Mono& o) const {  // requires o.divides(*this)
        Mono r;
        for (std::size_t i = 0; i < NVARS; ++i) r.e[i] = static_cast<u16>(e[i] - o.e[i]);
        return r;
    }
    static Mono var(int v, int k = 1) {
        Mono m;
        m.e[static_cast<std::size_t>(v)] = static_cast<u16>(k);
        return m;
    }
};
inline Mono mono_lcm(const Mono& a, const Mono& b) {
    Mono r;
    for (std::size_t i = 0; i < NVARS; ++i) r.e[i] = std::max(a.e[i], b.e[i]);
    return r;
}
inline Mono mono_gcd(const Mono& a, const Mono& b) {
    Mono r;
    for (std::size_t i = 0; i < NVARS; ++i) r.e[i] = std::min(a.e[i], b.e[i]);
    return r;
}
struct MonoHash {
    std::size_t operator()(const Mono& m) const {
        u64 h = 0xcbf29ce484222325ull;
        for (u16 x : m.e) h = (h ^ x) * 0x100000001b3ull;
        return static_cast<std::size_t>(h ^ (h >> 31));
    }
};

// Prime field element; the modulus is a thread-local set by ZpScope.
struct Zp {
    u64 v = 0;
    static thread_local u64 p;
    Zp() = default;
    Zp(i64 x) : v(x < 0 ? p - static_cast<u64>(-x) % p : static_cast<u64>(x) % p) {
        if (v == p) v = 0;
    }
    static Zp raw(u64 x) {
        Zp r;
        r.v = x;
        return r;
    }
    bool is_zero() const { return v == 0; }
    bool is_one() const { return v == 1; }
    bool operator==(const Zp&) const = default;
    Zp operator-() const { return raw(v ? p - v : 0); }
    friend Zp operator+(Zp a, Zp b) { return raw(addmod(a.v, b.v, p)); }
    friend Zp operator-(Zp a, Zp b) { return raw(submod(a.v, b.v, p)); }
    friend Zp operator*(Zp a, Zp b) { return raw(mulmod(a.v, b.v, p)); }
    friend Zp operator/(Zp a, Zp b) {
        if (!b.v) throw MathError("division by zero");
        return a * raw(invmod(b.v, p));
    }
};
struct ZpScope {
    u64 old;
    explicit ZpScope(u64 p) : old(Zp::p) { Zp::p = p; }
    ~ZpScope() { Zp::p = old; }
    ZpScope(const ZpScope&) = delete;
    ZpScope& operator=(const ZpScope&) = delete;
};

template <class C>
struct MPolyT {
    std::vector<std::pair<Mono, C>> t;
    MPolyT() = default;
    MPolyT(const C& c) {
        if (!c.is_zero()) t.emplace_back(Mono{}, c);
    }
    template <std::integral T>
    MPolyT(T v) : MPolyT(C(static_cast<i64>(v))) {}
    static MPolyT var(int v, int k = 1) { return term(Mono::var(v, k), C(1)); }
    static MPolyT term(const Mono& m, const C& c) {
        MPolyT r;
        if (!c.is_zero()) r.t.emplace_back(m, c);
        return r;
    }
    static MPolyT from_terms(std::vector<std::pair<Mono, C>> v) {
        std::sort(v.begin(), v.end(), [](auto& a, auto& b) { return a.first > b.first; });
        MPolyT r;
        for (auto& x : v) {
            if (!r.t.empty() && r.t.back().first == x.first)
                r.t.back().second = r.t.back().second + x.second;
            else
                r.t.push_back(std::move(x));
            if (r.t.back().second.is_zero()) r.t.pop_back();
        }
        return r;
    }
    bool is_zero() const { return t.empty(); }
    bool is_const() const { return t.empty() || (t.size() == 1 && t[0].first.is_one()); }
    bool is_one() const { return t.size() == 1 && t[0].first.is_one() && t[0].second.is_one(); }
    C constant() const { return t.empty() || !t.back().first.is_one() ? C() : t.back().second; }
    const C& lc() const { return t[0].second; }
    bool operator==(const MPolyT& o) const { return t == o.t; }
    int deg(int v) const {
        int d = -1;
        for (auto& x : t) d = std::max<int>(d, x.first.e[static_cast<std::size_t>(v)]);
        return d;
    }
    int total_deg() const {
        int d = -1;
        for (auto& x : t) d = std::max(d, static_cast<int>(x.first.deg()));
        return d;
    }
    u32 vars() const {
        u32 m = 0;
        for (auto& x : t)
            for (int i = 0; i < NVARS; ++i)
                if (x.first.e[static_cast<std::size_t>(i)]) m |= 1u << i;
        return m;
    }
    bool has(int v) const { return (vars() >> v) & 1; }
    MPolyT operator-() const {
        MPolyT r = *this;
        for (auto& x : r.t) x.second = -x.second;
        return r;
    }
    static MPolyT merge(const MPolyT& a, const MPolyT& b, bool neg) {
        MPolyT r;
        r.t.reserve(a.t.size() + b.t.size());
        std::size_t i = 0, j = 0;
        while (i < a.t.size() || j < b.t.size()) {
            if (j == b.t.size() || (i < a.t.size() && a.t[i].first > b.t[j].first)) {
                r.t.push_back(a.t[i++]);
            } else if (i == a.t.size() || b.t[j].first > a.t[i].first) {
                r.t.emplace_back(b.t[j].first, neg ? -b.t[j].second : b.t[j].second);
                ++j;
            } else {
                C c = neg ? a.t[i].second - b.t[j].second : a.t[i].second + b.t[j].second;
                if (!c.is_zero()) r.t.emplace_back(a.t[i].first, std::move(c));
                ++i;
                ++j;
            }
        }
        return r;
    }
    friend MPolyT operator+(const MPolyT& a, const MPolyT& b) { return merge(a, b, false); }
    friend MPolyT operator-(const MPolyT& a, const MPolyT& b) { return merge(a, b, true); }
    MPolyT mul_term(const Mono& m, const C& c) const {
        MPolyT r;
        if (c.is_zero()) return r;
        r.t.reserve(t.size());
        for (auto& x : t) r.t.emplace_back(x.first * m, x.second * c);
        return r;
    }
    MPolyT scale(const C& c) const { return mul_term(Mono{}, c); }
    friend MPolyT operator*(const MPolyT& a, const MPolyT& b) {
        if (a.is_zero() || b.is_zero()) return {};
        if (a.t.size() == 1) return b.mul_term(a.t[0].first, a.t[0].second);
        if (b.t.size() == 1) return a.mul_term(b.t[0].first, b.t[0].second);
        std::unordered_map<Mono, C, MonoHash> h;
        h.reserve(a.t.size() * b.t.size() / 2 + 8);
        for (auto& x : a.t)
            for (auto& y : b.t) {
                C& s = h[x.first * y.first];
                s = s + x.second * y.second;
            }
        MPolyT r;
        r.t.reserve(h.size());
        for (auto& [m, c] : h)
            if (!c.is_zero()) r.t.emplace_back(m, std::move(c));
        std::sort(r.t.begin(), r.t.end(), [](auto& x, auto& y) { return x.first > y.first; });
        return r;
    }
    // exact division; false when b does not divide a
    static bool divides(const MPolyT& a, const MPolyT& b, MPolyT& q) {
        if (b.is_zero()) throw MathError("division by zero polynomial");
        q = MPolyT();
        if (b.t.size() == 1) {
            C inv = C(1) / b.t[0].second;
            for (auto& x : a.t) {
                if (!b.t[0].first.divides(x.first)) return false;
                q.t.emplace_back(x.first / b.t[0].first, x.second * inv);
            }
            return true;
        }
        for (int v = 0; v < NVARS; ++v)
            if (a.deg(v) < b.deg(v) && !a.is_zero()) return false;
        std::unordered_map<Mono, C, MonoHash> rest;
        std::vector<Mono> heap;
        for (auto& x : a.t) {
            rest.emplace(x.first, x.second);
            heap.push_back(x.first);
        }
        std::make_heap(heap.begin(), heap.end());
        C inv = C(1) / b.lc();
        const Mono& lm = b.t[0].first;
        while (!heap.empty()) {
            std::pop_heap(heap.begin(), heap.end());
            Mono m = heap.back();
            heap.pop_back();
            auto it = rest.find(m);
            if (it == rest.end()) continue;
            C c = it->second;
            rest.erase(it);
            if (c.is_zero()) continue;
            if (!lm.divides(m)) return false;
            Mono qm = m / lm;
            C qc = c * inv;
            for (std::size_t i = 1; i < b.t.size(); ++i) {
                Mono k = b.t[i].first * qm;
                auto [p, fresh] = rest.try_emplace(k);
                p->second = p->second - qc * b.t[i].second;
                if (fresh) {
                    heap.push_back(k);
                    std::push_heap(heap.begin(), heap.end());
                }
            }
            q.t.emplace_back(qm, std::move(qc));
        }
        return true;
    }
    friend MPolyT operator/(const MPolyT& a, const MPolyT& b) {
        MPolyT q;
        if (!divides(a, b, q)) throw MathError("inexact polynomial division");
        return q;
    }
    MPolyT diff(int v) const {
        std::vector<std::pair<Mono, C>> r;
        for (auto& x : t) {
            u16 k = x.first.e[static_cast<std::size_t>(v)];
            if (!k) continue;
            Mono m = x.first;
            --m.e[static_cast<std::size_t>(v)];
            r.emplace_back(m, x.second * C(static_cast<i64>(k)));
        }
        return from_terms(std::move(r));
    }
    UPoly<MPolyT> in(int v) const {  // as a univariate polynomial in variable v
        int d = deg(v);
        UPoly<MPolyT> r;
        if (d < 0) return r;
        r.c.resize(static_cast<std::size_t>(d) + 1);
        for (auto& x : t) {
            Mono m = x.first;
            std::size_t k = m.e[static_cast<std::size_t>(v)];
            m.e[static_cast<std::size_t>(v)] = 0;
            r.c[k].t.emplace_back(m, x.second);
        }
        return r;  // relative order inside each coefficient is preserved
    }
    static MPolyT out(const UPoly<MPolyT>& u, int v) {
        std::vector<std::pair<Mono, C>> r;
        for (std::size_t i = 0; i < u.c.size(); ++i)
            for (auto& x : u.c[i].t) {
                Mono m = x.first;
                m.e[static_cast<std::size_t>(v)] = static_cast<u16>(m.e[static_cast<std::size_t>(v)] + i);
                r.emplace_back(m, x.second);
            }
        return from_terms(std::move(r));
    }
    MPolyT subst(int v, const MPolyT& s) const {
        auto u = in(v);
        MPolyT r;
        for (std::size_t i = u.c.size(); i-- > 0;) r = r * s + u.c[i];
        return r;
    }
    Mono mono_content() const {
        if (t.empty()) return {};
        Mono m = t[0].first;
        for (auto& x : t) m = mono_gcd(m, x.first);
        return m;
    }
};
template <class C>
MPolyT<C> pow(const MPolyT<C>& a, unsigned e) {
    MPolyT<C> r(C(1)), b = a;
    for (; e; e >>= 1) {
        if (e & 1) r = r * b;
        if (e > 1) b = b * b;
    }
    return r;
}
using MPoly = MPolyT<Rational>;
using MPolyP = MPolyT<Zp>;

MPolyP gcd(const MPolyP& a, const MPolyP& b);  // Brown's dense modular algorithm
MPoly gcd(const MPoly& a, const MPoly& b);     // integer-primitive, positive leading coefficient
MPoly primitive(const MPoly& a, Rational* content = nullptr);
MPolyP reduce(const MPoly& a);                 // into the current prime field
MPoly content_in(const MPoly& a, int v);
MPoly resultant(const MPoly& a, const MPoly& b, int v);
MPoly discriminant(const MPoly& a, int v);
struct MFactors {
    Rational content{1};
    std::vector<std::pair<MPoly, int>> f;
};
MFactors factor(const MPoly& f);
std::vector<std::pair<MPoly, int>> sqfree(const MPoly& f);
ZPoly to_zpoly(const MPoly& f, int v);  // primitive integer image of a univariate polynomial
QPoly to_qpoly(const MPoly& f, int v);
MPoly from_qpoly(const QPoly& f, int v);

// Rational functions over Q, always in lowest terms with a primitive, positive denominator.
struct RatFunc {
    MPoly n, d{Rational(1)};
    RatFunc() = default;
    RatFunc(MPoly num) : n(std::move(num)) {}
    RatFunc(const Rational& r) : n(r) {}
    template <std::integral T>
    RatFunc(T v) : n(Rational(v)) {}
    RatFunc(MPoly num, MPoly den) : n(std::move(num)), d(std::move(den)) { norm(); }
    void norm();
    bool is_zero() const { return n.is_zero(); }
    bool is_one() const { return n == d; }
    bool is_poly() const { return d.is_const(); }
    bool is_const() const { return n.is_const() && d.is_const(); }
    Rational constant() const { return n.constant() / d.constant(); }
    bool has(int v) const { return n.has(v) || d.has(v); }
    u32 vars() const { return n.vars() | d.vars(); }
    bool operator==(const RatFunc& o) const { return n == o.n && d == o.d; }
    RatFunc operator-() const {
        RatFunc r = *this;
        r.n = -r.n;
        return r;
    }
    RatFunc inv() const {
        if (is_zero()) throw MathError("division by zero");
        RatFunc r;
        r.n = d;
        r.d = n;
        r.norm_sign();
        return r;
    }
    void norm_sign();
    RatFunc diff(int v) const { return RatFunc(n.diff(v) * d - n * d.diff(v), d * d); }
    RatFunc subst(int v, const RatFunc& s) const;
};
RatFunc operator+(const RatFunc& a, const RatFunc& b);
RatFunc operator-(const RatFunc& a, const RatFunc& b);
RatFunc operator*(const RatFunc& a, const RatFunc& b);
RatFunc operator/(const RatFunc& a, const RatFunc& b);
RatFunc pow(const RatFunc& a, i64 e);

// Algebraic number fields Q(alpha).
struct NFCtx {
    QPoly m;
};
struct NF {
    QPoly v;
    const NFCtx* k = nullptr;
    NF() = default;
    NF(i64 x) : v(Rational(x)) {}
    NF(const Rational& r) : v(r) {}
    NF(QPoly p, const NFCtx* c) : v(c ? p % c->m : p), k(c) {}
    bool is_zero() const { return v.is_zero(); }
    bool operator==(const NF& o) const { return v == o.v; }
    NF operator-() const { return NF(-v, k); }
    static const NFCtx* ctx(const NF& a, const NF& b) { return a.k ? a.k : b.k; }
    friend NF operator+(const NF& a, const NF& b) { return NF(a.v + b.v, ctx(a, b)); }
    friend NF operator-(const NF& a, const NF& b) { return NF(a.v - b.v, ctx(a, b)); }
    friend NF operator*(const NF& a, const NF& b) { return NF(a.v * b.v, ctx(a, b)); }
    NF inv() const;
    friend NF operator/(const NF& a, const NF& b) { return a * b.inv(); }
};
using NFPoly = UPoly<NF>;
std::vector<std::pair<NFPoly, int>> nf_factor(const NFPoly& f, const NFCtx& k);  // Trager
}  // namespace ab
