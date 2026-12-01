#include "poly/fp.hpp"
#include "nt/nt.hpp"

namespace ab {
u64 next_prime_below(u64 p) {
    do --p;
    while (!is_prime64(p));
    return p;
}
FpPoly Fp::add(const FpPoly& a, const FpPoly& b) const {
    FpPoly r = a;
    if (r.c.size() < b.c.size()) r.c.resize(b.c.size());
    for (std::size_t i = 0; i < b.c.size(); ++i) r.c[i] = addmod(r.c[i], b.c[i], p);
    r.trim();
    return r;
}
FpPoly Fp::sub(const FpPoly& a, const FpPoly& b) const {
    FpPoly r = a;
    if (r.c.size() < b.c.size()) r.c.resize(b.c.size());
    for (std::size_t i = 0; i < b.c.size(); ++i) r.c[i] = submod(r.c[i], b.c[i], p);
    r.trim();
    return r;
}
FpPoly Fp::mul(const FpPoly& a, const FpPoly& b) const {
    FpPoly r;
    if (a.is_zero() || b.is_zero()) return r;
    std::size_t na = a.c.size(), nb = b.c.size();
    r.c.assign(na + nb - 1, 0);
    if (p < (1ull << 31)) {
        // accumulate with lazy reduction
        for (std::size_t k = 0; k < na + nb - 1; ++k) {
            u64 s = 0;
            std::size_t lo = k >= nb ? k - nb + 1 : 0, hi = std::min(k, na - 1);
            for (std::size_t i = lo; i <= hi; ++i) {
                s += a.c[i] * b.c[k - i];
                if (s >= (1ull << 63)) s %= p;
            }
            r.c[k] = s % p;
        }
    } else {
        for (std::size_t i = 0; i < na; ++i)
            if (a.c[i])
                for (std::size_t j = 0; j < nb; ++j) r.c[i + j] = addmod(r.c[i + j], mulmod(a.c[i], b.c[j], p), p);
    }
    r.trim();
    return r;
}
void Fp::divrem(const FpPoly& a, const FpPoly& b, FpPoly& q, FpPoly& r) const {
    if (b.is_zero()) throw MathError("polynomial division by zero");
    FpPoly rr = a, qq;
    int db = b.deg();
    u64 inv = invmod(b.c.back(), p);
    if (rr.deg() >= db) qq.c.assign(static_cast<std::size_t>(rr.deg() - db + 1), 0);
    bool small = p < (1ull << 31);
    for (int i = rr.deg(); i >= db; --i) {
        u64 k = rr.c[static_cast<std::size_t>(i)];
        if (!k) continue;
        k = mulmod(k, inv, p);
        std::size_t off = static_cast<std::size_t>(i - db);
        qq.c[off] = k;
        if (small) {
            u64 nk = p - k;
            for (std::size_t j = 0; j < b.c.size(); ++j) rr.c[off + j] = (rr.c[off + j] + nk * b.c[j]) % p;
        } else {
            for (std::size_t j = 0; j < b.c.size(); ++j) rr.c[off + j] = submod(rr.c[off + j], mulmod(k, b.c[j], p), p);
        }
    }
    rr.trim();
    qq.trim();
    q = std::move(qq);
    r = std::move(rr);
}
FpPoly Fp::rem(const FpPoly& a, const FpPoly& b) const {
    if (a.deg() < b.deg()) return a;
    FpPoly q, r;
    divrem(a, b, q, r);
    return r;
}
FpPoly Fp::quo(const FpPoly& a, const FpPoly& b) const {
    FpPoly q, r;
    divrem(a, b, q, r);
    return q;
}
FpPoly Fp::scale(const FpPoly& a, u64 k) const {
    FpPoly r = a;
    for (auto& x : r.c) x = mulmod(x, k, p);
    r.trim();
    return r;
}
FpPoly Fp::monic(const FpPoly& a) const { return a.is_zero() ? a : scale(a, invmod(a.c.back(), p)); }
FpPoly Fp::gcd(FpPoly a, FpPoly b) const {
    while (!b.is_zero()) {
        FpPoly r = rem(a, b);
        a = std::move(b);
        b = std::move(r);
    }
    return monic(a);
}
FpPoly Fp::xgcd(const FpPoly& a, const FpPoly& b, FpPoly& s, FpPoly& t) const {
    FpPoly r0 = a, r1 = b, s0{{1}}, s1, t0, t1{{1}};
    while (!r1.is_zero()) {
        FpPoly q, r;
        divrem(r0, r1, q, r);
        r0 = std::move(r1);
        r1 = std::move(r);
        FpPoly ns = sub(s0, mul(q, s1)), nt = sub(t0, mul(q, t1));
        s0 = std::move(s1);
        s1 = std::move(ns);
        t0 = std::move(t1);
        t1 = std::move(nt);
    }
    u64 k = invmod(r0.c.back(), p);
    s = scale(s0, k);
    t = scale(t0, k);
    return scale(r0, k);
}
FpPoly Fp::diff(const FpPoly& a) const {
    FpPoly r;
    for (std::size_t i = 1; i < a.c.size(); ++i) r.c.push_back(mulmod(a.c[i], i % p, p));
    r.trim();
    return r;
}
FpPoly Fp::powmod(const FpPoly& a, const BigInt& e, const FpPoly& m) const {
    FpPoly r{{1}}, x = rem(a, m);
    r = rem(r, m);
    for (std::size_t i = e.bits(); i-- > 0;) {
        r = rem(mul(r, r), m);
        if (e.bit(i)) r = rem(mul(r, x), m);
    }
    return r;
}
FpPoly Fp::from(const ZPoly& z) const {
    FpPoly r;
    for (auto& x : z.c) r.c.push_back(x.mod_u64(p));
    r.trim();
    return r;
}
std::vector<std::pair<FpPoly, int>> Fp::ddf(const FpPoly& f0) const {
    std::vector<std::pair<FpPoly, int>> out;
    FpPoly f = f0, x{{0, 1}}, h = rem(x, f);
    for (int d = 1; 2 * d <= f.deg(); ++d) {
        h = powmod(h, BigInt(p), f);
        FpPoly g = gcd(f, sub(h, x));
        if (g.deg() > 0) {
            out.emplace_back(g, d);
            f = quo(f, g);
            h = rem(h, f);
        }
    }
    if (f.deg() > 0) out.emplace_back(monic(f), f.deg());
    return out;
}
std::vector<FpPoly> Fp::edf(const FpPoly& f, int d, Rng& R) const {
    if (f.deg() == d) return {f};
    for (;;) {
        FpPoly a;
        for (int i = 0; i < f.deg(); ++i) a.c.push_back(R.below(p));
        a.trim();
        if (a.deg() < 1) continue;
        FpPoly b;
        if (p == 2) {  // trace map
            b = a;
            for (int i = 1; i < d; ++i) {
                a = rem(mul(a, a), f);
                b = add(b, a);
            }
        } else {
            b = sub(powmod(a, (pow(BigInt(p), static_cast<u64>(d)) - BigInt(1)) >> 1, f), FpPoly{{1}});
        }
        FpPoly g = gcd(f, b);
        if (g.deg() > 0 && g.deg() < f.deg()) {
            auto u = edf(g, d, R), v = edf(quo(f, g), d, R);
            u.insert(u.end(), v.begin(), v.end());
            return u;
        }
    }
}
std::vector<FpPoly> Fp::factor_sqfree(const FpPoly& f, Rng& R) const {
    std::vector<FpPoly> out;
    for (auto& [g, d] : ddf(f)) {
        auto v = edf(monic(g), d, R);
        out.insert(out.end(), v.begin(), v.end());
    }
    return out;
}
std::vector<std::pair<FpPoly, int>> Fp::factor(const FpPoly& f0, Rng& R) const {
    std::vector<std::pair<FpPoly, int>> out;
    if (f0.deg() < 1) return out;
    // square-free decomposition in characteristic p
    FpPoly f = monic(f0);
    auto put = [&](const FpPoly& g, int m) {
        for (auto& h : factor_sqfree(g, R)) out.emplace_back(h, m);
    };
    int scale_mult = 1;
    while (f.deg() > 0) {
        FpPoly d = diff(f);
        if (!d.is_zero()) {
            FpPoly c = gcd(f, d), w = quo(f, c);
            for (int i = 1; w.deg() > 0; ++i) {
                FpPoly y = gcd(w, c), g = quo(w, y);
                if (g.deg() > 0) put(monic(g), i * scale_mult);
                w = y;
                c = quo(c, y);
            }
            f = c;
        }
        if (f.deg() > 0) {  // f is a p-th power
            FpPoly g;
            for (std::size_t i = 0; i < f.c.size(); i += p) g.c.push_back(f.c[i]);
            f = g;
            scale_mult *= static_cast<int>(p);
        }
    }
    return out;
}
}  // namespace ab
