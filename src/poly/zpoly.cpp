// Integer polynomials: Kronecker multiplication, modular gcd, square-free parts, root isolation.
#include "poly/fp.hpp"

namespace ab {
ZPoly zmul(const ZPoly& a, const ZPoly& b) {
    if (std::min(a.c.size(), b.c.size()) < 24) return a * b;
    std::size_t ba = 0, bb = 0;
    for (auto& x : a.c) ba = std::max(ba, x.bits());
    for (auto& x : b.c) bb = std::max(bb, x.bits());
    std::size_t slot = (ba + bb + static_cast<std::size_t>(std::bit_width(std::min(a.c.size(), b.c.size()))) + 2 + 63) / 64;
    auto pack = [&](const ZPoly& f) {  // value of f at 2^(64 slot), assembled from positive and negative parts
        std::vector<u64> pos(f.c.size() * slot), neg(f.c.size() * slot);
        for (std::size_t i = 0; i < f.c.size(); ++i) {
            auto& l = f.c[i].limbs();
            auto& t = f.c[i].is_neg() ? neg : pos;
            std::copy(l.data(), l.data() + l.size(), t.begin() + static_cast<std::ptrdiff_t>(i * slot));
        }
        return BigInt::from_limbs(pos.data(), pos.size()) - BigInt::from_limbs(neg.data(), neg.size());
    };
    BigInt P = pack(a) * pack(b);
    bool neg = P.is_neg();
    std::size_t n = a.c.size() + b.c.size() - 1;
    ZPoly r;
    r.c.resize(n);
    std::vector<u64> w(P.limbs().data(), P.limbs().data() + P.size());
    w.resize((n + 1) * slot);
    u64 carry = 0;
    for (std::size_t i = 0; i < n; ++i) {
        u64* s = &w[i * slot];
        for (std::size_t j = 0; carry && j < slot; ++j) {
            s[j] += carry;
            carry = s[j] == 0;
        }
        bool top = s[slot - 1] >> 63;
        if (top) {  // two's complement digit
            u64 c = 1;
            for (std::size_t j = 0; j < slot; ++j) {
                s[j] = ~s[j] + c;
                c = c && s[j] == 0;
            }
        }
        r.c[i] = BigInt::from_limbs(s, slot, top != neg);
        carry = top || carry;
    }
    r.trim();
    return r;
}
bool zdivides(const ZPoly& a, const ZPoly& b, ZPoly& q) {
    if (b.is_zero()) return false;
    q = ZPoly();
    if (a.is_zero()) return true;
    if (a.deg() < b.deg()) return false;
    if (!a.c[0].is_zero() && (b.c[0].is_zero() || !(a.c[0] % b.c[0]).is_zero())) return false;
    ZPoly r = a;
    q.c.resize(static_cast<std::size_t>(a.deg() - b.deg() + 1));
    for (int i = a.deg(); i >= b.deg(); --i) {
        BigInt& t = r.c[static_cast<std::size_t>(i)];
        if (t.is_zero()) continue;
        BigInt k, m;
        tdivrem(t, b.lc(), k, m);
        if (!m.is_zero()) return false;
        std::size_t off = static_cast<std::size_t>(i - b.deg());
        for (std::size_t j = 0; j < b.c.size(); ++j) r.c[off + j] -= k * b.c[j];
        q.c[off] = std::move(k);
    }
    r.trim();
    return r.is_zero();
}
ZPoly primitive(const ZPoly& a, BigInt* content) {
    BigInt g;
    for (auto& x : a.c) {
        g = gcd(g, x);
        if (g.is_unit()) break;
    }
    if (!a.is_zero() && a.lc().is_neg()) g = -g;
    if (content) *content = g;
    ZPoly r = a;
    if (!g.is_one() && !g.is_zero())
        for (auto& x : r.c) x /= g;
    return r;
}
ZPoly zgcd(const ZPoly& a0, const ZPoly& b0) {
    if (a0.is_zero()) return primitive(b0);
    if (b0.is_zero()) return primitive(a0);
    ZPoly a = primitive(a0), b = primitive(b0);
    if (a.deg() == 0 || b.deg() == 0) return ZPoly(BigInt(1));
    BigInt lg = gcd(a.lc(), b.lc()), M(1);
    ZPoly acc, last;
    int best = std::min(a.deg(), b.deg()) + 1;
    u64 p = (1ull << 61) - 1;
    for (;; p = next_prime_below(p)) {
        if (lg.mod_u64(p) == 0) continue;
        Fp F{p};
        FpPoly g = F.gcd(F.from(a), F.from(b));
        if (g.deg() == 0) return ZPoly(BigInt(1));
        if (g.deg() > best) continue;
        g = F.scale(g, lg.mod_u64(p));
        if (g.deg() < best) {
            best = g.deg();
            M = BigInt(1);
            acc = ZPoly();
        }
        ZPoly nx;
        BigInt Mp(p);
        u64 inv = invmod(M.mod_u64(p), p);
        acc.c.resize(g.c.size());
        for (std::size_t i = 0; i < g.c.size(); ++i) {
            u64 d = mulmod(submod(g.c[i], acc.c[i].mod_u64(p), p), inv, p);
            nx.c.push_back(acc.c[i] + M * BigInt(d));
        }
        M = M * Mp;
        ZPoly sym = nx;
        for (auto& x : sym.c) x = smod(x, M);
        sym.trim();
        ZPoly cand = primitive(sym), q;
        acc = nx;
        if (cand == last) {
            if (zdivides(a, cand, q) && zdivides(b, cand, q)) return cand;
        }
        last = cand;
    }
}
std::vector<std::pair<ZPoly, int>> zsqfree(const ZPoly& a0) {
    std::vector<std::pair<ZPoly, int>> out;
    ZPoly a = primitive(a0);
    if (a.deg() < 1) return out;
    ZPoly g = zgcd(a, a.diff()), w, y, q;
    zdivides(a, g, w);
    zdivides(a.diff(), g, y);
    for (int i = 1; w.deg() > 0; ++i) {
        ZPoly z = y - w.diff();
        ZPoly f = z.is_zero() ? primitive(w) : zgcd(w, z);
        if (f.deg() > 0) out.emplace_back(f, i);
        zdivides(w, f, q);
        w = q;
        if (z.is_zero()) break;
        zdivides(z, f, y);
    }
    return out;
}

// ---- real roots ----------------------------------------------------------------
namespace {
void taylor1(std::vector<BigInt>& c) {  // c(x) -> c(x+1)
    for (std::size_t i = 0; i + 1 < c.size(); ++i)
        for (std::size_t j = c.size() - 1; j-- > i;) c[j] += c[j + 1];
}
int variations(const std::vector<BigInt>& c) {
    int v = 0, last = 0;
    for (auto& x : c) {
        int s = x.sign();
        if (s && last && s != last) ++v;
        if (s) last = s;
    }
    return v;
}
struct Dy {  // c / 2^k
    BigInt c;
    std::size_t k;
};
struct Found {
    Dy lo, hi;
};
void vca(std::vector<BigInt> q, const BigInt& c, std::size_t k, std::vector<Found>& out) {
    while (!q.empty() && q[0].is_zero()) {  // root at the left endpoint
        q.erase(q.begin());
        out.push_back({{c, k}, {c, k}});
    }
    if (q.size() <= 1) return;
    std::vector<BigInt> r(q.rbegin(), q.rend());
    taylor1(r);
    int v = variations(r);
    if (v == 0) return;
    if (v == 1) {
        out.push_back({{c, k}, {c + BigInt(1), k}});
        return;
    }
    std::size_t n = q.size() - 1;
    std::vector<BigInt> l = q;
    for (std::size_t i = 0; i <= n; ++i) l[i] = l[i] << (n - i);
    vca(l, c << 1, k + 1, out);
    taylor1(l);
    vca(l, (c << 1) + BigInt(1), k + 1, out);
}
int sgn(const ZPoly& f, const Rational& x) {  // sign of f(x) by homogeneous Horner
    BigInt r, w(1);
    for (std::size_t i = f.c.size(); i-- > 0;) {
        r = r * x.num() + f.c[i] * w;
        w *= x.den();
    }
    return r.sign();
}
}  // namespace
void refine(RootInterval& r, const Rational& width) {
    if (r.lo == r.hi) return;
    ZPoly d = r.factor.diff();
    int sl = sgn(r.factor, r.lo);
    if (!sl) sl = sgn(d, r.lo);
    while (r.hi - r.lo > width) {
        Rational m = (r.lo + r.hi) * Rational(BigInt(1), BigInt(2));
        int s = sgn(r.factor, m);
        if (!s) {
            r.lo = r.hi = m;
            return;
        }
        (s == sl ? r.lo : r.hi) = m;
    }
}
std::vector<RootInterval> real_roots(const ZPoly& f) {
    std::vector<RootInterval> out;
    for (auto& [g0, m] : zsqfree(f)) {
        ZPoly g = g0;
        if (g.c[0].is_zero()) {
            out.push_back({Rational(0), Rational(0), m, g0});
            g.c.erase(g.c.begin());
        }
        for (int side = 0; side < 2; ++side) {
            ZPoly h = g;
            if (side)
                for (std::size_t i = 1; i < h.c.size(); i += 2) h.c[i] = -h.c[i];
            if (h.deg() < 1) continue;
            if (variations(h.c) == 0) continue;
            std::size_t K = 0;  // Cauchy bound 1 + max|c_i/lc| < 2^K
            for (auto& x : h.c) K = std::max(K, x.bits() + 2 > h.lc().bits() ? x.bits() + 2 - h.lc().bits() : 0);
            ++K;
            std::vector<BigInt> q = h.c;
            for (std::size_t i = 0; i < q.size(); ++i) q[i] = q[i] << (K * i);
            std::vector<Found> fs;
            vca(q, BigInt(0), 0, fs);
            for (auto& x : fs) {
                auto val = [&](const Dy& d) { return Rational(d.c << K, BigInt(1) << d.k); };
                RootInterval ri{val(x.lo), val(x.hi), m, g0};
                if (side) {
                    Rational t = -ri.lo;
                    ri.lo = -ri.hi;
                    ri.hi = t;
                }
                out.push_back(ri);
            }
        }
    }
    // separate intervals belonging to different square-free factors, or touching at endpoints
    for (bool again = true; again;) {
        again = false;
        std::sort(out.begin(), out.end(), [](auto& a, auto& b) { return a.lo + a.hi < b.lo + b.hi; });
        for (std::size_t i = 0; i + 1 < out.size(); ++i) {
            auto &a = out[i], &b = out[i + 1];
            if (a.hi < b.lo) continue;
            Rational half(BigInt(1), BigInt(2));
            if (a.hi - a.lo >= b.hi - b.lo)
                refine(a, (a.hi - a.lo) * half);
            else
                refine(b, (b.hi - b.lo) * half);
            again = true;
        }
    }
    return out;
}
int sturm_count(const ZPoly& f, const Rational& a, const Rational& b) {
    std::vector<ZPoly> s{primitive(f), primitive(f.diff())};
    if (f.diff().lc().is_neg() != s[1].lc().is_neg()) s[1] = -s[1];
    if (f.lc().is_neg()) s[0] = -s[0];
    while (s.back().deg() > 0) {
        QPoly r = to_q(s[s.size() - 2]) % to_q(s.back());
        if (r.is_zero()) break;
        Rational c;
        ZPoly z = to_z(-r, &c);
        if (c.sign() < 0) z = -z;
        s.push_back(z);
    }
    auto var = [&](const Rational& x) {
        int v = 0, last = 0;
        for (auto& p : s) {
            int t = sgn(p, x);
            if (t && last && t != last) ++v;
            if (t) last = t;
        }
        return v;
    };
    return var(a) - var(b);
}
}  // namespace ab
