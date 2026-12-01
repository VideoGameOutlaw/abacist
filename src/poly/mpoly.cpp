// Multivariate gcd (Brown), resultants, rational functions, number fields.
#include "poly/mpoly.hpp"

#include "poly/fp.hpp"

namespace ab {
thread_local u64 Zp::p = 2147483647;

namespace {
int top_var(u32 mask) { return mask ? 31 - std::countl_zero(mask) : -1; }
FpPoly to_fp(const MPolyP& a, int v) {
    FpPoly r;
    if (a.is_zero()) return r;
    r.c.resize(static_cast<std::size_t>(std::max(a.deg(v), 0)) + 1);
    for (auto& x : a.t) r.c[x.first.e[static_cast<std::size_t>(v)]] = x.second.v;
    r.trim();
    return r;
}
MPolyP from_fp(const FpPoly& f, int v) {
    MPolyP r;
    for (int i = f.deg(); i >= 0; --i)
        if (f.c[static_cast<std::size_t>(i)]) r.t.emplace_back(Mono::var(v, i), Zp::raw(f.c[static_cast<std::size_t>(i)]));
    return r;
}
// Coefficients of a viewed in (Fp[v])[other variables], as a map from monomial to Fp[v].
std::vector<std::pair<Mono, FpPoly>> split(const MPolyP& a, int v) {
    std::unordered_map<Mono, std::size_t, MonoHash> at;
    std::vector<std::pair<Mono, FpPoly>> r;
    for (auto& x : a.t) {
        Mono m = x.first;
        std::size_t k = m.e[static_cast<std::size_t>(v)];
        m.e[static_cast<std::size_t>(v)] = 0;
        auto [it, fresh] = at.emplace(m, r.size());
        if (fresh) r.emplace_back(m, FpPoly{});
        auto& c = r[it->second].second.c;
        if (c.size() <= k) c.resize(k + 1);
        c[k] = x.second.v;
    }
    std::sort(r.begin(), r.end(), [](auto& x, auto& y) { return x.first > y.first; });
    return r;
}
MPolyP eval_at(const std::vector<std::pair<Mono, FpPoly>>& s, u64 a) {
    MPolyP r;
    for (auto& [m, f] : s) {
        u64 v = 0;
        for (std::size_t i = f.c.size(); i-- > 0;) v = addmod(mulmod(v, a, Zp::p), f.c[i], Zp::p);
        if (v) r.t.emplace_back(m, Zp::raw(v));
    }
    return r;
}
FpPoly vcontent(const std::vector<std::pair<Mono, FpPoly>>& s, const Fp& F) {
    FpPoly g;
    for (auto& x : s) {
        g = F.gcd(g, x.second);
        if (g.deg() == 0) break;
    }
    return g;
}
}  // namespace

MPolyP gcd(const MPolyP& a, const MPolyP& b) {
    auto monic = [](const MPolyP& x) { return x.is_zero() ? x : x.scale(Zp(1) / x.lc()); };
    if (a.is_zero()) return monic(b);
    if (b.is_zero()) return monic(a);
    u32 mask = a.vars() | b.vars();
    if (!mask || a.is_const() || b.is_const()) return MPolyP(1);
    Fp F{Zp::p};
    int v = top_var(mask);
    if (!(mask & (mask - 1))) return from_fp(F.gcd(to_fp(a, v), to_fp(b, v)), v);
    auto sa = split(a, v), sb = split(b, v);
    FpPoly ca = vcontent(sa, F), cb = vcontent(sb, F), cg = F.gcd(ca, cb);
    for (auto& x : sa) x.second = F.quo(x.second, ca);
    for (auto& x : sb) x.second = F.quo(x.second, cb);
    FpPoly la = sa[0].second, lb = sb[0].second, gam = F.gcd(la, lb);
    int bound = 0;
    for (auto& x : sa) bound = std::max(bound, x.second.deg());
    int bb = 0;
    for (auto& x : sb) bb = std::max(bb, x.second.deg());
    bound = std::min(bound, bb) + gam.deg();
    MPolyP pa, pb;
    auto join = [&](const std::vector<std::pair<Mono, FpPoly>>& s) {
        std::vector<std::pair<Mono, Zp>> t;
        for (auto& [m, f] : s)
            for (std::size_t i = 0; i < f.c.size(); ++i)
                if (f.c[i]) {
                    Mono k = m;
                    k.e[static_cast<std::size_t>(v)] = static_cast<u16>(i);
                    t.emplace_back(k, Zp::raw(f.c[i]));
                }
        return MPolyP::from_terms(std::move(t));
    };
    pa = join(sa);
    pb = join(sb);
    std::vector<std::pair<Mono, FpPoly>> H;  // Newton interpolant
    FpPoly M{{1}};
    Mono lead;
    int pts = 0;
    for (u64 al = 1;; ++al) {
        if (al >= Zp::p) throw MathError("field too small for modular gcd");
        u64 gv = 0;
        for (std::size_t i = gam.c.size(); i-- > 0;) gv = addmod(mulmod(gv, al, Zp::p), gam.c[i], Zp::p);
        if (!gv) continue;
        MPolyP ea = eval_at(sa, al), eb = eval_at(sb, al);
        if (ea.is_zero() || eb.is_zero()) continue;
        MPolyP g = gcd(ea, eb);
        if (g.is_const()) return from_fp(cg, v);
        g = g.scale(Zp::raw(gv));
        if (H.empty() || g.t[0].first < lead) {
            lead = g.t[0].first;
            H.clear();
            M = FpPoly{{1}};
            pts = 0;
        } else if (g.t[0].first > lead) {
            continue;
        }
        // H += M * (g - H(al)) / M(al)
        u64 mv = 0;
        for (std::size_t i = M.c.size(); i-- > 0;) mv = addmod(mulmod(mv, al, Zp::p), M.c[i], Zp::p);
        MPolyP dlt = (g - eval_at(H, al)).scale(Zp(1) / Zp::raw(mv));
        bool same = dlt.is_zero() && pts > 0;
        std::vector<std::pair<Mono, FpPoly>> N;
        std::size_t i = 0, j = 0;
        while (i < H.size() || j < dlt.t.size()) {
            if (j == dlt.t.size() || (i < H.size() && H[i].first > dlt.t[j].first)) {
                N.push_back(H[i++]);
            } else if (i == H.size() || dlt.t[j].first > H[i].first) {
                N.emplace_back(dlt.t[j].first, F.scale(M, dlt.t[j].second.v));
                ++j;
            } else {
                N.emplace_back(H[i].first, F.add(H[i].second, F.scale(M, dlt.t[j].second.v)));
                ++i;
                ++j;
            }
        }
        H = std::move(N);
        M = F.mul(M, FpPoly{{submod(0, al, Zp::p), 1}});
        ++pts;
        if (same || pts > bound) {
            auto P = H;
            FpPoly c = vcontent(P, F);
            for (auto& x : P) x.second = F.quo(x.second, c);
            MPolyP cand = join(P), q;
            if (MPolyP::divides(pa, cand, q) && MPolyP::divides(pb, cand, q)) return monic(cand * from_fp(cg, v));
        }
    }
}
MPoly primitive(const MPoly& a, Rational* content) {
    if (a.is_zero()) {
        if (content) *content = Rational(0);
        return a;
    }
    BigInt l(1), g;
    for (auto& x : a.t)
        if (!x.second.den().is_one()) l = lcm(l, x.second.den());
    for (auto& x : a.t) {
        g = gcd(g, x.second.num());
        if (g.is_unit()) break;
    }
    // gcd of numerators over lcm of denominators is the content of a
    Rational c(g, l);
    if (a.lc().sign() < 0) c = -c;
    if (content) *content = c;
    if (c.is_one()) return a;
    Rational k = c.inv();
    MPoly r = a;
    for (auto& x : r.t) x.second *= k;
    return r;
}
MPolyP reduce(const MPoly& a) {
    MPolyP r;
    for (auto& x : a.t) {
        Zp c = Zp::raw(x.second.num().mod_u64(Zp::p));
        if (!x.second.den().is_one()) c = c / Zp::raw(x.second.den().mod_u64(Zp::p));
        if (!c.is_zero()) r.t.emplace_back(x.first, c);
    }
    return r;
}
MPoly gcd(const MPoly& a0, const MPoly& b0) {
    if (a0.is_zero()) return primitive(b0);
    if (b0.is_zero()) return primitive(a0);
    if (a0.is_const() || b0.is_const()) return MPoly(1);
    MPoly a = primitive(a0), b = primitive(b0);
    if (a == b) return a;
    Mono ma = a.mono_content(), mb = b.mono_content(), mg = mono_gcd(ma, mb);
    if (!ma.is_one())
        for (auto& x : a.t) x.first = x.first / ma;
    if (!mb.is_one())
        for (auto& x : b.t) x.first = x.first / mb;
    MPoly mono = MPoly::term(mg, Rational(1));
    if (a.is_const() || b.is_const()) return mono;
    u32 va = a.vars(), vb = b.vars();
    if (!(va & vb)) return mono;
    // a variable missing from one side: gcd with the coefficients of the other side
    for (int v = 0; v < NVARS; ++v) {
        u32 bit = 1u << v;
        if ((va & bit) && !(vb & bit)) return mono * gcd(content_in(a, v), b);
        if ((vb & bit) && !(va & bit)) return mono * gcd(a, content_in(b, v));
    }
    if (!(va & (va - 1))) {
        int v = top_var(va);
        return mono * from_qpoly(to_q(zgcd(to_zpoly(a, v), to_zpoly(b, v))), v);
    }
    MPoly qq;
    const MPoly &sm = a.t.size() <= b.t.size() ? a : b, &lg = a.t.size() <= b.t.size() ? b : a;
    if (MPoly::divides(lg, sm, qq)) return mono * sm;
    BigInt lcg = gcd(a.lc().num(), b.lc().num()), M(1);
    u64 p = (1ull << 61) - 1;
    std::vector<std::pair<Mono, BigInt>> acc;
    Mono lead;
    MPoly last;
    for (;; p = next_prime_below(p)) {
        if (lcg.mod_u64(p) == 0) continue;
        ZpScope sc(p);
        MPolyP g = gcd(reduce(a), reduce(b));
        if (g.is_const()) return mono;
        g = g.scale(Zp::raw(lcg.mod_u64(p)));
        if (M.is_one() || g.t[0].first < lead) {
            lead = g.t[0].first;
            M = BigInt(1);
            acc.clear();
        } else if (g.t[0].first > lead) {
            continue;
        }
        std::vector<std::pair<Mono, BigInt>> nx;
        u64 inv = invmod(M.mod_u64(p), p);
        std::size_t i = 0, j = 0;
        auto lift = [&](const BigInt& o, u64 r) { return o + M * BigInt(mulmod(submod(r, o.mod_u64(p), p), inv, p)); };
        while (i < acc.size() || j < g.t.size()) {
            if (j == g.t.size() || (i < acc.size() && acc[i].first > g.t[j].first)) {
                nx.emplace_back(acc[i].first, lift(acc[i].second, 0));
                ++i;
            } else if (i == acc.size() || g.t[j].first > acc[i].first) {
                nx.emplace_back(g.t[j].first, lift(BigInt(), g.t[j].second.v));
                ++j;
            } else {
                nx.emplace_back(acc[i].first, lift(acc[i].second, g.t[j].second.v));
                ++i;
                ++j;
            }
        }
        acc = std::move(nx);
        M *= BigInt(p);
        MPoly cand;
        for (auto& x : acc) {
            BigInt s = smod(x.second, M);
            if (!s.is_zero()) cand.t.emplace_back(x.first, Rational(s));
        }
        cand = primitive(cand);
        if (cand == last || M.bits() < 64) {
            MPoly q;
            if (MPoly::divides(a, cand, q) && MPoly::divides(b, cand, q)) return mono * cand;
        }
        last = cand;
    }
}
MPoly content_in(const MPoly& a, int v) {
    MPoly g;
    auto u = a.in(v);
    std::sort(u.c.begin(), u.c.end(), [](auto& x, auto& y) { return x.t.size() < y.t.size(); });
    for (auto& c : u.c) {
        if (c.is_zero()) continue;
        g = gcd(g, c);
        if (g.is_one()) break;
    }
    return g;
}
MPoly resultant(const MPoly& a, const MPoly& b, int v) {
    MPoly r;
    subresultants(a.in(v), b.in(v), r);
    return r;
}
MPoly discriminant(const MPoly& a, int v) {
    int n = a.deg(v);
    if (n < 1) throw MathError("discriminant needs positive degree");
    if (n == 1) return MPoly(1);
    MPoly r = resultant(a, a.diff(v), v) / a.in(v).lc();
    return (n * (n - 1) / 2) % 2 ? -r : r;
}
QPoly to_qpoly(const MPoly& f, int v) {
    QPoly r;
    for (auto& x : f.t) {
        std::size_t k = x.first.e[static_cast<std::size_t>(v)];
        if (r.c.size() <= k) r.c.resize(k + 1);
        r.c[k] = x.second;
    }
    return r;
}
ZPoly to_zpoly(const MPoly& f, int v) { return to_z(to_qpoly(f, v)); }
MPoly from_qpoly(const QPoly& f, int v) {
    MPoly r;
    for (int i = f.deg(); i >= 0; --i)
        if (!f.c[static_cast<std::size_t>(i)].is_zero()) r.t.emplace_back(Mono::var(v, i), f.c[static_cast<std::size_t>(i)]);
    return r;
}

// ---- rational functions ----------------------------------------------------------
void RatFunc::norm_sign() {
    Rational c;
    d = primitive(d, &c);
    if (!c.is_one()) n = n.scale(c.inv());
}
void RatFunc::norm() {
    if (d.is_zero()) throw MathError("division by zero");
    if (n.is_zero()) {
        d = MPoly(1);
        return;
    }
    if (!d.is_const()) {
        MPoly g = gcd(n, d);
        if (!g.is_one()) {
            n = n / g;
            d = d / g;
        }
    }
    norm_sign();
}
RatFunc operator+(const RatFunc& a, const RatFunc& b) {
    if (a.is_zero()) return b;
    if (b.is_zero()) return a;
    if (a.d == b.d) {
        if (a.d.is_one()) return RatFunc(a.n + b.n);
        return RatFunc(a.n + b.n, a.d);
    }
    return RatFunc(a.n * b.d + b.n * a.d, a.d * b.d);
}
RatFunc operator-(const RatFunc& a, const RatFunc& b) { return a + (-b); }
RatFunc operator*(const RatFunc& a, const RatFunc& b) {
    if (a.is_zero() || b.is_zero()) return {};
    if (a.d.is_one() && b.d.is_one()) return RatFunc(a.n * b.n);
    MPoly g1 = gcd(a.n, b.d), g2 = gcd(b.n, a.d);
    RatFunc r;
    r.n = (a.n / g1) * (b.n / g2);
    r.d = (a.d / g2) * (b.d / g1);
    r.norm_sign();
    return r;
}
RatFunc operator/(const RatFunc& a, const RatFunc& b) { return a * b.inv(); }
RatFunc pow(const RatFunc& a, i64 e) {
    if (e < 0) return pow(a.inv(), -e);
    RatFunc r;
    r.n = pow(a.n, static_cast<unsigned>(e));
    r.d = pow(a.d, static_cast<unsigned>(e));
    return r;
}
RatFunc RatFunc::subst(int v, const RatFunc& s) const {
    auto go = [&](const MPoly& p) {
        auto u = p.in(v);
        RatFunc r;
        for (std::size_t i = u.c.size(); i-- > 0;) r = r * s + RatFunc(u.c[i]);
        return r;
    };
    return go(n) / go(d);
}

// ---- number fields ---------------------------------------------------------------
NF NF::inv() const {
    if (is_zero()) throw MathError("division by zero");
    if (!k) return NF(v.c[0].inv());
    QPoly s, t, g = xgcd(v, k->m, s, t);
    if (g.deg() != 0) throw MathError("zero divisor in number field");
    return NF(s, k);
}
std::vector<std::pair<NFPoly, int>> nf_factor(const NFPoly& f0, const NFCtx& k) {
    std::vector<std::pair<NFPoly, int>> out;
    // variable 0 = x, variable 1 = alpha
    MPoly m = from_qpoly(k.m, 1);
    for (auto& [g, mult] : sqfree(f0)) {
        if (g.deg() == 1) {
            out.emplace_back(g, mult);
            continue;
        }
        for (i64 s = 0;; s = s > 0 ? -s : 1 - s) {
            MPoly h;
            for (int i = 0; i <= g.deg(); ++i) h = h + from_qpoly(g.at(i).v, 1) * MPoly::var(0, i);
            MPoly hs = h.subst(0, MPoly::var(0) - MPoly::var(1).scale(Rational(s)));
            MPoly N = resultant(m, hs, 1);
            ZPoly z = to_zpoly(N, 0);
            if (zgcd(z, z.diff()).deg() > 0) continue;
            NFPoly rest = g;
            NF alpha(QPoly(std::vector<Rational>{Rational(0), Rational(1)}), &k);
            NFPoly shift(std::vector<NF>{alpha * NF(s), NF(1)});
            for (auto& q : zfactor_sqfree(z)) {
                NFPoly u;
                for (auto& c : q.c) u.c.push_back(NF(QPoly(Rational(c)), &k));
                NFPoly d = gcd(rest, compose(u, shift) % rest);
                if (d.deg() > 0) {
                    out.emplace_back(d, mult);
                    rest = rest / d;
                }
            }
            break;
        }
    }
    return out;
}
}  // namespace ab
