#include "poly/groebner.hpp"

#include "poly/fp.hpp"

#include <map>
#include <set>

namespace ab {
int MonoOrder::cmp(const Mono& a, const Mono& b) const {
    auto sum = [](const Mono& m, int lo, int hi) {
        u32 s = 0;
        for (int i = lo; i < hi; ++i) s += m.e[static_cast<std::size_t>(i)];
        return s;
    };
    auto revlex = [&](int lo, int hi) {
        u32 da = sum(a, lo, hi), db = sum(b, lo, hi);
        if (da != db) return da < db ? -1 : 1;
        for (int i = hi - 1; i >= lo; --i) {
            u16 x = a.e[static_cast<std::size_t>(i)], y = b.e[static_cast<std::size_t>(i)];
            if (x != y) return x > y ? -1 : 1;
        }
        return 0;
    };
    switch (kind) {
        case grlex: {
            u32 da = sum(a, 0, nv), db = sum(b, 0, nv);
            if (da != db) return da < db ? -1 : 1;
            [[fallthrough]];
        }
        case lex:
            return a < b ? -1 : a > b ? 1 : 0;
        case grevlex:
            return revlex(0, nv);
        default: {
            int c = revlex(0, block);
            return c ? c : revlex(block, nv);
        }
    }
}
namespace {
template <class C>
struct Terms {  // descending in the working order
    std::vector<std::pair<Mono, C>> t;
    bool empty() const { return t.empty(); }
    const Mono& lm() const { return t[0].first; }
};
template <class C>
Terms<C> sorted(const MPolyT<C>& f, const MonoOrder& o) {
    Terms<C> r{f.t};
    std::sort(r.t.begin(), r.t.end(), [&](auto& a, auto& b) { return o.cmp(a.first, b.first) > 0; });
    return r;
}
// a[from..] - c * m * b
template <class C>
void submul(Terms<C>& a, const C& c, const Mono& m, const Terms<C>& b, const MonoOrder& o) {
    std::vector<std::pair<Mono, C>> r;
    r.reserve(a.t.size() + b.t.size());
    std::size_t i = 0, j = 0;
    Mono bm;
    if (!b.t.empty()) bm = b.t[0].first * m;
    while (i < a.t.size() && j < b.t.size()) {
        int k = o.cmp(a.t[i].first, bm);
        if (k > 0) {
            r.push_back(std::move(a.t[i++]));
            continue;
        }
        if (k < 0) {
            r.emplace_back(bm, -(c * b.t[j].second));
        } else {
            C v = a.t[i].second - c * b.t[j].second;
            if (!v.is_zero()) r.emplace_back(bm, std::move(v));
            ++i;
        }
        if (++j < b.t.size()) bm = b.t[j].first * m;
    }
    for (; i < a.t.size(); ++i) r.push_back(std::move(a.t[i]));
    for (; j < b.t.size(); ++j) r.emplace_back(b.t[j].first * m, -(c * b.t[j].second));
    a.t = std::move(r);
}
struct Sig {
    Mono m;
    std::size_t i = 0;
};
template <class C>
struct Elem {
    Terms<C> p;
    Sig s;
    std::vector<MPolyT<C>> cof;
};
}  // namespace

template <class C>
Mono leading(const MPolyT<C>& f, const MonoOrder& ord) {
    Mono m = f.t[0].first;
    for (auto& x : f.t)
        if (ord.cmp(x.first, m) > 0) m = x.first;
    return m;
}
template <class C>
MPolyT<C> normal_form(const MPolyT<C>& f, const std::vector<MPolyT<C>>& g, const MonoOrder& ord,
                      std::vector<MPolyT<C>>* q) {
    std::vector<Terms<C>> G;
    for (auto& x : g) G.push_back(sorted(x, ord));
    Terms<C> a = sorted(f, ord);
    std::vector<std::pair<Mono, C>> rem;
    std::vector<std::vector<std::pair<Mono, C>>> qq(g.size());
    while (!a.empty()) {
        std::size_t k = 0;
        while (k < G.size() && (G[k].empty() || !G[k].lm().divides(a.lm()))) ++k;
        if (k == G.size()) {
            rem.push_back(a.t[0]);
            a.t.erase(a.t.begin());
            continue;
        }
        Mono m = a.lm() / G[k].lm();
        C c = a.t[0].second / G[k].t[0].second;
        submul(a, c, m, G[k], ord);
        qq[k].emplace_back(m, c);
    }
    if (q) {
        q->clear();
        for (auto& x : qq) q->push_back(MPolyT<C>::from_terms(std::move(x)));
    }
    return MPolyT<C>::from_terms(std::move(rem));
}
template <class C>
MPolyT<C> spoly(const MPolyT<C>& a, const MPolyT<C>& b, const MonoOrder& ord) {
    Terms<C> x = sorted(a, ord), y = sorted(b, ord);
    Mono l = mono_lcm(x.lm(), y.lm());
    return a.mul_term(l / x.lm(), C(1) / x.t[0].second) - b.mul_term(l / y.lm(), C(1) / y.t[0].second);
}

template <class C>
GbResult<C> groebner(const std::vector<MPolyT<C>>& gens, const MonoOrder& ord, bool cofactors) {
    GbResult<C> res;
    std::size_t n = gens.size();
    std::vector<Terms<C>> F;
    for (auto& g : gens) F.push_back(sorted(g, ord));
    // Schreyer order on signatures: compare m * lm(f_i), then the index
    auto scmp = [&](const Sig& a, const Sig& b) {
        int c = ord.cmp(a.m * F[a.i].lm(), b.m * F[b.i].lm());
        if (c) return c;
        return a.i == b.i ? 0 : a.i < b.i ? -1 : 1;
    };
    std::vector<Elem<C>> G;
    std::vector<std::vector<Mono>> syz(n);
    struct Job {
        Sig s;
        Mono t;          // multiplier
        std::size_t k;   // basis element, or npos for a generator
    };
    constexpr std::size_t npos = static_cast<std::size_t>(-1);
    auto jless = [&](const Job& a, const Job& b) {
        int c = scmp(a.s, b.s);
        return c < 0;
    };
    std::multiset<Job, decltype(jless)> queue(jless);
    for (std::size_t i = 0; i < n; ++i)
        if (!F[i].empty()) queue.insert({{Mono{}, i}, Mono{}, npos});
    auto add_syz = [&](const Sig& s) {
        for (auto& m : syz[s.i])
            if (m.divides(s.m)) return;
        std::erase_if(syz[s.i], [&](const Mono& m) { return s.m.divides(m); });
        syz[s.i].push_back(s.m);
    };
    auto syz_covers = [&](const Sig& s) {
        for (auto& m : syz[s.i])
            if (m.divides(s.m)) return true;
        return false;
    };
    while (!queue.empty()) {
        Job j = *queue.begin();
        queue.erase(queue.begin());
        ++res.pairs;
        if (syz_covers(j.s)) {
            ++res.covered;
            continue;
        }
        Elem<C> e;
        e.s = j.s;
        if (j.k == npos) {
            e.p = F[j.s.i];
            if (cofactors) {
                e.cof.resize(n);
                e.cof[j.s.i] = MPolyT<C>(C(1));
            }
        } else {
            Mono lm = j.t * G[j.k].p.lm();
            bool cov = false;
            for (auto& g : G)
                if (g.s.i == j.s.i && g.s.m.divides(j.s.m) && ord.cmp((j.s.m / g.s.m) * g.p.lm(), lm) < 0) {
                    cov = true;
                    break;
                }
            if (cov) {
                ++res.covered;
                continue;
            }
            e.p = G[j.k].p;
            for (auto& x : e.p.t) x.first = x.first * j.t;
            if (cofactors)
                for (auto& c : G[j.k].cof) e.cof.push_back(c.mul_term(j.t, C(1)));
        }
        // regular top reduction
        bool super = false;
        while (!e.p.empty()) {
            std::size_t pick = npos;
            super = false;
            for (std::size_t k = 0; k < G.size(); ++k) {
                if (!G[k].p.lm().divides(e.p.lm())) continue;
                Mono m = e.p.lm() / G[k].p.lm();
                int c = scmp({G[k].s.m * m, G[k].s.i}, e.s);
                if (c == 0) super = true;
                if (c < 0 && (pick == npos || G[k].p.t.size() < G[pick].p.t.size())) pick = k;
            }
            if (pick == npos) break;
            Mono m = e.p.lm() / G[pick].p.lm();
            C c = e.p.t[0].second;  // basis elements are monic
            submul(e.p, c, m, G[pick].p, ord);
            if (cofactors)
                for (std::size_t i = 0; i < n; ++i)
                    if (!G[pick].cof[i].is_zero()) e.cof[i] = e.cof[i] - G[pick].cof[i].mul_term(m, c);
        }
        if (e.p.empty()) {
            ++res.zero;
            add_syz(e.s);
            continue;
        }
        if (super) continue;
        C inv = C(1) / e.p.t[0].second;
        for (auto& x : e.p.t) x.second = x.second * inv;
        for (auto& c : e.cof) c = c.scale(inv);
        for (std::size_t k = 0; k < G.size(); ++k) {
            const auto& g = G[k];
            Sig a{g.p.lm() * e.s.m, e.s.i}, b{e.p.lm() * g.s.m, g.s.i};
            int c = scmp(a, b);
            if (c) add_syz(c > 0 ? a : b);
        }
        for (std::size_t k = 0; k < G.size(); ++k) {
            const auto& g = G[k];
            Mono l = mono_lcm(e.p.lm(), g.p.lm()), te = l / e.p.lm(), tg = l / g.p.lm();
            Sig a{te * e.s.m, e.s.i}, b{tg * g.s.m, g.s.i};
            int c = scmp(a, b);
            if (c == 0) continue;
            Job nj = c > 0 ? Job{a, te, G.size()} : Job{b, tg, k};
            if (!syz_covers(nj.s)) queue.insert(nj);
        }
        G.push_back(std::move(e));
    }
    // minimal, then reduced
    std::vector<std::size_t> keep;
    for (std::size_t i = 0; i < G.size(); ++i) {
        bool redundant = false;
        for (std::size_t k = 0; k < G.size() && !redundant; ++k)
            if (k != i && G[k].p.lm().divides(G[i].p.lm()) && (G[k].p.lm() != G[i].p.lm() || k < i)) redundant = true;
        if (!redundant) keep.push_back(i);
    }
    std::sort(keep.begin(), keep.end(), [&](auto a, auto b) { return ord.cmp(G[a].p.lm(), G[b].p.lm()) > 0; });
    std::vector<MPolyT<C>> B;
    std::vector<std::vector<MPolyT<C>>> K;
    for (auto i : keep) {
        B.push_back(MPolyT<C>::from_terms(G[i].p.t));
        K.push_back(G[i].cof);
    }
    for (std::size_t i = B.size(); i-- > 0;) {  // smallest first, so reducers are already reduced
        std::vector<MPolyT<C>> others, q;
        for (std::size_t k = 0; k < B.size(); ++k) others.push_back(k == i ? MPolyT<C>() : B[k]);
        B[i] = normal_form(B[i], others, ord, &q);
        if (cofactors)
            for (std::size_t k = 0; k < B.size(); ++k)
                if (!q[k].is_zero())
                    for (std::size_t j = 0; j < n; ++j) K[i][j] = K[i][j] - q[k] * K[k][j];
    }
    res.basis = B;
    if (cofactors) res.cof = K;
    return res;
}
#define INST(C)                                                                                                  \
    template GbResult<C> groebner<C>(const std::vector<MPolyT<C>>&, const MonoOrder&, bool);                     \
    template Mono leading<C>(const MPolyT<C>&, const MonoOrder&);                                                \
    template MPolyT<C> normal_form<C>(const MPolyT<C>&, const std::vector<MPolyT<C>>&, const MonoOrder&,         \
                                      std::vector<MPolyT<C>>*);                                                  \
    template MPolyT<C> spoly<C>(const MPolyT<C>&, const MPolyT<C>&, const MonoOrder&);
INST(Rational)
INST(Zp)

namespace {
bool ratrec(const BigInt& a, const BigInt& m, Rational& out) {  // |num|, den <= sqrt(m/2)
    BigInt bound = isqrt(m >> 1), r0 = m, r1 = a, t0, t1(1);
    while (r1 > bound) {
        BigInt q, r;
        tdivrem(r0, r1, q, r);
        r0 = std::move(r1);
        r1 = std::move(r);
        BigInt t = t0 - q * t1;
        t0 = std::move(t1);
        t1 = std::move(t);
    }
    if (t1.is_zero() || t1.abs() > bound || !gcd(r1, t1).is_one()) return false;
    out = Rational(r1, t1);
    return true;
}
struct CrtPoly {
    std::map<Mono, BigInt, std::greater<Mono>> c;
    void add(const MPolyP& g, const BigInt& M) {
        u64 p = Zp::p, inv = invmod(M.mod_u64(p), p);
        for (auto& x : g.t) c.try_emplace(x.first);
        std::size_t i = 0;
        for (auto& [m, v] : c) {
            u64 r = 0;
            if (i < g.t.size() && g.t[i].first == m) r = g.t[i++].second.v;
            u64 d = mulmod(submod(r, v.mod_u64(p), p), inv, p);
            if (d) v += M * BigInt(d);
        }
    }
    // Coefficients of one row share denominators, so a running common denominator D makes most
    // reconstructions a single multiplication. A wrong guess is caught by the exact verification.
    bool rational(const BigInt& M, MPoly& out, BigInt& D) const {
        out = MPoly();
        for (auto& [m, v] : c) {
            BigInt x = smod(v * D, M);
            if (x.is_zero()) continue;
            if (x.bits() + D.bits() + 30 < M.bits()) {
                out.t.emplace_back(m, Rational(x, D));
                continue;
            }
            Rational r;
            if (D.bits() * 2 > M.bits() || !ratrec(mod(x, M), M, r)) return false;
            if (r.num().bits() + r.den().bits() + D.bits() + 20 > M.bits()) return false;
            out.t.emplace_back(m, r * Rational(BigInt(1), D));
            D *= r.den();
        }
        return true;
    }
};
// Fraction-free test that f reduces to zero modulo primitive integer polynomials.
using ZTerms = std::vector<std::pair<Mono, BigInt>>;
ZTerms zsorted(const MPoly& f, const MonoOrder& o) {
    ZTerms r;
    for (auto& x : primitive(f).t) r.emplace_back(x.first, x.second.num());
    std::sort(r.begin(), r.end(), [&](auto& a, auto& b) { return o.cmp(a.first, b.first) > 0; });
    return r;
}
bool reduces_to_zero(ZTerms a, const std::vector<ZTerms>& G, const MonoOrder& o) {
    int steps = 0;
    while (!a.empty()) {
        std::size_t k = 0;
        while (k < G.size() && !G[k][0].first.divides(a[0].first)) ++k;
        if (k == G.size()) return false;
        Mono m = a[0].first / G[k][0].first;
        BigInt g = gcd(a[0].second, G[k][0].second), sa = G[k][0].second / g, sg = a[0].second / g;
        ZTerms r;
        std::size_t i = 1, j = 1;
        while (i < a.size() || j < G[k].size()) {
            Mono bm;
            if (j < G[k].size()) bm = G[k][j].first * m;
            int c = j == G[k].size() ? 1 : i == a.size() ? -1 : o.cmp(a[i].first, bm);
            if (c > 0) {
                r.emplace_back(a[i].first, a[i].second * sa);
                ++i;
            } else if (c < 0) {
                r.emplace_back(bm, -(G[k][j].second * sg));
                ++j;
            } else {
                BigInt v = a[i].second * sa - G[k][j].second * sg;
                if (!v.is_zero()) r.emplace_back(bm, std::move(v));
                ++i;
                ++j;
            }
        }
        a = std::move(r);
        if (++steps % 8 == 0) {
            BigInt c;
            for (auto& x : a) {
                c = gcd(c, x.second);
                if (c.is_unit()) break;
            }
            if (c.size() && !c.is_unit())
                for (auto& x : a) x.second /= c;
        }
    }
    return true;
}
}  // namespace

GbResult<Rational> groebner_q(const std::vector<MPoly>& gens0, const MonoOrder& ord) {
    std::vector<MPoly> gens;
    std::vector<Rational> scale;
    for (auto& g : gens0) {
        Rational c;
        gens.push_back(primitive(g, &c));
        scale.push_back(g.is_zero() ? Rational(1) : c);
    }
    std::size_t n = gens.size();
    u64 p = (1ull << 60) + 1;
    std::vector<Mono> shape;
    std::vector<CrtPoly> B, K;
    GbResult<Rational> res;
    BigInt M(1);
    int used = 0, next_try = 1;
    for (int it = 0; it < 4000; ++it) {
        p = next_prime_below(p);
        ZpScope sc(p);
        std::vector<MPolyP> gp;
        bool bad = false;
        for (auto& g : gens) {
            gp.push_back(reduce(g));
            bad |= gp.back().t.size() != g.t.size();
        }
        if (bad) continue;
        auto r = groebner<Zp>(gp, ord, true);
        std::vector<Mono> sh;
        for (auto& b : r.basis) sh.push_back(leading(b, ord));
        if (used && sh != shape) {
            if (used > 2) continue;
            used = 0;
        }
        if (!used) {
            shape = sh;
            M = BigInt(1);
            B.assign(sh.size(), {});
            K.assign(sh.size() * n, {});
            res.pairs = r.pairs;
            res.zero = r.zero;
            res.covered = r.covered;
            next_try = 1;
        }
        for (std::size_t i = 0; i < sh.size(); ++i) {
            B[i].add(r.basis[i], M);
            for (std::size_t j = 0; j < n; ++j) K[i * n + j].add(r.cof[i][j], M);
        }
        M *= BigInt(p);
        if (++used < next_try) continue;
        next_try = used + 1 + used / 3;
        res.basis.assign(sh.size(), {});
        res.cof.assign(sh.size(), std::vector<MPoly>(n));
        bool ok = true;
        for (std::size_t i = 0; i < sh.size() && ok; ++i) {
            BigInt D(1);
            ok = B[i].rational(M, res.basis[i], D);
        }
        for (std::size_t i = 0; i < sh.size() && ok; ++i) {
            BigInt D(1);
            for (std::size_t j = 0; j < n && ok; ++j) ok = K[i * n + j].rational(M, res.cof[i][j], D);
        }
        for (std::size_t i = 0; i < sh.size() && ok; ++i) {  // sum cof * gens = basis, denominators cleared
            BigInt D(1);
            for (auto& c : res.cof[i])
                for (auto& x : c.t) D = lcm(D, x.second.den());
            MPoly s;
            for (std::size_t j = 0; j < n; ++j) s = s + res.cof[i][j].scale(Rational(D)) * gens[j];
            ok = s == res.basis[i].scale(Rational(D));
        }
        if (!ok) continue;
        std::vector<ZTerms> zb;
        for (auto& b : res.basis) zb.push_back(zsorted(b, ord));
        for (std::size_t j = 0; j < n && ok; ++j) ok = reduces_to_zero(zsorted(gens[j], ord), zb, ord);
        std::vector<char> done(sh.size() * sh.size());  // chain criterion over pairs already verified
        for (std::size_t i = 0; i < sh.size() && ok; ++i)
            for (std::size_t j = 0; j < i && ok; ++j) {
                bool skip = mono_gcd(sh[i], sh[j]).is_one();
                Mono l = mono_lcm(sh[i], sh[j]);
                for (std::size_t k = 0; k < sh.size() && !skip; ++k)
                    skip = k != i && k != j && sh[k].divides(l) && done[i * sh.size() + k] && done[j * sh.size() + k];
                if (!skip) ok = reduces_to_zero(zsorted(spoly(res.basis[i], res.basis[j], ord), ord), zb, ord);
                done[i * sh.size() + j] = done[j * sh.size() + i] = 1;
            }
        if (!ok) continue;
        for (auto& row : res.cof)
            for (std::size_t j = 0; j < n; ++j) row[j] = row[j].scale(scale[j].inv());
        return res;
    }
    throw MathError("Groebner basis did not stabilise modulo primes");
}
}  // namespace ab
