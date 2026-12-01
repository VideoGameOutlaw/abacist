// Multivariate factorisation over Q: make the input monic in one variable, factor an evaluation in
// Z[x], lift the factors by total degree in the remaining variables, recombine by trial division.
#include "poly/mpoly.hpp"

namespace ab {
namespace {
MPoly trunc(const MPoly& a, int x, u32 D) {  // drop terms of total degree > D outside x
    MPoly r;
    for (auto& t : a.t)
        if (t.first.deg() - t.first.e[static_cast<std::size_t>(x)] <= D) r.t.push_back(t);
    return r;
}
// F monic in x, F(x, 0) = prod u_i with pairwise coprime monic u_i; lift to total degree D.
std::vector<MPoly> lift(const MPoly& F, const std::vector<QPoly>& u, int x, u32 D) {
    std::size_t r = u.size();
    QPoly whole(Rational(1));
    for (auto& q : u) whole = whole * q;
    std::vector<QPoly> bez(r);  // sum_i bez_i * whole/u_i = 1
    for (std::size_t i = 0; i < r; ++i) {
        QPoly s, t;
        xgcd(whole / u[i], u[i], s, t);
        bez[i] = s % u[i];
    }
    std::vector<MPoly> g;
    for (auto& q : u) g.push_back(from_qpoly(q, x));
    for (u32 k = 1; k <= D; ++k) {
        MPoly p(1);
        for (auto& h : g) p = trunc(p * h, x, k);
        MPoly e = trunc(F, x, k) - p;
        if (e.is_zero()) continue;
        // group by the monomial outside x; only degree exactly k remains
        std::unordered_map<Mono, QPoly, MonoHash> by;
        for (auto& t : e.t) {
            Mono m = t.first;
            std::size_t ex = m.e[static_cast<std::size_t>(x)];
            m.e[static_cast<std::size_t>(x)] = 0;
            auto& q = by[m];
            if (q.c.size() <= ex) q.c.resize(ex + 1);
            q.c[ex] = t.second;
        }
        std::vector<MPoly> add(r);
        for (auto& [m, q] : by)
            for (std::size_t i = 0; i < r; ++i) {
                QPoly c = q * bez[i] % u[i];
                if (!c.is_zero()) add[i] = add[i] + from_qpoly(c, x).mul_term(m, Rational(1));
            }
        for (std::size_t i = 0; i < r; ++i) g[i] = g[i] + add[i];
    }
    return g;
}
// f square-free, primitive over Z, primitive with respect to x, deg_x >= 1
std::vector<MPoly> factor_prim(const MPoly& f, int x) {
    int n = f.deg(x);
    u32 others = f.vars() & ~(1u << x);
    if (!others) {
        std::vector<MPoly> out;
        for (auto& h : zfactor_sqfree(to_zpoly(f, x))) out.push_back(from_qpoly(to_q(h), x));
        return out;
    }
    if (n == 1) return {f};
    auto u = f.in(x);
    MPoly L = u.lc();
    // F = L^(n-1) f(x/L), monic with polynomial coefficients
    UPoly<MPoly> Fu;
    Fu.c.resize(u.c.size());
    MPoly lp(1);
    Fu.c[static_cast<std::size_t>(n)] = MPoly(1);
    for (int i = n - 1; i >= 0; --i) {
        Fu.c[static_cast<std::size_t>(i)] = u.c[static_cast<std::size_t>(i)] * lp;
        lp = lp * L;
    }
    MPoly F = MPoly::out(Fu, x);
    Rng R(23);
    MPoly G;
    std::vector<QPoly> loc;
    std::vector<std::pair<int, i64>> shift;
    int tries = 0;
    for (int good = 0; good < 3 && tries < 400; ++tries) {
        std::vector<std::pair<int, i64>> sh;
        MPoly H = F;
        i64 span = 1 + tries / 2;
        for (int v = 0; v < NVARS; ++v)
            if ((others >> v) & 1) {
                i64 a = tries == 0 ? 0 : static_cast<i64>(R.below(static_cast<u64>(2 * span + 1))) - span;
                sh.emplace_back(v, a);
                if (a) H = H.subst(v, MPoly::var(v) + MPoly(a));
            }
        MPoly h0 = trunc(H, x, 0);
        ZPoly z = to_zpoly(h0, x);
        if (zgcd(z, z.diff()).deg() > 0) continue;
        auto fs = zfactor_sqfree(z);
        ++good;
        if (fs.size() == 1) return {f};
        if (loc.empty() || fs.size() < loc.size()) {
            loc.clear();
            for (auto& q : fs) loc.push_back(to_q(q).monic());
            G = H;
            shift = sh;
        }
    }
    if (loc.empty()) throw MathError("no suitable evaluation point for factoring");
    u32 D = 0;
    for (auto& t : G.t) D = std::max(D, t.first.deg() - t.first.e[static_cast<std::size_t>(x)]);
    std::vector<MPoly> g = lift(G, loc, x, D);
    std::vector<MPoly> out;
    auto emit = [&](const MPoly& h) {  // back through the shift and the x -> L x substitution
        MPoly r = h;
        for (auto& [v, a] : shift)
            if (a) r = r.subst(v, MPoly::var(v) - MPoly(a));
        r = r.subst(x, MPoly::var(x) * L);
        r = primitive(r / content_in(r, x));
        out.push_back(r);
    };
    MPoly rest = G;
    std::size_t k = 1;
    while (2 * k <= g.size()) {
        std::vector<std::size_t> s(k);
        for (std::size_t i = 0; i < k; ++i) s[i] = i;
        bool hit = false;
        for (;;) {
            MPoly h(1), q;
            for (auto i : s) h = trunc(h * g[i], x, D);
            bool integral = true;
            for (auto& t : h.t) integral &= t.second.is_int();
            if (integral && MPoly::divides(rest, h, q)) {
                emit(h);
                rest = q;
                std::vector<MPoly> keep;
                for (std::size_t i = 0; i < g.size(); ++i)
                    if (std::find(s.begin(), s.end(), i) == s.end()) keep.push_back(g[i]);
                g = keep;
                hit = true;
                break;
            }
            std::size_t i = k;
            while (i > 0 && s[i - 1] == g.size() - k + i - 1) --i;
            if (i == 0) break;
            ++s[i - 1];
            for (std::size_t j = i; j < k; ++j) s[j] = s[j - 1] + 1;
        }
        if (!hit) ++k;
    }
    if (rest.deg(x) > 0) emit(rest);
    return out;
}
int pick_var(const MPoly& f) {
    int best = -1, bd = 0;
    bool bc = false;
    for (int v = 0; v < NVARS; ++v) {
        int d = f.deg(v);
        if (d < 1) continue;
        bool c = f.in(v).lc().is_const();
        if (best < 0 || (c && !bc) || (c == bc && d < bd)) {
            best = v;
            bd = d;
            bc = c;
        }
    }
    return best;
}
void factor_sf(const MPoly& g, int e, MFactors& r) {
    if (g.is_const()) return;
    int x = pick_var(g);
    MPoly c = content_in(g, x);
    factor_sf(c, e, r);
    for (auto& h : factor_prim(primitive(g / c), x)) r.f.emplace_back(primitive(h), e);
}
void sqfree_rec(const MPoly& f, std::vector<std::pair<MPoly, int>>& out) {
    if (f.is_const()) return;
    int x = pick_var(f);
    MPoly c = content_in(f, x);
    sqfree_rec(c, out);
    MPoly a = primitive(f / c), d = a.diff(x), g = gcd(a, d), b = a / g, y = d / g;
    for (int i = 1; b.deg(x) > 0; ++i) {
        MPoly z = y - b.diff(x);
        MPoly h = z.is_zero() ? primitive(b) : gcd(b, z);
        if (h.deg(x) > 0) out.emplace_back(h, i);
        b = b / h;
        if (z.is_zero()) break;
        y = z / h;
    }
}
}  // namespace

std::vector<std::pair<MPoly, int>> sqfree(const MPoly& f) {
    std::vector<std::pair<MPoly, int>> out;
    sqfree_rec(primitive(f), out);
    return out;
}
MFactors factor(const MPoly& f0) {
    MFactors r;
    if (f0.is_zero()) {
        r.content = Rational(0);
        return r;
    }
    MPoly f = primitive(f0, &r.content);
    Mono m = f.mono_content();
    for (auto& t : f.t) t.first = t.first / m;
    for (int v = 0; v < NVARS; ++v)
        if (m.e[static_cast<std::size_t>(v)]) r.f.emplace_back(MPoly::var(v), m.e[static_cast<std::size_t>(v)]);
    for (auto& [g, e] : sqfree(f)) factor_sf(g, e, r);
    MPoly p(1);
    for (auto& [g, e] : r.f) p = p * MPoly::term(Mono{}, pow(g.lc(), e));
    r.content = f0.lc() / p.constant();
    std::stable_sort(r.f.begin(), r.f.end(), [](auto& a, auto& b) {
        int da = a.first.total_deg(), db = b.first.total_deg();
        if (da != db) return da < db;
        if (a.first.t.size() != b.first.t.size()) return a.first.t.size() < b.first.t.size();
        for (std::size_t i = 0; i < a.first.t.size(); ++i) {
            if (a.first.t[i].first != b.first.t[i].first) return a.first.t[i].first < b.first.t[i].first;
            if (!(a.first.t[i].second == b.first.t[i].second)) return a.first.t[i].second < b.first.t[i].second;
        }
        return false;
    });
    return r;
}
}  // namespace ab
