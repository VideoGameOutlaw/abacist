// Gosper's algorithm and Zeilberger's creative telescoping with rational certificates.
#include "calc/calculus.hpp"

namespace ab {
namespace {
using P = UPoly<RatFunc>;
i64 int_slope(Ex e, Ex k) {  // e = s*k + (free of k)
    Ex d = simplify(diff(e, k));
    if (!is_int(d) || !d->q.num().fits_i64() || d->q.abs() > Rational(50)) throw Unknown("not hypergeometric in " + text(k) + ": " + text(e));
    return d->q.num().to_i64();
}
// f(k+1)/f(k) for a hypergeometric term, as a rational expression
Ex ratio(Ex f, Ex k) {
    if (!depends(f, k)) return num(1);
    Ex k1 = add(k, num(1));
    if (f->k == K::Mul) {
        std::vector<Ex> v;
        for (Ex a : f->a) v.push_back(ratio(a, k));
        return mul(v);
    }
    if (f->k == K::Pow) {
        if (is_num(f->a[1])) return pow(ratio(f->a[0], k), f->a[1]);
        if (!depends(f->a[0], k)) {
            i64 s = int_slope(f->a[1], k);
            return pow(f->a[0], num(s));
        }
        throw Unknown("not hypergeometric: " + text(f));
    }
    if (is_fn(f, "factorial")) {
        Ex u = f->a[0];
        i64 s = int_slope(u, k);
        std::vector<Ex> v;
        for (i64 j = 1; j <= s; ++j) v.push_back(add(u, num(j)));
        for (i64 j = 0; j < -s; ++j) v.push_back(pow(sub(u, num(j)), num(-1)));
        return mul(v);
    }
    if (is_fn(f, "gamma")) return ratio(fn("factorial", {sub(f->a[0], num(1))}), k);
    if (is_fn(f, "binomial")) {
        Ex a = f->a[0], b = f->a[1];
        auto F = [](Ex u) { return fn("factorial", {u}); };
        return mul({ratio(F(a), k), pow(ratio(F(b), k), num(-1)), pow(ratio(F(sub(a, b)), k), num(-1))});
    }
    return div(subs(f, k, k1), f);
}
struct Ctx {
    Field F;
    int k, n = -1, h;
    Ctx(Ex kk, Ex nn) : F({kk}) {
        k = F.var(kk);
        if (nn) n = F.var(nn);
        h = F.var(sym("_h"));
    }
    P up(const RatFunc& f) const {
        P r;
        for (auto& c : f.n.in(k).c) r.c.push_back(RatFunc(c));
        RatFunc i = RatFunc(f.d).inv();
        if (f.d.has(k)) throw MathError("internal: polynomial expected");
        return r.scale(i);
    }
    RatFunc down(const P& p) const {
        RatFunc r, x(MPoly::var(k));
        for (std::size_t i = p.c.size(); i-- > 0;) r = r * x + p.c[i];
        return r;
    }
    P sh(const P& p, const RatFunc& s) const { return compose(p, P(std::vector<RatFunc>{s, RatFunc(1)})); }
    RatFunc shr(const RatFunc& f, int v, i64 s) const { return f.subst(v, RatFunc(MPoly::var(v) + MPoly(s))); }
    RatFunc rat(Ex e) {
        F.prepare(e);
        RatFunc f = F.normal(F.to(e));
        for (int v = 0; v < static_cast<int>(F.ker.size()); ++v)
            if (f.has(v) && v != k && depends(F.ker[static_cast<std::size_t>(v)], F.ker[static_cast<std::size_t>(k)])) throw Unknown("term ratio is not rational");
        return f;
    }
    // r = a(k)/b(k) * c(k+1)/c(k), gcd(a(k), b(k+j)) = 1 for all j >= 0
    void normal_form(const RatFunc& r, P& a, P& b, P& c) {
        a = up(RatFunc(r.n));
        b = up(RatFunc(r.d));
        c = P(RatFunc(1));
        MPoly bn = r.d.subst(k, MPoly::var(k) + MPoly::var(h));
        std::vector<i64> js;
        if (r.n.has(k) && bn.has(k)) {
            MPoly R = resultant(r.n, bn, k);
            for (auto& [q, e] : factor(R).f) {
                auto u = q.in(h);
                if (u.deg() != 1) continue;
                RatFunc root = -RatFunc(u.at(0), u.at(1));
                if (root.is_const() && root.constant().is_int() && root.constant().sign() >= 0) js.push_back(root.constant().num().to_i64());
            }
        }
        std::sort(js.begin(), js.end());
        for (i64 j : js) {
            if (j > 5000) throw Unknown("dispersion is too large");
            P g = gcd(a, sh(b, RatFunc(j)));
            if (g.deg() < 1) continue;
            a = a / g;
            b = b / sh(g, RatFunc(-j));
            for (i64 i = 1; i <= j; ++i) c = c * sh(g, RatFunc(-i));
        }
    }
    // polynomials x (and multipliers) with A x(k+1) - B x(k) = sum_j m_j C_j; nontrivial m required
    bool solve_gosper(const P& A, const P& B, const std::vector<P>& C, P& x, std::vector<RatFunc>& m) {
        int dc = -1;
        for (auto& c : C) dc = std::max(dc, c.deg());
        int da = A.deg(), db = B.deg(), d;
        if (da != db || !(A.lc() == B.lc())) {
            d = dc - std::max(da, db);
        } else {
            d = dc - da + 1;
            RatFunc k0 = (B.at(da - 1) - A.at(da - 1)) / A.lc();
            if (k0.is_const() && k0.constant().is_int() && k0.constant().sign() >= 0) {
                if (k0.constant() > Rational(400)) throw Unknown("the degree bound " + k0.constant().str() + " is too large");
                d = std::max(d, static_cast<int>(k0.constant().num().to_i64()));
            }
        }
        if (d < 0) d = -1;
        if (d > 400) throw Unknown("the degree bound " + std::to_string(d) + " is too large");
        std::size_t nx = static_cast<std::size_t>(d + 1), nm = C.size();
        std::vector<P> col;
        for (std::size_t i = 0; i < nx; ++i) {
            P mono = P::mono(RatFunc(1), i);
            col.push_back(A * sh(mono, RatFunc(1)) - B * mono);
        }
        for (auto& c : C) col.push_back(-c);
        int rows = 0;
        for (auto& c : col) rows = std::max(rows, c.deg() + 1);
        std::vector<std::vector<RatFunc>> M(static_cast<std::size_t>(rows), std::vector<RatFunc>(nx + nm));
        for (std::size_t j = 0; j < col.size(); ++j)
            for (int i = 0; i <= col[j].deg(); ++i) M[static_cast<std::size_t>(i)][j] = col[j].at(i);
        // row reduce; a free column among the last nm gives a nontrivial multiplier
        std::size_t r = 0;
        std::vector<std::size_t> piv;
        for (std::size_t c = 0; c < nx + nm && r < M.size(); ++c) {
            std::size_t p = r;
            while (p < M.size() && M[p][c].is_zero()) ++p;
            if (p == M.size()) continue;
            std::swap(M[p], M[r]);
            RatFunc inv = M[r][c].inv();
            for (auto& v : M[r]) v = v * inv;
            for (std::size_t i = 0; i < M.size(); ++i) {
                if (i == r || M[i][c].is_zero()) continue;
                RatFunc q = M[i][c];
                for (std::size_t j = c; j < nx + nm; ++j)
                    if (!M[r][j].is_zero()) M[i][j] = M[i][j] - q * M[r][j];
            }
            piv.push_back(c);
            ++r;
        }
        for (std::size_t f = nx; f < nx + nm; ++f) {
            if (std::find(piv.begin(), piv.end(), f) != piv.end()) continue;
            std::vector<RatFunc> v(nx + nm);
            v[f] = RatFunc(1);
            for (std::size_t i = 0; i < piv.size(); ++i) v[piv[i]] = -M[i][f];
            x = P(std::vector<RatFunc>(v.begin(), v.begin() + static_cast<std::ptrdiff_t>(nx)));
            m.assign(v.begin() + static_cast<std::ptrdiff_t>(nx), v.end());
            return true;
        }
        return false;
    }
};
}  // namespace

Gosper gosper(Ex t, Ex k) {
    Gosper g;
    Ctx X(k, nullptr);
    RatFunc r = X.rat(ratio(t, k));
    P a, b, c, x;
    std::vector<RatFunc> m;
    X.normal_form(r, a, b, c);
    P B = X.sh(b, RatFunc(-1));
    if (!X.solve_gosper(a, B, {c}, x, m)) return g;
    RatFunc R = X.down(B * x) / X.down(c);
    // T = R t with R(k+1) r(k) - R(k) = 1
    if (!X.F.zero(X.shr(R, X.k, 1) * r - R - RatFunc(1))) throw MathError("internal: Gosper certificate failed");
    g.summable = true;
    g.R = X.F.back(R);
    g.T = mul(g.R, t);
    g.cert = "{\"kind\":\"gosper\",\"term\":" + json_tree(t) + ",\"k\":" + jstr(k->s) + ",\"R\":" + json_tree(g.R) + "}";
    return g;
}
Zeil zeilberger(Ex Fx, Ex n, Ex k, int max_order) {
    Zeil z;
    Ctx X(k, n);
    RatFunc r = X.rat(ratio(Fx, k)), s = X.rat(ratio(Fx, n));
    for (int J = 0; J <= max_order; ++J) {
        std::vector<RatFunc> R{RatFunc(1)};  // F(n+j,k)/F(n,k)
        for (int j = 0; j < J; ++j) R.push_back(R.back() * X.shr(s, X.n, j));
        MPoly q(1);
        for (auto& f : R) q = q * (f.d / gcd(q, f.d));
        std::vector<P> C;
        RatFunc Q{q};
        P a, b, c, x;
        X.normal_form(r * Q / X.shr(Q, X.k, 1), a, b, c);
        for (auto& f : R) C.push_back(X.up(f * Q) * c);
        P B = X.sh(b, RatFunc(-1));
        std::vector<RatFunc> m;
        if (!X.solve_gosper(a, B, C, x, m)) continue;
        // clear denominators of the coefficients
        MPoly den(1);
        for (auto& f : m) den = den * (f.d / gcd(den, f.d));
        MPoly cont;
        for (auto& f : m) cont = gcd(cont, (f * RatFunc(den)).n);
        RatFunc scale = RatFunc(den, cont);
        RatFunc G = X.down(B * x) / (X.down(c) * Q) * scale, lhs;
        for (std::size_t j = 0; j < m.size(); ++j) {
            m[j] = m[j] * scale;
            lhs = lhs + m[j] * R[j];
        }
        if (!X.F.zero(lhs - (X.shr(G, X.k, 1) * r - G))) throw MathError("internal: creative telescoping certificate failed");
        z.found = true;
        std::string as;
        for (auto& f : m) {
            z.a.push_back(X.F.back(f));
            as += (as.empty() ? "" : ",") + json_tree(z.a.back());
        }
        z.R = X.F.back(G);
        z.cert = "{\"kind\":\"zeilberger\",\"term\":" + json_tree(Fx) + ",\"n\":" + jstr(n->s) + ",\"k\":" + jstr(k->s) + ",\"a\":[" + as + "],\"R\":" + json_tree(z.R) + "}";
        return z;
    }
    return z;
}
}  // namespace ab
