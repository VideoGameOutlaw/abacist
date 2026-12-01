// The Risch differential equation D y + f y = g over a tower (Bronstein, chapter 6).
#include "calc/tower.hpp"

namespace ab {
namespace {
constexpr int MINF = -1000000;
bool pos_int(const RatFunc& r, i64& n) {
    if (!r.is_const()) return false;
    Rational c = r.constant();
    if (!c.is_int() || !c.num().fits_i64()) return false;
    n = c.num().to_i64();
    return true;
}
}  // namespace

// Is h = Du/u for some u in K_l (l = -1: the constants)?
std::optional<RatFunc> Tower::log_deriv(const RatFunc& h, int l) {
    if (h.is_zero()) return RatFunc(1);
    // Every exponential of the field contributes an integer multiple of its eta, so with exponentials
    // present a remainder that is not such a multiple is left undecided.
    auto by_exponentials = [&, top = l](const RatFunc& r) -> std::optional<RatFunc> {
        bool any = false;
        for (int k = top; k >= 1; --k) {
            if (!is_exp(k)) continue;
            any = true;
            i64 m = 0;
            if (pos_int(r / eta(k), m)) return pow(theta(k), m);
        }
        if (any) throw Unknown("parametric logarithmic derivative problem");
        return std::nullopt;
    };
    while (l >= 0 && !h.has(tv(l))) --l;
    if (l < 0) return by_exponentials(h);  // a nonzero constant
    RPoly n, d, q, r;
    numden(h, l, n, d);
    divrem(n, d, q, r);
    RatFunc u(1), rest = h;
    if (!r.is_zero()) {
        if (is_exp(l) && d.at(0).is_zero()) return std::nullopt;
        if (gcd(d, d.diff()).deg() > 0) return std::nullopt;
        std::vector<LogPart> logs;
        try {
            residues(r, d, l, logs);
        } catch (const NotElementary&) {
            return std::nullopt;
        }
        for (auto& p : logs) {
            i64 m;
            if (!p.q.is_zero() || !pos_int(p.c, m)) return std::nullopt;
            u = u * pow(RatFunc(p.arg), m);
        }
        rest = F.normal(h - D(u) / u);
    }
    if (rest.is_zero()) return u;
    if (rest.has(tv(l))) return std::nullopt;
    if (auto w = by_exponentials(rest)) return u * *w;
    auto w = log_deriv(rest, l - 1);
    if (!w) return std::nullopt;
    return u * *w;
}
// alpha = m eta_l + Du/u with u in K_{l-1}?
bool Tower::exp_special(const RatFunc& alpha, int l, i64& m) {
    RatFunc e = eta(l);
    if (alpha.is_zero()) {
        m = 0;
        return true;
    }
    if (pos_int(alpha / e, m)) return true;
    if (l == 1 || [&] {
            for (int k = 1; k < l; ++k)
                if (is_exp(k)) return false;
            return true;
        }()) {
        // Over a tower without lower exponentials every logarithmic derivative is proper in each
        // level with simple normal poles, so m is forced by the polynomial part of eta if it has one.
        for (int k = l - 1; k >= 0; --k) {
            if (!e.has(tv(k)) && !alpha.has(tv(k))) continue;
            RPoly ne, de, na, da, qe, qa, r;
            numden(e, k, ne, de);
            numden(alpha, k, na, da);
            divrem(ne, de, qe, r);
            divrem(na, da, qa, r);
            if (qe.deg() > 0 || (k == 0 && qe.deg() == 0)) {
                RatFunc ratio = qa.at(qe.deg()) / qe.lc();
                if (!pos_int(ratio, m)) return false;
                return log_deriv(F.normal(alpha - e * RatFunc(m)), l - 1).has_value();
            }
            if (qa.deg() > 0 || (k == 0 && qa.deg() == 0)) return false;
            // multiple poles of eta force m as well: compare with the highest-order pole
            auto sf = sqfree(de);
            int top = 0;
            RPoly p;
            for (auto& [s, mult] : sf)
                if (mult > top) {
                    top = mult;
                    p = s;
                }
            if (top >= 2) {
                // alpha - m eta must have only simple poles at p
                RatFunc pf = down(p, k);
                RatFunc x1 = e * pow(pf, top), x2 = alpha * pow(pf, top);
                RPoly n1, d1, n2, d2, s, tt;
                numden(x1, k, n1, d1);
                numden(x2, k, n2, d2);
                if (gcd(d2, p).deg() > 0) return false;
                xgcd(n1 * d2 % p, p, s, tt);
                RPoly ratio = n2 * d1 % p * s % p;
                if (ratio.deg() > 0) return false;
                if (!pos_int(ratio.at(0), m)) return false;
                return log_deriv(F.normal(alpha - e * RatFunc(m)), l - 1).has_value();
            }
            break;
        }
    }
    throw Unknown("parametric logarithmic derivative problem");
}

std::optional<RatFunc> Tower::rde(RatFunc f, RatFunc g, int l) {
    if (g.is_zero()) return RatFunc();
    while (l >= 0 && !f.has(tv(l)) && !g.has(tv(l))) {
        // y may live one level up only when f is an integer multiple of eta or a logarithm is needed;
        // inside K_l with f, g in K_{l-1} the general solver below still handles it, except at the base.
        if (l == 0) return f.is_zero() ? std::optional<RatFunc>(g * theta(0)) : std::optional<RatFunc>(g / f);
        break;
    }
    if (l < 0) {
        if (f.is_zero()) return std::nullopt;
        return g / f;
    }
    if (f.is_zero()) {
        Parts p;
        try {
            p = integrate(g, l, l);
        } catch (const NotElementary&) {
            return std::nullopt;
        }
        if (!p.logs.empty()) return std::nullopt;
        return p.v;
    }
    return rde_top(f, g, l);
}

std::optional<RatFunc> Tower::rde_top(const RatFunc& f0, const RatFunc& g0, int l) {
    RatFunc f = f0, g = g0;
    // --- weak normalisation: remove positive integer residues of f
    RatFunc wn(1);
    {
        RPoly n, d;
        numden(f, l, n, d);
        RPoly dn = d;
        if (is_exp(l))
            while (dn.deg() > 0 && dn.at(0).is_zero()) dn = dn / RPoly::mono(RatFunc(1), 1);
        if (dn.deg() > 0) {
            RPoly h = gcd(dn, dn.diff()), ds = dn / h, d1 = ds / gcd(ds, h);
            if (d1.deg() > 0) {
                RPoly a, b;
                diophantine(d / d1, d1, n, a, b);
                RPoly dd1 = DP(d1, l);
                MPoly A = down(d1, l).n, B = (down(a, l) - RatFunc(MPoly::var(z)) * down(dd1, l)).n, R;
                subresultants(A.in(tv(l)), B.in(tv(l)), R);
                for (auto& [q, mult] : factor(R).f) {
                    auto u = q.in(z);
                    if (u.deg() != 1) continue;
                    i64 k;
                    if (!pos_int(-RatFunc(u.at(0), u.at(1)), k) || k <= 0) continue;
                    RPoly s = gcd(a - dd1.scale(RatFunc(k)), d1);
                    wn = wn * pow(down(s, l), k);
                }
                if (!wn.is_const()) {
                    f = F.normal(f - D(wn) / wn);
                    g = g * wn;
                }
            }
        }
    }
    // --- normal part of the denominator
    RPoly fn, fd, gn, gd;
    numden(f, l, fn, fd);
    numden(g, l, gn, gd);
    auto normal_part = [&](RPoly d, int& ord) {
        ord = 0;
        if (is_exp(l))
            while (d.deg() > 0 && d.at(0).is_zero()) {
                d = d / RPoly::mono(RatFunc(1), 1);
                ++ord;
            }
        return d;
    };
    int of, og;
    RPoly dn = normal_part(fd, of), en = normal_part(gd, og);
    RPoly p = gcd(dn, en), h = gcd(en, en.diff()) / gcd(p, p.diff());
    RPoly qq, rr;
    divrem(dn * h * h, en, qq, rr);
    if (!rr.is_zero()) return std::nullopt;
    RatFunc H = down(h, l), DN = down(dn, l);
    RPoly a = dn * h;
    RatFunc bR = F.normal(DN * H * f - DN * D(H)), cR = F.normal(DN * H * H * g);
    RatFunc th = theta(l), sp(1);  // y = q * sp / H
    RPoly b, c;
    if (is_exp(l)) {
        auto ord = [&](const RatFunc& r) {  // order at theta = 0
            if (r.is_zero()) return -MINF;
            RPoly n, d;
            numden(r, l, n, d);
            int o = 0;
            while (n.at(o).is_zero()) ++o;
            int k = 0;
            while (d.at(k).is_zero()) ++k;
            return o - k;
        };
        int nb = ord(bR), nc = ord(cR);
        int n = std::min(0, nc - std::min(0, nb));
        if (nb == 0) {
            RatFunc alpha = -up(bR, l).at(0) / a.at(0);
            i64 m;
            if (exp_special(alpha, l, m)) n = static_cast<int>(std::min<i64>(n, m));
        }
        int Nn = std::max({0, nb == -MINF ? 0 : -nb, n - nc});
        RatFunc A = down(a, l), tN = pow(th, Nn);
        bR = F.normal((bR + RatFunc(n) * A * eta(l)) * tN);
        cR = F.normal(cR * pow(th, Nn - n));
        a = up(F.normal(A * tN), l);
        sp = pow(th, n);
    }
    b = up(bR, l);
    c = up(cR, l);
    // --- degree bound
    int da = a.deg(), db = b.is_zero() ? MINF : b.deg(), dc = c.deg();
    int n;
    i64 m = 0;
    if (l == 0) {
        n = std::max(0, dc - std::max(db, da - 1));
        if (db == da - 1 && pos_int(-b.lc() / a.lc(), m) && m > 0) n = std::max({0, static_cast<int>(m), dc - db});
    } else if (!is_exp(l)) {
        n = db > da ? std::max(0, dc - db) : std::max(0, dc - da + 1);
        if (db == da - 1) {
            RatFunc w, k, alpha = -b.lc() / a.lc();
            if (limited(alpha, l, w, k) && pos_int(k, m) && m > 0) n = std::max(n, static_cast<int>(m));
        } else if (db == da) {
            RatFunc alpha = -b.lc() / a.lc();
            if (auto u = log_deriv(alpha, l - 1)) {
                RatFunc w, k, A = down(a, l), B = down(b, l);
                RPoly num = up(F.normal(A * D(*u) + B * *u), l);
                RatFunc beta = -num.at(da - 1) / (*u * a.lc());
                if (num.deg() >= da) throw Unknown("unexpected degree in the primitive bound");
                if (limited(beta, l, w, k) && pos_int(k, m) && m > 0) n = std::max(n, static_cast<int>(m));
            }
        }
    } else {
        n = std::max(0, dc - std::max(db, da));
        if (da == db && exp_special(-b.lc() / a.lc(), l, m)) n = std::max(n, static_cast<int>(m));
    }
    // --- SPDE
    RPoly alpha(RatFunc(1)), beta;
    for (;;) {
        if (c.is_zero()) {
            b = RPoly();
            break;
        }
        if (n < 0) return std::nullopt;
        RPoly k = b.is_zero() ? a.monic() : gcd(a, b);
        divrem(c, k, qq, rr);
        if (!rr.is_zero()) return std::nullopt;
        a = a / k;
        b = b / k;
        c = qq;
        if (a.deg() == 0) {
            RatFunc inv = a.lc().inv();
            b = b.scale(inv);
            c = c.scale(inv);
            break;
        }
        RPoly r, s;
        diophantine(b, a, c, r, s);  // r*b + s*a = c, deg r < deg a
        b = b + DP(a, l);
        c = s - DP(r, l);
        n -= a.deg();
        beta = beta + alpha * r;
        alpha = alpha * a;
    }
    std::optional<RPoly> q = c.is_zero() ? std::optional<RPoly>(RPoly()) : poly_rde(b, c, n, l);
    if (!q) return std::nullopt;
    RatFunc y = F.normal(down(alpha * *q + beta, l) * sp / H / wn);
    // certify before trusting
    if (!F.zero(D(y) + f0 * y - g0)) throw MathError("internal: Risch equation solution failed its check");
    return y;
}

// D q + b q = c with b, c in K[theta], deg q <= n.
std::optional<RPoly> Tower::poly_rde(RPoly b, RPoly c, int n, int l) {
    RPoly q;
    if (!b.is_zero() && (l == 0 || b.deg() > 0)) {  // no cancellation
        while (!c.is_zero()) {
            int m = c.deg() - b.deg();
            if (n < 0 || m < 0 || m > n) return std::nullopt;
            RPoly s = RPoly::mono(c.lc() / b.lc(), static_cast<std::size_t>(m));
            q = q + s;
            n = m - 1;
            c = c - DP(s, l) - b * s;
        }
        return q;
    }
    if (b.is_zero()) {
        Parts p;
        try {
            p = integrate(down(c, l), l, l);
        } catch (const NotElementary&) {
            return std::nullopt;
        }
        if (!p.logs.empty()) return std::nullopt;
        if (p.v.d.has(tv(l))) return std::nullopt;
        RPoly u = up(p.v, l);
        // the integral is determined up to a constant
        if (u.deg() > std::max(n, 0)) return std::nullopt;
        return u;
    }
    RatFunc b0 = b.at(0);
    if (!is_exp(l)) {
        if (auto u = log_deriv(b0, l - 1)) {  // (u q)' = u c
            auto w = poly_rde(RPoly(), c.scale(*u), n, l);
            if (!w) return std::nullopt;
            return w->scale(u->inv());
        }
    } else {
        i64 m;
        if (exp_special(b0, l, m)) {
            // b0 = m eta + Du/u: (u theta^m q)' = u theta^m c
            auto u = log_deriv(F.normal(b0 - eta(l) * RatFunc(m)), l - 1);
            if (!u) throw Unknown("parametric logarithmic derivative problem");
            RatFunc k = *u * pow(theta(l), m);
            Parts p;
            try {
                p = integrate(F.normal(down(c, l) * k), l, l);
            } catch (const NotElementary&) {
                return std::nullopt;
            }
            if (!p.logs.empty()) return std::nullopt;
            RatFunc y = F.normal(p.v / k);
            if (y.d.has(tv(l))) {
                // a constant of integration could repair the pole: y + C/k
                throw Unknown("integration constant needed in the exponential cancellation case");
            }
            RPoly r = up(y, l);
            if (r.deg() > n) {
                if (m < 0) throw Unknown("integration constant needed in the exponential cancellation case");
                return std::nullopt;
            }
            return r;
        }
    }
    while (!c.is_zero()) {
        int m = c.deg();
        if (n < m) return std::nullopt;
        RatFunc bb = is_exp(l) ? F.normal(b0 + eta(l) * RatFunc(m)) : b0;
        auto s = rde(bb, c.lc(), l - 1);
        if (!s) return std::nullopt;
        RPoly sp = RPoly::mono(*s, static_cast<std::size_t>(m));
        q = q + sp;
        n = m - 1;
        c = c - b * sp - DP(sp, l);
    }
    return q;
}
}  // namespace ab
