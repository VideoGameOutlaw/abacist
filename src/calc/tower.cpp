// Hermite reduction, residue criterion and polynomial parts (Bronstein, chapters 2, 5).
#include "calc/tower.hpp"

namespace ab {
void Tower::build(const RatFunc& f) {
    t.clear();
    t.push_back(F.var(x));
    std::set<int> want;
    std::function<void(const RatFunc&)> need = [&](const RatFunc& g) {
        for (int v = 0; v < static_cast<int>(F.ker.size()); ++v) {
            if (!g.has(v) || v == t[0] || want.count(v)) continue;
            RatFunc d = F.dvar(v, x);
            if (d.is_zero()) continue;
            if (!F.is_exp_var(v) && !F.is_log_var(v)) throw Unknown("the integrand involves " + text(F.ker[static_cast<std::size_t>(v)]) + ", which is not an exponential or logarithm");
            want.insert(v);
            need(d);
            if (F.is_exp_var(v)) need(F.exp_arg(v));
            else need(F.to(F.ker[static_cast<std::size_t>(v)]->a[0]));
        }
    };
    need(f);
    for (int v : want) t.push_back(v);  // creation order is dependency order
    std::vector<RatFunc> seen;
    for (int l = 1; l < levels(); ++l) {
        if (is_exp(l)) continue;
        RatFunc d = D(theta(l));
        for (auto& s : seen)
            if (constant(d / s)) throw Unknown("logarithms that differ by a constant");
        seen.push_back(d);
    }
    z = F.var(sym("_R"));
}
RPoly Tower::up(const RatFunc& f, int l) const {
    if (f.d.has(tv(l))) throw MathError("internal: not a polynomial in the top kernel");
    RPoly r;
    RatFunc inv = RatFunc(f.d).inv();
    for (auto& c : f.n.in(tv(l)).c) r.c.push_back(RatFunc(c) * inv);
    r.trim();
    return r;
}
RatFunc Tower::down(const RPoly& p, int l) const {
    RatFunc r, th = theta(l);
    for (std::size_t i = p.c.size(); i-- > 0;) r = r * th + p.c[i];
    return r;
}
void Tower::numden(const RatFunc& f, int l, RPoly& n, RPoly& d) const {
    n = RPoly();
    d = RPoly();
    for (auto& c : f.n.in(tv(l)).c) n.c.push_back(RatFunc(c));
    for (auto& c : f.d.in(tv(l)).c) d.c.push_back(RatFunc(c));
    n.trim();
    RatFunc k = d.lc().inv();
    n = n.scale(k);
    d = d.scale(k);
}
MPoly Tower::clear(const RPoly& p, int l) const { return primitive(down(p, l).n); }

// Quadratic Hermite reduction of a/d, d normal: a/d = D g + ra/rd with rd square-free.
void Tower::hermite(RPoly a, RPoly d, int l, RatFunc& g, RPoly& ra, RPoly& rd) {
    g = RatFunc();
    for (;;) {
        auto sf = sqfree(d);
        int m = 1;
        RPoly v;
        for (auto& [p, e] : sf)
            if (e > m) {
                m = e;
                v = p;
            }
        if (m == 1) break;
        RPoly u = d / pow(v, static_cast<unsigned>(m));
        for (int j = m - 1; j >= 1; --j) {
            RPoly b, c;
            diophantine(u * DP(v, l), v, a.scale(RatFunc(Rational(BigInt(-1), BigInt(j)))), b, c);
            g = g + down(b, l) / pow(down(v, l), j);
            a = c.scale(RatFunc(-j)) - u * DP(b, l);
        }
        d = u * v;
        RPoly k = gcd(a, d);
        if (k.deg() > 0) {
            a = a / k;
            d = d / k;
        }
    }
    ra = a;
    rd = d;
}
// Residues of a/d (d square-free and normal) by the Lazard-Rioboo-Trager subresultant method.
void Tower::residues(const RPoly& a, const RPoly& d, int l, std::vector<LogPart>& out) {
    RPoly dd = DP(d, l);
    // clear denominators of d and of a - z d'
    MPoly A, B;
    RatFunc fd = down(d, l), fe = down(a, l) - RatFunc(MPoly::var(z)) * down(dd, l);
    A = fd.n;
    B = fe.n;
    MPoly R;
    auto chain = subresultants(A.in(tv(l)), B.in(tv(l)), R);
    if (R.is_zero()) throw MathError("internal: zero resultant in residue computation");
    MFactors rf = factor(R);
    MPoly nonconst;
    for (auto& [q, m] : rf.f) {
        if (!q.has(z)) continue;
        auto u = q.in(z);
        bool ok = true;
        for (auto& c : u.c) ok &= constant(RatFunc(c, u.lc()));
        if (!ok) {
            std::string why = "the residues of " + show(down(a, l) / fd) + " are the roots of " + text(F.back(q)) +
                              " = 0 (in _R), and they are not all constant";
            throw NotElementary{why, "\"reason\":\"residue\",\"theta\":" + json_tree(F.ker[static_cast<std::size_t>(tv(l))]) + ",\"a\":" + tree(down(a, l)) +
                                         ",\"d\":" + tree(fd) + ",\"dprime\":" + tree(down(dd, l)) + ",\"factor\":" + json_tree(F.back(q))};
        }
    }
    for (auto& [q, m] : rf.f) {
        if (!q.has(z)) continue;
        auto u = q.in(z);
        LogPart p;
        if (u.deg() == 1) {
            p.c = -RatFunc(u.at(0), u.at(1));
            RPoly s = gcd(d, a - dd.scale(p.c));
            p.arg = clear(s, l);
            out.push_back(p);
            continue;
        }
        RPoly S;
        bool found = false;
        if (m == d.deg()) {
            S = d;
            found = true;
        }
        for (auto& c : chain)
            if (!found && c.deg() == m) {
                for (auto& k : c.c) S.c.push_back(RatFunc(k));
                found = true;
            }
        if (!found) throw Unknown("missing subresultant");
        // make S monic modulo q(z)
        RPoly Q, lc, s1, t1;
        for (auto& c : u.c) Q.c.push_back(RatFunc(c));
        Q = Q.monic();
        auto zin = [&](const RatFunc& f) {
            RPoly r;
            for (auto& c : f.n.in(z).c) r.c.push_back(RatFunc(c));
            RatFunc k = RatFunc(f.d).inv();
            return r.scale(k);
        };
        lc = zin(S.lc()) % Q;
        RPoly g = xgcd(lc, Q, s1, t1);
        if (g.deg() != 0) throw Unknown("leading coefficient vanishes at a residue");
        RatFunc acc, th = theta(l);
        for (int k = S.deg(); k >= 0; --k) {
            RPoly c = zin(S.at(k)) % Q * s1 % Q;
            RatFunc cz;
            for (int j = c.deg(); j >= 0; --j) cz = cz * RatFunc(MPoly::var(z)) + c.at(j);
            acc = acc * th + cz;
        }
        p.q = q;
        p.S = RatFunc(primitive(acc.n));
        out.push_back(p);
    }
}
RatFunc Tower::log_derivative(const LogPart& p) {
    if (p.q.is_zero()) return p.c * D(RatFunc(p.arg)) / RatFunc(p.arg);
    return F.trace(p.q, z, RatFunc(MPoly::var(z)) * D(p.S) / p.S);
}
void Tower::absorb(Parts& p, int L) {
    std::vector<LogPart> keep;
    for (auto& lg : p.logs) {
        if (!lg.q.is_zero()) {
            keep.push_back(lg);
            continue;
        }
        for (auto& [f, e] : factor(lg.arg).f) {
            RatFunc c = lg.c * RatFunc(e);
            bool done = constant(RatFunc(f));
            for (int l = 1; l <= L && !done; ++l) {
                if (is_exp(l)) {
                    if (f == MPoly::var(tv(l))) {
                        p.v = p.v + c * F.exp_arg(tv(l));
                        done = true;
                    }
                    continue;
                }
                RatFunc g = F.to(F.ker[static_cast<std::size_t>(tv(l))]->a[0]);
                if (constant(RatFunc(f) / g)) {
                    p.v = p.v + c * theta(l);
                    done = true;
                }
            }
            if (done) continue;
            bool merged = false;
            for (auto& k : keep)
                if (k.q.is_zero() && k.arg == f) {
                    k.c = k.c + c;
                    merged = true;
                }
            if (!merged) keep.push_back({c, f, {}, {}});
        }
    }
    p.logs.clear();
    for (auto& k : keep)
        if (!k.q.is_zero() || !k.c.is_zero()) p.logs.push_back(k);
}
bool Tower::limited(const RatFunc& a, int l, RatFunc& b, RatFunc& c) {
    Parts p;
    try {
        p = integrate(a, l - 1, l);
    } catch (const NotElementary&) {
        return false;  // D b + c D theta always has an elementary integral
    }
    // Every logarithm of the tower up to level l has been absorbed into v. Remaining ones are
    // logarithms of irreducibles outside the tower, hence independent of D(K_{l-1}) + C D(theta_l).
    if (!p.logs.empty()) return false;
    RatFunc v = p.v;
    for (int k = levels() - 1; k > l; --k)
        if (v.has(tv(k))) return false;
    RPoly u = up(v, l);
    if (u.deg() > 1 || (u.deg() == 1 && !constant(u.at(1)))) throw Unknown("unexpected form in limited integration");
    c = u.at(1);
    b = u.at(0);
    return true;
}

Parts Tower::integrate(const RatFunc& f0, int l, int L) {
    Parts res;
    RatFunc f = f0;
    if (f.is_zero()) return res;
    while (l > 0 && !f.has(tv(l))) --l;
    int v = tv(l);
    RPoly N, Dn, q, r;
    numden(f, l, N, Dn);
    divrem(N, Dn, q, r);
    RPoly an = r, dn = Dn;
    if (is_exp(l)) {  // split off the special denominator theta^k
        std::size_t k = 0;
        while (Dn.at(static_cast<int>(k)).is_zero()) ++k;
        if (k) {
            RPoly th = RPoly::mono(RatFunc(1), k), s, tt;
            dn = Dn / th;
            diophantine(th, dn, r, s, tt);  // s*theta^k + tt*dn = r
            an = s;
        }
    }
    RPoly ha, hd;
    RatFunc g;
    if (!an.is_zero()) {
        RPoly k = gcd(an, dn);
        if (k.deg() > 0) {
            an = an / k;
            dn = dn / k;
        }
        hermite(an, dn, l, g, ha, hd);
        if (!g.is_zero()) steps.push_back("Hermite reduction in " + text(F.ker[static_cast<std::size_t>(v)]) + ": rational part " + show(g));
        RPoly qq;
        divrem(ha, hd, qq, ha);
        if (!ha.is_zero()) {
            std::size_t before = res.logs.size();
            try {
                residues(ha, hd, l, res.logs);
            } catch (NotElementary& e) {
                RatFunc rest = F.normal(f - D(g) - down(ha, l) / down(hd, l));
                e.cert += ",\"piece\":" + tree(f) + ",\"g\":" + tree(g) + ",\"rest\":" + tree(rest);
                throw;
            }
            for (std::size_t i = before; i < res.logs.size(); ++i) {
                auto& p = res.logs[i];
                steps.push_back(p.q.is_zero() ? "residue " + show(p.c) + " on " + text(F.back(p.arg))
                                              : "residues at the roots of " + text(F.back(p.q)) + " on " + show(p.S));
            }
        }
    }
    res.v = g;
    RatFunc p = f - D(g);
    for (auto& lg : res.logs) p = p - log_derivative(lg);
    p = F.normal(p);
    // what is left lies in K[theta] or K[theta, 1/theta]
    if (l == 0) {
        RPoly u = up(p, 0);
        RPoly w;
        for (int i = 0; i <= u.deg(); ++i) w = w + RPoly::mono(u.at(i) / RatFunc(i + 1), static_cast<std::size_t>(i + 1));
        res.v = res.v + down(w, 0);
        absorb(res, L);
        return res;
    }
    RatFunc rest;
    if (!is_exp(l)) {
        RPoly u = up(p, l);
        while (u.deg() > 0) {
            int m = u.deg();
            RatFunc b, c;
            if (!limited(u.lc(), l, b, c)) {
                std::string th = text(F.ker[static_cast<std::size_t>(v)]);
                throw NotElementary{"the coefficient " + show(u.lc()) + " of " + th + (m > 1 ? "^" + std::to_string(m) : "") +
                                        " is not a derivative plus a constant multiple of " + show(D(theta(l))),
                                    "\"reason\":\"limited\",\"theta\":" + jstr(th) + ",\"a\":" + tree(u.lc()) + ",\"dtheta\":" + tree(D(theta(l)))};
            }
            RPoly s = RPoly::mono(c / RatFunc(m + 1), static_cast<std::size_t>(m + 1)) + RPoly::mono(b, static_cast<std::size_t>(m));
            res.v = res.v + down(s, l);
            u = u - DP(s, l);
            if (u.deg() >= m) throw MathError("internal: primitive polynomial part did not shrink");
        }
        rest = u.at(0);
    } else {
        RatFunc et = eta(l);
        // p = sum_i p_i theta^i, i from -k
        int k = 0;
        RPoly dd;
        for (auto& c : p.d.in(v).c) dd.c.push_back(RatFunc(c));
        k = dd.deg();
        RPoly u = up(p * pow(theta(l), k), l);
        for (int i = u.deg(); i >= 0; --i) {
            int e = i - k;
            RatFunc c = u.at(i);
            if (c.is_zero()) continue;
            if (e == 0) {
                rest = c;
                continue;
            }
            RatFunc fi = et * RatFunc(e);
            auto y = rde(fi, c, l - 1);
            std::string th = text(F.ker[static_cast<std::size_t>(v)]);
            if (!y)
                throw NotElementary{"the Risch differential equation y' + (" + show(fi) + ")*y = " + show(c) + ", which the coefficient of (" + th +
                                        ")^" + std::to_string(e) + " must satisfy, has no solution in the field below",
                                    "\"reason\":\"rde\",\"theta\":" + json_tree(F.ker[static_cast<std::size_t>(v)]) + ",\"power\":" + std::to_string(e) + ",\"piece\":" + tree(f) + ",\"f\":" + tree(fi) + ",\"g\":" + tree(c) + ",\"level\":" + std::to_string(l - 1)};
            steps.push_back("solved y' + (" + show(fi) + ")*y = " + show(c) + ": y = " + show(*y));
            res.v = res.v + *y * pow(theta(l), e);
        }
    }
    if (!rest.is_zero()) {
        Parts low = integrate(rest, l - 1, L);
        res.v = res.v + low.v;
        res.logs.insert(res.logs.end(), low.logs.begin(), low.logs.end());
    }
    absorb(res, L);
    return res;
}
}  // namespace ab
