// Driver: builds the tower, calls the decision procedure, turns the answer into real closed forms,
// falls back to trigonometric methods, and checks every antiderivative by differentiation.
#include "calc/tower.hpp"

namespace ab {
namespace {
Ex root_logs(Tower& T, const LogPart& p) {
    Field& F = T.F;
    Ex Rz = sym("_R");
    auto u = p.q.in(T.z);
    bool numeric = p.q.vars() == (1u << T.z);
    if (u.deg() == 2 && numeric && p.S.d.is_const() && p.S.n.deg(T.z) <= 1) {
        Rational A = u.at(2).constant(), B = u.at(1).constant(), C = u.at(0).constant();
        Rational disc = B * B - Rational(4) * A * C, re = -B / (Rational(2) * A);
        auto s = p.S.n.in(T.z);
        Ex S0 = F.back(s.at(0)), S1 = F.back(s.at(1));
        if (disc.sign() > 0) {
            Ex im = div(sqrt_(num(disc)), num((Rational(2) * A).abs()));
            Ex c1 = add(num(re), im), c2 = sub(num(re), im);
            return add(mul(c1, log_(add(S0, mul(c1, S1)))), mul(c2, log_(add(S0, mul(c2, S1)))));
        }
        // c = re +- i*im: re*log(A^2 + B^2) - 2*im*atan(B/A)
        Ex im = div(sqrt_(num(-disc)), num((Rational(2) * A).abs()));
        Ex a = add(S0, mul(num(re), S1)), b1 = S1;
        std::vector<Ex> out;
        if (re.sign()) {
            Ex norm = expand(add(pow(a, num(2)), mul({num(-disc / (Rational(4) * A * A)), pow(b1, num(2))})));
            Field G;
            G.prepare(norm);
            out.push_back(mul(num(re), log_(G.back(primitive(G.to(norm).n)))));
        }
        Rational imr;
        bool rat = is_num(im);
        if (rat) imr = im->q;
        int xv = T.tv(0);
        u32 only = (1u << xv) | (1u << T.z);
        if (rat && depends(b1, T.x) && !(p.S.n.vars() & ~only)) {
            // Rioboo's continuous conversion over Q[x]
            QPoly s0, s1;
            for (auto& t : p.S.n.t) {
                auto& q = t.first.e[static_cast<std::size_t>(T.z)] ? s1 : s0;
                q = q + QPoly::mono(t.second, t.first.e[static_cast<std::size_t>(xv)]);
            }
            QPoly PA = s0 + s1.scale(re), PB = s1.scale(imr);
            // Rioboo's LogToAtan(A, B) = i*log((A+iB)/(A-iB)) as a sum of arctangents of polynomials;
            // here the contribution is -2*im*arg(A+iB) = im * LogToAtan(A, B).
            std::vector<Ex> ats;
            for (int guard = 0; guard < 60; ++guard) {
                if (PA.deg() < PB.deg()) {
                    QPoly t = PA;
                    PA = -PB;
                    PB = t;
                    continue;
                }
                QPoly q, r;
                divrem(PA, PB, q, r);
                if (r.is_zero()) {
                    ats.push_back(fn("atan", {F.back(from_qpoly(q, xv))}));
                    break;
                }
                QPoly Dq, Cq, G = xgcd(PB, -PA, Dq, Cq);
                ats.push_back(fn("atan", {F.back(from_qpoly((PA * Dq + PB * Cq) / G, xv))}));
                PA = Dq;
                PB = Cq;
            }
            out.push_back(mul({num(2), im, add(ats)}));
        } else {
            Ex arg = depends(b1, T.x) ? div(mul(im, b1), a) : div(a, mul(im, b1));
            Ex at = fn("atan", {simplify(arg)});
            out.push_back(mul({num(depends(b1, T.x) ? -2 : 2), im, at}));
        }
        return add(out);
    }
    return fn("RootSum", {F.back(p.q), Rz, mul(Rz, log_(F.back(p.S)))});
}
Integral run(Ex f, Ex x) {
    Integral r;
    Field F({x});
    F.prepare(f);
    RatFunc g = F.normal(F.to(f));
    Tower T(F, x);
    T.build(g);
    for (auto& rl : F.rels)
        if (depends(F.ker[static_cast<std::size_t>(rl.v)], x) && g.has(rl.v))
            throw Unknown("algebraic function in the integrand");
    std::string tower;
    for (int l = 1; l < T.levels(); ++l) {
        tower += (l > 1 ? "," : "") + json_tree(F.ker[static_cast<std::size_t>(T.tv(l))]);
        r.steps.push_back("kernel " + text(F.ker[static_cast<std::size_t>(T.tv(l))]) + " with derivative " + T.show(T.D(T.theta(l))));
    }
    try {
        Parts p = T.integrate(g, T.levels() - 1, T.levels() - 1);
        std::vector<Ex> out{F.back(F.normal(p.v))};
        if (out[0]->k != K::Num) {  // drop additive constants
            if (out[0]->k == K::Add) {
                std::vector<Ex> v;
                for (Ex t : out[0]->a)
                    if (depends(t, x)) v.push_back(t);
                out[0] = add(v);
            }
        } else {
            out[0] = num(0);
        }
        for (auto& lg : p.logs) {
            if (!lg.q.is_zero())
                out.push_back(root_logs(T, lg));
            else
                out.push_back(mul(F.back(lg.c), log_(F.back(lg.arg))));
        }
        r.st = Integral::elementary;
        r.F = add(out);
    } catch (const NotElementary& e) {
        r.st = Integral::nonelementary;
        r.reason = e.why;
        for (int v = 0; v < static_cast<int>(F.ker.size()); ++v) {
            Ex k = F.ker[static_cast<std::size_t>(v)];
            if (v != T.z && k != x && !depends(k, x) && k->k != K::Sym && g.has(v)) {
                r.st = Integral::unknown;
                r.reason = "a constant such as " + text(k) + " was treated as a free parameter; generic obstruction: " + e.why;
            }
        }
        r.cert = "{\"kind\":\"nonelementary\",\"integrand\":" + json_tree(f) + ",\"x\":" + jstr(x->s) + ",\"tower\":[" + tower + "]," + e.cert + "}";
    }
    r.steps.insert(r.steps.end(), T.steps.begin(), T.steps.end());
    return r;
}

bool has_trig(Ex e, Ex x) {
    if ((is_fn(e, "sin") || is_fn(e, "cos") || is_fn(e, "tan")) && depends(e, x)) return true;
    for (Ex a : e->a)
        if (has_trig(a, x)) return true;
    return false;
}
// products of sines and cosines -> sums (linear in trig functions)
Ex linearise(Ex e) {
    e = expand(e);
    std::vector<Ex> terms = e->k == K::Add ? e->a : std::vector<Ex>{e};
    std::vector<Ex> out;
    bool changed = false;
    for (Ex t : terms) {
        std::vector<Ex> fs = t->k == K::Mul ? t->a : std::vector<Ex>{t}, rest, tr;
        for (Ex f : fs) {
            Ex b = f->k == K::Pow ? f->a[0] : f;
            if ((is_fn(b, "sin") || is_fn(b, "cos")) && (f == b || (is_int(f->a[1]) && f->a[1]->q.sign() > 0 && f->a[1]->q < Rational(40)))) {
                i64 n = f == b ? 1 : f->a[1]->q.num().to_i64();
                for (i64 i = 0; i < n; ++i) tr.push_back(b);
            } else {
                rest.push_back(f);
            }
        }
        if (tr.size() < 2) {
            out.push_back(t);
            continue;
        }
        changed = true;
        Ex a = tr[0]->a[0], b = tr[1]->a[0], h = num(Rational(BigInt(1), BigInt(2))), two;
        bool sa = is_fn(tr[0], "sin"), sb = is_fn(tr[1], "sin");
        auto S = [](Ex u) { return fn("sin", {expand(u)}); };
        auto C = [](Ex u) { return fn("cos", {expand(u)}); };
        if (sa && sb) two = sub(C(sub(a, b)), C(add(a, b)));
        else if (!sa && !sb) two = add(C(sub(a, b)), C(add(a, b)));
        else if (sa) two = add(S(add(a, b)), S(sub(a, b)));
        else two = add(S(add(a, b)), S(sub(b, a)));
        rest.insert(rest.end(), tr.begin() + 2, tr.end());
        rest.push_back(h);
        rest.push_back(two);
        out.push_back(expand(mul(rest)));
    }
    Ex r = add(out);
    return changed ? linearise(r) : r;
}
// sum of p(x) e^(ax) {sin,cos}(bx+c): undetermined coefficients
Ex trig_poly(Ex f, Ex x) {
    Ex e = linearise(f);
    std::vector<Ex> terms = e->k == K::Add ? e->a : std::vector<Ex>{e}, out;
    std::vector<Ex> plain;
    for (Ex t : terms) {
        std::vector<Ex> fs = t->k == K::Mul ? t->a : std::vector<Ex>{t}, coef;
        Ex a = num(0), arg = nullptr;
        bool is_s = false;
        for (Ex g : fs) {
            if (is_fn(g, "sin") || is_fn(g, "cos")) {
                if (arg) throw Unknown("product of trigonometric functions");
                arg = g->a[0];
                is_s = is_fn(g, "sin");
            } else if (g->k == K::Pow && g->a[0] == E_() && depends(g, x)) {
                a = add(a, g->a[1]);
            } else {
                coef.push_back(g);
            }
        }
        if (!arg || !depends(arg, x)) {
            plain.push_back(t);
            continue;
        }
        Ex b = diff(arg, x), al = diff(a, x);
        if (depends(b, x) || depends(al, x)) throw Unknown("trigonometric argument is not linear");
        Ex P = mul(coef);
        // y = e^a (A sin + B cos): integrate by parts with the closed-form multiplier until P' vanishes
        Ex s = fn("sin", {arg}), c = fn("cos", {arg}), w = add(pow(al, num(2)), pow(b, num(2)));
        // antiderivative operator on e^{a} sin, e^{a} cos
        Ex As = div(al, w), Bs = div(neg(b), w), Ac = div(b, w), Bc = div(al, w);
        Ex ca = is_s ? num(1) : num(0), cb = is_s ? num(0) : num(1);
        Ex dp = P, sum = num(0);
        for (int k = 0;; ++k) {
            if (k > 60) throw Unknown("coefficient is not a polynomial");
            if (zero_test(dp)) break;
            Ex na = add(mul(ca, As), mul(cb, Ac)), nb = add(mul(ca, Bs), mul(cb, Bc));
            ca = together(na);
            cb = together(nb);
            Ex term = mul(dp, add(mul(ca, s), mul(cb, c)));
            sum = k % 2 ? sub(sum, term) : add(sum, term);
            dp = diff(dp, x);
            if (depends(dp, x) && k > 40) throw Unknown("coefficient is not a polynomial");
        }
        out.push_back(mul(exp_(a), sum));
    }
    if (!plain.empty()) {
        if (has_trig(add(plain), x)) throw Unknown("trigonometric functions outside a polynomial position");
        Integral r = integrate(add(plain), x);
        if (r.st != Integral::elementary) throw Unknown("non-trigonometric part was not integrated");
        out.push_back(r.F);
    }
    return add(out);
}
// rational function of sin, cos, tan of one argument u = b x + c: t = tan(u/2)
Ex half_angle(Ex f, Ex x) {
    std::set<Ex> args;
    std::function<void(Ex)> go = [&](Ex e) {
        if ((is_fn(e, "sin") || is_fn(e, "cos") || is_fn(e, "tan")) && depends(e, x)) {
            args.insert(e->a[0]);
            return;
        }
        for (Ex a : e->a) go(a);
    };
    Field F0({x});
    F0.prepare(f);
    Ex g = F0.back(F0.normal(F0.to(f)));  // multiple angles folded onto one generator
    go(g);
    if (args.size() != 1) throw Unknown("several trigonometric arguments");
    Ex u = *args.begin(), b = diff(u, x);
    if (depends(b, x)) throw Unknown("trigonometric argument is not linear");
    Ex t = sym("_t"), t2 = add(num(1), pow(t, num(2)));
    Ex s = div(mul(num(2), t), t2), c = div(sub(num(1), pow(t, num(2))), t2);
    Ex h = subs(g, {{fn("sin", {u}), s}, {fn("cos", {u}), c}, {fn("tan", {u}), div(s, c)}});
    if (depends(h, x)) throw Unknown("mixed algebraic and trigonometric integrand");
    Integral r = integrate(mul({h, num(2), pow(t2, num(-1)), pow(b, num(-1))}), t);
    if (r.st != Integral::elementary) throw Unknown("half-angle form was not integrated");
    return subs(r.F, t, fn("tan", {div(u, num(2))}));
}
}  // namespace

Integral integrate(Ex f, Ex x) {
    Integral r;
    if (!depends(f, x)) {
        r.st = Integral::elementary;
        r.F = mul(f, x);
        r.verified = true;
        return r;
    }
    try {
        if (has_trig(f, x)) {
            std::string how;
            try {
                r.F = trig_poly(f, x);
                how = "product-to-sum and undetermined coefficients";
            } catch (const Unknown&) {
                r.F = half_angle(f, x);
                how = "half-angle substitution t = tan(u/2), then the rational algorithm";
            }
            r.st = Integral::elementary;
            r.steps.push_back(how);
        } else {
            r = run(f, x);
        }
    } catch (const Unknown& e) {
        r.st = Integral::unknown;
        r.reason = e.what();
        r.steps.push_back(std::string("outside the decision procedure: ") + e.what());
    }
    if (r.st == Integral::elementary) {
        try {
            r.verified = zero_test(sub(diff(r.F, x), f));
            if (!r.verified) {
                r.st = Integral::unknown;
                r.reason = "candidate antiderivative failed the differentiation check";
            }
        } catch (const Unknown& e) {
            r.reason = std::string("derivative check undecided: ") + e.what();
        }
        r.cert = "{\"kind\":\"antiderivative\",\"integrand\":" + json_tree(f) + ",\"x\":" + jstr(x->s) + ",\"F\":" + json_tree(r.F) + "}";
    }
    return r;
}
double quadrature(Ex f, Ex x, double a, double b) {
    double h = 1.0 / 64, s = 0, c = (a + b) / 2, d = (b - a) / 2;
    for (int k = -260; k <= 260; ++k) {
        double t = k * h, w = 1.5707963267948966 * std::sinh(t), u = std::tanh(w), g = 1.5707963267948966 * std::cosh(t) / (std::cosh(w) * std::cosh(w));
        if (g < 1e-300) continue;
        double v = eval_double(f, {{x, c + d * u}});
        if (std::isfinite(v)) s += v * g;
    }
    return s * h * d;
}
}  // namespace ab
