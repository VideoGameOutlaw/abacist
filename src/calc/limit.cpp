#include <algorithm>

#include "calc/calculus.hpp"

namespace ab {
namespace {
const Rational ONE(1);
struct LostTerms : Unknown {
    using Unknown::Unknown;
};
Ser cst(Ex e) {
    Ser s;
    if (!is_zero(e)) s.c[Rational(0)] = e;
    return s;
}
void cut(Ser& s) {
    if (s.exact) return;
    for (auto it = s.c.lower_bound(s.ord); it != s.c.end();) it = s.c.erase(it);
}
Ser sadd(const Ser& a, const Ser& b) {
    Ser r = a;
    for (auto& [e, c] : b.c) {
        auto [it, fresh] = r.c.emplace(e, c);
        if (!fresh) it->second = add(it->second, c);
        if (is_zero(it->second)) r.c.erase(it);
    }
    if (!a.exact && !b.exact) r.ord = std::min(a.ord, b.ord);
    else if (!b.exact) r.ord = b.ord;
    r.exact = a.exact && b.exact;
    cut(r);
    return r;
}
// drop leading coefficients that are identically zero
void strip(Ser& s) {
    while (!s.c.empty() && zero_test(s.c.begin()->second)) s.c.erase(s.c.begin());
}
Rational low(const Ser& s) { return s.c.empty() ? s.ord : s.c.begin()->first; }
Ser smul(const Ser& a, const Ser& b) {
    Ser r;
    r.exact = a.exact && b.exact;
    if ((a.c.empty() && a.exact) || (b.c.empty() && b.exact)) return Ser{};
    if (!a.exact && !b.exact) r.ord = std::min(low(a) + b.ord, low(b) + a.ord);
    else if (!a.exact) r.ord = low(b) + a.ord;
    else if (!b.exact) r.ord = low(a) + b.ord;
    std::map<Rational, std::vector<Ex>> t;
    for (auto& [e, c] : a.c)
        for (auto& [f, d] : b.c) {
            Rational g = e + f;
            if (!r.exact && g >= r.ord) break;
            t[g].push_back(mul(c, d));
        }
    for (auto& [e, v] : t) {
        Ex s = v.size() == 1 ? v[0] : expand(add(v));
        if (!is_zero(s)) r.c[e] = s;
    }
    return r;
}
Ser shift(const Ser& a, const Rational& e, Ex k) {
    Ser r;
    r.exact = a.exact;
    r.ord = a.ord + e;
    for (auto& [f, c] : a.c) r.c[f + e] = mul(c, k);
    return r;
}
// sum_k coef(k) u^k with every exponent of u positive, to relative order n
Ser compose(const Ser& u, const std::function<Ex(int)>& coef, int n) {
    Ser r = cst(coef(0));
    r.exact = false;
    r.ord = Rational(n);
    if (u.c.empty()) {
        if (u.exact) r.exact = true;
        else r.ord = std::min(r.ord, u.ord);
        return r;
    }
    if (!u.exact) r.ord = std::min(r.ord, u.ord);
    Ser p = cst(num(1));
    Rational m = low(u);
    for (int k = 1; m * Rational(k) < r.ord; ++k) {
        if (k > 400) throw Unknown("series needs too many terms");
        p = smul(p, u);
        Ser t = p;
        t.exact = false;
        t.ord = p.exact ? r.ord : std::min(p.ord, r.ord);
        cut(t);
        r = sadd(r, shift(t, Rational(0), coef(k)));
    }
    return r;
}
}  // namespace

Ser series(Ex e, Ex w, Ex logw, int n) {
    if (!depends(e, w)) return cst(e);
    if (e == w) {
        Ser s;
        s.c[ONE] = num(1);
        return s;
    }
    if (e->k == K::Add) {
        Ser r;
        for (Ex a : e->a) r = sadd(r, series(a, w, logw, n));
        return r;
    }
    if (e->k == K::Mul) {
        Ser r = cst(num(1));
        for (Ex a : e->a) r = smul(r, series(a, w, logw, n));
        return r;
    }
    auto inf = [] { return LostTerms("the expansion lost all its terms"); };
    if (e->k == K::Pow && e->a[0] != E_() && !depends(e->a[1], w)) {
        Ser b = series(e->a[0], w, logw, n);
        strip(b);
        if (b.c.empty()) throw inf();
        Rational e0 = b.c.begin()->first;
        Ex c0 = b.c.begin()->second, ex = e->a[1];
        if (!is_num(ex) && !e0.is_zero()) throw Unknown("symbolic power of an infinitesimal");
        Rational q = is_num(ex) ? ex->q : Rational(0);
        Ser u = shift(b, -e0, pow(c0, num(-1)));
        u.c.erase(Rational(0));
        if (u.c.empty() && u.exact) return shift(cst(num(1)), e0 * q, pow(c0, ex));
        Ser s;
        if (is_int(ex) && ex->q.sign() > 0 && ex->q < Rational(12)) {
            s = cst(num(1));
            for (Rational i(0); i < ex->q; i += ONE) s = smul(s, b);
            return s;
        }
        std::vector<Ex> cf{num(1)};
        s = compose(u, [&](int k) {
            while (static_cast<int>(cf.size()) <= k) {
                int j = static_cast<int>(cf.size());
                cf.push_back(mul({cf.back(), sub(ex, num(j - 1)), num(Rational(BigInt(1), BigInt(j)))}));
            }
            return cf[static_cast<std::size_t>(k)];
        }, n);
        return shift(s, e0 * q, pow(c0, ex));
    }
    if (e->k == K::Pow) {
        Ex arg = e->a[0] == E_() ? e->a[1] : mul(e->a[1], log_(e->a[0]));
        Ser b = series(arg, w, logw, n);
        strip(b);
        if (!b.c.empty() && b.c.begin()->first.sign() < 0) throw Unknown("essential singularity in a series");
        if (!b.exact && b.ord.sign() <= 0) throw inf();
        Ex c0 = num(0);
        if (b.c.count(Rational(0))) c0 = b.c[Rational(0)];
        b.c.erase(Rational(0));
        Ser s = compose(b, [](int k) { return num(Rational(BigInt(1), factorial(static_cast<u64>(k)))); }, n);
        return shift(s, Rational(0), exp_(c0));
    }
    if (e->s == "log") {
        Ser b = series(e->a[0], w, logw, n);
        strip(b);
        if (b.c.empty()) throw inf();
        Rational e0 = b.c.begin()->first;
        Ex c0 = b.c.begin()->second;
        Ser u = shift(b, -e0, pow(c0, num(-1)));
        u.c.erase(Rational(0));
        Ser s = compose(u, [](int k) { return k ? num(Rational(BigInt(k % 2 ? 1 : -1), BigInt(k))) : num(0); }, n);
        return sadd(s, cst(add(log_(c0), mul(num(e0), logw))));
    }
    if (e->k == K::Fn && e->a.size() == 1) {
        Ser b = series(e->a[0], w, logw, n);
        strip(b);
        if (!b.c.empty() && b.c.begin()->first.sign() < 0) {
            if (e->s == "atan") {
                int sg = sign_const(b.c.begin()->second);
                Ex half = div(mul(num(sg), PI_()), num(2));
                return sadd(cst(half), series(neg(fn("atan", {pow(e->a[0], num(-1))})), w, logw, n));
            }
            throw Unknown("essential singularity in a series");
        }
        if (!b.exact && b.ord.sign() <= 0) throw inf();
        Ex c0 = num(0);
        if (b.c.count(Rational(0))) c0 = b.c[Rational(0)];
        b.c.erase(Rational(0));
        Ex y = sym("_y");
        std::vector<Ex> ds{fn(e->s, {y})};
        return compose(b, [&](int k) {
            while (static_cast<int>(ds.size()) <= k) {
                Ex d = diff(ds.back(), y);
                ds.push_back(e->s == "sin" || e->s == "cos" ? d : together(d));
            }
            return mul(subs(ds[static_cast<std::size_t>(k)], y, c0), num(Rational(BigInt(1), factorial(static_cast<u64>(k)))));
        }, n);
    }
    throw Unknown("no series rule for " + text(e));
}
Ex series_at(Ex f, Ex x, Ex a, int n) {
    Ex w = sym("_w");
    Ex g = a == OO() ? subs(f, x, pow(w, num(-1))) : subs(f, x, add(a, w));
    Ser s;
    for (int m = n + 2; m <= 4 * n + 40; m += n + 4) {  // cancellations may need more working terms
        try {
            s = series(g, w, log_(w), m);
        } catch (const LostTerms&) {
            continue;
        }
        strip(s);
        if (s.exact || s.ord >= Rational(n)) break;
    }
    Ex back = a == OO() ? pow(x, num(-1)) : sub(x, a);
    std::vector<Ex> v;
    for (auto& [e, c] : s.c)
        if (e < Rational(n)) v.push_back(mul(simplify(subs(c, w, back)), pow(back, num(e))));
    return add(v);
}
int sign_const(Ex e) {
    if (is_num(e)) return e->q.sign();
    if (!is_const(e)) throw Unknown("sign of " + text(e) + " depends on a parameter");
    for (i64 p = 64; p <= 1024; p *= 4) {
        int s = eval_ball(e, p).sign();
        if (s) return s;
        if (p == 64 && zero_test(e)) return 0;
    }
    throw Unknown("undetermined sign of " + text(e));
}

// ---- Gruntz ----------------------------------------------------------------------
namespace {
struct Gz {
    Ex x;
    std::vector<std::string>* log;
    int depth = 0;
    std::map<Ex, Ex> memo;

    void note(const std::string& s) {
        if (log && depth <= 2 && log->size() < 24) log->push_back(std::string(static_cast<std::size_t>(std::max(0, depth - 1)) * 2, ' ') + s);
    }
    Ex norm(Ex e) {  // powers with variable exponents as exponentials
        if (e->a.empty()) return e;
        std::vector<Ex> v;
        for (Ex a : e->a) v.push_back(norm(a));
        if (e->k == K::Add) return add(v);
        if (e->k == K::Mul) return mul(v);
        if (e->k == K::Pow) {
            if (v[0] != E_() && depends(v[1], x)) {
                // keep exp(u*log v) unevaluated by expanding the exponent into a sum
                Ex u = expand(mul(v[1], log_(v[0])));
                return raw_exp(u);
            }
            return pow(v[0], v[1]);
        }
        if (e->s == "sinh") return mul(num(Rational(BigInt(1), BigInt(2))), sub(exp_(v[0]), exp_(neg(v[0]))));
        if (e->s == "cosh") return mul(num(Rational(BigInt(1), BigInt(2))), add(exp_(v[0]), exp_(neg(v[0]))));
        if (e->s == "tanh") return div(sub(exp_(v[0]), exp_(neg(v[0]))), add(exp_(v[0]), exp_(neg(v[0]))));
        if (e->s == "tan") return div(fn("sin", v), fn("cos", v));
        return fn(e->s, v);
    }
    // exp(u) whose canonical form would fold u = k*log(v) back into a power: hide it behind a marker function
    Ex raw_exp(Ex u) {
        Ex p = exp_(u);
        return p->k == K::Pow && p->a[0] == E_() ? p : fn("exp*", {u});
    }
    static bool isexp(Ex e) { return (e->k == K::Pow && e->a[0] == E_()) || is_fn(e, "exp*"); }
    static Ex earg(Ex e) { return is_fn(e, "exp*") ? e->a[0] : e->a[1]; }
    Ex lg(Ex e) { return isexp(e) ? earg(e) : log_(e); }

    bool linear(Ex u) {  // c * x with a nonzero constant c
        Ex d = div(u, x);
        return !depends(d, x);
    }
    int cmpr(Ex a, Ex b) {  // comparability classes
        // exp(c x) dominates x; everything else shifts down to this case, so the recursion ends
        if (b == x && isexp(a) && linear(earg(a))) return 1;
        if (a == x && isexp(b) && linear(earg(b))) return -1;
        Ex c = lim(div(lg(a), lg(b)));
        if (is_zero(c)) return -1;
        if (c == OO() || c == neg(OO())) return 1;
        return 0;
    }
    std::vector<Ex> unite(const std::vector<Ex>& a, const std::vector<Ex>& b) {
        if (a.empty()) return b;
        if (b.empty()) return a;
        std::vector<Ex> both;
        for (Ex e : a)
            if (std::find(b.begin(), b.end(), e) != b.end()) both.push_back(e);
        int c = both.empty() ? cmpr(a[0], b[0]) : 0;
        if (c > 0) return a;
        if (c < 0) return b;
        std::vector<Ex> r = a;
        for (Ex e : b)
            if (std::find(r.begin(), r.end(), e) == r.end()) r.push_back(e);
        return r;
    }
    std::vector<Ex> mrv(Ex e) {
        if (!depends(e, x)) return {};
        if (e == x) return {x};
        if (isexp(e)) {
            Ex l = lim(earg(e));
            std::vector<Ex> m = mrv(earg(e));
            if (l == OO() || l == neg(OO())) return unite({e}, m);
            return m;
        }
        if ((is_fn(e, "sin") || is_fn(e, "cos"))) {
            Ex l = lim(e->a[0]);
            if (l == OO() || l == neg(OO())) throw Unknown("oscillating function at infinity");
        }
        std::vector<Ex> r;
        for (Ex a : e->a) r = unite(r, mrv(a));
        return r;
    }
    Ex up(Ex e) {  // x -> exp(x), log(x) -> x
        if (e == x) return exp_(x);
        if (is_fn(e, "log") && e->a[0] == x) return x;
        if (e->a.empty()) return e;
        std::vector<Ex> v;
        for (Ex a : e->a) v.push_back(up(a));
        if (e->k == K::Add) return add(v);
        if (e->k == K::Mul) return mul(v);
        if (e->k == K::Pow) return pow(v[0], v[1]);
        if (is_fn(e, "exp*")) return raw_exp(expand(v[0]));
        return fn(e->s, v);
    }
    void leadterm(Ex e, Ex& c0, Rational& e0) {
        std::vector<Ex> m = mrv(e);
        if (m.empty()) {
            c0 = e;
            e0 = Rational(0);
            return;
        }
        if (std::find(m.begin(), m.end(), x) != m.end()) {
            Ex c;
            leadterm(up(e), c, e0);
            // coefficients live one level up; move back
            c0 = down(c);
            return;
        }
        std::sort(m.begin(), m.end(), [](Ex a, Ex b) { return size(a) < size(b); });
        Ex g = m[0], t = earg(g);
        if (sgn(lim(t)) > 0) t = neg(t);  // w = exp(t) -> 0
        Ex w = sym("_w" + std::to_string(depth));
        std::map<Ex, Ex> done;
        std::function<Ex(Ex)> rew = [&](Ex y) -> Ex {
            if (!depends(y, x)) return y;
            auto it = done.find(y);
            if (it != done.end()) return it->second;
            Ex r;
            if (std::find(m.begin(), m.end(), y) != m.end()) {
                Ex s = earg(y), c = lim(div(s, t));
                if (!is_num(c)) throw Unknown("irrational comparability ratio");
                Ex d = expand(together(sub(s, mul(c, t))));
                r = mul(pow(w, c), depends(d, x) ? pow(E_(), rew(d)) : exp_(d));
            } else if (y->a.empty()) {
                r = y;
            } else {
                std::vector<Ex> v;
                for (Ex a : y->a) v.push_back(rew(a));
                r = y->k == K::Add ? add(v) : y->k == K::Mul ? mul(v) : y->k == K::Pow ? pow(v[0], v[1]) : is_fn(y, "exp*") ? raw_exp(v[0]) : fn(y->s, v);
            }
            return done[y] = r;
        };
        Ex f = rew(e);
        note("mrv class of " + text(g) + "; w = exp(" + text(t) + "); rewritten: " + text(f));
        for (int n = 2; n <= 40; n = n * 2) {
            Ser s;
            try {
                s = series(f, w, t, n);
            } catch (const LostTerms&) {  // cancellation ate every computed term
                continue;
            }
            strip(s);
            if (!s.c.empty()) {
                e0 = s.c.begin()->first;
                c0 = s.c.begin()->second;
                note("leading term (" + text(c0) + ") * w^(" + e0.str() + ")");
                return;
            }
            if (s.exact) {
                c0 = num(0);
                e0 = Rational(0);
                return;
            }
        }
        throw Unknown("leading term not found");
    }
    static std::size_t size(Ex e) {
        std::size_t n = 1;
        for (Ex a : e->a) n += size(a);
        return n;
    }
    Ex down(Ex e) {  // exp(x) -> x, x -> log(x)
        if (e == x) return log_(x);
        if (is_exp(e) && e->k == K::Pow && e->a[1] == x) return x;
        if (e->a.empty()) return e;
        std::vector<Ex> v;
        for (Ex a : e->a) v.push_back(down(a));
        return e->k == K::Add ? add(v) : e->k == K::Mul ? mul(v) : e->k == K::Pow ? pow(v[0], v[1]) : fn(e->s, v);
    }
    int sgn(Ex e) {
        if (e == OO()) return 1;
        if (e == neg(OO())) return -1;
        if (!depends(e, x)) return sign_const(e);
        Ex c;
        Rational q;
        leadterm(norm(e), c, q);
        return sgn(c);
    }
    // Near oo every |u| is u or -u, by the sign of the leading term of u.
    Ex open_abs(Ex e) {
        if (!depends(e, x)) return e;
        std::map<Ex, Ex> m;
        for (Ex a : e->a) {
            Ex b = open_abs(a);
            if (b != a) m[a] = b;
        }
        Ex r = m.empty() ? e : subs(e, m);
        if (r->k != K::Fn || r->s != "abs") return r;
        Ex u = norm(r->a[0]), c = u;
        Rational q;
        if (is_zero(u)) return num(0);
        leadterm(u, c, q);
        return sgn(c) < 0 ? neg(u) : u;
    }
    Ex lim(Ex e0) {
        if (e0 == x) return OO();
        auto it = memo.find(e0);
        if (it != memo.end()) return it->second;
        if (++depth > 30) throw Unknown("limit recursion is too deep");
        Ex e = norm(e0), r;
        if (!depends(e, x)) {
            r = e;
        } else {
            Ex c;
            Rational q;
            leadterm(e, c, q);
            if (is_zero(c)) r = c;
            else if (q.sign() > 0) r = num(0);
            else if (q.sign() < 0) r = sgn(c) > 0 ? OO() : neg(OO());
            else r = lim(c);
        }
        --depth;
        return memo[e0] = r;
    }
};
}  // namespace
Ex limit(Ex f, Ex x, Ex a, Side side, std::vector<std::string>* steps) {
    auto at = [&](Ex g) {
        Gz z{x, steps, 0, {}};
        Ex r = z.lim(z.open_abs(g));
        return r == OO() || r == neg(OO()) ? r : simplify(r);
    };
    if (a == OO()) return at(f);
    if (a == neg(OO())) return at(subs(f, x, neg(x)));
    if (depends(a, x)) throw MathError("limit point depends on the variable");
    Ex inv = pow(x, num(-1));
    Ex p = nullptr, m = nullptr;
    if (side != Side::minus) p = at(subs(f, x, add(a, inv)));
    if (side != Side::plus) m = at(subs(f, x, sub(a, inv)));
    if (side == Side::plus) return p;
    if (side == Side::minus) return m;
    bool same = p == m || (p != OO() && m != OO() && p != neg(OO()) && m != neg(OO()) && zero_test(sub(p, m)));
    if (!same) throw MathError("one-sided limits differ: " + text(m) + " from the left, " + text(p) + " from the right");
    return p;
}
}  // namespace ab
