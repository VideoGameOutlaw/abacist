#include "calc/field.hpp"

#include "linalg/linalg.hpp"

namespace ab {
namespace {
const Rational HALF(BigInt(1), BigInt(2));
int nest(Ex e) {  // nesting depth of exponentials and trigonometric functions
    int d = 0;
    for (Ex a : e->a) d = std::max(d, nest(a));
    bool t = (e->k == K::Pow && !is_num(e->a[1])) || (e->k == K::Fn && e->s != "list");
    return d + (t ? 1 : 0);
}
bool hyper(Ex e) { return is_fn(e, "sinh") || is_fn(e, "cosh") || is_fn(e, "tanh"); }
bool trigf(Ex e) { return is_fn(e, "sin") || is_fn(e, "cos") || is_fn(e, "tan"); }
// Integer row vectors of rational functions over a common denominator, with the monomial columns.
struct Rows {
    MPoly den{1};
    std::vector<Mono> cols;
    QMat m;
};
Rows rows_of(const std::vector<RatFunc>& v) {
    Rows r;
    for (auto& f : v) r.den = r.den * (f.d / gcd(r.den, f.d));
    std::map<Mono, std::size_t> at;
    std::vector<MPoly> nums;
    for (auto& f : v) {
        nums.push_back(f.n * (r.den / f.d));
        for (auto& t : nums.back().t)
            if (at.emplace(t.first, at.size()).second) r.cols.push_back(t.first);
    }
    for (auto& p : nums) {
        std::vector<Rational> row(r.cols.size());
        for (auto& t : p.t) row[at[t.first]] = t.second;
        r.m.push_back(row);
    }
    return r;
}
}  // namespace

Field::Field(std::vector<Ex> first) {
    for (Ex e : first) var(e);
}
int Field::var(Ex k) {
    auto [it, fresh] = idx_.emplace(k, static_cast<int>(ker.size()));
    if (fresh) {
        if (ker.size() >= NVARS - 1) {
            idx_.erase(it);
            throw Unknown("more than " + std::to_string(NVARS - 1) + " independent kernels");
        }
        ker.push_back(k);
    }
    return it->second;
}
bool Field::is_exp_var(int v) const {
    for (auto& g : exps_)
        if (g.v == v) return true;
    return false;
}
RatFunc Field::exp_arg(int v) const {
    for (auto& g : exps_)
        if (g.v == v) return g.arg;
    throw MathError("not an exponential kernel");
}
void Field::scan(Ex e, std::map<int, std::vector<Ex>>& ex, std::map<int, std::vector<Ex>>& tr) {
    for (Ex a : e->a) scan(a, ex, tr);
    if (e->k == K::Pow) {
        if (e->a[0] == E_())
            ex[nest(e)].push_back(e->a[1]);
        else if (!is_num(e->a[1]))
            ex[nest(e)].push_back(mul(e->a[1], log_(e->a[0])));
        else if (!e->a[1]->q.is_int()) {
            int& d = rootden_[e->a[0]];
            int q = static_cast<int>(e->a[1]->q.den().to_i64());
            d = d ? static_cast<int>(lcm(BigInt(d), BigInt(q)).to_i64()) : q;
        }
    }
    if (hyper(e)) ex[nest(e)].push_back(e->a[0]);
    if (trigf(e)) tr[nest(e)].push_back(e->a[0]);
}
void Field::prepare(Ex e) {
    std::map<int, std::vector<Ex>> ex, tr;
    scan(e, ex, tr);
    std::set<int> levels;
    for (auto& [l, v] : ex) levels.insert(l);
    for (auto& [l, v] : tr) levels.insert(l);
    for (int l : levels) {
        std::vector<RatFunc> a, b;
        for (Ex u : ex[l]) {
            RatFunc f;
            a.push_back(strip_logs(to(u), f));
        }
        for (Ex u : tr[l]) {
            RatFunc r = to(u);
            int p = find(PI_());
            if (p >= 0 && r.is_poly()) {
                MPoly q;
                for (auto& t : r.n.t)
                    if (t.first != Mono::var(p)) q.t.push_back(t);
                r = RatFunc(q, r.d);
            }
            b.push_back(r);
        }
        collect(a, exps_, false);
        collect(b, trigs_, true);
    }
}
bool Field::express(const RatFunc& u, const std::vector<Gen>& gens, std::vector<BigInt>& k) const {
    k.assign(gens.size(), BigInt());
    if (u.is_zero()) return true;
    if (gens.empty()) return false;
    std::vector<RatFunc> v;
    for (auto& g : gens) v.push_back(g.arg);
    v.push_back(u);
    Rows r = rows_of(v);
    QMat A(r.cols.size(), std::vector<Rational>(gens.size()));
    std::vector<Rational> b(r.cols.size()), x;
    for (std::size_t c = 0; c < r.cols.size(); ++c) {
        for (std::size_t g = 0; g < gens.size(); ++g) A[c][g] = r.m[g][c];
        b[c] = r.m[gens.size()][c];
    }
    if (!solve(A, b, x)) return false;
    for (std::size_t g = 0; g < gens.size(); ++g) {
        if (!x[g].is_int()) throw Unknown("exponential or trigonometric arguments are rationally dependent in an unsupported way");
        k[g] = x[g].num();
    }
    return true;
}
void Field::collect(const std::vector<RatFunc>& args, std::vector<Gen>& gens, bool trig) {
    std::vector<RatFunc> fresh;
    for (auto& a : args) {
        std::vector<BigInt> k;
        if (a.is_zero()) continue;
        if (express(a, gens, k)) continue;
        RatFunc r = a;  // remove integer multiples of single-term generators already present
        for (auto& g : gens) {
            if (g.arg.n.t.size() != 1 || !g.arg.is_poly() || !r.is_poly()) continue;
            for (auto& t : r.n.t)
                if (t.first == g.arg.n.t[0].first) {
                    Rational c = t.second / r.d.constant() / (g.arg.n.t[0].second / g.arg.d.constant());
                    if (c.is_int()) r = r - g.arg * RatFunc(c);
                    break;
                }
        }
        fresh.push_back(r);
    }
    if (fresh.empty()) return;
    Rows r = rows_of(fresh);
    BigInt L(1);
    for (auto& row : r.m)
        for (auto& x : row) L = lcm(L, x.den());
    ZMat z;
    for (auto& row : r.m) {
        std::vector<BigInt> t;
        for (auto& x : row) t.push_back(x.num() * (L / x.den()));
        z.push_back(t);
    }
    ZMat h = hnf(z);
    for (auto& row : h) {
        MPoly p;
        std::vector<std::pair<Mono, Rational>> t;
        for (std::size_t c = 0; c < row.size(); ++c)
            if (!row[c].is_zero()) t.emplace_back(r.cols[c], Rational(row[c], L));
        if (t.empty()) continue;
        p = MPoly::from_terms(std::move(t));
        RatFunc arg(p, r.den);
        Ex ae = back(arg);
        Gen g;
        g.arg = arg;
        g.ex = ae;
        if (!trig) {
            g.v = var(exp_(ae));
            g.v2 = -1;
        } else {
            Ex s = fn("sin", {ae}), c = fn("cos", {ae});
            if (s->k != K::Fn) {  // canonical sign flipped: use the negated argument
                ae = neg(ae);
                g.arg = -arg;
                g.ex = ae;
                s = fn("sin", {ae});
                c = fn("cos", {ae});
            }
            g.v2 = var(c);
            g.v = var(s);
            rels.push_back({g.v, 2, RatFunc(MPoly(1) - MPoly::var(g.v2, 2)), true});
        }
        gens.push_back(g);
    }
    // the generators must stay rationally independent
    std::vector<RatFunc> all;
    for (auto& g : gens) all.push_back(g.arg);
    Rows ra = rows_of(all);
    if (rref(ra.m) < all.size()) throw Unknown("exponential or trigonometric arguments are rationally dependent in an unsupported way");
}
// Remove rational multiples of logarithm kernels from an exponent: exp(r log p) = p^r.
RatFunc Field::strip_logs(const RatFunc& u, RatFunc& factor) {
    factor = RatFunc(1);
    if (!u.is_poly()) return u;
    MPoly rest;
    Rational dinv = u.d.constant().inv();
    for (auto& t : u.n.t) {
        bool done = false;
        if (t.first.deg() == 1)
            for (int v = 0; v < static_cast<int>(ker.size()); ++v)
                if (t.first.e[static_cast<std::size_t>(v)] == 1 && is_log_var(v)) {
                    Ex arg = ker[static_cast<std::size_t>(v)]->a[0];
                    Rational c = t.second * dinv;
                    RatFunc b = to(arg);
                    if (c.is_int())
                        factor = factor * pow(b, c.num().to_i64());
                    else
                        factor = factor * root(b, c, arg);
                    done = true;
                }
        if (!done) rest.t.push_back(t);
    }
    return RatFunc(rest.scale(dinv));
}
RatFunc Field::exp_of(const RatFunc& u0, Ex) {
    RatFunc f, u = strip_logs(u0, f);
    if (u.is_zero()) return f;
    std::vector<BigInt> k;
    if (!express(u, exps_, k)) {
        collect({u}, exps_, false);
        express(u, exps_, k);
    }
    for (std::size_t i = 0; i < k.size(); ++i)
        if (!k[i].is_zero()) {
            i64 e = k[i].to_i64();
            if (e > 20000 || e < -20000) throw Unknown("exponent of an exponential kernel is too large");
            f = f * pow(RatFunc(MPoly::var(exps_[i].v)), e);
        }
    return f;
}
void Field::trig_of(const RatFunc& u0, RatFunc& s, RatFunc& c) {
    RatFunc u = u0;
    s = RatFunc();
    c = RatFunc(1);
    auto turn = [&](const RatFunc& s2, const RatFunc& c2) {
        RatFunc ns = normal(s * c2 + c * s2), nc = normal(c * c2 - s * s2);
        s = ns;
        c = nc;
    };
    int p = find(PI_());
    if (p >= 0 && u.is_poly()) {
        MPoly rest;
        for (auto& t : u.n.t) {
            if (t.first != Mono::var(p)) {
                rest.t.push_back(t);
                continue;
            }
            Ex a = mul(num(t.second / u.d.constant()), PI_());
            Ex es = fn("sin", {a}), ec = fn("cos", {a});
            if (is_fn(es, "sin") || is_fn(ec, "cos")) {
                rest.t.push_back(t);
                continue;
            }
            turn(to(es), to(ec));
        }
        u = RatFunc(rest, u.d);
    }
    if (u.is_zero()) return;
    std::vector<BigInt> k;
    if (!express(u, trigs_, k)) {
        collect({u}, trigs_, true);
        express(u, trigs_, k);
    }
    for (std::size_t i = 0; i < k.size(); ++i) {
        if (k[i].is_zero()) continue;
        i64 e = k[i].to_i64();
        if (e > 200 || e < -200) throw Unknown("trigonometric multiple angle is too large");
        RatFunc sv(MPoly::var(trigs_[i].v)), cv(MPoly::var(trigs_[i].v2));
        if (e < 0) {
            sv = -sv;
            e = -e;
        }
        for (i64 j = 0; j < e; ++j) turn(sv, cv);
    }
}
RatFunc Field::root(const RatFunc& b, const Rational& e, Ex bex) {
    if (b.is_zero()) return b;
    Ex key = bex;
    int q = static_cast<int>(e.den().to_i64());
    auto it = rootden_.find(key);
    int full = it == rootden_.end() ? q : it->second;
    if (full % q) throw Unknown("root index grew after preparation");
    Ex k = pow(key, num(Rational(BigInt(1), BigInt(full))));
    if (k->k != K::Pow || k->a[0] != key) {  // the canonical form rewrote it
        if (k->k == K::Num) return pow(RatFunc(k->q), (e * Rational(full)).num().to_i64());
        if (k->k == K::Pow && is_num(k->a[1])) {
            RatFunc r = root(to(k->a[0]), k->a[1]->q, k->a[0]);
            return pow(r, (e * Rational(full)).num().to_i64());
        }
        RatFunc r = to(k);
        return pow(r, (e * Rational(full)).num().to_i64());
    }
    bool fresh = find(k) < 0;
    int v = var(k);
    if (fresh) rels.push_back({v, full, b, false});
    i64 n = (e * Rational(full)).num().to_i64();
    BigInt w = fdiv(BigInt(n), BigInt(full));
    i64 rest = n - w.to_i64() * full;
    return pow(b, w.to_i64()) * RatFunc(MPoly::var(v, static_cast<int>(rest)));
}
RatFunc Field::log_of(const RatFunc& f) {
    if (f.is_zero()) throw MathError("logarithm of zero");
    RatFunc r;
    MFactors a = factor(f.n), b = factor(f.d);
    Rational c = a.content / b.content;
    bool ng = c.sign() < 0;
    std::vector<std::pair<MPoly, int>> fs;
    for (auto& x : a.f) fs.push_back(x);
    for (auto& [p, e] : b.f) fs.emplace_back(p, -e);
    for (auto& [p, e] : fs) {
        if (p.t.size() == 1 && p.t[0].second.is_one() && p.t[0].first.deg() == 1) {
            int v = 0;
            while (!p.t[0].first.e[static_cast<std::size_t>(v)]) ++v;
            if (is_exp_var(v)) {
                r = r + exp_arg(v) * RatFunc(e);
                continue;
            }
            Ex kv = ker[static_cast<std::size_t>(v)];
            if (kv == E_()) {
                r = r + RatFunc(e);
                continue;
            }
            if (kv->k == K::Pow && is_num(kv->a[1])) {  // log of a root kernel
                r = r + log_of(to(kv->a[0])) * RatFunc(kv->a[1]->q * Rational(e));
                continue;
            }
        }
        MPoly q = p;
        if (ng && e % 2) {
            q = -p;
            ng = false;
        }
        r = r + RatFunc(MPoly::var(var(log_(back(q))))) * RatFunc(e);
    }
    if (ng) throw Unknown("logarithm of a negative quantity");
    Rational ca = c.abs();
    if (!ca.is_one()) r = r + to(log_(num(ca)));
    return r;
}
// RootSum(q(z), z, body) with a rational body: the sum over the roots is a trace.
RatFunc Field::rootsum(Ex e) {
    Ex z = e->a[1];
    int v = var(z);
    RatFunc q = to(e->a[0]), b = to(e->a[2]);
    for (auto& k : ker)
        if (k->k == K::Fn && depends(k, z)) throw Unknown("RootSum with a transcendental body");
    return trace(q.n, v, b);
}
RatFunc Field::trace(const MPoly& q, int v, const RatFunc& b) const {
    UPoly<RatFunc> Q, N, D, s, t;
    for (auto& c : q.in(v).c) Q.c.push_back(RatFunc(c));
    for (auto& c : b.n.in(v).c) N.c.push_back(RatFunc(c));
    for (auto& c : b.d.in(v).c) D.c.push_back(RatFunc(c));
    Q = Q.monic();
    UPoly<RatFunc> g = xgcd(D % Q, Q, s, t);
    if (g.deg() != 0) throw Unknown("RootSum body has a pole at a root");
    UPoly<RatFunc> h = N % Q * s % Q;
    int n = Q.deg();
    std::vector<RatFunc> ps(static_cast<std::size_t>(n));  // power sums by Newton's identities
    ps[0] = RatFunc(n);
    for (int k = 1; k < n; ++k) {
        RatFunc acc = Q.at(n - k) * RatFunc(k);
        for (int i = 1; i < k; ++i) acc = acc + Q.at(n - i) * ps[static_cast<std::size_t>(k - i)];
        ps[static_cast<std::size_t>(k)] = -acc;
    }
    RatFunc r;
    for (int k = 0; k <= h.deg(); ++k) r = r + h.at(k) * ps[static_cast<std::size_t>(k)];
    return r;
}
RatFunc Field::to(Ex e) {
    auto it = memo_.find(e);
    if (it != memo_.end()) return it->second;
    RatFunc r;
    switch (e->k) {
        case K::Num: r = RatFunc(e->q); break;
        case K::Sym:
            if (e == E_())
                r = exp_of(RatFunc(1), e);
            else if (e == OO())
                throw MathError("infinity inside an algebraic expression");
            else
                r = RatFunc(MPoly::var(var(e)));
            break;
        case K::Add:
            for (Ex a : e->a) r = r + to(a);
            break;
        case K::Mul:
            r = RatFunc(1);
            for (Ex a : e->a) r = r * to(a);
            break;
        case K::Pow: {
            Ex b = e->a[0], x = e->a[1];
            if (b == E_()) {
                r = exp_of(to(x), e);
            } else if (is_int(x)) {
                i64 n = x->q.num().to_i64();
                if (n > 5000 || n < -5000) throw Unknown("power is too large to expand");
                r = pow(to(b), n);
            } else if (is_num(x)) {
                r = root(to(b), x->q, b);
            } else {
                r = exp_of(to(x) * log_of(to(b)), e);
            }
            break;
        }
        case K::Fn: {
            if (e->s == "log" && is_num(e->a[0])) {  // canonical: the logarithm of a prime
                r = RatFunc(MPoly::var(var(e)));
            } else if (e->s == "log") {
                r = log_of(to(e->a[0]));
            } else if (trigf(e)) {
                RatFunc s, c;
                trig_of(to(e->a[0]), s, c);
                r = e->s == "sin" ? s : e->s == "cos" ? c : s / c;
            } else if (hyper(e)) {
                RatFunc p = exp_of(to(e->a[0]), e), m = p.inv();
                r = e->s == "sinh" ? (p - m) * RatFunc(HALF) : e->s == "cosh" ? (p + m) * RatFunc(HALF) : (p - m) / (p + m);
            } else if (e->s == "RootSum") {
                r = rootsum(e);
            } else if (e->s == "list" || e->s == "equation") {
                throw MathError("expected an expression, found a " + e->s);
            } else {
                std::vector<Ex> args;
                for (Ex a : e->a) args.push_back(together(a));
                Ex k = fn(e->s, args);
                r = k->k == K::Fn && k->s == e->s ? RatFunc(MPoly::var(var(k))) : to(k);
            }
            break;
        }
    }
    r = normal(r);
    memo_[e] = r;
    return r;
}
MPoly Field::reduce(const MPoly& p0) const {
    MPoly p = p0;
    for (int round = 0; round < 60; ++round) {
        bool changed = false;
        for (std::size_t i = rels.size(); i-- > 0;) {
            auto& rl = rels[i];
            if (p.deg(rl.v) < rl.q) continue;
            changed = true;
            auto u = p.in(rl.v);
            // v^q = n/d; multiplying through by powers of d is only valid for zero tests, so d must be constant here
            MPoly acc;
            int top = u.deg() / rl.q;
            for (int k = 0; k <= u.deg(); ++k) {
                MPoly t = u.at(k) * pow(rl.value.n, static_cast<unsigned>(k / rl.q)) * pow(rl.value.d, static_cast<unsigned>(top - k / rl.q));
                acc = acc + t * MPoly::var(rl.v, k % rl.q);
            }
            p = acc;
        }
        if (!changed) return p;
    }
    throw Unknown("algebraic reduction did not terminate");
}
RatFunc Field::normal(const RatFunc& f) const {
    bool need = false;
    for (auto& r : rels) need |= f.n.deg(r.v) >= r.q || f.d.deg(r.v) >= 1;
    if (!need) return f;
    auto red = [&](const MPoly& p) {
        RatFunc g{p};
        for (int round = 0; round < 60; ++round) {
            bool changed = false;
            for (std::size_t i = rels.size(); i-- > 0;) {
                auto& rl = rels[i];
                if (g.n.deg(rl.v) < rl.q) continue;
                changed = true;
                auto u = g.n.in(rl.v);
                RatFunc acc;
                for (int k = 0; k <= u.deg(); ++k)
                    if (!u.at(k).is_zero()) acc = acc + RatFunc(u.at(k) * MPoly::var(rl.v, k % rl.q)) * pow(rl.value, k / rl.q);
                g = acc / RatFunc(g.d);
            }
            if (!changed) return g;
        }
        throw Unknown("algebraic reduction did not terminate");
    };
    RatFunc n = red(f.n), d = red(f.d);
    if (d.is_zero()) throw MathError("division by zero");
    // clear algebraic variables from the denominator by inverting modulo the relation
    for (std::size_t i = rels.size(); i-- > 0;) {
        auto& rl = rels[i];
        if (d.n.deg(rl.v) < 1 || d.d.has(rl.v)) continue;
        UPoly<RatFunc> D, M, s, t;
        for (auto& c : d.n.in(rl.v).c) D.c.push_back(RatFunc(c));
        M = UPoly<RatFunc>::mono(RatFunc(1), static_cast<std::size_t>(rl.q)) - UPoly<RatFunc>(rl.value);
        UPoly<RatFunc> g = xgcd(D, M, s, t);
        if (g.deg() != 0) continue;
        RatFunc inv;
        for (int k = 0; k <= s.deg(); ++k) inv = inv + s.at(k) * RatFunc(MPoly::var(rl.v, k));
        n = n * inv * RatFunc(d.d);
        n = red(n.n) / RatFunc(n.d);
        d = RatFunc(1);
        if (n.d.has(rl.v)) break;
        // other algebraic variables may sit in the denominator of n
        RatFunc nn{n.n}, dd{n.d};
        n = nn;
        d = dd;
    }
    return n / d;
}
RatFunc Field::dvar(int v, Ex x) {
    auto key = std::make_pair(v, x);
    auto it = dcache_.find(key);
    if (it != dcache_.end()) return it->second;
    Ex k = ker[static_cast<std::size_t>(v)];
    RatFunc r;
    if (k == x)
        r = RatFunc(1);
    else if (depends(k, x))
        r = to(diff(k, x));
    dcache_[key] = r;
    return r;
}
RatFunc Field::derive(const RatFunc& f, Ex x) {
    RatFunc r;
    u32 m = f.vars();
    for (int v = 0; v < static_cast<int>(ker.size()); ++v) {
        if (!((m >> v) & 1)) continue;
        RatFunc d = dvar(v, x);
        if (d.is_zero()) continue;
        r = r + f.diff(v) * d;
    }
    return normal(r);
}
Ex Field::back(const MPoly& p) const {
    std::vector<Ex> s;
    for (auto& t : p.t) {
        std::vector<Ex> m{num(t.second)};
        for (std::size_t v = 0; v < ker.size(); ++v)
            if (t.first.e[v]) m.push_back(pow(ker[v], num(static_cast<i64>(t.first.e[v]))));
        s.push_back(mul(m));
    }
    return add(s);
}
Ex Field::back(const RatFunc& f) const {
    if (f.d.is_const()) return back(f.n.scale(f.d.constant().inv()));
    std::vector<Ex> v{back(f.n)};
    MFactors d = factor(f.d);
    v.push_back(num(d.content.inv()));
    for (auto& [p, e] : d.f) v.push_back(pow(back(p), num(-e)));
    return mul(v);
}
bool zero_test(Ex e) {
    if (is_zero(e)) return true;
    Field F;
    F.prepare(e);
    return F.zero(F.to(e));
}
Ex together(Ex e) {
    if (e->a.empty()) return e;
    Field F;
    F.prepare(e);
    return F.back(F.normal(F.to(e)));
}
Ex simplify(Ex e) {
    if (is_fn(e, "list") || is_fn(e, "equation")) {
        std::vector<Ex> v;
        for (Ex a : e->a) v.push_back(simplify(a));
        return fn(e->s, v);
    }
    if (e->a.empty()) return e;
    try {
        Ex t = together(e);
        std::string a = text(e), b = text(t);
        Ex f = factor_expr(t);
        if (text(f).size() < b.size()) t = f;
        return text(t).size() <= a.size() ? t : e;
    } catch (const Unknown&) {
        return e;
    }
}
Ex factor_expr(Ex e) {
    Field F;
    F.prepare(e);
    RatFunc f = F.normal(F.to(e));
    if (f.is_zero()) return num(0);
    MFactors a = factor(f.n), b = factor(f.d);
    std::vector<Ex> v{num(a.content / b.content)};
    for (auto& [p, k] : a.f) v.push_back(pow(F.back(p), num(k)));
    for (auto& [p, k] : b.f) v.push_back(pow(F.back(p), num(-k)));
    return mul(v);
}
}  // namespace ab
