#include "calc/expr.hpp"

#include <algorithm>
#include <deque>
#include <unordered_map>

#include "nt/nt.hpp"

namespace ab {
namespace {
std::deque<Node>& arena() {
    static std::deque<Node> a;
    return a;
}
std::unordered_multimap<std::size_t, Ex>& table() {
    static std::unordered_multimap<std::size_t, Ex> t;
    return t;
}
Ex intern(K k, const Rational& q, const std::string& s, std::vector<Ex> a) {
    std::size_t h = static_cast<std::size_t>(k) * 0x9e3779b97f4a7c15ull;
    if (k == K::Num) h ^= q.hash();
    h ^= std::hash<std::string>()(s) * 3;
    for (Ex x : a) h = (h ^ x->id) * 0x100000001b3ull + (h >> 31);
    auto [lo, hi] = table().equal_range(h);
    for (; lo != hi; ++lo) {
        Ex n = lo->second;
        if (n->k == k && n->s == s && n->a == a && (k != K::Num || n->q == q)) return n;
    }
    arena().push_back(Node{k, q, s, std::move(a), h, static_cast<u32>(arena().size())});
    Ex n = &arena().back();
    table().emplace(h, n);
    return n;
}
Ex raw(K k, std::vector<Ex> a) { return intern(k, Rational(), "", std::move(a)); }
int rank(Ex e) {
    switch (e->k) {
        case K::Num: return 0;
        case K::Sym: return 1;
        case K::Pow: return 2;
        case K::Fn: return 3;
        case K::Mul: return 4;
        default: return 5;
    }
}
}  // namespace
std::size_t node_count() { return arena().size(); }
Ex num(const Rational& q) { return intern(K::Num, q, "", {}); }
Ex sym(const std::string& s) { return intern(K::Sym, Rational(), s, {}); }
const Ex& E_() {
    static const Ex e = sym("e");
    return e;
}
const Ex& PI_() {
    static const Ex e = sym("pi");
    return e;
}
const Ex& OO() {
    static const Ex e = sym("oo");
    return e;
}
bool is_num(Ex e) { return e->k == K::Num; }
bool is_int(Ex e) { return e->k == K::Num && e->q.is_int(); }
bool is_zero(Ex e) { return e->k == K::Num && e->q.is_zero(); }
bool is_one(Ex e) { return e->k == K::Num && e->q.is_one(); }
bool is_fn(Ex e, const char* n) { return e->k == K::Fn && e->s == n; }
bool is_exp(Ex e) { return e == E_() || (e->k == K::Pow && e->a[0] == E_()); }

bool ex_less(Ex a, Ex b) {
    if (a == b) return false;
    if (rank(a) != rank(b)) return rank(a) < rank(b);
    if (a->k == K::Num) return a->q < b->q;
    if (a->s != b->s) return a->s < b->s;
    std::size_t n = std::min(a->a.size(), b->a.size());
    for (std::size_t i = 0; i < n; ++i)
        if (a->a[i] != b->a[i]) return ex_less(a->a[i], b->a[i]);
    return a->a.size() < b->a.size();
}
void split_coeff(Ex e, Rational& c, Ex& rest) {
    if (e->k == K::Num) {
        c = e->q;
        rest = num(1);
    } else if (e->k == K::Mul && e->a[0]->k == K::Num) {
        c = e->a[0]->q;
        std::vector<Ex> v(e->a.begin() + 1, e->a.end());
        rest = v.size() == 1 ? v[0] : raw(K::Mul, v);
    } else {
        c = Rational(1);
        rest = e;
    }
}
Ex neg(Ex a) { return mul(num(-1), a); }
Ex sub(Ex a, Ex b) { return add(a, neg(b)); }
Ex div(Ex a, Ex b) { return mul(a, pow(b, num(-1))); }
Ex exp_(Ex a) { return pow(E_(), a); }
Ex log_(Ex a) { return fn("log", {a}); }
Ex sqrt_(Ex a) { return pow(a, num(Rational(BigInt(1), BigInt(2)))); }

Ex add(std::vector<Ex> v) {
    Rational c;
    std::map<Ex, Rational, decltype(&ex_less)> t(&ex_less);
    std::function<void(Ex)> take = [&](Ex e) {
        if (e->k == K::Add) {
            for (Ex x : e->a) take(x);
            return;
        }
        Rational q;
        Ex r;
        split_coeff(e, q, r);
        if (is_one(r))
            c += q;
        else
            t[r] += q;
    };
    for (Ex e : v) take(e);
    if (t.count(OO())) {  // infinity absorbs numbers; its sign must be the same in every term
        int sign = 0;
        for (Ex e : v) {
            if (is_num(e)) continue;
            Ex r;
            Rational q;
            split_coeff(e, q, r);
            if (r != OO() || (sign && sign != q.sign())) throw MathError("undefined arithmetic with infinity");
            sign = q.sign();
        }
        return sign > 0 ? OO() : raw(K::Mul, {num(-1), OO()});
    }
    std::vector<Ex> out;
    if (!c.is_zero()) out.push_back(num(c));
    for (auto& [r, q] : t) {
        if (q.is_zero()) continue;
        if (q.is_one())
            out.push_back(r);
        else if (r->k == K::Mul) {
            std::vector<Ex> a{num(q)};
            a.insert(a.end(), r->a.begin(), r->a.end());
            out.push_back(raw(K::Mul, a));
        } else
            out.push_back(raw(K::Mul, {num(q), r}));
    }
    if (out.empty()) return num(0);
    if (out.size() == 1) return out[0];
    return raw(K::Add, out);
}
namespace {
// n^(p/q) for an integer n >= 2: returns coefficient * prod prime^(frac); kept as canonical factors
void root_parts(const BigInt& n, const Rational& e, Rational& coef, std::map<Ex, Rational, decltype(&ex_less)>& bases) {
    auto put = [&](const BigInt& p, const Rational& k) {
        BigInt w = fdiv(k.num(), k.den());
        coef *= pow(Rational(p), w.to_i64());
        Rational f = k - Rational(w);
        if (!f.is_zero()) bases[num(Rational(p))] += f;
    };
    BigInt m = n;
    for (std::size_t i = 0; i < 300 && m.size() && !m.is_one(); ++i) {
        u32 p = small_primes()[i];
        unsigned k = 0;
        while (m.mod_u64(p) == 0) {
            m /= BigInt(p);
            ++k;
        }
        if (k) put(BigInt(p), e * Rational(k));
    }
    if (!m.is_one()) {
        if (m.bits() <= 64 && !is_prime_bpsw(m)) {
            for (auto& [p, k] : factor(m)) put(p, e * Rational(k));
        } else {
            put(m, e);
        }
    }
}
}  // namespace
Ex mul(std::vector<Ex> v) {
    Rational c(1);
    std::map<Ex, std::vector<Ex>, decltype(&ex_less)> t(&ex_less);
    std::function<void(Ex)> take = [&](Ex e) {
        if (e->k == K::Mul) {
            for (Ex x : e->a) take(x);
        } else if (e->k == K::Num) {
            c *= e->q;
        } else if (e->k == K::Pow) {
            t[e->a[0]].push_back(e->a[1]);
        } else {
            t[e].push_back(num(1));
        }
    };
    for (Ex e : v) take(e);
    if (t.count(OO())) {
        if (t.size() > 1 || c.is_zero()) throw MathError("undefined arithmetic with infinity");
        return c.sign() > 0 ? OO() : raw(K::Mul, {num(-1), OO()});
    }
    std::vector<Ex> out;
    std::vector<Ex> redo;
    for (auto& [b, es] : t) {
        Ex ex = es.size() == 1 ? es[0] : add(es);
        Ex p = pow(b, ex);
        if (p->k == K::Num)
            c *= p->q;
        else if (p->k == K::Mul || (p->k == K::Pow && p->a[0] != b) || (b->k == K::Num && es.size() > 1))
            redo.push_back(p);
        else
            out.push_back(p);
    }
    if (!redo.empty()) {
        redo.push_back(num(c));
        redo.insert(redo.end(), out.begin(), out.end());
        // powers were rewritten; flatten and collect once more
        bool again = false;
        for (Ex r : redo) again |= r->k == K::Mul;
        if (again) return mul(redo);
        for (std::size_t i = 0; i + 1 < redo.size(); ++i) {
            Ex bi = redo[i]->k == K::Pow ? redo[i]->a[0] : redo[i];
            for (std::size_t j = i + 1; j < redo.size(); ++j) {
                Ex bj = redo[j]->k == K::Pow ? redo[j]->a[0] : redo[j];
                if (bi == bj) return mul(redo);
            }
        }
        out.clear();
        for (Ex r : redo)
            if (r->k != K::Num) out.push_back(r);
    }
    if (c.is_zero()) return num(0);
    std::sort(out.begin(), out.end(), ex_less);
    if (out.empty()) return num(c);
    if (out.size() == 1 && c.is_one()) return out[0];
    if (out.size() == 1 && out[0]->k == K::Add) {  // distribute a numeric factor over a sum
        std::vector<Ex> s;
        for (Ex x : out[0]->a) s.push_back(mul(num(c), x));
        return add(s);
    }
    if (!c.is_one()) out.insert(out.begin(), num(c));
    return raw(K::Mul, out);
}
Ex pow(Ex b, Ex e) {
    if (is_zero(e)) return num(1);
    if (is_one(e)) return b;
    if (is_one(b)) return b;
    if (is_zero(b)) {
        if (is_num(e)) {
            if (e->q.sign() > 0) return b;
            throw MathError("division by zero");
        }
        return raw(K::Pow, {b, e});
    }
    if (b->k == K::Num && e->k == K::Num) {
        if (e->q.is_int()) return num(pow(b->q, e->q.num().to_i64()));
        const Rational& q = b->q;
        if (q.sign() > 0) {
            Rational coef(1);
            std::map<Ex, Rational, decltype(&ex_less)> bases(&ex_less);
            if (!q.num().is_one()) root_parts(q.num(), e->q, coef, bases);
            if (!q.den().is_one()) root_parts(q.den(), -e->q, coef, bases);
            std::vector<Ex> out;
            for (auto& [p, f0] : bases) {
                Rational f = f0;
                BigInt w = fdiv(f.num(), f.den());
                coef *= pow(p->q, w.to_i64());
                f -= Rational(w);
                if (!f.is_zero()) out.push_back(raw(K::Pow, {p, num(f)}));
            }
            if (out.empty()) return num(coef);
            if (out.size() == 1 && coef.is_one()) return out[0];
            if (!coef.is_one()) out.insert(out.begin(), num(coef));
            return raw(K::Mul, out);
        }
        if (e->q.den().is_odd()) {  // real odd root of a negative number
            Ex r = pow(num(-q), e);
            return e->q.num().is_odd() ? neg(r) : r;
        }
        return raw(K::Pow, {b, e});
    }
    if (b->k == K::Pow && is_int(e)) return pow(b->a[0], mul(b->a[1], e));
    if (b->k == K::Pow && is_exp(b)) return pow(E_(), mul(b->a[1], e));  // (e^u)^v, real u
    if (b->k == K::Mul && is_int(e)) {
        std::vector<Ex> v;
        for (Ex x : b->a) v.push_back(pow(x, e));
        return mul(v);
    }
    if (b->k == K::Mul && e->k == K::Num && b->a[0]->k == K::Num && b->a[0]->q.sign() > 0) {
        Rational c;
        Ex r;
        split_coeff(b, c, r);
        return mul(pow(num(c), e), pow(r, e));
    }
    if (b == E_()) {
        if (is_fn(e, "log")) return e->a[0];
        if (e->k == K::Mul) {  // e^(k log u)
            for (std::size_t i = 0; i < e->a.size(); ++i)
                if (is_fn(e->a[i], "log")) {
                    std::vector<Ex> rest = e->a;
                    rest.erase(rest.begin() + static_cast<std::ptrdiff_t>(i));
                    bool ok = true;
                    for (Ex x : rest) ok &= is_const(x) || x->k == K::Sym;
                    if (ok) return pow(e->a[i]->a[0], mul(rest));
                }
        }
        if (e->k == K::Add) {  // pull k*log(u) terms out
            std::vector<Ex> keep, fac;
            for (Ex x : e->a) {
                Ex p = pow(b, x);
                if (p->k == K::Pow && p->a[0] == b)
                    keep.push_back(x);
                else if (x == e->a[0] && is_num(x))
                    keep.push_back(x);
                else
                    fac.push_back(p);
            }
            if (!fac.empty()) {
                fac.push_back(pow(b, add(keep)));
                return mul(fac);
            }
        }
    }
    if (b == OO()) {
        if (is_num(e)) return e->q.sign() > 0 ? b : num(0);
        throw MathError("undefined arithmetic with infinity");
    }
    return raw(K::Pow, {b, e});
}
namespace {
// sin(k*pi) for rational k with denominator dividing 12 where a closed form is kept simple
bool sin_pi(Rational k, Ex& out) {
    BigInt fl = fdiv(k.num(), k.den() * BigInt(2));
    k -= Rational(fl * BigInt(2));  // [0, 2)
    bool n = false;
    if (k >= Rational(1)) {
        k -= Rational(1);
        n = true;
    }
    if (k > Rational(BigInt(1), BigInt(2))) k = Rational(1) - k;
    Ex r;
    if (k.is_zero()) r = num(0);
    else if (k == Rational(BigInt(1), BigInt(6))) r = num(Rational(BigInt(1), BigInt(2)));
    else if (k == Rational(BigInt(1), BigInt(4))) r = div(sqrt_(num(2)), num(2));
    else if (k == Rational(BigInt(1), BigInt(3))) r = div(sqrt_(num(3)), num(2));
    else if (k == Rational(BigInt(1), BigInt(2))) r = num(1);
    else return false;
    out = n ? neg(r) : r;
    return true;
}
bool negative_lead(Ex e) {
    Rational c;
    Ex r;
    if (e->k == K::Add) {
        // sign of the first non-constant term decides
        for (Ex x : e->a)
            if (!is_num(x)) {
                split_coeff(x, c, r);
                return c.sign() < 0;
            }
    }
    split_coeff(e, c, r);
    return c.sign() < 0;
}
bool pi_multiple(Ex e, Rational& k) {
    if (is_zero(e)) {
        k = Rational(0);
        return true;
    }
    Ex r;
    split_coeff(e, k, r);
    return r == PI_();
}
}  // namespace
Ex fn(const std::string& name, std::vector<Ex> a) {
    static const std::map<std::string, std::size_t> arity{
        {"exp", 1}, {"sqrt", 1}, {"ln", 1}, {"log", 1}, {"sin", 1}, {"cos", 1}, {"tan", 1}, {"cot", 1}, {"sec", 1}, {"csc", 1}, {"asin", 1}, {"acos", 1}, {"atan", 1},
        {"sinh", 1}, {"cosh", 1}, {"tanh", 1}, {"erf", 1}, {"abs", 1}, {"factorial", 1}, {"gamma", 1}, {"binomial", 2}, {"RootSum", 3}, {"equation", 2}, {"Integral", 2}};
    auto ar = arity.find(name);
    if (ar != arity.end() && ar->second != a.size()) throw MathError(name + " takes " + std::to_string(ar->second) + " argument(s)");
    if (name == "RootSum" && a[1]->k != K::Sym) throw MathError("RootSum needs a variable as its second argument");
    Ex x = a.empty() ? nullptr : a[0];
    Rational k;
    Ex r;
    if (a.size() == 1) {
        if (name == "exp") return exp_(x);
        if (name == "sqrt") return sqrt_(x);
        if (name == "ln") return fn("log", a);
        if (name == "cot") return div(fn("cos", a), fn("sin", a));
        if (name == "sec") return pow(fn("cos", a), num(-1));
        if (name == "csc") return pow(fn("sin", a), num(-1));
        if (name == "log") {
            if (is_one(x)) return num(0);
            if (x == E_()) return num(1);
            if (x->k == K::Pow && x->a[0] == E_()) return x->a[1];
            if (x == OO()) return x;
            if (x->k == K::Num && x->q.sign() > 0) {
                if (!x->q.num().is_one() && !x->q.den().is_one())
                    return sub(log_(num(Rational(x->q.num()))), log_(num(Rational(x->q.den()))));
                if (!x->q.den().is_one()) return neg(log_(num(Rational(x->q.den()))));
                if (x->q.num().bits() <= 64) {
                    auto f = factor(x->q.num());
                    if (f.size() > 1 || f[0].second > 1) {
                        std::vector<Ex> v;
                        for (auto& [p, e] : f) v.push_back(mul(num(e), log_(num(Rational(p)))));
                        return add(v);
                    }
                }
            }
            if (x->k == K::Pow && x->a[0]->k == K::Num && x->a[1]->k == K::Num) return mul(x->a[1], log_(x->a[0]));
        } else if (name == "sin") {
            if (pi_multiple(x, k) && sin_pi(k, r)) return r;
            if (negative_lead(x)) return neg(fn(name, {neg(x)}));
        } else if (name == "cos") {
            if (pi_multiple(x, k) && sin_pi(k + Rational(BigInt(1), BigInt(2)), r)) return r;
            if (negative_lead(x)) return fn(name, {neg(x)});
        } else if (name == "tan") {
            Ex s, c;
            if (pi_multiple(x, k) && sin_pi(k, s) && sin_pi(k + Rational(BigInt(1), BigInt(2)), c)) return div(s, c);
            if (negative_lead(x)) return neg(fn(name, {neg(x)}));
        } else if (name == "atan" || name == "asin" || name == "sinh" || name == "tanh" || name == "erf") {
            if (is_zero(x)) return x;
            if (negative_lead(x)) return neg(fn(name, {neg(x)}));
            if (name == "atan" && is_one(x)) return div(PI_(), num(4));
            if (name == "atan" && x == OO()) return div(PI_(), num(2));
            if (name == "asin" && is_one(x)) return div(PI_(), num(2));
        } else if (name == "cosh") {
            if (is_zero(x)) return num(1);
            if (negative_lead(x)) return fn(name, {neg(x)});
        } else if (name == "acos") {
            if (is_one(x)) return num(0);
            if (is_zero(x)) return div(PI_(), num(2));
        } else if (name == "factorial") {
            if (is_int(x) && x->q.sign() >= 0 && x->q.num().bits() < 18) return num(Rational(factorial(x->q.num().low())));
        } else if (name == "gamma") {
            if (is_int(x) && x->q.sign() > 0) return fn("factorial", {sub(x, num(1))});
        } else if (name == "abs") {
            if (is_num(x)) return num(x->q.abs());
        }
    } else if (name == "binomial" && a.size() == 2) {
        if (is_int(a[0]) && is_int(a[1]) && a[0]->q.num().bits() < 32) {
            if (a[1]->q.sign() < 0) return num(0);
            if (a[1]->q.num().bits() < 16) return num(Rational(binomial(a[0]->q.num(), a[1]->q.num().low())));
        }
        if (is_zero(a[1])) return num(1);
    }
    return intern(K::Fn, Rational(), name, std::move(a));
}

// ---- structure -------------------------------------------------------------------
bool depends(Ex e, Ex x) {
    if (e == x) return true;
    for (Ex a : e->a)
        if (depends(a, x)) return true;
    return false;
}
std::set<std::string> free_symbols(Ex e) {
    std::set<std::string> s;
    std::function<void(Ex)> go = [&](Ex y) {
        if (y->k == K::Sym && y != E_() && y != PI_() && y != OO()) s.insert(y->s);
        for (Ex a : y->a) go(a);
    };
    go(e);
    return s;
}
bool is_const(Ex e) { return free_symbols(e).empty(); }
Ex subs(Ex e, const std::map<Ex, Ex>& m) {
    auto it = m.find(e);
    if (it != m.end()) return it->second;
    if (e->a.empty()) return e;
    std::vector<Ex> v;
    bool same = true;
    for (Ex a : e->a) {
        v.push_back(subs(a, m));
        same &= v.back() == a;
    }
    if (same) return e;
    switch (e->k) {
        case K::Add: return add(v);
        case K::Mul: return mul(v);
        case K::Pow: return pow(v[0], v[1]);
        default: return fn(e->s, v);
    }
}
Ex subs(Ex e, Ex x, Ex v) { return subs(e, std::map<Ex, Ex>{{x, v}}); }

Ex diff(Ex e, Ex x) {
    static std::map<std::pair<Ex, Ex>, Ex> memo;
    if (e == x) return num(1);
    if (e->k == K::Num || e->k == K::Sym || !depends(e, x)) return num(0);
    auto key = std::make_pair(e, x);
    auto it = memo.find(key);
    if (it != memo.end()) return it->second;
    Ex r = nullptr;
    auto& a = e->a;
    if (e->k == K::Add) {
        std::vector<Ex> v;
        for (Ex t : a) v.push_back(diff(t, x));
        r = add(v);
    } else if (e->k == K::Mul) {
        std::vector<Ex> v;
        for (std::size_t i = 0; i < a.size(); ++i) {
            Ex d = diff(a[i], x);
            if (is_zero(d)) continue;
            std::vector<Ex> t = a;
            t[i] = d;
            v.push_back(mul(t));
        }
        r = add(v);
    } else if (e->k == K::Pow) {
        Ex db = diff(a[0], x), de = diff(a[1], x);
        std::vector<Ex> v;
        if (!is_zero(db)) v.push_back(mul({a[1], pow(a[0], sub(a[1], num(1))), db}));
        if (!is_zero(de)) v.push_back(mul({e, log_(a[0]), de}));
        r = add(v);
    } else if (e->s == "RootSum") {
        r = fn("RootSum", {a[0], a[1], diff(a[2], x)});
    } else if (e->s == "Integral" && a.size() == 2 && a[1] == x) {
        r = a[0];
    } else if (a.size() == 1) {
        Ex u = a[0], d = diff(u, x), one = num(1), g;
        auto sq = [](Ex y) { return pow(y, num(2)); };
        const std::string& f = e->s;
        if (f == "log") g = pow(u, num(-1));
        else if (f == "sin") g = fn("cos", {u});
        else if (f == "cos") g = neg(fn("sin", {u}));
        else if (f == "tan") g = add(one, sq(e));
        else if (f == "atan") g = pow(add(one, sq(u)), num(-1));
        else if (f == "asin") g = pow(sub(one, sq(u)), num(Rational(BigInt(-1), BigInt(2))));
        else if (f == "acos") g = neg(pow(sub(one, sq(u)), num(Rational(BigInt(-1), BigInt(2)))));
        else if (f == "sinh") g = fn("cosh", {u});
        else if (f == "cosh") g = fn("sinh", {u});
        else if (f == "tanh") g = sub(one, sq(e));
        else if (f == "erf") g = mul({num(2), pow(PI_(), num(Rational(BigInt(-1), BigInt(2)))), exp_(neg(sq(u)))});
        else if (f == "abs") g = div(u, e);
        else throw MathError("no derivative rule for " + f);
        r = mul(g, d);
    } else {
        throw MathError("no derivative rule for " + e->s);
    }
    memo[key] = r;
    return r;
}
Ex expand(Ex e) {
    if (e->a.empty()) return e;
    std::vector<Ex> v;
    for (Ex a : e->a) v.push_back(expand(a));
    if (e->k == K::Add) return add(v);
    if (e->k == K::Pow) {
        Ex b = v[0], x = v[1];
        if (b->k == K::Add && is_int(x) && x->q.sign() > 0 && x->q.num().bits() < 10) {
            u64 n = x->q.num().low();
            Ex r = b;
            for (u64 i = 1; i < n; ++i) {  // term by term: mul(b, b) would fold back into a power
                std::vector<Ex> t, left = r->k == K::Add ? r->a : std::vector<Ex>{r};
                if (left.size() * b->a.size() > 200000) throw MathError("expansion is too large");
                for (Ex u : left)
                    for (Ex v2 : b->a) t.push_back(mul(u, v2));
                r = add(t);
            }
            return r;
        }
        return pow(b, x);
    }
    if (e->k == K::Mul) {
        Ex m = mul(v);
        if (m->k != K::Mul) return m == e ? m : expand(m);
        v = m->a;
        std::vector<Ex> terms{num(1)};
        for (Ex f : v) {
            std::vector<Ex> nx;
            if (f->k == K::Add) {
                for (Ex t : terms)
                    for (Ex s : f->a) nx.push_back(mul(t, s));
            } else {
                for (Ex t : terms) nx.push_back(mul(t, f));
            }
            terms = std::move(nx);
            if (terms.size() > 200000) throw MathError("expansion is too large");
        }
        return add(terms);
    }
    return fn(e->s, v);
}

// ---- numerics --------------------------------------------------------------------
Ball eval_ball(Ex e, i64 p, const std::map<Ex, Ball>& env) {
    auto it = env.find(e);
    if (it != env.end()) return it->second;
    auto ev = [&](Ex x) { return eval_ball(x, p, env); };
    switch (e->k) {
        case K::Num: return from_rational(e->q, p);
        case K::Sym:
            if (e == PI_()) return pi(p);
            if (e == E_()) return exp(Ball(1), p);
            if (e->s == "EulerGamma") return euler_gamma(p);
            throw MathError("no numerical value for symbol " + e->s);
        case K::Add: {
            Ball s;
            for (Ex x : e->a) s = add(s, ev(x), p);
            return s;
        }
        case K::Mul: {
            Ball s(1);
            for (Ex x : e->a) s = mul(s, ev(x), p);
            return s;
        }
        case K::Pow: {
            if (e->a[0] == E_()) return exp(ev(e->a[1]), p);
            Ball b = ev(e->a[0]);
            if (is_int(e->a[1]) && e->a[1]->q.num().fits_i64()) return powi(b, e->a[1]->q.num().to_i64(), p);
            if (is_num(e->a[1]) && e->a[1]->q.den() == BigInt(2)) return powi(sqrt(b, p), e->a[1]->q.num().to_i64(), p);
            if (b.sign() < 0 && is_num(e->a[1]) && e->a[1]->q.den().is_odd()) {
                Ball r = exp(mul(ev(e->a[1]), log(-b, p), p), p);
                return e->a[1]->q.num().is_odd() ? -r : r;
            }
            return exp(mul(ev(e->a[1]), log(b, p), p), p);
        }
        default: break;
    }
    if (e->a.size() != 1) throw MathError("no numerical evaluation for " + e->s);
    Ball x = ev(e->a[0]), s, c, t;
    const std::string& f = e->s;
    Ball one(1);
    if (f == "log") return log(x, p);
    if (f == "sin" || f == "cos" || f == "tan") {
        sincos(x, s, c, p);
        return f == "sin" ? s : f == "cos" ? c : div(s, c, p);
    }
    if (f == "atan") return atan(x, p);
    if (f == "asin" || f == "acos") {
        Ball w = sub(one, mul(x, x, p), p);
        Ball as = atan(div(x, sqrt(w, p), p), p);
        return f == "asin" ? as : sub(pi(p).shift(-1), as, p);
    }
    if (f == "sinh" || f == "cosh" || f == "tanh") {
        Ball a = exp(x, p), b = exp(-x, p), sh = sub(a, b, p).shift(-1), ch = add(a, b, p).shift(-1);
        return f == "sinh" ? sh : f == "cosh" ? ch : div(sh, ch, p);
    }
    if (f == "abs") return x.sign() < 0 ? -x : x.sign() > 0 ? x : throw MathError("abs of an undetermined sign");
    throw MathError("no numerical evaluation for " + f);
}
double eval_double(Ex e, const std::map<Ex, double>& env) {
    auto it = env.find(e);
    if (it != env.end()) return it->second;
    auto ev = [&](Ex x) { return eval_double(x, env); };
    switch (e->k) {
        case K::Num: return e->q.to_double();
        case K::Sym: return e == PI_() ? 3.14159265358979323846 : e == E_() ? 2.71828182845904523536 : std::nan("");
        case K::Add: {
            double s = 0;
            for (Ex x : e->a) s += ev(x);
            return s;
        }
        case K::Mul: {
            double s = 1;
            for (Ex x : e->a) s *= ev(x);
            return s;
        }
        case K::Pow: return std::pow(ev(e->a[0]), ev(e->a[1]));
        default: break;
    }
    if (e->a.size() != 1) return std::nan("");
    double x = ev(e->a[0]);
    const std::string& f = e->s;
    return f == "log" ? std::log(x) : f == "sin" ? std::sin(x) : f == "cos" ? std::cos(x) : f == "tan" ? std::tan(x)
         : f == "atan" ? std::atan(x) : f == "asin" ? std::asin(x) : f == "acos" ? std::acos(x) : f == "sinh" ? std::sinh(x)
         : f == "cosh" ? std::cosh(x) : f == "tanh" ? std::tanh(x) : f == "abs" ? std::fabs(x) : f == "erf" ? std::erf(x)
         : f == "factorial" ? std::tgamma(x + 1) : std::nan("");
}
}  // namespace ab
