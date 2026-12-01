#include "cli/session.hpp"

#include <functional>

#include "linalg/linalg.hpp"
#include "nt/nt.hpp"
#include "poly/fp.hpp"
#include "poly/groebner.hpp"

namespace ab {
namespace {
using Args = std::vector<Ex>;
Ex I(const BigInt& n) { return num(Rational(n)); }
BigInt int_arg(Ex e, const char* what) {
    if (!is_int(e)) throw MathError(std::string(what) + " must be an integer");
    return e->q.num();
}
Ex list(std::vector<Ex> v) { return fn("list", std::move(v)); }
const std::vector<Ex>& items(Ex e, const char* what) {
    if (!is_fn(e, "list")) throw MathError(std::string(what) + " must be a list [..]");
    return e->a;
}
Ex symbol(Ex e) {
    if (e->k != K::Sym || e == E_() || e == PI_() || e == OO()) throw MathError("expected a variable, found " + text(e));
    return e;
}
std::string q(const std::string& s) { return jstr(s); }
std::string jb(const BigInt& b) { return jstr(b.str()); }
std::string join(const std::vector<std::string>& v) {
    std::string s;
    for (auto& x : v) s += (s.empty() ? "" : ",") + x;
    return s;
}
template <class V, class F>
std::string jarr(const V& v, F f) {
    std::vector<std::string> o;
    for (auto& x : v) o.push_back(f(x));
    return "[" + join(o) + "]";
}
std::string jz(const ZPoly& f) {
    return jarr(f.c, jb);
}
std::string jmat(const ZMat& m) {
    return jarr(m, [](const std::vector<BigInt>& r) { return jarr(r, jb); });
}
std::string jprime(const PrimeCert& c) {
    std::string s = "{\"n\":" + jb(c.n) + ",\"witnesses\":[";
    for (std::size_t i = 0; i < c.wit.size(); ++i) {
        auto& w = c.wit[i];
        s += std::string(i ? "," : "") + "{\"q\":" + jb(w.q) + ",\"e\":" + std::to_string(w.e) + ",\"a\":" + jb(w.a) + ",\"proof\":" + jprime(*w.cert) + "}";
    }
    return s + "]}";
}
Ex power_list(const Factors& f) {
    std::vector<Ex> v;
    for (auto& [p, e] : f) v.push_back(list({I(p), num(static_cast<i64>(e))}));
    return list(v);
}

// Polynomial conversion over a fixed ordered variable list
struct Polys {
    Field F;
    std::vector<Ex> vars;
    explicit Polys(std::vector<Ex> v) : F(v), vars(v) {
        if (std::set<Ex>(v.begin(), v.end()).size() != v.size()) throw MathError("a variable is listed twice");
    }
    MPoly get(Ex e) {
        RatFunc r = F.to(e);
        if (!r.is_poly()) throw MathError("not a polynomial: " + text(e));
        MPoly p = r.n.scale(r.d.constant().inv());
        for (std::size_t i = vars.size(); i < F.ker.size(); ++i)
            if (p.has(static_cast<int>(i))) throw MathError("not a polynomial in the given variables: " + text(e));
        return p;
    }
    std::string j(const MPoly& p) const {
        return jarr(p.t, [&](const std::pair<Mono, Rational>& t) {
            std::string s = "[" + q(t.second.str()) + ",[";
            for (std::size_t i = 0; i < vars.size(); ++i) s += (i ? "," : "") + std::to_string(t.first.e[i]);
            return s + "]]";
        });
    }
    std::string names() const {
        return jarr(vars, [](Ex e) { return q(e->s); });
    }
};
std::vector<Ex> all_vars(const std::vector<Ex>& es) {
    std::set<std::string> s;
    for (Ex e : es)
        for (auto& n : free_symbols(e)) s.insert(n);
    std::vector<Ex> v;
    for (auto& n : s) v.push_back(sym(n));
    return v;
}
MonoOrder order_of(Ex e, std::size_t nv, int block) {
    MonoOrder o;
    o.nv = static_cast<int>(nv);
    o.block = block;
    if (!e || e->s == "grevlex") o.kind = MonoOrder::grevlex;
    else if (e->s == "lex") o.kind = MonoOrder::lex;
    else if (e->s == "grlex") o.kind = MonoOrder::grlex;
    else if (e->s == "elim") o.kind = MonoOrder::elim;
    else throw MathError("unknown order " + text(e) + " (lex, grlex, grevlex)");
    return o;
}
std::string order_name(const MonoOrder& o) {
    static const char* n[] = {"lex", "grlex", "grevlex", "elim"};
    return n[o.kind];
}
ZMat matrix(Ex e) {
    ZMat m;
    for (Ex r : items(e, "matrix")) {
        m.emplace_back();
        for (Ex x : items(r, "matrix row")) m.back().push_back(int_arg(x, "matrix entry"));
        if (m.back().size() != m[0].size() || m[0].empty()) throw MathError("matrix rows must have equal positive length");
    }
    if (m.empty() || m.size() > 60) throw MathError("matrix must have between 1 and 60 rows");
    return m;
}
Ex to_list(const ZMat& m) {
    std::vector<Ex> r;
    for (auto& row : m) {
        std::vector<Ex> v;
        for (auto& x : row) v.push_back(I(x));
        r.push_back(list(v));
    }
    return list(r);
}
Ex interval(const RootInterval& r) { return list({num(r.lo), num(r.hi), num(r.mult)}); }

// ---- commands ------------------------------------------------------------------
Answer c_factor(const Args& a) {
    Answer r;
    Ex e = a[0];
    if (is_int(e)) {
        if (e->q.is_zero()) throw MathError("cannot factor zero");
        Factors f = factor(e->q.num());
        std::vector<Ex> v;
        std::string fs, plain = e->q.sign() < 0 ? "-1" : "";
        for (auto& [p, k] : f) {
            plain += (plain.empty() ? "" : " * ") + p.str() + (k > 1 ? "^" + std::to_string(k) : "");
            std::string proof;
            try {
                auto c = prove_prime(p);
                proof = jprime(*c);
            } catch (const MathError&) {
                r.notes.push_back(p.str() + " passed Baillie-PSW only; no certificate within the effort limit");
                proof = "null";
            }
            fs += (fs.empty() ? "" : ",") + ("[" + jb(p) + "," + std::to_string(k) + "," + proof + "]");
        }
        r.plain = plain.empty() ? "1" : plain;
        r.value = power_list(f);
        r.cert = "{\"kind\":\"ifactor\",\"n\":" + jb(e->q.num()) + ",\"factors\":[" + fs + "]}";
        return r;
    }
    auto vars = all_vars({e});
    Field F(vars);
    F.prepare(e);
    RatFunc f = F.normal(F.to(e));
    r.value = factor_expr(e);
    if (F.ker.size() == vars.size() && f.is_poly() && !f.is_zero()) {
        Polys P(vars);
        MPoly p = P.get(e);
        MFactors mf = factor(p);
        std::string fs;
        for (auto& [g, k] : mf.f) {
            std::string irr = "null";
            if (vars.size() == 1) {
                auto ps = irreducibility_primes(to_zpoly(g, 0));
                if (!ps.empty() || g.total_deg() == 1) irr = jarr(ps, [](u64 x) { return std::to_string(x); });
                else r.notes.push_back("irreducibility of " + text(P.F.back(g)) + " rests on the lattice recombination; degree patterns alone do not prove it");
            }
            fs += (fs.empty() ? "" : ",") + ("[" + P.j(g) + "," + std::to_string(k) + "," + irr + "]");
        }
        r.cert = "{\"kind\":\"polyfactor\",\"vars\":" + P.names() + ",\"f\":" + P.j(p) + ",\"content\":" + q(mf.content.str()) + ",\"factors\":[" + fs + "]}";
    }
    return r;
}
Answer c_integrate(const Args& a) {
    Answer r;
    Integral i = integrate(a[0], symbol(a[1]));
    r.steps = i.steps;
    r.cert = i.cert;
    if (i.st == Integral::elementary) {
        r.value = i.F;
        r.notes.push_back(i.verified ? "verified: the derivative minus the integrand is identically zero" : "not verified: " + i.reason);
    } else {
        r.value = fn("Integral", {a[0], a[1]});
        r.notes.push_back(i.st == Integral::nonelementary ? "proved not elementary: " + i.reason : "no decision: " + i.reason);
    }
    return r;
}
Answer c_gcd(const Args& a) {
    Answer r;
    if (is_int(a[0]) && is_int(a[1])) {
        BigInt s, t, g = xgcd(a[0]->q.num(), a[1]->q.num(), s, t);
        r.value = I(g);
        r.cert = "{\"kind\":\"igcd\",\"a\":" + jb(a[0]->q.num()) + ",\"b\":" + jb(a[1]->q.num()) + ",\"g\":" + jb(g) + ",\"s\":" + jb(s) + ",\"t\":" + jb(t) + "}";
        return r;
    }
    Polys P(all_vars({a[0], a[1]}));
    MPoly x = P.get(a[0]), y = P.get(a[1]), g = gcd(x, y);
    r.value = P.F.back(g);
    if (P.vars.size() == 1 && !g.is_zero()) {
        QPoly s, t, gx = xgcd(to_qpoly(x, 0), to_qpoly(y, 0), s, t);
        Rational k = to_qpoly(g, 0).lc();
        s = s.scale(k);
        t = t.scale(k);
        r.cert = "{\"kind\":\"pgcd\",\"vars\":" + P.names() + ",\"a\":" + P.j(x) + ",\"b\":" + P.j(y) + ",\"g\":" + P.j(g) + ",\"s\":" +
                 P.j(from_qpoly(s, 0)) + ",\"t\":" + P.j(from_qpoly(t, 0)) + "}";
    } else {
        r.notes.push_back("verified by exact division only; no coprimality certificate for several variables");
    }
    return r;
}
Answer c_groebner(const Args& a, bool member) {
    std::size_t o = member ? 1 : 0;
    if (a.size() < o + 2) throw MathError("generators and a variable list are required");
    std::vector<Ex> vars;
    for (Ex v : items(a[o + 1], "variables")) vars.push_back(symbol(v));
    Polys P(vars);
    std::vector<MPoly> gens;
    for (Ex g : items(a[o], "generators")) {
        MPoly p = P.get(is_fn(g, "equation") ? sub(g->a[0], g->a[1]) : g);
        if (!p.is_zero()) gens.push_back(p);
    }
    if (gens.empty()) throw MathError("no nonzero generators");
    MonoOrder ord = order_of(a.size() > o + 2 ? a[o + 2] : nullptr, vars.size(), 0);
    auto gb = groebner_q(gens, ord);
    Answer r;
    std::vector<Ex> out;
    for (auto& b : gb.basis) out.push_back(P.F.back(b));
    auto jp = [&](const MPoly& p) { return P.j(p); };
    std::string base = "\"vars\":" + P.names() + ",\"order\":" + q(order_name(ord)) + ",\"gens\":" + jarr(gens, jp) + ",\"basis\":" + jarr(gb.basis, jp) +
                       ",\"cofactors\":" + jarr(gb.cof, [&](const std::vector<MPoly>& row) { return jarr(row, jp); });
    if (!member) {
        r.value = list(out);
        r.steps.push_back(std::to_string(gb.pairs) + " signatures processed, " + std::to_string(gb.covered) + " discarded by criteria, " + std::to_string(gb.zero) + " reductions to zero");
        r.cert = "{\"kind\":\"groebner\"," + base + "}";
        return r;
    }
    MPoly f = P.get(a[0]);
    std::vector<MPoly> qs;
    MPoly rem = normal_form(f, gb.basis, ord, &qs);
    std::vector<MPoly> cof(gens.size());
    for (std::size_t i = 0; i < qs.size(); ++i)
        for (std::size_t j = 0; j < gens.size(); ++j) cof[j] = cof[j] + qs[i] * gb.cof[i][j];
    r.value = sym(rem.is_zero() ? "true" : "false");
    r.notes.push_back(rem.is_zero() ? "f = sum c_j * g_j with the cofactors in the certificate" : "normal form " + text(P.F.back(rem)));
    r.cert = "{\"kind\":\"member\"," + base + ",\"f\":" + P.j(f) + ",\"remainder\":" + P.j(rem) + ",\"fcof\":" + jarr(cof, jp) + "}";
    return r;
}
Answer c_eliminate(const Args& a) {  // eliminate([gens], [drop], [keep])
    std::vector<Ex> vars;
    for (Ex v : items(a[1], "variables to eliminate")) vars.push_back(symbol(v));
    int block = static_cast<int>(vars.size());
    for (Ex v : items(a[2], "variables to keep")) vars.push_back(symbol(v));
    Polys P(vars);
    std::vector<MPoly> gens;
    for (Ex g : items(a[0], "generators")) gens.push_back(P.get(is_fn(g, "equation") ? sub(g->a[0], g->a[1]) : g));
    auto gb = groebner_q(gens, order_of(sym("elim"), vars.size(), block));
    Answer r;
    std::vector<Ex> out;
    for (auto& b : gb.basis) {
        bool free = true;
        for (int i = 0; i < block; ++i) free &= !b.has(i);
        if (free) out.push_back(P.F.back(b));
    }
    r.value = list(out);
    return r;
}
Answer c_roots(const Args& a) {
    auto vars = all_vars({a[0]});
    if (a.size() < 2 && vars.empty()) throw MathError("a nonconstant polynomial is required");
    Ex x = a.size() > 1 ? symbol(a[1]) : vars[0];
    Polys P({x});
    MPoly p = P.get(a[0]);
    if (p.total_deg() < 1) throw MathError("a nonconstant polynomial is required");
    ZPoly z = to_zpoly(p, 0);
    auto rs = real_roots(z);
    Answer r;
    std::vector<Ex> out;
    std::string js;
    for (auto& t : rs) {
        refine(t, Rational(BigInt(1), BigInt(1) << 20));
        out.push_back(interval(t));
        js += (js.empty() ? "" : ",") + ("[" + q(t.lo.str()) + "," + q(t.hi.str()) + "," + std::to_string(t.mult) + "]");
        r.steps.push_back("root near " + std::to_string(((t.lo + t.hi) * Rational(BigInt(1), BigInt(2))).to_double()) + ", multiplicity " + std::to_string(t.mult));
    }
    r.value = list(out);
    r.cert = "{\"kind\":\"realroots\",\"f\":" + jz(z) + ",\"intervals\":[" + js + "]}";
    return r;
}
// The product of the geometric factors c^(..) of a term, or of all its other factors.
Ex parts_of(Ex e, Ex k, bool other) {
    std::vector<Ex> v;
    for (Ex p : e->k == K::Mul ? e->a : std::vector<Ex>{e})
        if ((p->k != K::Pow || depends(p->a[0], k)) == other) v.push_back(p);
    return mul(v);
}
// Telescoping is only valid over a range in which the summand has no pole.
void check_poles(const Args& a, Ex k, Answer& r) {
    Ex t = parts_of(a[0], k, true);  // geometric factors have no poles
    Field F({k});
    F.prepare(t);
    RatFunc f = F.normal(F.to(t));
    if (!f.d.has(0)) return;
    for (auto& [g, e] : factor(f.d).f) {
        auto u = g.in(0);
        if (u.deg() != 1) continue;
        RatFunc root = -RatFunc(u.at(0), u.at(1));
        if (!root.is_const() || !root.constant().is_int()) continue;
        Rational p = root.constant();
        // the terms are a..b, or b+1..a-1 for a reversed range
        bool lo = is_num(a[2]), hi = is_num(a[3]), inside = lo && hi && (a[2]->q <= a[3]->q ? p >= a[2]->q && p <= a[3]->q : p > a[3]->q && p < a[2]->q);
        if (inside) throw MathError("the summand has a pole at " + k->s + " = " + p.str() + " inside the range");
        if ((lo && hi) || (lo && p < a[2]->q) || (hi && p > a[3]->q)) continue;
        if (lo && p == a[2]->q) throw MathError("the summand has a pole at " + k->s + " = " + p.str() + " inside the range");
        r.notes.push_back("valid for ranges without the pole of the summand at " + k->s + " = " + p.str());
    }
}
Answer c_sum(const Args& a) {
    Ex k = symbol(a[1]);
    if (a.size() == 3) throw MathError("a sum takes either no limits or both");
    Gosper g = gosper(a[0], k);
    Answer r;
    r.cert = g.cert;
    if (!g.summable) {
        r.value = fn("Sum", {a[0], k});
        r.notes.push_back("proved: no hypergeometric antidifference exists (Gosper)");
        return r;
    }
    if (a.size() == 4) {
        check_poles(a, k, r);
        auto over = [&](Ex T) { return simplify(sub(subs(T, k, add(a[3], num(1))), subs(T, k, a[2]))); };
        try {
            r.value = over(g.T);
        } catch (const MathError&) {  // a removable pole of T at a limit
            try {
                r.value = over(mul(simplify(mul(g.R, parts_of(a[0], k, true))), parts_of(a[0], k, false)));
            } catch (const MathError&) {
                if (!is_int(a[2]) || !is_int(a[3]) || a[3]->q < a[2]->q || a[3]->q - a[2]->q > Rational(10000)) throw;
                std::vector<Ex> terms;
                for (Rational i = a[2]->q; i <= a[3]->q; i += Rational(1)) terms.push_back(subs(a[0], k, num(i)));
                r.value = simplify(add(terms));
                r.notes.push_back("summed term by term: T = " + text(g.T) + " has a pole at a limit");
                return r;
            }
        }
        r.notes.push_back("telescoped from T = " + text(g.T));
    } else {
        r.value = g.T;
        r.notes.push_back("T(k+1) - T(k) equals the summand");
    }
    return r;
}
Answer c_zeil(const Args& a) {
    Zeil z = zeilberger(a[0], symbol(a[1]), symbol(a[2]));
    Answer r;
    if (!z.found) throw MathError("no recurrence of order at most 4 found");
    std::vector<Ex> terms;
    for (std::size_t j = 0; j < z.a.size(); ++j) terms.push_back(mul(factor_expr(z.a[j]), fn("S", {add(a[1], num(static_cast<i64>(j)))})));
    r.value = fn("equation", {add(terms), num(0)});
    r.notes.push_back("S(" + text(a[1]) + ") is the sum over all " + text(a[2]) + " (natural boundaries); certificate R = " + text(factor_expr(z.R)));
    r.cert = z.cert;
    return r;
}
Answer c_matrix(const std::string& name, const Args& a) {
    ZMat m = matrix(a[0]);
    Answer r;
    auto inv = [&](const ZMat& u) {  // inverse of a unimodular matrix via its HNF transform
        ZMat t;
        hnf(u, &t);
        return t;
    };
    if (name == "det") {
        r.value = I(det(m));
    } else if (name == "hnf") {
        ZMat u, h = hnf(m, &u);
        r.value = to_list(h);
        r.cert = "{\"kind\":\"hnf\",\"a\":" + jmat(m) + ",\"h\":" + jmat(h) + ",\"u\":" + jmat(u) + ",\"uinv\":" + jmat(inv(u)) + "}";
    } else if (name == "snf") {
        ZMat s, u, v;
        snf(m, s, u, v);
        r.value = to_list(s);
        r.cert = "{\"kind\":\"snf\",\"a\":" + jmat(m) + ",\"s\":" + jmat(s) + ",\"u\":" + jmat(u) + ",\"v\":" + jmat(v) + ",\"uinv\":" + jmat(inv(u)) + ",\"vinv\":" + jmat(inv(v)) + "}";
    } else if (name == "lll") {
        ZMat b = m, u;
        lll(b, &u);
        r.value = to_list(b);
        r.cert = "{\"kind\":\"lll\",\"a\":" + jmat(m) + ",\"b\":" + jmat(b) + ",\"u\":" + jmat(u) + ",\"uinv\":" + jmat(inv(u)) + "}";
    } else {
        auto c = charpoly(m);
        std::vector<Ex> t;
        for (std::size_t i = 0; i < c.size(); ++i) t.push_back(mul(I(c[i]), pow(sym("x"), num(static_cast<i64>(i)))));
        r.value = add(t);
        r.cert = "{\"kind\":\"charpoly\",\"a\":" + jmat(m) + ",\"p\":" + jarr(c, jb) + "}";
    }
    return r;
}
Answer c_prove(const Args& a) {
    BigInt n = int_arg(a[0], "argument");
    if (n.bits() > 600) throw MathError("prove_prime accepts at most 600 bits");
    auto c = prove_prime(n);
    Answer r;
    r.value = sym(c ? "true" : "false");
    if (c) {
        r.cert = "{\"kind\":\"prime\",\"proof\":" + jprime(*c) + "}";
        r.notes.push_back(c->wit.empty() ? "proved by trial division" : "Pocklington certificate with " + std::to_string(c->wit.size()) + " prime factors of n-1");
    } else {
        r.notes.push_back("composite (Baillie-PSW witness)");
    }
    return r;
}
Answer c_dlog(const Args& a) {
    BigInt g = int_arg(a[0], "base"), h = int_arg(a[1], "target"), p = int_arg(a[2], "modulus");
    Factors of;
    auto x = dlog(g, h, p, &of);
    Answer r;
    if (!x) {
        r.value = sym("none");
        r.notes.push_back("the target is not a power of the base");
        return r;
    }
    r.value = I(*x);
    r.cert = "{\"kind\":\"dlog\",\"g\":" + jb(g) + ",\"h\":" + jb(h) + ",\"p\":" + jb(p) + ",\"x\":" + jb(*x) + "}";
    return r;
}
Answer c_factormod(const Args& a) {
    BigInt pb = int_arg(a[1], "modulus");
    if (pb.bits() > 31 || !is_prime64(pb.low())) throw MathError("modulus must be a prime below 2^31");
    auto vars = all_vars({a[0]});
    if (vars.empty()) throw MathError("a nonconstant polynomial is required");
    Polys P({vars[0]});
    ZPoly z = to_z(to_qpoly(P.get(a[0]), 0));
    Rational c;
    to_z(to_qpoly(P.get(a[0]), 0), &c);
    if (c.den().mod_u64(pb.low()) == 0) throw MathError("denominator vanishes modulo p");
    Fp F{pb.low()};
    FpPoly f = F.scale(F.from(z), mulmod(c.num().mod_u64(F.p), invmod(c.den().mod_u64(F.p), F.p), F.p));
    if (f.is_zero()) throw MathError("the polynomial vanishes modulo p");
    Rng R(9);
    auto fs = F.factor(f, R);
    std::sort(fs.begin(), fs.end(), [](auto& u, auto& v) { return u.first.c.size() != v.first.c.size() ? u.first.c.size() < v.first.c.size() : u.first.c < v.first.c; });
    std::vector<Ex> out{num(static_cast<i64>(f.c.back()))};
    Answer r;
    std::string js;
    for (auto& [g, m] : fs) {
        MPoly mp;
        for (int i = g.deg(); i >= 0; --i)
            if (g.c[static_cast<std::size_t>(i)]) mp.t.emplace_back(Mono::var(0, i), Rational(g.c[static_cast<std::size_t>(i)]));
        out.push_back(list({P.F.back(mp), num(m)}));
        js += (js.empty() ? "" : ",") + ("[" + jarr(g.c, [](u64 v) { return q(std::to_string(v)); }) + "," + std::to_string(m) + "]");
    }
    r.value = list(out);
    r.cert = "{\"kind\":\"fpfactor\",\"p\":" + jb(pb) + ",\"f\":" + jarr(f.c, [](u64 v) { return q(std::to_string(v)); }) + ",\"factors\":[" + js + "]}";
    return r;
}
Answer c_sieve(const Args& a) {
    BigInt n = int_arg(a[0], "argument").abs();
    if (n.bits() < 64 || n.bits() > 280 || !n.is_odd() || is_prime_bpsw(n) || is_square(n)) throw MathError("sieve expects an odd composite non-square of 64 to 280 bits");
    SiqsStats st;
    BigInt f = siqs(n, 1, &st);
    if (f.is_one()) throw MathError("the sieve found only trivial congruences");
    Answer r;
    r.value = list({I(f), I(n / f)});
    r.steps = {"multiplier " + std::to_string(st.multiplier) + ", factor base of " + std::to_string(st.factor_base) + " primes",
               std::to_string(st.polys) + " polynomials sieved", std::to_string(st.full) + " full relations, " + std::to_string(st.partial) + " partial, " + std::to_string(st.combined) + " combined"};
    r.cert = "{\"kind\":\"sieve\",\"n\":" + jb(n) + ",\"f\":" + jb(f) + ",\"relations\":" + jarr(st.sample, [](const SiqsStats::Rel& x) {
        bool ng = false;
        std::vector<u32> ps;
        for (u32 p : x.primes) {
            if (p == 1) ng = !ng;
            else ps.push_back(p);
        }
        std::sort(ps.begin(), ps.end());
        return "[" + jb(x.ax_b) + "," + (ng ? "-1" : "1") + "," + jarr(ps, [](u32 p) { return std::to_string(p); }) + "]";
    }) + "}";
    return r;
}
struct Cmd {
    std::size_t lo, hi;
    const char* usage;
    std::function<Answer(const Args&)> f;
};
Answer val(Ex e) {
    Answer r;
    r.value = e;
    return r;
}
const std::map<std::string, Cmd>& commands() {
    static const std::map<std::string, Cmd> c{
        {"factor", {1, 1, "factor(integer or polynomial)", c_factor}},
        {"factormod", {2, 2, "factormod(f, p)", c_factormod}},
        {"expand", {1, 1, "expand(e)", [](const Args& a) { return val(expand(a[0])); }}},
        {"simplify", {1, 1, "simplify(e)", [](const Args& a) { return val(simplify(a[0])); }}},
        {"together", {1, 1, "together(e)", [](const Args& a) { return val(together(a[0])); }}},
        {"iszero", {1, 1, "iszero(e)", [](const Args& a) { return val(sym(zero_test(a[0]) ? "true" : "false")); }}},
        {"diff", {2, 3, "diff(f, x [, n])", [](const Args& a) {
             Ex e = a[0];
             i64 n = a.size() > 2 ? int_arg(a[2], "order").to_i64() : 1;
             if (n < 0 || n > 100) throw MathError("derivative order out of range");
             for (i64 i = 0; i < n; ++i) e = diff(e, symbol(a[1]));
             return val(simplify(e));
         }}},
        {"integrate", {2, 2, "integrate(f, x)", c_integrate}},
        {"limit", {3, 4, "limit(f, x, a [, plus | minus])", [](const Args& a) {
             Answer r;
             Side s = a.size() < 4 ? Side::both : a[3]->s == "plus" ? Side::plus : a[3]->s == "minus" ? Side::minus : throw MathError("side must be plus or minus");
             r.value = limit(a[0], symbol(a[1]), a[2], s, &r.steps);
             return r;
         }}},
        {"series", {4, 4, "series(f, x, a, n)", [](const Args& a) {
             i64 n = int_arg(a[3], "order").to_i64();
             if (n < 1 || n > 40) throw MathError("series order must lie between 1 and 40");
             Answer r = val(series_at(a[0], symbol(a[1]), a[2], static_cast<int>(n)));
             r.notes.push_back("up to O((" + text(a[2] == OO() ? pow(a[1], num(-1)) : sub(a[1], a[2])) + ")^" + std::to_string(n) + ")");
             return r;
         }}},
        {"sum", {2, 4, "sum(t, k [, a, b])", c_sum}},
        {"zeilberger", {3, 3, "zeilberger(F, n, k)", c_zeil}},
        {"gcd", {2, 2, "gcd(a, b)", c_gcd}},
        {"resultant", {3, 3, "resultant(a, b, x)", [](const Args& a) {
             std::vector<Ex> v{symbol(a[2])};
             for (Ex e : all_vars({a[0], a[1]}))
                 if (e != a[2]) v.push_back(e);
             Polys P(v);
             return val(P.F.back(resultant(P.get(a[0]), P.get(a[1]), 0)));
         }}},
        {"discriminant", {2, 2, "discriminant(f, x)", [](const Args& a) {
             std::vector<Ex> v{symbol(a[1])};
             for (Ex e : all_vars({a[0]}))
                 if (e != a[1]) v.push_back(e);
             Polys P(v);
             return val(P.F.back(discriminant(P.get(a[0]), 0)));
         }}},
        {"groebner", {2, 3, "groebner([f, ..], [x, ..] [, lex | grlex | grevlex])", [](const Args& a) { return c_groebner(a, false); }}},
        {"member", {3, 4, "member(f, [g, ..], [x, ..] [, order])", [](const Args& a) { return c_groebner(a, true); }}},
        {"eliminate", {3, 3, "eliminate([f, ..], [drop, ..], [keep, ..])", c_eliminate}},
        {"realroots", {1, 2, "realroots(f [, x])", c_roots}},
        {"det", {1, 1, "det(M)", [](const Args& a) { return c_matrix("det", a); }}},
        {"hnf", {1, 1, "hnf(M)", [](const Args& a) { return c_matrix("hnf", a); }}},
        {"snf", {1, 1, "snf(M)", [](const Args& a) { return c_matrix("snf", a); }}},
        {"lll", {1, 1, "lll(M)", [](const Args& a) { return c_matrix("lll", a); }}},
        {"charpoly", {1, 1, "charpoly(M)", [](const Args& a) { return c_matrix("charpoly", a); }}},
        {"isprime", {1, 1, "isprime(n)", [](const Args& a) { return val(sym(is_prime_bpsw(int_arg(a[0], "argument")) ? "true" : "false")); }}},
        {"prove_prime", {1, 1, "prove_prime(n)", c_prove}},
        {"nextprime", {1, 1, "nextprime(n)", [](const Args& a) { return val(I(next_prime(int_arg(a[0], "argument")))); }}},
        {"powmod", {3, 3, "powmod(a, e, m)", [](const Args& a) { return val(I(powmod(int_arg(a[0], "base"), int_arg(a[1], "exponent"), int_arg(a[2], "modulus")))); }}},
        {"phi", {1, 1, "phi(n)", [](const Args& a) { return val(I(euler_phi(int_arg(a[0], "argument")))); }}},
        {"sieve", {1, 1, "sieve(n)", c_sieve}},
        {"dlog", {3, 3, "dlog(g, h, p)", c_dlog}},
        {"subs", {3, 3, "subs(e, x, value)", [](const Args& a) { return val(subs(a[0], symbol(a[1]), a[2])); }}},
        {"latex", {1, 1, "latex(e)", [](const Args& a) {
             Answer r = val(a[0]);
             r.plain = latex(a[0]);
             return r;
         }}},
        {"N", {1, 2, "N(e [, digits])", [](const Args& a) {
             i64 d = a.size() > 1 ? int_arg(a[1], "digits").to_i64() : 20;
             if (d < 1 || d > 20000) throw MathError("digits must lie between 1 and 20000");
             i64 want = static_cast<i64>(static_cast<double>(d) * 3.33) + 8;
             Answer r;
             r.value = a[0];
             for (i64 p = want + 24;; p = p * 2) {
                 Ball b = eval_ball(a[0], p);
                 i64 err = b.r.is_zero() ? -(i64(1) << 40) : b.r.e + std::bit_width(b.r.m);
                 if (b.top() - err >= want || p > want * 16) {
                     r.plain = b.str(static_cast<int>(d));
                     break;
                 }
             }
             return r;
         }}},
    };
    return c;
}
}  // namespace

std::string Answer::text_out() const { return !plain.empty() ? plain : value ? text(value) : ""; }
std::string Answer::latex_out() const { return value ? latex(value) : plain; }
const char* Session::help() {
    static std::string s;
    if (s.empty()) {
        s = "name := expression     bind a name\n";
        for (auto& [n, c] : commands()) s += std::string(c.usage) + "\n";
    }
    return s.c_str();
}
Answer Session::eval(const std::string& st) {
    std::string s = st;
    std::size_t as = s.find(":=");
    Ex name = nullptr;
    if (as != std::string::npos) {
        name = symbol(parse_expr(s.substr(0, as)));
        s = s.substr(as + 2);
    }
    Ex e = parse_expr(s);
    // A command may appear anywhere; inner ones are evaluated first and only the outermost keeps its certificate.
    std::function<Answer(Ex)> go = [&](Ex x) -> Answer {
        auto it = vars_.find(x);
        if (it != vars_.end()) return val(it->second);
        if (x->a.empty()) return val(x);
        std::vector<Ex> v;
        for (Ex a : x->a) v.push_back(go(a).value);
        if (x->k == K::Fn) {
            auto c = commands().find(x->s);
            if (c != commands().end()) {
                if (v.size() < c->second.lo || v.size() > c->second.hi) throw MathError(std::string("usage: ") + c->second.usage);
                return c->second.f(v);
            }
            return val(fn(x->s, v));
        }
        return val(x->k == K::Add ? add(v) : x->k == K::Mul ? mul(v) : pow(v[0], v[1]));
    };
    Answer r = go(e);
    if (name) vars_[name] = r.value;
    return r;
}
}  // namespace ab
