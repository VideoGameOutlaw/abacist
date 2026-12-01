// Property tests with known truths: round trips, independent recomputation, planted factorisations.
#include <cstdlib>
#include <functional>
#include <iostream>

#include "calc/calculus.hpp"
#include "calc/tower.hpp"
#include "linalg/linalg.hpp"
#include "nt/nt.hpp"
#include "poly/fp.hpp"
#include "poly/groebner.hpp"
using namespace ab;

static int checks = 0, failures = 0;
#define CHECK(c)                                                             \
    do {                                                                     \
        ++checks;                                                            \
        if (!(c)) {                                                          \
            ++failures;                                                      \
            std::cout << "FAIL " << __LINE__ << ": " #c << std::endl;        \
        }                                                                    \
    } while (0)

static Rng R(99);
static ZPoly rz(int d, int bits) {
    ZPoly f;
    for (int i = 0; i <= d; ++i) {
        BigInt x = R.bits(static_cast<std::size_t>(bits));
        f.c.push_back(R.next() & 1 ? x : -x);
    }
    if (f.c.back().is_zero()) f.c.back() = BigInt(1);
    return f;
}
static MPoly rm(int nv, int d, int terms) {
    MPoly f;
    for (int i = 0; i < terms; ++i) {
        Mono m;
        int left = static_cast<int>(R.below(static_cast<u64>(d) + 1));
        for (int v = 0; v < nv; ++v) {
            int k = static_cast<int>(R.below(static_cast<u64>(left) + 1));
            m.e[static_cast<std::size_t>(v)] = static_cast<u16>(k);
            left -= k;
        }
        f = f + MPoly::term(m, Rational(static_cast<i64>(R.below(19)) - 9));
    }
    return f;
}
static void integers() {
    for (int b : {20, 40, 64, 80, 100, 120, 140}) {
        BigInt p = next_prime(R.bits(static_cast<std::size_t>(b / 2))), q = next_prime(R.bits(static_cast<std::size_t>(b / 2)) + BigInt(5));
        BigInt n = p * q * BigInt(12);
        BigInt prod(1);
        for (auto& [f, e] : factor(n)) {
            CHECK(is_prime_bpsw(f));
            prod *= pow(f, e);
        }
        CHECK(prod == n);
    }
    // strong pseudoprimes to several bases and Carmichael numbers
    for (const char* s : {"3215031751", "3474749660383", "341550071728321", "3825123056546413051", "318665857834031151167461", "561", "1105", "294409", "56052361"})
        CHECK(!is_prime_bpsw(BigInt(s)));
    CHECK(is_prime_bpsw((BigInt(1) << 521) - BigInt(1)));
    for (u64 n = 0; n < 20000; ++n) {
        bool pr = n > 1;
        for (u64 d = 2; d * d <= n; ++d)
            if (n % d == 0) pr = false;
        CHECK(is_prime64(n) == pr);
        if (n > 40 && n % 2 && n % 3) CHECK((strong_probable_prime(BigInt(n), BigInt(2)) && strong_lucas(BigInt(n))) == pr);
    }
    for (int b : {50, 90, 130, 200}) {
        BigInt p = next_prime(R.bits(static_cast<std::size_t>(b)));
        auto c = prove_prime(p);
        CHECK(c && check_cert(*c));
        auto bad = *c;
        bad.n = p + BigInt(2);
        CHECK(!check_cert(bad));
        bad = *c;  // too little of n - 1 factored proves nothing
        bad.wit.resize(bad.wit.size() > 1 ? 1 : 0);
        if (p.bits() > 60 && (bad.wit.empty() || bad.wit[0].q.bits() * 3 < p.bits())) CHECK(!check_cert(bad));
    }
    for (int i = 0; i < 12; ++i) {
        BigInt p = next_prime(R.bits(45)), x = R.below(p - BigInt(1));
        BigInt g(2), h = powmod(g, x, p);
        auto r = dlog(g, h, p);
        CHECK(r && powmod(g, *r, p) == h);
    }
}
static void univariate() {
    for (int it = 0; it < 150; ++it) {
        ZPoly f(BigInt(1));
        int k = 1 + static_cast<int>(R.below(5)), n = 0;
        for (int i = 0; i < k; ++i) {
            int deg = 1 + static_cast<int>(R.below(6));
            ZPoly g = rz(deg, 1 + static_cast<int>(R.below(20)));
            n += g.deg() > 0;
            f = f * g;
        }
        auto r = zfactor(f);
        ZPoly p(r.content);
        int c = 0;
        for (auto& [g, m] : r.f) {
            for (int i = 0; i < m; ++i) p = p * g;
            c += m;
        }
        CHECK(p == f);
        CHECK(c >= n);
        ZPoly a = rz(3, 8), b = rz(4, 8), g = rz(5, 8);
        ZPoly h = zgcd(zmul(a, g), zmul(b, g)), q;
        CHECK(zdivides(h, primitive(g), q));
        ZPoly u = rz(60, 100), v = rz(70, 130);
        CHECK(zmul(u, v) == u * v);
    }
    // Swinnerton-Dyer polynomial of degree 32: irreducible, 16 local factors, needs the lattice
    QPoly sd(std::vector<Rational>{Rational(0), Rational(1)}), x = sd;
    QPoly sd16;
    for (int p : {2, 3, 5, 7, 11}) {
        if (p == 11) sd16 = sd;
        QPoly A, B, a(Rational(1)), b;
        for (int i = 0; i <= sd.deg(); ++i) {
            A = A + a.scale(sd.at(i));
            B = B + b.scale(sd.at(i));
            QPoly na = a * x + b.scale(Rational(p)), nb = b * x + a;
            a = na;
            b = nb;
        }
        sd = A * A - (B * B).scale(Rational(p));
    }
    zfactor_stats = {};
    CHECK(zfactor(to_z(sd)).f.size() == 1);
    CHECK(zfactor_stats.van_hoeij >= 1 && zfactor_stats.local_factors == 16);
    // two irreducible factors of degree 16 with 16 local factors in all
    auto two = zfactor(to_z(sd16 * compose(sd16, QPoly(std::vector<Rational>{Rational(1), Rational(1)}))));
    CHECK(two.f.size() == 2 && two.f[0].first.deg() == 16 && zfactor_stats.van_hoeij >= 2);
    for (int n : {24, 60, 105}) {  // x^n - 1 has one factor per divisor
        ZPoly f;
        f.c.resize(static_cast<std::size_t>(n) + 1);
        f.c[0] = BigInt(-1);
        f.c[static_cast<std::size_t>(n)] = BigInt(1);
        std::size_t d = 0;
        for (int i = 1; i <= n; ++i) d += n % i == 0;
        CHECK(zfactor(f).f.size() == d);
    }
    for (u64 p : {2ull, 3ull, 7ull, 101ull, 1000003ull}) {
        Fp F{p};
        for (int it = 0; it < 60; ++it) {
            FpPoly f{{1}};
            for (int k = 0; k < 3; ++k) {
                FpPoly g;
                for (u64 i = 0; i < 1 + R.below(5); ++i) g.c.push_back(R.below(p));
                g.c.push_back(1);
                for (u64 m = 0; m <= R.below(3); ++m) f = F.mul(f, g);
            }
            FpPoly q{{1}};
            for (auto& [g, m] : F.factor(f, R)) {
                CHECK(F.factor_sqfree(g, R).size() == 1);
                for (int i = 0; i < m; ++i) q = F.mul(q, g);
            }
            CHECK(q == f);
        }
    }
    for (int it = 0; it < 150; ++it) {
        int deg = 2 + static_cast<int>(R.below(12));
        ZPoly f = rz(deg, 1 + static_cast<int>(R.below(12))), sf(BigInt(1));
        if (it % 3 == 0) f = f * rz(2, 3) * rz(2, 3);
        for (auto& [g, m] : zsqfree(f)) sf = sf * g;
        if (sf.deg() < 1) continue;
        auto rr = real_roots(f);
        Rational big(BigInt(1) << 200);
        CHECK(sturm_count(sf, -big, big) == static_cast<int>(rr.size()));
        for (auto& r : rr) CHECK(r.lo == r.hi || sturm_count(sf, r.lo, r.hi) == 1);
    }
    NFCtx k{QPoly(std::vector<Rational>{Rational(-2), Rational(0), Rational(1)})};
    auto nf = nf_factor(NFPoly(std::vector<NF>{NF(1), NF(0), NF(0), NF(0), NF(1)}), k);  // x^4 + 1 over Q(sqrt 2)
    CHECK(nf.size() == 2);
    NFPoly prod(NF(1));
    for (auto& [g, m] : nf) prod = prod * g;
    CHECK(prod == NFPoly(std::vector<NF>{NF(1), NF(0), NF(0), NF(0), NF(1)}));
}
static void multivariate() {
    for (int it = 0; it < 150; ++it) {
        MPoly g = rm(3, 3, 4), a = rm(3, 3, 4), b = rm(3, 3, 4);
        if (g.is_zero() || a.is_zero() || b.is_zero()) continue;
        MPoly h = gcd(a * g, b * g), q;
        CHECK(MPoly::divides(h, primitive(g), q));
        CHECK(MPoly::divides(a * g, h, q) && MPoly::divides(b * g, h, q));
        CHECK(gcd(a * g / h, b * g / h).is_const());
        MFactors f = factor(a * b * g);
        MPoly p(f.content);
        int c = 0, want = !a.is_const() + !b.is_const() + !g.is_const();
        for (auto& [u, m] : f.f) {
            p = p * pow(u, static_cast<unsigned>(m));
            c += m;
        }
        CHECK(p == a * b * g);
        CHECK(c >= want);
        // the resultant vanishes exactly when there is a common factor
        if (g.deg(0) > 0) CHECK(resultant(a * g, b * g, 0).is_zero());
        else if (a.deg(0) > 0 && b.deg(0) > 0) CHECK(resultant(a, b, 0).is_zero() == (gcd(a, b).deg(0) > 0));
    }
    for (int it = 0; it < 25; ++it) {
        std::vector<MPoly> F{rm(3, 2, 3), rm(3, 2, 3), rm(3, 2, 3)};
        bool z = false;
        for (auto& f : F) z |= f.is_zero();
        if (z) continue;
        for (auto kind : {MonoOrder::lex, MonoOrder::grlex, MonoOrder::grevlex}) {
            MonoOrder o;
            o.kind = kind;
            o.nv = 3;
            auto r = groebner_q(F, o);
            for (std::size_t i = 0; i < r.basis.size(); ++i) {
                MPoly s;
                for (std::size_t j = 0; j < 3; ++j) s = s + r.cof[i][j] * F[j];
                CHECK(s == r.basis[i]);
                for (std::size_t j = 0; j < i; ++j) CHECK(normal_form(spoly(r.basis[i], r.basis[j], o), r.basis, o).is_zero());
            }
        }
    }
}
static void linear() {
    for (int it = 0; it < 60; ++it) {
        std::size_t n = 1 + R.below(6);
        ZMat a(n, std::vector<BigInt>(n));
        for (auto& r : a)
            for (auto& x : r) x = BigInt(static_cast<i64>(R.below(41)) - 20);
        // determinant by Leibniz expansion over permutations
        std::vector<std::size_t> p(n);
        for (std::size_t i = 0; i < n; ++i) p[i] = i;
        BigInt d;
        do {
            BigInt t(1);
            int inv = 0;
            for (std::size_t i = 0; i < n; ++i) {
                t *= a[i][p[i]];
                for (std::size_t j = 0; j < i; ++j) inv += p[j] > p[i];
            }
            d += inv % 2 ? -t : t;
        } while (std::next_permutation(p.begin(), p.end()));
        CHECK(det(a) == d);
        auto c = charpoly(a);
        CHECK((n % 2 ? -c[0] : c[0]) == d);
        // Cayley-Hamilton
        ZMat pw = identity(n), s(n, std::vector<BigInt>(n));
        for (auto& k : c) {
            for (std::size_t i = 0; i < n; ++i)
                for (std::size_t j = 0; j < n; ++j) s[i][j] += k * pw[i][j];
            pw = matmul(pw, a);
        }
        CHECK(s == ZMat(n, std::vector<BigInt>(n)));
        ZMat u, v, sm, h = hnf(a, &u);
        CHECK(matmul(u, a) == h && det(u).is_unit());
        snf(a, sm, u, v);
        CHECK(matmul(matmul(u, a), v) == sm && det(u).is_unit() && det(v).is_unit());
        if (!d.is_zero()) {
            ZMat b = a;
            lll(b, &u);
            CHECK(matmul(u, a) == b && det(u).is_unit());
        }
    }
}
// Risch: the derivative of a random element of a random tower must integrate, and the answer must verify.
static void risch() {
    Ex x = sym("x");
    std::vector<Ex> base{x, log_(x), exp_(x), log_(add(x, num(1))), exp_(pow(x, num(2))), exp_(div(num(1), x)), log_(log_(x)), exp_(exp_(x))};
    int unknown = 0;
    for (int it = 0; it < 220; ++it) {
        std::size_t k = 1 + R.below(2);
        std::vector<Ex> g{x};
        for (std::size_t i = 0; i < k; ++i) g.push_back(base[R.below(base.size())]);
        auto poly = [&](int terms) {
            std::vector<Ex> s;
            for (int i = 0; i < terms; ++i) {
                std::vector<Ex> m{num(static_cast<i64>(R.below(9)) - 4)};
                for (Ex y : g) m.push_back(pow(y, num(static_cast<i64>(R.below(3)))));
                s.push_back(mul(m));
            }
            return add(s);
        };
        Ex F = poly(3), d = poly(2);
        if (it % 2 && !is_zero(d)) F = div(F, d);
        if (it % 3 == 0 && !is_zero(d)) F = add(F, log_(d));
        Ex f;
        try {
            f = diff(F, x);
            if (zero_test(f)) continue;
        } catch (const MathError&) {
            continue;
        }
        Integral r = integrate(f, x);
        if (r.st == Integral::unknown) {
            ++unknown;
            std::cout << "  undecided: d/dx " << text(F) << ": " << r.reason << std::endl;
            continue;
        }
        if (r.st == Integral::nonelementary) std::cout << "wrong verdict for d/dx " << text(F) << ": " << r.reason << std::endl;
        CHECK(r.st == Integral::elementary);
        CHECK(r.st != Integral::elementary || zero_test(sub(diff(r.F, x), f)));
    }
    std::cout << "  risch: undecided " << unknown << " of 220" << std::endl;
    CHECK(unknown < 40);
    // y' + f y = g over Q(x) with a planted rational solution; integer residues of f need weak normalisation
    for (int it = 0; it < 120; ++it) {
        Field F({x});
        Tower T(F, x);
        T.build(RatFunc(MPoly::var(0)));
        auto rf = [&](int terms) {
            MPoly n = rm(1, 3, terms), d = rm(1, 2, 2);
            return d.is_zero() ? RatFunc(n) : RatFunc(n, d);
        };
        RatFunc y = rf(3), f = it % 2 ? rf(2) : RatFunc(static_cast<i64>(R.below(4)) + 1) / RatFunc(MPoly::var(0) - MPoly(static_cast<i64>(R.below(3)))) + RatFunc(rm(1, 2, 2));
        if (it % 4 == 0) y = y * RatFunc(MPoly::var(0) - MPoly(static_cast<i64>(R.below(3)))).inv();
        RatFunc g = T.D(y) + f * y;
        auto s = T.rde(f, g, 0);
        CHECK(s && F.zero(T.D(*s) + f * *s - g));
    }
    // numeric quadrature, independent of all symbolic machinery
    struct Q {
        const char* f;
        double a, b;
    };
    for (Q q : {Q{"1/(x^3+1)", 0, 2}, Q{"1/(x^4-16)", 3, 5}, Q{"x^2*log(x)^2", 1, 3}, Q{"exp(x)*sin(x)", 0, 2}, Q{"exp(x)/(exp(x)+1)", -1, 2},
                Q{"(x^4-3*x^2+6)/(x^6-5*x^4+5*x^2+4)", -2, 3}, Q{"1/(x*log(x))", 2, 5}, Q{"cos(x)^3*sin(x)^2", 0, 1}, Q{"1/(2+cos(x))", 0, 3},
                Q{"x*exp(x)/(x+1)^2", 0, 2}, Q{"1/(exp(x)+exp(-x))", -1, 1}, Q{"x^3*exp(x)", 0, 1}}) {
        Ex f = parse_expr(q.f);
        Integral r = integrate(f, x);
        CHECK(r.st == Integral::elementary);
        if (r.st != Integral::elementary) continue;
        double num_ = quadrature(f, x, q.a, q.b), sy = eval_double(r.F, {{x, q.b}}) - eval_double(r.F, {{x, q.a}});
        if (!(std::fabs(num_ - sy) < 1e-7)) std::cout << q.f << " " << num_ << " " << sy << std::endl;
        CHECK(std::fabs(num_ - sy) < 1e-7);
    }
}
static void limits() {
    // compared with the function's own value near the limit point
    Ex x = sym("x");
    struct L {
        const char *f, *a;
        double at, tol;
    };
    for (L l : {L{"sin(x)/x", "0", 1e-4, 1e-6}, L{"(1+1/x)^x", "oo", 1e6, 1e-5}, L{"(exp(x)-1-x)/x^2", "0", 1e-4, 1e-3}, L{"x*(sqrt(x^2+1)-x)", "oo", 1e3, 1e-5},
                L{"(tan(x)-sin(x))/x^3", "0", 1e-3, 1e-5}, L{"exp(x+exp(-x))-exp(x)", "oo", 15, 1e-5}, L{"(cos(x)-1)/x^2", "0", 1e-3, 1e-6},
                L{"x^(1/x)", "oo", 1e7, 1e-4}, L{"(1-cos(x))^2/x^4", "0", 1e-2, 1e-3}, L{"log(1+x)/x", "0", 1e-6, 1e-5}, L{"atan(x)", "oo", 1e7, 1e-6},
                L{"(x+1)/(2*x-3)", "oo", 1e8, 1e-6}, L{"(2^x-1)/x", "0", 1e-6, 1e-5}, L{"(sin(x)-x)/x^3", "0", 1e-2, 1e-5}}) {
        Ex f = parse_expr(l.f), r = limit(f, x, parse_expr(l.a), Side::plus);
        CHECK(std::fabs(eval_double(r, {}) - eval_double(f, {{x, l.at}})) < l.tol);
    }
    // Taylor coefficients against repeated differentiation
    for (const char* s : {"exp(sin(x))", "1/(1-x-x^2)", "tan(x)", "sqrt(1+x)", "log(1+x)*exp(x)", "atan(x)", "cos(x)^3"}) {
        Ex f = parse_expr(s), d = f, t = series_at(f, x, num(0), 6);
        for (int k = 0; k < 6; ++k) {
            Ex c = subs(d, x, num(0)), dt = t;
            for (int j = 0; j < k; ++j) dt = diff(dt, x);
            CHECK(zero_test(sub(c, subs(dt, x, num(0)))));
            d = diff(d, x);
        }
    }
}
int main(int argc, char** argv) {
    struct G {
        const char* n;
        void (*f)();
    };
    for (G g : {G{"integers", integers}, G{"univariate", univariate}, G{"multivariate", multivariate}, G{"linear", linear}, G{"limits", limits}, G{"risch", risch}}) {
        if (argc > 1 && std::string(argv[1]) != g.n) continue;
        int f0 = failures, c0 = checks;
        try {
            g.f();
        } catch (const std::exception& e) {
            ++failures;
            std::cout << "EXCEPTION " << e.what() << std::endl;
        }
        std::cout << g.n << ": " << checks - c0 << " checks, " << failures - f0 << " failures" << std::endl;
    }
    return failures != 0;
}
