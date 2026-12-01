// Factorisation in Z[x]: Cantor-Zassenhaus modulo a prime, quadratic Hensel lifting, subset
// recombination for few local factors and van Hoeij's knapsack lattice (CLD form) for many.
#include <set>

#include "linalg/linalg.hpp"
#include "nt/nt.hpp"
#include "poly/fp.hpp"

namespace ab {
thread_local ZFactorStats zfactor_stats;
namespace {
ZPoly pmod(ZPoly a, const BigInt& m) {
    for (auto& x : a.c) x = mod(x, m);
    a.trim();
    return a;
}
ZPoly psmod(ZPoly a, const BigInt& m) {
    for (auto& x : a.c) x = smod(x, m);
    a.trim();
    return a;
}
// Division by a monic polynomial modulo m.
void mdivrem(const ZPoly& a, const ZPoly& b, const BigInt& m, ZPoly& q, ZPoly& r) {
    ZPoly rr = a;
    q = ZPoly();
    int db = b.deg();
    if (rr.deg() >= db) q.c.resize(static_cast<std::size_t>(rr.deg() - db + 1));
    for (int i = rr.deg(); i >= db; --i) {
        BigInt k = mod(rr.c[static_cast<std::size_t>(i)], m);
        std::size_t off = static_cast<std::size_t>(i - db);
        if (!k.is_zero())
            for (std::size_t j = 0; j < b.c.size(); ++j) rr.c[off + j] -= k * b.c[j];
        q.c[off] = std::move(k);
    }
    if (static_cast<int>(rr.c.size()) > db) rr.c.resize(static_cast<std::size_t>(std::max(db, 0)));
    r = pmod(rr, m);
    q.trim();
}
ZPoly from_fp(const FpPoly& f) {
    ZPoly z;
    for (u64 x : f.c) z.c.push_back(BigInt(x));
    return z;
}
// Lift f = prod g_i (all monic) from mod p to mod p^(2^steps).
void hensel(const ZPoly& f, const std::vector<FpPoly>& g, std::size_t lo, std::size_t hi, u64 p, int steps,
            std::vector<ZPoly>& out) {
    if (hi - lo == 1) {
        out.push_back(f);
        return;
    }
    Fp F{p};
    std::size_t mid = (lo + hi) / 2;
    FpPoly a{{1}}, b{{1}}, sf, tf;
    for (std::size_t i = lo; i < mid; ++i) a = F.mul(a, g[i]);
    for (std::size_t i = mid; i < hi; ++i) b = F.mul(b, g[i]);
    F.xgcd(a, b, sf, tf);
    ZPoly G = from_fp(a), H = from_fp(b), s = from_fp(sf), t = from_fp(tf), q, r;
    BigInt m(p);
    for (int k = 0; k < steps; ++k) {
        m = m * m;
        ZPoly e = pmod(f - zmul(G, H), m);
        mdivrem(pmod(zmul(s, e), m), H, m, q, r);
        ZPoly G2 = pmod(G + zmul(t, e) + zmul(q, G), m), H2 = pmod(H + r, m);
        G = G2;
        H = H2;
        if (k + 1 < steps) {
            ZPoly d = pmod(zmul(s, G) + zmul(t, H) - ZPoly(BigInt(1)), m);
            mdivrem(pmod(zmul(s, d), m), H, m, q, r);
            s = pmod(s - r, m);
            t = pmod(t - zmul(t, d) - zmul(q, G), m);
        }
    }
    hensel(G, g, lo, mid, p, steps, out);
    hensel(H, g, mid, hi, p, steps, out);
}
BigInt norm1(const ZPoly& f) {
    BigInt s;
    for (auto& x : f.c) s += x.abs();
    return s;
}
// Coefficient bound for f h'/h over all factors h of f (h in Z[x]).
BigInt cld_bound(const ZPoly& f, std::size_t j) {
    // For every r > 0 each root a satisfies |a| <= r or |a| >= r; bound [x^j] f/(x-a) both ways.
    BigInt best;
    bool have = false;
    for (int lr = -6; lr <= 12; ++lr) {
        // r = 2^lr; terms |f_i| r^(i-j-1), rounded up
        BigInt lowsum, hisum;
        for (std::size_t i = 0; i < f.c.size(); ++i) {
            i64 e = static_cast<i64>(lr) * (static_cast<i64>(i) - static_cast<i64>(j) - 1);
            BigInt v = f.c[i].abs();
            v = e >= 0 ? v << static_cast<std::size_t>(e) : (v >> static_cast<std::size_t>(-e)) + BigInt(1);
            (i <= j ? lowsum : hisum) += v;
        }
        BigInt b = std::max(lowsum, hisum);
        if (!have || b < best) best = b;
        have = true;
    }
    return best * BigInt(f.deg());
}

// Recombination. Returns the irreducible factors or an empty vector if more precision is needed.
std::vector<ZPoly> zassenhaus(ZPoly f, std::vector<ZPoly> g, const BigInt& P) {
    std::vector<ZPoly> out;
    std::size_t k = 1;
    while (2 * k <= g.size()) {
        std::vector<std::size_t> s(k);
        for (std::size_t i = 0; i < k; ++i) s[i] = i;
        bool hit = false;
        for (;;) {
            // quick constant-term test
            BigInt c = f.lc();
            for (auto i : s) c = mod(c * g[i].at(0), P);
            c = smod(c, P);
            BigInt target = f.lc() * f.at(0);
            if (c.is_zero() ? target.is_zero() : (target % c).is_zero()) {
                ZPoly h(f.lc()), q;
                for (auto i : s) h = pmod(zmul(h, g[i]), P);
                h = primitive(psmod(h, P));
                if (zdivides(f, h, q)) {
                    out.push_back(h);
                    f = primitive(q);
                    std::vector<ZPoly> rest;
                    for (std::size_t i = 0; i < g.size(); ++i)
                        if (std::find(s.begin(), s.end(), i) == s.end()) rest.push_back(g[i]);
                    g = std::move(rest);
                    hit = true;
                    break;
                }
            }
            std::size_t i = k;
            while (i > 0 && s[i - 1] == g.size() - k + i - 1) --i;
            if (i == 0) break;
            ++s[i - 1];
            for (std::size_t j = i; j < k; ++j) s[j] = s[j - 1] + 1;
        }
        if (!hit) ++k;
    }
    if (f.deg() > 0) out.push_back(f);
    return out;
}
std::vector<ZPoly> van_hoeij(const ZPoly& f, const std::vector<ZPoly>& g, const BigInt& P) {
    std::size_t r = g.size(), n = static_cast<std::size_t>(f.deg());
    std::vector<ZPoly> cld(r);
    for (std::size_t i = 0; i < r; ++i) {
        ZPoly q, rem;
        // f/g_i mod P: monic g_i
        mdivrem(pmod(f, P), g[i], P, q, rem);
        cld[i] = psmod(zmul(q, g[i].diff()), P);
    }
    ZMat M = identity(r);
    BigInt C(static_cast<u64>(r));
    std::vector<std::size_t> order;
    for (std::size_t a = 0, b = n - 1; a <= b; ++a, --b) {
        order.push_back(b);
        if (a != b) order.push_back(a);
        if (b == 0) break;
    }
    for (std::size_t j : order) {
        BigInt B = cld_bound(f, j);
        std::size_t s = B.bits();
        if (P.bits() < s + 10) continue;
        BigInt Pm = P >> s;
        std::size_t k = M.size();
        ZMat L(k + 1, std::vector<BigInt>(r + 1));
        for (std::size_t i = 0; i < k; ++i) {
            BigInt v;
            for (std::size_t t = 0; t < r; ++t) {
                L[i][t] = M[i][t] * C;
                v += M[i][t] * cld[t].at(static_cast<int>(j));
            }
            L[i][r] = smod(v, P) >> s;
        }
        L[k][r] = Pm;
        // put the modulus row first: the lattice basis is then already near-triangular
        std::swap(L[0], L[k]);
        std::vector<Rational> gso;
        lll(L, nullptr, &gso);
        // A 0/1 vector has |entries| <= C in r places; the data column is at most 1 plus rounding,
        // each reduced row adding at most 1 and the truncated modulus at most r + 1.
        BigInt e = BigInt(static_cast<u64>(2 * r + 4));
        Rational bound(C * C * BigInt(static_cast<u64>(r)) + e * e);
        std::size_t keep = L.size();
        while (keep > 0 && gso[keep - 1] > bound) --keep;
        if (keep == 0) return {};
        // project to the first r columns and drop dependencies
        ZMat N;
        for (std::size_t i = 0; i < keep; ++i) {
            std::vector<BigInt> row(r);
            for (std::size_t t = 0; t < r; ++t) row[t] = L[i][t] / C;
            N.push_back(row);
        }
        ZMat h = hnf(N);
        M.clear();
        for (auto& row : h) {
            bool z = true;
            for (auto& x : row) z &= x.is_zero();
            if (!z) M.push_back(row);
        }
        if (M.size() == 1) return {f};
        // reduced row echelon form must be a 0/1 partition matrix
        QMat Q;
        for (auto& row : M) {
            std::vector<Rational> q;
            for (auto& x : row) q.push_back(Rational(x));
            Q.push_back(q);
        }
        rref(Q);
        bool part = true;
        for (std::size_t t = 0; t < r && part; ++t) {
            int ones = 0;
            for (auto& row : Q) {
                if (row[t].is_zero()) continue;
                if (row[t].is_one())
                    ++ones;
                else
                    part = false;
            }
            part &= ones == 1;
        }
        if (part) {
            std::vector<ZPoly> out;
            ZPoly rest = f;
            bool ok = true;
            for (auto& row : Q) {
                ZPoly h2(f.lc()), q;
                for (std::size_t t = 0; t < r; ++t)
                    if (!row[t].is_zero()) h2 = pmod(zmul(h2, g[t]), P);
                h2 = primitive(psmod(h2, P));
                if (!zdivides(rest, h2, q)) {
                    ok = false;
                    break;
                }
                out.push_back(h2);
                rest = q;
            }
            if (ok && rest.deg() == 0) return out;
        }
        lll(M);
    }
    return {};
}
}  // namespace

std::vector<ZPoly> zfactor_sqfree(const ZPoly& f0) {
    ZPoly f = primitive(f0);
    int n = f.deg();
    if (n <= 1) return n == 1 ? std::vector<ZPoly>{f} : std::vector<ZPoly>{};
    if (f.c[0].is_zero()) {
        ZPoly x(std::vector<BigInt>{BigInt(0), BigInt(1)}), q;
        zdivides(f, x, q);
        auto v = zfactor_sqfree(q);
        v.push_back(x);
        return v;
    }
    Rng R(17);
    std::vector<FpPoly> best;
    u64 bp = 0;
    std::vector<char> possible(static_cast<std::size_t>(n) + 1, 1);
    int good = 0;
    for (std::size_t i = 1; i < small_primes().size() && good < 9; ++i) {
        u64 p = small_primes()[i];
        if (f.lc().mod_u64(p) == 0) continue;
        Fp F{p};
        FpPoly g = F.monic(F.from(f));
        if (F.gcd(g, F.diff(g)).deg() > 0) continue;
        ++good;
        auto fs = F.factor_sqfree(g, R);
        std::vector<char> sums(static_cast<std::size_t>(n) + 1, 0);
        sums[0] = 1;
        for (auto& h : fs)
            for (int d = n; d >= h.deg(); --d) sums[static_cast<std::size_t>(d)] |= sums[static_cast<std::size_t>(d - h.deg())];
        int left = 0;
        for (int d = 1; d < n; ++d) {
            possible[static_cast<std::size_t>(d)] &= sums[static_cast<std::size_t>(d)];
            left += possible[static_cast<std::size_t>(d)];
        }
        if (left == 0) return {f};
        if (!bp || fs.size() < best.size()) {
            best = fs;
            bp = p;
        }
        if (best.size() <= 3 && good >= 5) break;
    }
    if (best.size() == 1) return {f};
    zfactor_stats.local_factors = static_cast<int>(best.size());
    zfactor_stats.prime = bp;
    // Mignotte: factors of lc*f have coefficients below 2^n * |f|_1 * |lc|
    BigInt bound = (norm1(f) * f.lc()) << static_cast<std::size_t>(n + 1);
    bool lattice = best.size() > 11;
    std::size_t need = bound.bits() + 2;
    if (lattice) need += best.size() * 3 + 40;
    for (;;) {
        int steps = 0;
        BigInt P(bp);
        while (P.bits() < need) {
            P = P * P;
            ++steps;
        }
        ZPoly fm = f;
        BigInt li = invmod(f.lc(), P);
        for (auto& x : fm.c) x = mod(x * li, P);
        std::vector<ZPoly> lifted;
        hensel(fm, best, 0, best.size(), bp, steps, lifted);
        if (!lattice) return zassenhaus(f, lifted, P);
        zfactor_stats.van_hoeij++;
        auto v = van_hoeij(f, lifted, P);
        if (!v.empty()) return v;
        need = P.bits() * 2 - 1;
        if (need > 400000) return zassenhaus(f, lifted, P);
    }
}
ZFactors zfactor(const ZPoly& f) {
    ZFactors r;
    if (f.is_zero()) {
        r.content = BigInt();
        return r;
    }
    ZPoly p = primitive(f, &r.content);
    for (auto& [g, m] : zsqfree(p))
        for (auto& h : zfactor_sqfree(g)) r.f.emplace_back(h, m);
    std::sort(r.f.begin(), r.f.end(), [](auto& a, auto& b) {
        if (a.first.deg() != b.first.deg()) return a.first.deg() < b.first.deg();
        if (a.second != b.second) return a.second < b.second;
        for (int i = a.first.deg(); i >= 0; --i) {
            int c = cmp(a.first.at(i), b.first.at(i));
            if (c) return c < 0;
        }
        return false;
    });
    return r;
}
std::vector<u64> irreducibility_primes(const ZPoly& f, int tries) {
    int n = f.deg();
    std::vector<char> possible(static_cast<std::size_t>(n) + 1, 1);
    std::vector<u64> used;
    for (std::size_t i = 1; i < small_primes().size() && tries > 0; ++i) {
        u64 p = small_primes()[i];
        if (f.lc().mod_u64(p) == 0) continue;
        Fp F{p};
        FpPoly g = F.monic(F.from(f));
        if (F.gcd(g, F.diff(g)).deg() > 0) continue;
        --tries;
        std::vector<char> sums(static_cast<std::size_t>(n) + 1, 0);
        sums[0] = 1;
        for (auto& [h, d] : F.ddf(g))
            for (int k = h.deg() / d; k-- > 0;)
                for (int e = n; e >= d; --e) sums[static_cast<std::size_t>(e)] |= sums[static_cast<std::size_t>(e - d)];
        bool helped = false;
        int left = 0;
        for (int d = 1; d < n; ++d) {
            auto& q = possible[static_cast<std::size_t>(d)];
            if (q && !sums[static_cast<std::size_t>(d)]) {
                q = 0;
                helped = true;
            }
            left += q;
        }
        if (helped) used.push_back(p);
        if (left == 0) return used;
    }
    return n <= 1 ? used : std::vector<u64>{};
}
}  // namespace ab
