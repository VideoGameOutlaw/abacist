// Pollard rho, ECM, the factoring driver and discrete logarithms.
#include <algorithm>
#include <unordered_map>

#include "nt/nt.hpp"

namespace ab {
BigInt pollard_rho64(u64 n, u64 seed) {
    if (n % 2 == 0) return BigInt(2);
    BigInt root;
    if (is_square(BigInt(n), &root)) return root;
    Mont64 M;
    bool mont = n < (1ull << 63);
    if (mont) M = Mont64(n);
    Rng R(seed);
    for (;;) {
        u64 c = R.below(n - 1) + 1, y = R.below(n), x = y, ys = y, q = mont ? M.r1 : 1, g = 1;
        auto f = [&](u64 v) { return mont ? M.add(M.mul(v, v), c) : addmod(mulmod(v, v, n), c, n); };
        auto mul = [&](u64 a, u64 b) { return mont ? M.mul(a, b) : mulmod(a, b, n); };
        auto gcd64 = [](u64 a, u64 b) {
            while (b) {
                u64 t = a % b;
                a = b;
                b = t;
            }
            return a;
        };
        for (u64 r = 1; g == 1; r *= 2) {
            x = y;
            for (u64 i = 0; i < r; ++i) y = f(y);
            for (u64 k = 0; k < r && g == 1; k += 128) {
                ys = y;
                for (u64 i = 0; i < std::min<u64>(128, r - k); ++i) {
                    y = f(y);
                    u64 d = x > y ? x - y : y - x;
                    q = mul(q, d);
                }
                g = gcd64(q, n);
            }
        }
        if (g == n) {
            do {
                ys = f(ys);
                g = gcd64(x > ys ? x - ys : ys - x, n);
            } while (g == 1);
        }
        if (g != n) return BigInt(g);
    }
}

// Montgomery-curve ECM with Suyama's parametrisation; stage 2 is a baby-step giant-step over
// multiples of 210.
BigInt ecm(const BigInt& n, u64 B1, u64 B2, int curves, u64 seed) {
    if (!n.is_odd()) return BigInt(2);
    Mont M(n);
    Rng R(seed);
    std::vector<u32> primes;
    for (u32 p : small_primes())
        if (p <= std::max(B1, std::min<u64>(B2, 1u << 20))) primes.push_back(p);
    B2 = std::min<u64>(B2, (1u << 20) - 1);
    struct P {
        BigInt x, z;
    };
    for (int cv = 0; cv < curves; ++cv) {
        BigInt sg = BigInt(6) + R.below(BigInt(1) << 30);
        BigInt s = M.in(sg), five = M.in(BigInt(5)), u = M.sub(M.mul(s, s), five), v = M.mul(M.in(BigInt(4)), s);
        BigInt u3 = M.mul(M.mul(u, u), u), v3 = M.mul(M.mul(v, v), v);
        BigInt vmu = M.sub(v, u), num = M.mul(M.mul(M.mul(vmu, vmu), vmu), M.add(M.mul(M.in(BigInt(3)), u), v));
        BigInt den = M.mul(M.in(BigInt(16)), M.mul(u3, v));  // a24 = num/den
        BigInt g = gcd(M.out(den), n);
        if (!g.is_one()) {
            if (g != n) return g;
            continue;
        }
        BigInt a24 = M.mul(num, M.in(invmod(M.out(den), n)));
        P Q{u3, v3};
        auto dbl = [&](const P& p) {
            BigInt a = M.add(p.x, p.z), b = M.sub(p.x, p.z);
            a = M.mul(a, a);
            b = M.mul(b, b);
            BigInt c = M.sub(a, b);
            return P{M.mul(a, b), M.mul(c, M.add(b, M.mul(a24, c)))};
        };
        auto addp = [&](const P& p, const P& q, const P& d) {
            BigInt a = M.mul(M.add(p.x, p.z), M.sub(q.x, q.z)), b = M.mul(M.sub(p.x, p.z), M.add(q.x, q.z));
            BigInt t = M.add(a, b), w = M.sub(a, b);
            return P{M.mul(M.mul(t, t), d.z), M.mul(M.mul(w, w), d.x)};
        };
        auto ladder = [&](const P& p, u64 k) {
            if (k == 1) return p;
            P r0 = p, r1 = dbl(p);
            for (int i = 62 - std::countl_zero(k); i >= 0; --i) {
                if ((k >> i) & 1) {
                    r0 = addp(r0, r1, p);
                    r1 = dbl(r1);
                } else {
                    r1 = addp(r0, r1, p);
                    r0 = dbl(r0);
                }
            }
            return r0;
        };
        std::size_t i = 0;
        for (; i < primes.size() && primes[i] <= B1; ++i) {
            u64 q = primes[i], k = q;
            while (k * q <= B1) k *= q;
            Q = ladder(Q, k);
        }
        g = gcd(M.out(Q.z), n);
        if (!g.is_one()) {
            if (g != n) return g;
            continue;
        }
        constexpr u64 D = 210;
        std::vector<P> baby(D / 2 + 1);
        for (u64 j = 1; j <= D / 2; j += 2) baby[j] = ladder(Q, j);
        P step = ladder(Q, D);
        u64 c = B1 / D;
        if (c == 0) c = 1;
        P prev = c > 1 ? ladder(Q, (c - 1) * D) : P{M.one(), BigInt()}, cur = ladder(Q, c * D);
        BigInt acc = M.one();
        for (; i < primes.size() && primes[i] <= B2; ++i) {
            u64 q = primes[i];
            while (c * D + D / 2 < q) {
                P nx = c == 1 ? dbl(step) : addp(cur, step, prev);
                prev = cur;
                cur = nx;
                ++c;
            }
            u64 j = q > c * D ? q - c * D : c * D - q;
            if (j > D / 2 || j % 2 == 0) continue;
            const P& b = baby[j];
            acc = M.mul(acc, M.sub(M.mul(cur.x, b.z), M.mul(b.x, cur.z)));
        }
        g = gcd(M.out(acc), n);
        if (!g.is_one() && g != n) return g;
    }
    return BigInt(1);
}

namespace {
void factor_rec(const BigInt& n, std::vector<BigInt>& out) {
    if (n.is_one()) return;
    if (is_prime_bpsw(n)) {
        out.push_back(n);
        return;
    }
    if (n.fits_u64()) {
        BigInt f = pollard_rho64(n.low(), 7);
        factor_rec(f, out);
        factor_rec(n / f, out);
        return;
    }
    for (unsigned k = 2; k <= n.bits() / 16; ++k) {
        BigInt r = iroot(n, k);
        if (pow(r, k) == n) {
            std::vector<BigInt> sub;
            factor_rec(r, sub);
            for (auto& p : sub) out.insert(out.end(), k, p);
            return;
        }
    }
    BigInt f(1);
    if (n.bits() <= 100) {
        for (u64 s = 1; f.is_one(); ++s) f = ecm(n, 2000 * s, 100000 * s, 20, s);
    } else {
        std::size_t b = n.bits();
        f = ecm(n, 2000, 100000, 12, 1);
        if (f.is_one() && b > 170) f = ecm(n, 11000, 600000, 20, 2);
        if (f.is_one() && b > 210) f = ecm(n, 50000, 1000000, 40, 3);
        if (f.is_one() && b <= 300) f = siqs(n);
        for (u64 s = 4; f.is_one(); ++s) {
            if (s > 12) throw MathError("factoring effort limit reached for " + n.str());
            f = ecm(n, 250000, 1000000, 50, s);
        }
    }
    factor_rec(f, out);
    factor_rec(n / f, out);
}
}  // namespace

Factors factor(const BigInt& n0) {
    BigInt n = n0.abs();
    if (n.is_zero()) throw MathError("cannot factor zero");
    Factors r;
    for (u32 p : small_primes()) {
        if (p > 100000) break;
        if (n.size() == 1 && static_cast<u64>(p) * p > n.low()) break;
        unsigned e = 0;
        while (n.mod_u64(p) == 0) {
            n /= BigInt(p);
            ++e;
        }
        if (e) r.emplace_back(BigInt(p), e);
    }
    std::vector<BigInt> v;
    factor_rec(n, v);
    std::sort(v.begin(), v.end());
    for (auto& p : v) {
        if (!r.empty() && r.back().first == p)
            ++r.back().second;
        else
            r.emplace_back(p, 1);
    }
    return r;
}
BigInt euler_phi(const BigInt& n) {
    BigInt r(1);
    for (auto& [p, e] : factor(n)) r *= pow(p, e - 1) * (p - BigInt(1));
    return r;
}
BigInt order_mod(const BigInt& g, const BigInt& p, const Factors& group) {
    BigInt o = p - BigInt(1);
    for (auto& [q, e] : group)
        for (unsigned i = 0; i < e; ++i) {
            if (!powmod(g, o / q, p).is_one()) break;
            o /= q;
        }
    return o;
}
namespace {
// log of h to base g of prime order q
BigInt dlog_prime(const BigInt& g, const BigInt& h, const BigInt& q, const Mont& M) {
    if (q.bits() <= 40) {
        u64 m = isqrt(q).low() + 1;
        std::unordered_map<BigInt, u64> t;
        t.reserve(m);
        BigInt x = M.one();
        for (u64 j = 0; j < m; ++j) {
            t.emplace(x, j);
            x = M.mul(x, g);
        }
        BigInt s = M.in(invmod(M.out(x), M.modulus())), y = h;
        for (u64 i = 0; i <= m; ++i) {
            auto it = t.find(y);
            if (it != t.end()) return BigInt(i) * BigInt(m) + BigInt(it->second);
            y = M.mul(y, s);
        }
        throw MathError("no discrete logarithm");
    }
    if (q.bits() > 62) throw MathError("discrete logarithm: a prime factor of the group order exceeds 62 bits");
    // Pollard rho with a 32-way adding walk and distinguished points.
    Rng R(5);
    u64 ord = q.low();
    for (;;) {
        struct S {
            BigInt e;
            u64 a, b;
        };
        std::vector<S> step(32);
        for (auto& s : step) {
            s.a = R.below(ord);
            s.b = R.below(ord);
            s.e = M.mul(M.pow(g, BigInt(s.a)), M.pow(h, BigInt(s.b)));
        }
        int dbits = std::max(0, static_cast<int>(q.bits()) / 2 - 16);
        std::unordered_map<BigInt, std::pair<u64, u64>> seen;
        for (;;) {
            u64 a = R.below(ord), b = R.below(ord);
            BigInt x = M.mul(M.pow(g, BigInt(a)), M.pow(h, BigInt(b)));
            for (u64 it = 0; it < (64ull << dbits); ++it) {
                u64 k = (x.low() * 0x9e3779b97f4a7c15ull) >> 59;
                x = M.mul(x, step[k].e);
                a = addmod(a, step[k].a, ord);
                b = addmod(b, step[k].b, ord);
                if ((x.low() & ((1ull << dbits) - 1)) == 0) break;
            }
            auto [pos, fresh] = seen.emplace(x, std::make_pair(a, b));
            if (fresh) continue;
            u64 db = submod(pos->second.second, b, ord), da = submod(a, pos->second.first, ord);
            if (db == 0) continue;
            BigInt r(mulmod(da, invmod(db, ord), ord));
            if (M.pow(g, r) == h) return r;
        }
    }
}
}  // namespace
std::optional<BigInt> dlog(const BigInt& g, const BigInt& h, const BigInt& p, Factors* of) {
    if (!is_prime_bpsw(p) || p == BigInt(2)) throw MathError("dlog needs an odd prime modulus");
    if (mod(g, p).is_zero() || mod(h, p).is_zero()) throw MathError("dlog arguments must be nonzero modulo p");
    Factors group = factor(p - BigInt(1));
    BigInt n = order_mod(g, p, group);
    if (!powmod(h, n, p).is_one()) return std::nullopt;
    Mont M(p);
    BigInt x, m(1), G = M.in(g), H = M.in(h);
    for (auto& [q, e0] : group) {
        unsigned e = 0;
        BigInt t = n;
        while ((t % q).is_zero()) {
            t /= q;
            ++e;
        }
        if (!e) continue;
        if (of) of->emplace_back(q, e);
        BigInt qe = pow(q, e), gi = M.pow(G, n / qe), hi = M.pow(H, n / qe), gq = M.pow(gi, pow(q, e - 1)), xi, w(1);
        BigInt ginv = M.in(invmod(M.out(gi), p));
        for (unsigned k = 0; k < e; ++k) {
            BigInt d = dlog_prime(gq, M.pow(M.mul(hi, M.pow(ginv, xi)), pow(q, e - 1 - k)), q, M);
            xi += d * w;
            w *= q;
        }
        x = crt(x, m, xi, qe);
        m *= qe;
    }
    return x;
}
}  // namespace ab
