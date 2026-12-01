#include "nt/nt.hpp"

namespace ab {
const std::vector<u32>& small_primes() {
    static const std::vector<u32> v = [] {
        constexpr u32 N = 1u << 20;
        std::vector<bool> c(N);
        std::vector<u32> p;
        for (u32 i = 2; i < N; ++i) {
            if (c[i]) continue;
            p.push_back(i);
            for (u64 j = static_cast<u64>(i) * i; j < N; j += i) c[j] = true;
        }
        return p;
    }();
    return v;
}
bool is_prime64(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37})
        if (n % p == 0) return n == p;
    u64 d = n - 1;
    int s = std::countr_zero(d);
    d >>= s;
    for (u64 a : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int i = 1; i < s && comp; ++i) {
            x = mulmod(x, x, n);
            comp = x != n - 1;
        }
        if (comp) return false;
    }
    return true;
}
bool strong_probable_prime(const BigInt& n, const BigInt& base) {
    BigInt nm = n - BigInt(1), d = nm;
    std::size_t s = d.ctz();
    d = d >> s;
    Mont M(n);
    BigInt x = M.pow(M.in(base), d), one = M.one(), neg = n - one;
    if (x == one || x == neg) return true;
    for (std::size_t i = 1; i < s; ++i) {
        x = M.mul(x, x);
        if (x == neg) return true;
    }
    return false;
}
// Strong Lucas test with Selfridge's parameters.
bool strong_lucas(const BigInt& n) {
    i64 D = 5;
    for (;;) {
        int j = jacobi(BigInt(D), n);
        if (j == 0 && cmpabs(BigInt(D), n) < 0) return false;
        if (j == -1) break;
        D = D > 0 ? -(D + 2) : -D + 2;
        if (D == 17 && is_square(n)) return false;
    }
    i64 Q = (1 - D) / 4;
    BigInt d = n + BigInt(1);
    std::size_t s = d.ctz();
    d = d >> s;
    Mont M(n);
    BigInt inv2 = M.in((n + BigInt(1)) >> 1), Dm = M.in(BigInt(D)), Qm = M.in(BigInt(Q));
    BigInt U = M.one(), V = M.one(), Qk = Qm;
    for (std::size_t i = d.bits() - 1; i-- > 0;) {
        U = M.mul(U, V);
        V = M.sub(M.sub(M.mul(V, V), Qk), Qk);
        Qk = M.mul(Qk, Qk);
        if (d.bit(i)) {
            BigInt u = M.mul(M.add(U, V), inv2);
            V = M.mul(M.add(M.mul(Dm, U), V), inv2);
            U = std::move(u);
            Qk = M.mul(Qk, Qm);
        }
    }
    if (U.is_zero() || V.is_zero()) return true;
    for (std::size_t i = 1; i < s; ++i) {
        V = M.sub(M.sub(M.mul(V, V), Qk), Qk);
        if (V.is_zero()) return true;
        Qk = M.mul(Qk, Qk);
    }
    return false;
}
bool is_prime_bpsw(const BigInt& n) {
    if (n.sign() <= 0) return false;
    if (n.fits_u64()) return is_prime64(n.low());
    for (std::size_t i = 0; i < 200; ++i)
        if (n.mod_u64(small_primes()[i]) == 0) return false;
    return strong_probable_prime(n, BigInt(2)) && strong_lucas(n);
}
BigInt next_prime(BigInt n) {
    if (n < BigInt(2)) return BigInt(2);
    n += BigInt(n.is_odd() ? 2 : 1);
    while (!is_prime_bpsw(n)) n += BigInt(2);
    return n;
}

namespace {
bool trial_prime(u64 n) {
    if (n < 2) return false;
    for (u32 p : small_primes()) {
        if (static_cast<u64>(p) * p > n) return true;
        if (n % p == 0) return false;
    }
    return true;
}
bool bls_condition(const BigInt& n, const BigInt& F) {
    if (F * F > n) return true;
    if (F * F * F <= n) return false;
    // n = c2 F^2 + c1 F + 1; every prime factor is 1 mod F, so at most two of them.
    BigInt q, c1, c2, r;
    tdivrem(n, F, q, r);
    if (!r.is_one()) return false;
    tdivrem(q, F, c2, c1);
    BigInt disc = c1 * c1 - BigInt(4) * c2;
    return disc.is_neg() || !is_square(disc);
}
}  // namespace

std::shared_ptr<PrimeCert> prove_prime(const BigInt& n) {
    if (!is_prime_bpsw(n)) return nullptr;
    auto c = std::make_shared<PrimeCert>();
    c->n = n;
    if (n.bits() <= 40) return c;
    BigInt nm = n - BigInt(1), R = nm, F(1);
    auto take = [&](const BigInt& q) {
        unsigned e = 0;
        BigInt qq, r;
        for (;;) {
            tdivrem(R, q, qq, r);
            if (!r.is_zero()) break;
            R = qq;
            F *= q;
            ++e;
        }
        BigInt a(2);
        for (;; a += BigInt(1)) {
            if (a > BigInt(1000)) throw MathError("no Pocklington witness found");
            if (!powmod(a, nm, n).is_one()) throw MathError("Fermat test failed for a claimed prime");
            if (gcd(powmod(a, nm / q, n) - BigInt(1), n).is_one()) break;
        }
        c->wit.push_back({q, a, e, prove_prime(q)});
    };
    for (u32 p : small_primes()) {
        if (p > 200000) break;
        if (R.mod_u64(p) == 0) take(BigInt(p));
    }
    u64 seed = 11;
    std::vector<BigInt> todo;
    if (!R.is_one()) todo.push_back(R);
    int effort = 0;
    while (!bls_condition(n, F)) {
        if (todo.empty()) throw MathError("could not complete the primality certificate");
        std::sort(todo.begin(), todo.end());
        BigInt m = todo.front();
        todo.erase(todo.begin());
        if (is_prime_bpsw(m)) {
            if (R.is_zero() || !(R % m).is_zero()) continue;
            take(m);
            continue;
        }
        BigInt f(1);
        if (m.fits_u64())
            f = pollard_rho64(m.low(), seed++);
        else if (m.bits() <= 190)
            f = factor(m).front().first;
        else {
            static const struct { u64 b1; int curves; } plan[] = {{2000, 25}, {11000, 60}, {50000, 120}, {250000, 60}};
            while (f.is_one() && effort < 4) {
                f = ecm(m, plan[effort].b1, plan[effort].b1 * 50, plan[effort].curves, seed++);
                if (f.is_one()) ++effort;
            }
            if (f.is_one()) throw MathError("n-1 has no accessible factorisation: no Pocklington certificate within the effort limit");
        }
        if (f.is_one() || f == m) {
            todo.push_back(m);
            continue;
        }
        todo.push_back(f);
        todo.push_back(m / f);
    }
    return c;
}
bool check_cert(const PrimeCert& c) {
    if (c.n.bits() <= 40) return c.n.fits_u64() && trial_prime(c.n.low());
    BigInt nm = c.n - BigInt(1), F(1);
    for (auto& w : c.wit) {
        if (!w.cert || w.cert->n != w.q || !check_cert(*w.cert)) return false;
        F *= pow(w.q, w.e);
        if (!powmod(w.a, nm, c.n).is_one()) return false;
        if (!gcd(powmod(w.a, nm / w.q, c.n) - BigInt(1), c.n).is_one()) return false;
    }
    return (nm % F).is_zero() && bls_condition(c.n, F);
}
BigInt crt(const BigInt& r1, const BigInt& m1, const BigInt& r2, const BigInt& m2) {
    return r1 + m1 * mod((r2 - r1) * invmod(m1, m2), m2);
}
}  // namespace ab
