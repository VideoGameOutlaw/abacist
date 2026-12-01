// Integer multiplication: schoolbook, Karatsuba, Toom-3 and a three-prime NTT.
#include <memory>
#include <mutex>
#include <vector>

#include "arith/bigint.hpp"

namespace ab::mp {
Thresholds tuning;

void mul_school(u64* r, const u64* a, std::size_t an, const u64* b, std::size_t bn) {
    r[an] = mul1(r, a, an, b[0]);
    for (std::size_t j = 1; j < bn; ++j) r[an + j] = addmul1(r + j, a, an, b[j]);
}

namespace {
u64 add_at(u64* r, std::size_t rn, const u64* a, std::size_t an) {
    u64 c = 0;
    std::size_t i = 0;
    for (; i < an; ++i) r[i] = addc(r[i], a[i], c);
    for (; c && i < rn; ++i) {
        r[i] += c;
        c = r[i] == 0;
    }
    return c;
}

// n x n Karatsuba using the |a1-a0|*|b1-b0| form; scratch holds 2n + 128 limbs.
void kara(u64* r, const u64* a, const u64* b, std::size_t n, u64* t) {
    if (n < tuning.karatsuba) {
        mul_school(r, a, n, b, n);
        return;
    }
    std::size_t h = n / 2, k = n - h;  // low half k limbs, high half h <= k limbs
    u64 *da = r, *db = r + k;
    auto diff = [&](u64* d, const u64* x) {
        std::size_t hn = h, kn = k;
        const u64* hi = x + k;
        std::size_t hh = hn, ll = kn;
        while (hh && !hi[hh - 1]) --hh;
        while (ll && !x[ll - 1]) --ll;
        if (cmp(hi, hh, x, ll) >= 0) {
            std::memset(d, 0, k * 8);
            std::memcpy(d, hi, hh * 8);
            sub(d, d, k, x, ll);
            return false;
        }
        std::memcpy(d, x, k * 8);
        sub(d, d, k, hi, hh);
        return true;
    };
    bool sa = diff(da, a), sb = diff(db, b);
    kara(t, da, db, k, t + 2 * k);  // |a1-a0||b1-b0|
    kara(r, a, b, k, t + 2 * k);
    kara(r + 2 * k, a + k, b + k, h, t + 2 * k);
    // middle = z0 + z2 -/+ t
    u64* m = t + 2 * k;
    m[2 * k] = add(m, r, 2 * k, r + 2 * k, 2 * h);
    if (sa == sb)
        m[2 * k] -= sub(m, m, 2 * k, t, 2 * k);
    else
        m[2 * k] += add(m, m, 2 * k, t, 2 * k);
    std::size_t mn = 2 * k + 1, room = 2 * n - k;
    while (mn > room) --mn;
    add_at(r + k, room, m, mn);
}

struct SNat {  // signed magnitude scratch value for Toom-3
    std::vector<u64> v;
    bool neg = false;
    void trim() {
        while (!v.empty() && !v.back()) v.pop_back();
        if (v.empty()) neg = false;
    }
};
SNat from(const u64* p, std::size_t n) {
    SNat s;
    s.v.assign(p, p + n);
    s.trim();
    return s;
}
SNat adds(const SNat& a, const SNat& b, bool flip = false) {
    bool bn = b.neg != flip;
    SNat r;
    if (a.neg == bn) {
        const auto& x = a.v.size() >= b.v.size() ? a.v : b.v;
        const auto& y = a.v.size() >= b.v.size() ? b.v : a.v;
        r.v.resize(x.size() + 1);
        r.v[x.size()] = add(r.v.data(), x.data(), x.size(), y.data(), y.size());
        r.neg = a.neg;
    } else {
        int c = cmp(a.v.data(), a.v.size(), b.v.data(), b.v.size());
        if (c == 0) return r;
        const auto& x = c > 0 ? a : b;
        const auto& y = c > 0 ? b : a;
        r.v.resize(x.v.size());
        sub(r.v.data(), x.v.data(), x.v.size(), y.v.data(), y.v.size());
        r.neg = c > 0 ? a.neg : bn;
    }
    r.trim();
    return r;
}
SNat muls(const SNat& a, const SNat& b) {
    SNat r;
    if (a.v.empty() || b.v.empty()) return r;
    r.v.resize(a.v.size() + b.v.size());
    if (a.v.size() >= b.v.size())
        mul(r.v.data(), a.v.data(), a.v.size(), b.v.data(), b.v.size());
    else
        mul(r.v.data(), b.v.data(), b.v.size(), a.v.data(), a.v.size());
    r.neg = a.neg != b.neg;
    r.trim();
    return r;
}
void dbl(SNat& a) {
    u64 c = 0;
    for (auto& x : a.v) {
        u64 n = x >> 63;
        x = (x << 1) | c;
        c = n;
    }
    if (c) a.v.push_back(c);
}
void half(SNat& a) {
    for (std::size_t i = 0; i < a.v.size(); ++i)
        a.v[i] = (a.v[i] >> 1) | (i + 1 < a.v.size() ? a.v[i + 1] << 63 : 0);
    a.trim();
}
void third(SNat& a) {
    divrem1(a.v.data(), a.v.data(), a.v.size(), 3);
    a.trim();
}

// Toom-3 (Bodrato's sequence) for n x n limbs, points 0, 1, -1, -2, infinity.
void toom3(u64* r, const u64* a, const u64* b, std::size_t n) {
    std::size_t k = (n + 2) / 3;
    SNat a0 = from(a, k), a1 = from(a + k, k), a2 = from(a + 2 * k, n - 2 * k);
    SNat b0 = from(b, k), b1 = from(b + k, k), b2 = from(b + 2 * k, n - 2 * k);
    auto eval = [](const SNat& x0, const SNat& x1, const SNat& x2, SNat& p1, SNat& m1, SNat& m2) {
        SNat s = adds(x0, x2);
        p1 = adds(s, x1);
        m1 = adds(s, x1, true);
        m2 = adds(m1, x2);
        dbl(m2);
        m2 = adds(m2, x0, true);
    };
    SNat pa, ma, na, pb, mb, nb;
    eval(a0, a1, a2, pa, ma, na);
    eval(b0, b1, b2, pb, mb, nb);
    SNat r0 = muls(a0, b0), r1 = muls(pa, pb), rm = muls(ma, mb), r2 = muls(na, nb), ri = muls(a2, b2);
    SNat t3 = adds(r2, r1, true);
    third(t3);
    SNat t1 = adds(r1, rm, true);
    half(t1);
    SNat t2 = adds(rm, r0, true);
    t3 = adds(t2, t3, true);
    half(t3);
    SNat ri2 = ri;
    dbl(ri2);
    t3 = adds(t3, ri2);
    t2 = adds(adds(t2, t1), ri, true);
    t1 = adds(t1, t3, true);
    std::memset(r, 0, 2 * n * 8);
    auto put = [&](const SNat& s, std::size_t off) {
        if (!s.v.empty()) add_at(r + off, 2 * n - off, s.v.data(), s.v.size());
    };
    put(r0, 0);
    put(t1, k);
    put(t2, 2 * k);
    put(t3, 3 * k);
    put(ri, 4 * k);
}

// ---- NTT over three primes c*2^k + 1 just below 2^62 -------------------------
struct NttPrime {
    Mont64 M;
    int two;  // 2-adic valuation of p-1
    std::vector<u64> w, wi;  // bit-reversed-stage twiddles
    u64 root;
};
bool prime64(u64 n) {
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
struct NttTables {
    NttPrime P[3];
    u64 inv01, inv02, inv12;
    NttTables() {
        int got = 0;
        constexpr int K = 40;
        for (u64 c = (1ull << 22) - 1; got < 3; c -= 2) {
            u64 p = (c << K) + 1;
            if (!prime64(p)) continue;
            auto& q = P[got++];
            q.M = Mont64(p);
            q.two = K;
            for (u64 g = 2;; ++g) {
                u64 z = powmod(g, c, p);
                if (powmod(z, 1ull << (K - 1), p) == p - 1) {
                    q.root = z;
                    break;
                }
            }
        }
        u64 p0 = P[0].M.m, p1 = P[1].M.m, p2 = P[2].M.m;
        inv01 = powmod(p0 % p1, p1 - 2, p1);
        inv02 = powmod(p0 % p2, p2 - 2, p2);
        inv12 = powmod(p1 % p2, p2 - 2, p2);
    }
};
NttTables& tables() {
    static NttTables t;
    return t;
}
// Twiddles for a transform of size 2^lg: w[j], j < 2^(lg-1), in bit-reversed order.
std::shared_ptr<std::vector<u64>> twiddles(int pi, int lg, bool inverse) {
    static std::mutex mu;
    static std::shared_ptr<std::vector<u64>> cache[3][2];
    std::lock_guard<std::mutex> g(mu);
    auto& c = cache[pi][inverse];
    std::size_t need = std::size_t(1) << (lg > 0 ? lg - 1 : 0);
    if (c && c->size() >= need) return c;
    auto& P = tables().P[pi];
    const Mont64& M = P.M;
    auto v = std::make_shared<std::vector<u64>>(need);
    (*v)[0] = M.r1;
    // w_br[2^s + j] = w_br[j] * root^(N/4 / 2^s): the standard recursive fill
    for (int s = 0; (std::size_t(1) << s) < need; ++s) {
        u64 e = powmod(P.root, 1ull << (P.two - 2 - s), M.m);  // primitive 2^(s+2)-th root
        if (inverse) e = powmod(e, M.m - 2, M.m);
        u64 em = M.in(e);
        for (std::size_t j = 0; j < (std::size_t(1) << s); ++j) (*v)[(std::size_t(1) << s) + j] = M.mul((*v)[j], em);
    }
    c = v;
    return c;
}
// Decimation in frequency with natural input, bit-reversed output.
void fwd(std::vector<u64>& a, int lg, int pi) {
    auto tw = twiddles(pi, lg, false);
    const u64* w = tw->data();
    const Mont64 M = tables().P[pi].M;
    std::size_t n = a.size();
    for (std::size_t len = n / 2, blocks = 1; len >= 1; len /= 2, blocks *= 2)
        for (std::size_t b = 0; b < blocks; ++b) {
            u64 z = w[b];
            u64* p = a.data() + 2 * b * len;
            u64* q = p + len;
            for (std::size_t i = 0; i < len; ++i) {
                u64 u = p[i], v = M.mul(q[i], z);
                p[i] = M.add(u, v);
                q[i] = M.sub(u, v);
            }
        }
}
void inv(std::vector<u64>& a, int lg, int pi) {
    auto tw = twiddles(pi, lg, true);
    const u64* w = tw->data();
    const Mont64 M = tables().P[pi].M;
    std::size_t n = a.size();
    for (std::size_t len = 1, blocks = n / 2; len < n; len *= 2, blocks /= 2)
        for (std::size_t b = 0; b < blocks; ++b) {
            u64 z = w[b];
            u64* p = a.data() + 2 * b * len;
            u64* q = p + len;
            for (std::size_t i = 0; i < len; ++i) {
                u64 u = p[i], v = q[i];
                p[i] = M.add(u, v);
                q[i] = M.mul(M.sub(u, v), z);
            }
        }
    u64 ni = M.in(powmod(n % M.m, M.m - 2, M.m));
    for (auto& x : a) x = M.mul(x, ni);
}
}  // namespace

void mul_ntt(u64* r, const u64* a, std::size_t an, const u64* b, std::size_t bn) {
    std::size_t rn = an + bn;
    int lg = 0;
    while ((std::size_t(1) << lg) < rn) ++lg;
    std::size_t n = std::size_t(1) << lg;
    auto& T = tables();
    bool sq = a == b && an == bn;
    std::vector<u64> res[3];
    for (int k = 0; k < 3; ++k) {
        const Mont64 M = T.P[k].M;
        std::vector<u64> fa(n), fb;
        for (std::size_t i = 0; i < an; ++i) fa[i] = M.mul(a[i] % M.m, M.r2);
        fwd(fa, lg, k);
        if (sq) {
            for (auto& x : fa) x = M.mul(x, x);
        } else {
            fb.assign(n, 0);
            for (std::size_t i = 0; i < bn; ++i) fb[i] = M.mul(b[i] % M.m, M.r2);
            fwd(fb, lg, k);
            for (std::size_t i = 0; i < n; ++i) fa[i] = M.mul(fa[i], fb[i]);
        }
        inv(fa, lg, k);
        for (std::size_t i = 0; i < rn; ++i) fa[i] = M.mul(fa[i], 1);
        res[k] = std::move(fa);
    }
    // Garner: x = x0 + p0*(y1 + p1*y2), accumulated into a 192-bit carry chain.
    u64 p0 = T.P[0].M.m, p1 = T.P[1].M.m, p2 = T.P[2].M.m;
    const Mont64 &M1 = T.P[1].M, &M2 = T.P[2].M;
    u64 i01 = M1.in(T.inv01), i02 = M2.in(T.inv02), i12 = M2.in(T.inv12);
    W2 p01 = mulw(p0, p1);
    u64 c0 = 0, c1 = 0, c2 = 0;
    for (std::size_t i = 0; i < rn; ++i) {
        u64 x0 = res[0][i], x1 = res[1][i], x2 = res[2][i];
        u64 y1 = M1.mul(M1.sub(x1, x0 % p1), i01);
        u64 t = M2.mul(M2.sub(x2, x0 % p2), i02);
        u64 y2 = M2.mul(M2.sub(t, y1 % p2), i12);
        W2 a1 = mulw(p0, y1);
        W2 b0 = mulw(p01.lo, y2), b1 = mulw(p01.hi, y2);
        u64 c = 0;
        u64 s0 = addc(c0, x0, c);
        u64 s1 = addc(c1, 0, c);
        u64 s2 = c2 + c;
        c = 0;
        s0 = addc(s0, a1.lo, c);
        s1 = addc(s1, a1.hi, c);
        s2 += c;
        c = 0;
        s0 = addc(s0, b0.lo, c);
        s1 = addc(s1, b0.hi, c);
        s2 += b1.hi + c;
        c = 0;
        s1 = addc(s1, b1.lo, c);
        s2 += c;
        r[i] = s0;
        c0 = s1;
        c1 = s2;
        c2 = 0;
    }
}

void mul(u64* r, const u64* a, std::size_t an, const u64* b, std::size_t bn) {
    if (an < bn) {
        std::swap(a, b);
        std::swap(an, bn);
    }
    if (bn < tuning.karatsuba) {
        mul_school(r, a, an, b, bn);
        return;
    }
    if (bn >= tuning.ntt && an <= 6 * bn) {
        mul_ntt(r, a, an, b, bn);
        return;
    }
    if (an == bn) {
        if (an >= tuning.toom3) {
            toom3(r, a, b, an);
        } else {
            std::vector<u64> t(4 * an + 256);
            kara(r, a, b, an, t.data());
        }
        return;
    }
    if (an < 2 * bn && 4 * bn >= 3 * an) {  // nearly balanced: zero-pad the short operand
        std::vector<u64> bb(b, b + bn), rr(2 * an);
        bb.resize(an);
        mul(rr.data(), a, an, bb.data(), an);
        std::memcpy(r, rr.data(), (an + bn) * 8);
        return;
    }
    std::memset(r, 0, (an + bn) * 8);
    std::vector<u64> t(2 * bn);
    for (std::size_t off = 0; off < an; off += bn) {
        std::size_t len = std::min(bn, an - off);
        mul(t.data(), b, bn, a + off, len);
        add_at(r + off, an + bn - off, t.data(), bn + len);
    }
}
}  // namespace ab::mp
