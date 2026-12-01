// Self-initialising quadratic sieve with one large prime and dense GF(2) elimination.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <mutex>
#include <set>
#include <thread>
#include <unordered_map>

#include "nt/nt.hpp"

namespace ab {
namespace {
struct Rel {
    BigInt v;                 // v^2 = prod(primes) * large^2-part (mod N)
    std::vector<u32> idx;     // factor-base indices with repetition; 0 is the sign
    u32 large = 1;
};
struct Params {
    double bits;
    u32 fb, mult, sieve;
};
constexpr Params TABLE[] = {{64, 100, 40, 65536},   {128, 450, 40, 65536},   {160, 1000, 40, 65536},
                            {183, 2000, 40, 65536}, {200, 3000, 50, 131072}, {212, 5000, 50, 196608},
                            {233, 10000, 100, 196608}, {249, 24000, 100, 262144}, {300, 60000, 100, 393216}};

struct Shared {
    BigInt N, kN;
    u32 k = 1, lp = 0, half = 0;
    std::vector<u32> p, t;  // primes and sqrt(kN) mod p; entry 0 is -1
    std::vector<u8> lg;
    double target_bits = 0;
    int threshold = 0;
    std::mutex mu;
    std::set<std::vector<u32>> used;
    Rng rng{20240601};
    std::vector<Rel> full;
    std::unordered_map<u32, Rel> partial;
    u64 npart = 0, ncomb = 0, npoly = 0, ndup = 0;
    std::set<BigInt> seen;
    std::atomic<bool> stop{false};
    std::size_t need = 0;
    u32 lo = 0, hi = 0, s = 1;

    std::vector<u32> pick_a() {
        std::lock_guard<std::mutex> g(mu);
        std::vector<u32> best;
        double best_err = 1e9;
        for (int tries = 0; tries < 60 || best.empty(); ++tries) {
            std::vector<u32> c;
            double b = 0;
            while (c.size() + 1 < s) {
                u32 i = lo + static_cast<u32>(rng.below(hi - lo));
                if (std::find(c.begin(), c.end(), i) != c.end()) continue;
                c.push_back(i);
                b += std::log2(p[i]);
            }
            double want = target_bits - b;
            u32 v = want > 31 ? 0xffffffffu : static_cast<u32>(std::exp2(std::max(want, 2.0)));
            auto it = std::lower_bound(p.begin() + 3, p.end(), v);
            u32 j = static_cast<u32>(std::min<std::ptrdiff_t>(it - p.begin(), static_cast<std::ptrdiff_t>(p.size()) - 1));
            j = static_cast<u32>(std::clamp<i64>(static_cast<i64>(j) + static_cast<i64>(rng.below(7)) - 3, 3, static_cast<i64>(p.size()) - 1));
            if (std::find(c.begin(), c.end(), j) != c.end() || k % p[j] == 0) continue;
            c.push_back(j);
            std::sort(c.begin(), c.end());
            double err = std::fabs(b + std::log2(p[j]) - target_bits);
            if (err < best_err && !used.count(c)) {
                best_err = err;
                best = c;
            }
            if (tries > 4000) break;
        }
        if (!best.empty()) used.insert(best);
        return best;
    }
    void submit(std::vector<Rel>& v, u64 polys) {
        std::lock_guard<std::mutex> g(mu);
        npoly += polys;
        for (auto& r : v) {
            if (!seen.insert(r.v).second) {
                ++ndup;
                continue;
            }
            if (r.large == 1) {
                full.push_back(std::move(r));
                continue;
            }
            auto [it, fresh] = partial.emplace(r.large, r);
            if (fresh) {
                ++npart;
                continue;
            }
            Rel c;
            BigInt L(r.large);
            c.v = mod(r.v * it->second.v, N) * invmod(L, N) % N;
            c.idx = r.idx;
            c.idx.insert(c.idx.end(), it->second.idx.begin(), it->second.idx.end());
            full.push_back(std::move(c));
            ++ncomb;
        }
        v.clear();
        if (full.size() >= need) stop = true;
    }
};

void worker(Shared& S) {
    std::size_t n = S.p.size();
    u32 size = 2 * S.half;
    std::vector<u32> ainv(n), r1(n), r2(n);
    std::vector<std::vector<u32>> delta;
    std::vector<u8> sieve(size + 8);
    std::vector<Rel> out;
    u64 polys = 0;
    while (!S.stop) {
        std::vector<u32> A = S.pick_a();
        if (A.empty()) return;
        u32 s = static_cast<u32>(A.size());
        BigInt a(1);
        for (u32 i : A) a *= BigInt(S.p[i]);
        std::vector<BigInt> B(s);
        for (u32 l = 0; l < s; ++l) {
            u32 q = S.p[A[l]];
            BigInt aq = a / BigInt(q);
            u64 g = mulmod(S.t[A[l]], invmod(aq.mod_u64(q), q), q);
            if (g > q / 2) g = q - g;
            B[l] = aq * BigInt(g);
        }
        delta.assign(s, std::vector<u32>(n));
        std::vector<char> inA(n, 0);
        for (u32 i : A) inA[i] = 1;
        BigInt b;
        for (u32 l = 0; l < s; ++l) b += B[l];
        for (std::size_t i = 2; i < n; ++i) {
            u32 p = S.p[i];
            if (inA[i]) continue;
            u64 inv = invmod(a.mod_u64(p), p);
            ainv[i] = static_cast<u32>(inv);
            for (u32 l = 0; l < s; ++l) delta[l][i] = static_cast<u32>(2 * B[l].mod_u64(p) % p * inv % p);
            u64 bm = b.mod_u64(p), h = S.half % p;
            r1[i] = static_cast<u32>(((S.t[i] + p - bm) % p * inv + h) % p);
            r2[i] = static_cast<u32>(((2ull * p - S.t[i] - bm) % p * inv + h) % p);
        }
        for (u64 poly = 0; poly < (1ull << (s - 1)) && !S.stop; ++poly) {
            if (poly) {
                u32 v = static_cast<u32>(std::countr_zero(poly));
                bool minus = ((poly >> (v + 1)) & 1) == 0;  // Gray code: subtract 2B_v first
                b = minus ? b - (B[v] << 1) : b + (B[v] << 1);
                const u32* d = delta[v].data();
                for (std::size_t i = 2; i < n; ++i) {
                    u32 p = S.p[i], e = d[i];
                    if (!minus) e = e ? p - e : 0;
                    u32 x = r1[i] + e, y = r2[i] + e;
                    r1[i] = x >= p ? x - p : x;
                    r2[i] = y >= p ? y - p : y;
                }
            }
            ++polys;
            BigInt c = (b * b - S.kN) / a;
            std::memset(sieve.data(), 0, size);
            u8* sv = sieve.data();
            std::size_t i = 2;
            while (i < n && S.p[i] < 30) ++i;
            std::size_t mid = i;
            while (mid < n && S.p[mid] < 32768) ++mid;
            // small and medium primes block by block, large ones over the whole interval
            thread_local std::vector<u32> q1, q2;
            q1.assign(r1.begin(), r1.begin() + static_cast<std::ptrdiff_t>(mid));
            q2.assign(r2.begin(), r2.begin() + static_cast<std::ptrdiff_t>(mid));
            for (u32 base = 0; base < size; base += 32768) {
                u32 end = std::min(base + 32768, size);
                for (std::size_t j = i; j < mid; ++j) {
                    if (inA[j]) continue;
                    u32 p = S.p[j], u = q1[j], w = q2[j];
                    u8 lg = S.lg[j];
                    if (u == w) {
                        for (; u < end; u += p) sv[u] = static_cast<u8>(sv[u] + lg);
                        q1[j] = q2[j] = u;
                        continue;
                    }
                    for (; u < end; u += p) sv[u] = static_cast<u8>(sv[u] + lg);
                    for (; w < end; w += p) sv[w] = static_cast<u8>(sv[w] + lg);
                    q1[j] = u;
                    q2[j] = w;
                }
            }
            for (std::size_t j = mid; j < n; ++j) {
                if (inA[j]) continue;
                u32 p = S.p[j];
                u8 lg = S.lg[j];
                for (u32 u = r1[j]; u < size; u += p) sv[u] = static_cast<u8>(sv[u] + lg);
                for (u32 u = r2[j]; u < size; u += p) sv[u] = static_cast<u8>(sv[u] + lg);
            }
            int th = S.threshold;
            for (u32 x0 = 0; x0 < size; ++x0) {
                if (sv[x0] < th) continue;
                i64 x = static_cast<i64>(x0) - static_cast<i64>(S.half);
                BigInt X(x), Q = (a * X + (b << 1)) * X + c, v = a * X + b;
                Rel r;
                if (Q.is_neg()) {
                    r.idx.push_back(0);
                    Q = -Q;
                }
                if (Q.is_zero()) continue;
                std::size_t tz = Q.ctz();
                r.idx.insert(r.idx.end(), tz, 1);
                Q = Q >> tz;
                for (std::size_t j = 2; j < n; ++j) {
                    u32 p = S.p[j];
                    if (!inA[j]) {
                        u32 m = x0 % p;
                        if (m != r1[j] && m != r2[j]) continue;
                    }
                    while (Q.mod_u64(p) == 0) {
                        Q /= BigInt(p);
                        r.idx.push_back(static_cast<u32>(j));
                    }
                    if (Q.is_one()) break;
                }
                if (!Q.is_one() && !(Q.fits_u64() && Q.low() < S.lp)) continue;
                r.large = Q.is_one() ? 1 : static_cast<u32>(Q.low());
                for (u32 l : A) r.idx.push_back(l);
                r.v = mod(v, S.N);
                if (cmpabs(r.v << 1, S.N) > 0) r.v = S.N - r.v;
                out.push_back(std::move(r));
            }
            if (out.size() >= 16 || (poly & 63) == 63) {
                S.submit(out, polys);
                polys = 0;
            }
        }
        S.submit(out, polys);
        polys = 0;
    }
}

// Kernel vectors of the exponent-parity matrix; tries each for a factor.
BigInt solve(const Shared& S) {
    std::size_t rows = S.full.size(), cols = S.p.size();
    std::size_t cw = (cols + 63) / 64, rw = (rows + 63) / 64, w = cw + rw;
    std::vector<u64> m(rows * w);
    for (std::size_t i = 0; i < rows; ++i) {
        u64* r = &m[i * w];
        for (u32 j : S.full[i].idx) r[j / 64] ^= 1ull << (j % 64);
        r[cw + i / 64] |= 1ull << (i % 64);
    }
    std::vector<char> used(rows, 0);
    for (std::size_t c = 0; c < cols; ++c) {
        std::size_t piv = rows;
        for (std::size_t i = 0; i < rows; ++i)
            if (!used[i] && ((m[i * w + c / 64] >> (c % 64)) & 1)) {
                piv = i;
                break;
            }
        if (piv == rows) continue;
        used[piv] = 1;
        const u64* pr = &m[piv * w];
        for (std::size_t i = 0; i < rows; ++i) {
            if (used[i]) continue;  // rows already used as pivots never enter a kernel vector again
            u64* r = &m[i * w];
            if ((r[c / 64] >> (c % 64)) & 1)
                for (std::size_t k = c / 64; k < w; ++k) r[k] ^= pr[k];
        }
    }
    for (std::size_t i = 0; i < rows; ++i) {
        if (used[i]) continue;
        BigInt x(1), y(1);
        std::vector<u32> e(cols);
        for (std::size_t j = 0; j < rows; ++j)
            if ((m[i * w + cw + j / 64] >> (j % 64)) & 1) {
                x = x * S.full[j].v % S.N;
                for (u32 k : S.full[j].idx) ++e[k];
            }
        for (std::size_t k = 1; k < cols; ++k)
            if (e[k]) y = y * powmod(BigInt(S.p[k]), BigInt(e[k] / 2), S.N) % S.N;
        BigInt g = gcd(x - y, S.N);
        if (!g.is_one() && g != S.N) return g;
    }
    return BigInt(1);
}
}  // namespace

BigInt siqs(const BigInt& n, int threads, SiqsStats* st) {
    auto t0 = std::chrono::steady_clock::now();
    Shared S;
    S.N = n;
    // Knuth-Schroeppel multiplier
    double best = -1e9;
    for (u32 k = 1; k < 80; ++k) {
        bool sqfree = true;
        for (u32 d = 2; d * d <= k; ++d) sqfree &= k % (d * d) != 0;
        if (!sqfree) continue;
        BigInt kn = n * BigInt(k);
        u64 r8 = kn.low() & 7;
        double sc = -0.5 * std::log(k) + (r8 == 1 ? 2 : r8 == 5 ? 1 : 0.5) * std::log(2.0);
        if (!kn.is_odd()) sc = -0.5 * std::log(k) + 0.5 * std::log(2.0);
        for (std::size_t i = 1; i < 200; ++i) {
            u32 p = small_primes()[i];
            if (k % p == 0)
                sc += std::log(p) / p;
            else if (powmod(kn.mod_u64(p), (p - 1) / 2, p) == 1)
                sc += 2 * std::log(p) / (p - 1);
        }
        if (sc > best) {
            best = sc;
            S.k = k;
        }
    }
    S.kN = n * BigInt(S.k);
    double bits = static_cast<double>(S.kN.bits());
    Params P = TABLE[0];
    for (std::size_t i = 0; i + 1 < std::size(TABLE); ++i)
        if (bits >= TABLE[i].bits) {
            double f = std::min(1.0, (bits - TABLE[i].bits) / (TABLE[i + 1].bits - TABLE[i].bits));
            P.fb = static_cast<u32>(TABLE[i].fb + f * (TABLE[i + 1].fb - TABLE[i].fb));
            P.mult = TABLE[i].mult;
            P.sieve = f > 0.5 ? TABLE[i + 1].sieve : TABLE[i].sieve;
        }
    S.half = P.sieve / 2;
    S.p = {1, 2};
    S.t = {0, static_cast<u32>(S.kN.low() & 1)};
    S.lg = {0, 1};
    for (std::size_t i = 1; S.p.size() < P.fb && i < small_primes().size(); ++i) {
        u32 p = small_primes()[i];
        u64 r = S.kN.mod_u64(p);
        if (r == 0) {
            if (S.k % p) return BigInt(p);
        } else if (powmod(r, (p - 1) / 2, p) != 1) {
            continue;
        }
        S.p.push_back(p);
        S.t.push_back(static_cast<u32>(sqrtmod(BigInt(r), BigInt(p)).low()));
        S.lg.push_back(static_cast<u8>(std::lround(std::log2(p))));
    }
    u32 pmax = S.p.back();
    S.lp = static_cast<u32>(std::min<u64>(static_cast<u64>(pmax) * P.mult, 0xfffffff0u));
    S.target_bits = (bits + 1) / 2 - std::log2(S.half);
    double qbits = bits / 2 - 0.5 + std::log2(S.half);
    S.threshold = static_cast<int>(qbits - std::log2(S.lp) - 6.5);
    if (S.threshold < 20) S.threshold = 20;
    // choose how many primes make up a, and the window they come from
    double lgmax = std::log2(S.p.back());
    double want = std::min(11.0, lgmax - 1.0);
    S.s = std::max<u32>(2, static_cast<u32>(std::lround(S.target_bits / want)));
    double center = std::exp2(S.target_bits / S.s);
    u32 ci = static_cast<u32>(std::lower_bound(S.p.begin(), S.p.end(), static_cast<u32>(center)) - S.p.begin());
    u32 w = std::max<u32>(30, static_cast<u32>(S.p.size() / 12));
    S.lo = ci > w + 5 ? ci - w : 5;
    S.hi = std::min<u32>(ci + w, static_cast<u32>(S.p.size()) - 1);
    if (S.lo >= S.hi) S.lo = S.hi > 25 ? S.hi - 20 : 5;
    S.need = S.p.size() + 64;
    BigInt f(1);
    for (int round = 0; round < 4 && f.is_one(); ++round) {
        S.stop = false;
        std::vector<std::thread> th;
        for (int i = 1; i < threads; ++i) th.emplace_back([&S] { worker(S); });
        worker(S);
        for (auto& t : th) t.join();
        f = solve(S);
        S.need = S.full.size() + 64;
    }
    if (st) {
        st->factor_base = static_cast<u32>(S.p.size());
        st->multiplier = S.k;
        st->polys = S.npoly;
        st->full = S.full.size() - S.ncomb;
        st->partial = S.npart;
        st->combined = S.ncomb;
        st->seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        for (std::size_t i = 0; i < S.full.size() && st->sample.size() < 60; ++i) {
            SiqsStats::Rel r{S.full[i].v, {}, S.full[i].large};
            for (u32 j : S.full[i].idx) r.primes.push_back(S.p[j]);
            st->sample.push_back(std::move(r));
        }
    }
    return f;
}
}  // namespace ab
