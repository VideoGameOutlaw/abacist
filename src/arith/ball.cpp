#include "arith/ball.hpp"

#include <map>

namespace ab {
Mag Mag::of(u64 m, i64 e) {
    int b = std::bit_width(m);
    if (b > 32) {
        int s = b - 32;
        u64 q = (m >> s) + ((m & ((1ull << s) - 1)) != 0);
        m = q;
        e += s;
        if (m >> 32) {
            m >>= 1;
            ++e;
        }
    }
    return {m, m ? e : 0};
}
Mag Mag::upper(const BigInt& a, i64 e) {
    if (a.is_zero()) return {};
    std::size_t b = a.bits();
    if (b <= 32) return {a.low(), e};
    u64 t = (a >> (b - 31)).abs().low() + 1;
    return Mag::of(t, e + static_cast<i64>(b) - 31);
}
BigInt Mag::as_big(i64 exp) const {
    i64 s = e - exp;
    if (s >= 0) return BigInt(m) << static_cast<std::size_t>(s);
    if (s < -62) return BigInt(m ? 1 : 0);
    return BigInt((m >> -s) + ((m & ((1ull << -s) - 1)) != 0));
}
Mag operator+(const Mag& a, const Mag& b) {
    if (!a.m) return b;
    if (!b.m) return a;
    const Mag &x = a.e >= b.e ? a : b, &y = a.e >= b.e ? b : a;
    i64 d = x.e - y.e;
    if (d >= 31) {  // x.m << 31 < 2^63; y becomes at most 2^32 >> (d - 31), rounded up
        u64 yy = d - 31 >= 40 ? 1 : (y.m >> (d - 31)) + 1;
        return Mag::of((x.m << 31) + yy, x.e - 31);
    }
    return Mag::of((x.m << d) + y.m, y.e);
}
Mag operator*(const Mag& a, const Mag& b) {
    if (!a.m || !b.m) return {};
    return Mag::of(a.m * b.m, a.e + b.e);
}
namespace {
Rational dyadic(const BigInt& m, i64 e) {
    if (e >= 0) return Rational(m << static_cast<std::size_t>(e));
    return Rational(m, BigInt(1) << static_cast<std::size_t>(-e));
}
Mag ulp(i64 e) { return {1, e}; }
}  // namespace
Rational Ball::mid() const { return dyadic(m, e); }
Rational Ball::rad() const { return dyadic(BigInt(r.m), r.e); }
bool Ball::contains_zero() const { return sign() == 0; }
int Ball::sign() const {
    if (r.is_zero()) return m.sign();
    i64 s = e - r.e;  // compare |m| 2^s with r.m
    if (s > 0 && s <= 64 ? cmpabs(m << static_cast<std::size_t>(s), BigInt(r.m)) <= 0 : cmpabs(m, r.as_big(e)) <= 0) return 0;
    return m.sign();
}
double Ball::to_double() const {
    std::size_t b = m.bits();
    BigInt t = b > 64 ? m >> (b - 64) : m;
    i64 ex = e + (b > 64 ? static_cast<i64>(b) - 64 : 0);
    return std::ldexp(t.to_double(), static_cast<int>(std::clamp<i64>(ex, -5000, 5000)));
}
Ball Ball::shift(i64 k) const {
    Ball b = *this;
    b.e += k;
    if (b.r.m) b.r.e += k;
    return b;
}
Ball Ball::round(i64 prec) const {
    i64 b = static_cast<i64>(m.bits());
    if (b <= prec) return *this;
    i64 s = b - prec;
    Ball q;
    q.m = m >> static_cast<std::size_t>(s);
    q.e = e + s;
    q.r = r + ulp(q.e);
    return q;
}
Ball from_rational(const Rational& q, i64 prec) {
    if (q.is_int()) return Ball(q.num()).round(prec);
    i64 s = prec + static_cast<i64>(q.den().bits()) - static_cast<i64>(q.num().bits()) + 1;
    Ball b;
    b.m = s >= 0 ? (q.num() << static_cast<std::size_t>(s)) / q.den() : q.num() / (q.den() << static_cast<std::size_t>(-s));
    b.e = -s;
    b.r = ulp(-s);
    return b;
}
Ball add(const Ball& a, const Ball& b, i64 prec) {
    Ball c;
    c.r = a.r + b.r;
    if (a.m.is_zero()) {
        c.m = b.m;
        c.e = b.e;
    } else if (b.m.is_zero()) {
        c.m = a.m;
        c.e = a.e;
    } else {
        const Ball &x = a.e >= b.e ? a : b, &y = a.e >= b.e ? b : a;
        i64 d = x.e - y.e;
        if (d > 4 * prec + 64 + static_cast<i64>(y.m.bits())) {  // y is far below x
            c.m = x.m;
            c.e = x.e;
            c.r = c.r + Mag::upper(y.m, y.e);
        } else {
            c.m = (x.m << static_cast<std::size_t>(d)) + y.m;
            c.e = y.e;
        }
    }
    return c.round(prec);
}
Ball sub(const Ball& a, const Ball& b, i64 prec) { return add(a, -b, prec); }
Ball mul(const Ball& a, const Ball& b, i64 prec) {
    Ball c;
    c.m = a.m * b.m;
    c.e = a.e + b.e;
    c.r = Mag::upper(a.m, a.e) * b.r + Mag::upper(b.m, b.e) * a.r + a.r * b.r;
    return c.round(prec);
}
namespace {
// lower bound of |b| as a Mag-style value returned as an upper bound of 1/|b|
Mag inv_upper(const Ball& b) {
    i64 fine = b.r.is_zero() ? 0 : std::clamp<i64>(b.e - b.r.e, 0, 64);  // extra bits so that a small radius is not rounded up to an ulp
    i64 le = b.e - fine;
    BigInt lo = (b.m.abs() << static_cast<std::size_t>(fine)) - b.r.as_big(le);
    if (lo.sign() <= 0) throw MathError("ball contains zero");
    std::size_t k = lo.bits();
    // lo >= t * 2^(k-32) with t = floor(top 32 bits)
    u64 t = k > 32 ? (lo >> (k - 32)).low() : lo.low() << (32 - k);
    i64 ex = le + static_cast<i64>(k) - 32;
    u64 q = (1ull << 63) / t + 1;
    return Mag::of(q, -63 - ex);
}
}  // namespace
Ball div(const Ball& a, const Ball& b, i64 prec) {
    if (b.sign() == 0) throw MathError("ball division by zero");
    Ball c;
    i64 s = prec + static_cast<i64>(b.m.bits()) - static_cast<i64>(a.m.bits()) + 2;
    if (s < 0) s = 0;
    c.m = (a.m << static_cast<std::size_t>(s)) / b.m;
    c.e = a.e - b.e - s;
    // |a/b - m_a/m_b| <= (r_a + |m_a/m_b| r_b) / |b|_low
    Mag qu = Mag::upper(c.m, c.e) + ulp(c.e);
    c.r = ulp(c.e);
    if (!a.r.is_zero() || !b.r.is_zero()) c.r = c.r + (a.r + qu * b.r) * inv_upper(b);
    return c.round(prec);
}
Ball sqrt(const Ball& a, i64 prec) {
    if (a.m.is_zero() && a.r.is_zero()) return a;
    if (a.sign() <= 0) throw MathError("square root of a ball that is not positive");
    i64 s = 2 * prec - static_cast<i64>(a.m.bits()) + 2;
    if (s < 0) s = 0;
    if ((a.e - s) % 2) ++s;
    Ball c;
    c.m = isqrt(a.m << static_cast<std::size_t>(s));
    c.e = (a.e - s) / 2;
    Mag er = ulp(c.e);
    if (!a.r.is_zero()) {  // |sqrt(x)-sqrt(m)| <= r / sqrt(m)
        Ball t;
        t.m = c.m;
        t.e = c.e;
        er = er + a.r * inv_upper(t);
    }
    c.r = er;
    return c.round(prec);
}
Ball powi(const Ball& a, i64 k, i64 prec) {
    if (k < 0) return div(Ball(1), powi(a, -k, prec + 8), prec);
    Ball r(1), b = a;
    for (u64 n = static_cast<u64>(k); n; n >>= 1) {
        if (n & 1) r = mul(r, b, prec + 16);
        if (n > 1) b = mul(b, b, prec + 16);
    }
    return r.round(prec);
}
std::string Ball::str(int digits) const {
    // decimal midpoint with `digits` significant digits and an outward-rounded error
    Rational mi = mid(), ra = rad();
    if (mi.is_zero() && ra.is_zero()) return "0";
    Rational big = mi.abs() > ra ? mi.abs() : ra;
    i64 lg = static_cast<i64>(std::floor((static_cast<double>(static_cast<i64>(big.num().bits()) - static_cast<i64>(big.den().bits()))) * 0.30103));
    while (pow(Rational(10), lg + 1) <= big) ++lg;
    while (pow(Rational(10), lg) > big) --lg;
    i64 dec = digits - 1 - lg;  // digits after the point
    if (dec < 0) dec = 0;
    Rational sc = pow(Rational(10), dec);
    Rational v = mi * sc;
    BigInt n = fdiv(v.num() * BigInt(2) + v.den(), v.den() * BigInt(2));
    Rational err = ra + (mi - Rational(n) / sc).abs();
    std::string s = n.abs().str();
    if (dec > 0) {
        if (static_cast<i64>(s.size()) <= dec) s.insert(0, static_cast<std::size_t>(dec + 1) - s.size(), '0');
        s.insert(s.size() - static_cast<std::size_t>(dec), ".");
    }
    if (n.is_neg()) s = "-" + s;
    if (err.is_zero()) return s;
    i64 k = static_cast<i64>(std::ceil((static_cast<double>(err.num().bits()) - static_cast<double>(err.den().bits())) * 0.30103)) - 3;
    while (pow(Rational(10), k) < err) ++k;
    return s + " +/- 1e" + std::to_string(k);
}

// ---- constants -----------------------------------------------------------------
namespace {
struct PQT {
    BigInt p, q, t;
};
PQT chud(u64 a, u64 b) {  // terms a .. b-1
    if (b - a == 1) {
        PQT r;
        BigInt A(a);
        r.p = a ? (BigInt(6 * a - 5) * BigInt(2 * a - 1) * BigInt(6 * a - 1)) : BigInt(1);
        static const BigInt C("10939058860032000");
        r.q = a ? A * A * A * C : BigInt(1);
        r.t = r.p * (BigInt(13591409) + BigInt(545140134) * A);
        if (a & 1) r.t = -r.t;
        return r;
    }
    u64 m = (a + b) / 2;
    PQT l = chud(a, m), r = chud(m, b);
    return {l.p * r.p, l.q * r.q, l.t * r.q + l.p * r.t};
}
// atanh(1/n) as a ball by binary-splitting-free summation in fixed point
Ball atanh_inv(u64 n, i64 prec) {
    i64 w = prec + 20;
    BigInt one = BigInt(1) << static_cast<std::size_t>(w), t = one / BigInt(n), s, n2(n * n);
    u64 k = 1;
    u64 terms = 0;
    while (!t.is_zero()) {
        s += t / BigInt(k);
        t /= n2;
        k += 2;
        ++terms;
    }
    Ball b(s, -w);
    b.r = Mag::of(4 * terms + 8, -w);  // each division truncates by < 1 ulp twice, the tail is below 2 ulp
    return b.round(prec);
}
std::map<i64, Ball>& cache(int which) {
    static thread_local std::map<i64, Ball> c[3];
    return c[which];
}
}  // namespace
Ball pi(i64 prec) {
    auto& c = cache(0);
    auto it = c.lower_bound(prec);
    if (it != c.end()) return it->second.round(prec);
    i64 w = prec + 32;
    u64 n = static_cast<u64>(w / 47 + 2);
    PQT r = chud(0, n);
    Ball s = sqrt(Ball(10005), w);
    Ball v = div(mul(Ball(r.q * BigInt(426880)), s, w), Ball(r.t), w);
    // the neglected alternating tail is below 2^(-47 n) relative to the sum
    v = v.with(Mag::of(4, -47 * static_cast<i64>(n) + 2));
    c[prec] = v;
    return v.round(prec);
}
Ball log2_const(i64 prec) {
    auto& c = cache(1);
    auto it = c.lower_bound(prec);
    if (it != c.end()) return it->second.round(prec);
    i64 w = prec + 16;
    Ball v = sub(add(mul(Ball(18), atanh_inv(26, w), w), mul(Ball(8), atanh_inv(8749, w), w), w),
                 mul(Ball(2), atanh_inv(4801, w), w), w);
    c[prec] = v;
    return v.round(prec);
}
// Brent-McMillan B1: gamma = S(n)/I(n) - log n, error below e^(-4n) * pi.
Ball euler_gamma(i64 prec) {
    auto& c = cache(2);
    auto it = c.lower_bound(prec);
    if (it != c.end()) return it->second.round(prec);
    i64 w = prec + 30;
    u64 lg = 1;
    while ((static_cast<double>(1ull << lg)) * 5.7 < static_cast<double>(w)) ++lg;
    u64 n = 1ull << lg;
    i64 wp = w + static_cast<i64>(3 * n) + 64;  // terms grow to e^(2n)
    BigInt one = BigInt(1) << static_cast<std::size_t>(wp), A, B = one, S, I = one, n2(n * n);
    u64 k = 1;
    for (;; ++k) {
        B = B * n2 / BigInt(k) / BigInt(k);
        A = (A * n2 / BigInt(k) + B) / BigInt(k);
        S += A;
        I += B;
        if (k > 4 * n && B.is_zero() && A.is_zero()) break;
    }
    // every division loses under one unit and errors amplify by at most the term growth; 2^40 k units is ample
    Ball Sb(S, -wp), Ib(I, -wp);
    Sb.r = Ib.r = Mag::of(k, -wp + 40 + static_cast<i64>(3 * n));
    Ball v = sub(div(Sb, Ib, w), mul(Ball(static_cast<i64>(lg)), log2_const(w), w), w);
    v = v.with(Mag::of(4, -static_cast<i64>(static_cast<double>(n) * 5.77)));
    c[prec] = v;
    return v.round(prec);
}

// ---- elementary functions: evaluate at the midpoint, then widen by a derivative bound -----------
namespace {
i64 halvings(i64 prec) { return static_cast<i64>(std::sqrt(static_cast<double>(prec)) * 0.7) + 4; }
Ball exact_mid(const Ball& a) {
    Ball b;
    b.m = a.m;
    b.e = a.e;
    return b;
}
}  // namespace
Ball exp(const Ball& a, i64 prec) {
    if (a.top() > 40) throw MathError("exponential argument is too large");
    Ball x = exact_mid(a);
    if (x.m.is_zero() && a.r.is_zero()) return Ball(1);
    i64 s = halvings(prec), w = prec + 2 * s + 40 + std::max<i64>(0, a.top());
    BigInt k;
    Ball r = x;
    if (a.top() > -2) {
        Ball q = div(x, log2_const(w), w);
        Rational f = q.mid() + Rational(BigInt(1), BigInt(2));
        k = fdiv(f.num(), f.den());
        r = sub(x, mul(Ball(k), log2_const(w), w), w);
    }
    r = r.shift(-s);  // |r| < 2^(-s+1)
    Ball sum(1), t(1);
    i64 n = 1;
    for (;; ++n) {
        t = div(mul(t, r, w), Ball(n), w);
        sum = add(sum, t, w);
        if (t.top() < -w || (t.m.is_zero())) break;
    }
    // tail <= 2 |t| since the ratio of consecutive terms is below 1/2
    sum = sum.with(t.mag() * Mag::of(2, 0));
    for (i64 i = 0; i < s; ++i) sum = mul(sum, sum, w);
    sum = sum.shift(k.to_i64());
    if (!a.r.is_zero()) {
        if (a.r.as_big(-1) > BigInt(1)) throw MathError("ball too wide for exp");
        sum = sum.with(sum.mag() * (a.r * Mag::of(2, 0)));  // e^r - 1 <= 2r for r <= 1/2
    }
    return sum.round(prec);
}
Ball log(const Ball& a, i64 prec) {
    if (a.sign() <= 0) throw MathError("logarithm of a ball that is not positive");
    Ball x = exact_mid(a);
    i64 w = prec + 40, k = x.top();
    Ball f = x.shift(-k);  // in [1/2, 1)
    if (f.mid() < Rational(BigInt(3), BigInt(4))) {
        f = f.shift(1);
        --k;
    }
    // log f = 2^(s+1) atanh(z); s square roots shrink the argument
    i64 s = std::min<i64>(halvings(prec) / 2, 30);
    i64 ww = w + s + 10;
    Ball g = f.round(ww);
    for (i64 i = 0; i < s; ++i) g = sqrt(g, ww);
    Ball z = div(sub(g, Ball(1), ww), add(g, Ball(1), ww), ww), z2 = mul(z, z, ww), t = z, sum = z;
    if (!(z.m.is_zero() && z.r.is_zero())) {
        for (i64 n = 3;; n += 2) {
            t = mul(t, z2, ww);
            Ball u = div(t, Ball(n), ww);
            sum = add(sum, u, ww);
            if (t.top() < -ww - 10 || t.m.is_zero()) {
                sum = sum.with(t.mag() * Mag::of(2, 0));
                break;
            }
        }
    }
    Ball r = add(sum.shift(s + 1), mul(Ball(k), log2_const(w + 16), w + 16), w);
    if (!a.r.is_zero()) r = r.with(a.r * inv_upper(a));
    return r.round(prec);
}
void sincos(const Ball& a, Ball& so, Ball& co, i64 prec) {
    if (a.top() > 4 * prec + 1000) throw MathError("trigonometric argument is too large");
    Ball x = exact_mid(a);
    i64 s = halvings(prec), w = prec + 2 * s + 40 + std::max<i64>(0, a.top());
    BigInt k;
    Ball r = x;
    if (a.top() > 0) {
        Ball h = pi(w).shift(-1);
        Rational f = div(x, h, w).mid() + Rational(BigInt(1), BigInt(2));
        k = fdiv(f.num(), f.den());
        r = sub(x, mul(Ball(k), h, w), w);
    }
    r = r.shift(-s);
    Ball r2 = mul(r, r, w), t = r, S = r;
    for (i64 n = 2;; n += 2) {
        t = div(mul(t, r2, w), Ball(n * (n + 1)), w);
        t = -t;
        S = add(S, t, w);
        if (t.top() < -w - s || t.m.is_zero()) break;
    }
    S = S.with(t.mag());
    // V = 1 - cos = 2 sin^2(half) keeps small-angle accuracy while doubling
    Ball c = sqrt(sub(Ball(1), mul(S, S, w), w), w), V = div(mul(S, S, w), add(Ball(1), c, w), w);
    for (i64 i = 0; i < s; ++i) {
        // 1 - cos 2t = 2 sin^2 t; sin 2t = 2 sin t cos t
        Ball S2 = mul(S, sub(Ball(1), V, w), w).shift(1);
        V = mul(S, S, w).shift(1);
        S = S2;
    }
    Ball C = sub(Ball(1), V, w);
    u64 q = mod(k, BigInt(4)).low();
    Ball sn = q == 0 ? S : q == 1 ? C : q == 2 ? -S : -C;
    Ball cs = q == 0 ? C : q == 1 ? -S : q == 2 ? -C : S;
    so = sn.with(a.r).round(prec);
    co = cs.with(a.r).round(prec);
}
Ball atan(const Ball& a, i64 prec) {
    Ball x = exact_mid(a);
    if (x.m.is_zero()) return a;
    i64 s = halvings(prec) / 2 + 1, w = prec + 2 * s + 40;
    bool inv = x.top() > 1;
    if (inv) x = div(Ball(1), x, w);
    for (i64 i = 0; i < s; ++i) x = div(x, add(Ball(1), sqrt(add(Ball(1), mul(x, x, w), w), w), w), w);
    Ball x2 = mul(x, x, w), t = x, S = x;
    for (i64 n = 3;; n += 2) {
        t = -mul(t, x2, w);
        S = add(S, div(t, Ball(n), w), w);
        if (t.top() < x.top() - w || t.m.is_zero()) break;
    }
    S = S.with(t.mag()).shift(s);
    if (inv) {
        Ball h = pi(w).shift(-1);
        S = sub(a.m.is_neg() ? -h : h, S, w);
    }
    return S.with(a.r).round(prec);
}
}  // namespace ab
