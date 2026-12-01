#include "arith/bigint.hpp"

#include <cmath>

namespace ab {

BigInt BigInt::from_limbs(const u64* p, std::size_t n, bool neg) {
    BigInt r;
    r.d_.assign(p, n);
    r.neg_ = neg;
    r.fix();
    return r;
}
BigInt BigInt::from_double(double v) {
    if (!std::isfinite(v)) throw MathError("non-finite double");
    int e = 0;
    double f = std::frexp(std::fabs(v), &e);
    BigInt r(static_cast<u64>(std::ldexp(f, 53)));
    r = e >= 53 ? r << static_cast<std::size_t>(e - 53) : r >> static_cast<std::size_t>(53 - e);
    return v < 0 ? -r : r;
}
std::size_t BigInt::bits() const {
    return d_.empty() ? 0 : d_.size() * 64 - static_cast<std::size_t>(std::countl_zero(d_.back()));
}
std::size_t BigInt::ctz() const {
    for (std::size_t i = 0; i < d_.size(); ++i)
        if (d_[i]) return i * 64 + static_cast<std::size_t>(std::countr_zero(d_[i]));
    return 0;
}
bool BigInt::fits_i64() const {
    if (d_.size() > 1) return false;
    return d_.empty() || d_[0] < (1ull << 63) || (neg_ && d_[0] == (1ull << 63));
}
i64 BigInt::to_i64() const {
    if (!fits_i64()) throw MathError("integer too large here");
    u64 v = low();
    return static_cast<i64>(neg_ ? ~v + 1 : v);
}
double BigInt::to_double() const {
    std::size_t b = bits();
    if (b == 0) return 0;
    double r;
    if (b <= 64)
        r = static_cast<double>(d_[0]);
    else
        r = std::ldexp(static_cast<double>((*this >> (b - 64)).low()), static_cast<int>(std::min<std::size_t>(b - 64, 4000)));
    return neg_ ? -r : r;
}
u64 BigInt::mod_u64(u64 m) const {
    u64 r = 0;
    for (std::size_t i = d_.size(); i-- > 0;) divw(r, d_[i], m, r);
    return neg_ && r ? m - r : r;
}
std::size_t BigInt::hash() const {
    u64 h = neg_ ? 0x9e3779b97f4a7c15ull : 0x2545f4914f6cdd1dull;
    for (std::size_t i = 0; i < d_.size(); ++i) h = (h ^ d_[i]) * 0x100000001b3ull + (h >> 29);
    return static_cast<std::size_t>(h);
}
int cmpabs(const BigInt& a, const BigInt& b) { return mp::cmp(a.d_.data(), a.size(), b.d_.data(), b.size()); }
int cmp(const BigInt& a, const BigInt& b) {
    if (a.neg_ != b.neg_) return a.neg_ ? -1 : 1;
    int c = cmpabs(a, b);
    return a.neg_ ? -c : c;
}
void BigInt::add_mag(BigInt& r, const BigInt& a, const BigInt& b) {
    const BigInt& x = a.size() >= b.size() ? a : b;
    const BigInt& y = a.size() >= b.size() ? b : a;
    std::size_t n = x.size();
    r.d_.resize(n + 1);
    r.d_[n] = mp::add(r.d_.data(), x.d_.data(), n, y.d_.data(), y.size());
}
void BigInt::sub_mag(BigInt& r, const BigInt& a, const BigInt& b) {
    r.d_.resize(a.size());
    mp::sub(r.d_.data(), a.d_.data(), a.size(), b.d_.data(), b.size());
}
void BigInt::addsub(BigInt& r, const BigInt& a, const BigInt& b, bool bneg) {
    if (a.neg_ == bneg) {
        add_mag(r, a, b);
        r.neg_ = a.neg_;
    } else if (cmpabs(a, b) >= 0) {
        sub_mag(r, a, b);
        r.neg_ = a.neg_;
    } else {
        sub_mag(r, b, a);
        r.neg_ = bneg;
    }
    r.fix();
}
BigInt operator+(const BigInt& a, const BigInt& b) {
    BigInt r;
    BigInt::addsub(r, a, b, b.neg_);
    return r;
}
BigInt operator-(const BigInt& a, const BigInt& b) {
    BigInt r;
    BigInt::addsub(r, a, b, !b.neg_);
    return r;
}
BigInt operator*(const BigInt& a, const BigInt& b) {
    BigInt r;
    if (a.is_zero() || b.is_zero()) return r;
    r.d_.resize(a.size() + b.size());
    if (a.size() == 1 && b.size() == 1) {
        W2 w = mulw(a.d_[0], b.d_[0]);
        r.d_[0] = w.lo;
        r.d_[1] = w.hi;
    } else {
        mp::mul(r.d_.data(), a.d_.data(), a.size(), b.d_.data(), b.size());
    }
    r.neg_ = a.neg_ != b.neg_;
    r.fix();
    return r;
}
BigInt BigInt::operator<<(std::size_t s) const {
    if (is_zero() || s == 0) return *this;
    std::size_t w = s / 64;
    BigInt r;
    r.d_.resize(size() + w + 1);
    mp::shl(r.d_.data() + w, d_.data(), size(), static_cast<int>(s % 64));
    r.neg_ = neg_;
    r.fix();
    return r;
}
BigInt BigInt::operator>>(std::size_t s) const {
    std::size_t w = s / 64;
    int k = static_cast<int>(s % 64);
    if (w >= size()) return {};
    BigInt r;
    std::size_t n = size() - w;
    r.d_.resize(n);
    for (std::size_t i = 0; i < n; ++i) {
        u64 v = d_[i + w] >> k;
        if (k && i + w + 1 < size()) v |= d_[i + w + 1] << (64 - k);
        r.d_[i] = v;
    }
    r.neg_ = neg_;
    r.fix();
    return r;
}
BigInt BigInt::low_bits(std::size_t s) const {
    std::size_t w = s / 64, k = s % 64;
    if (w >= size()) return abs();
    BigInt r;
    r.d_.assign(d_.data(), w + (k ? 1 : 0));
    if (k) r.d_[w] &= (1ull << k) - 1;
    r.fix();
    return r;
}

// ---- division ---------------------------------------------------------------
namespace {
// Knuth D on magnitudes.
void div_knuth(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r) {
    std::size_t n = b.size(), m = a.size() - n;
    int s = std::countl_zero(b.limbs().back());
    std::vector<u64> u(a.size() + 1), v(n + 1), qq(m + 1);
    mp::shl(u.data(), a.limbs().data(), a.size(), s);
    mp::shl(v.data(), b.limbs().data(), n, s);
    u64 v1 = v[n - 1], v2 = v[n - 2];
    for (std::size_t j = m + 1; j-- > 0;) {
        u64 q0, rr;
        bool over = false;
        if (u[j + n] >= v1) {
            q0 = ~0ull;
            rr = u[j + n - 1] + v1;
            over = rr < v1 || u[j + n] > v1;
        } else {
            q0 = divw(u[j + n], u[j + n - 1], v1, rr);
        }
        while (!over) {
            W2 t = mulw(q0, v2);
            if (t.hi < rr || (t.hi == rr && t.lo <= u[j + n - 2])) break;
            --q0;
            rr += v1;
            over = rr < v1;
        }
        u64 c = mp::submul1(&u[j], v.data(), n, q0);
        u64 t = u[j + n];
        u[j + n] = t - c;
        if (t < c) {
            --q0;
            u[j + n] += mp::add(&u[j], &u[j], n, v.data(), n);
        }
        qq[j] = q0;
    }
    q = BigInt::from_limbs(qq.data(), m + 1);
    r = BigInt::from_limbs(u.data(), n) >> static_cast<std::size_t>(s);
}
void div_mag(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r);

// Burnikel-Ziegler on non-negative values; n counts bits.
void div2n1n(const BigInt& a, const BigInt& b, std::size_t n, BigInt& q, BigInt& r);
void div3n2n(const BigInt& a12, const BigInt& a3, const BigInt& b, const BigInt& b1, const BigInt& b2,
             std::size_t n, BigInt& q, BigInt& r) {
    if ((a12 >> n) == b1) {
        q = (BigInt(1) << n) - BigInt(1);
        r = a12 - (b1 << n) + b1;
    } else {
        div2n1n(a12, b1, n, q, r);
    }
    r = ((r << n) + a3) - q * b2;
    while (r.is_neg()) {
        q -= BigInt(1);
        r += b;
    }
}
void div2n1n(const BigInt& a, const BigInt& b, std::size_t n, BigInt& q, BigInt& r) {
    if (cmpabs(a, b) < 0) {
        q = BigInt();
        r = a;
        return;
    }
    if (n <= mp::tuning.bz * 64) {
        if (b.size() < 2) {
            div_mag(a, b, q, r);
        } else {
            div_knuth(a, b, q, r);
        }
        return;
    }
    if (n % 2) {
        div2n1n(a << 1, b << 1, n + 1, q, r);
        r = r >> 1;
        return;
    }
    std::size_t h = n / 2;
    BigInt b1 = b >> h, b2 = b.low_bits(h), q1, q2, r1;
    div3n2n(a >> n, (a >> h).low_bits(h), b, b1, b2, h, q1, r1);
    div3n2n(r1, a.low_bits(h), b, b1, b2, h, q2, r);
    q = (q1 << h) + q2;
}
void div_mag(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r) {
    if (cmpabs(a, b) < 0) {
        r = a;
        q = BigInt();
        return;
    }
    if (b.size() == 1) {
        std::vector<u64> t(a.size());
        u64 rem = mp::divrem1(t.data(), a.limbs().data(), a.size(), b.limbs()[0]);
        q = BigInt::from_limbs(t.data(), t.size());
        r = BigInt(rem);
        return;
    }
    if (b.size() < mp::tuning.bz || a.size() - b.size() < mp::tuning.bz / 2) {
        div_knuth(a, b, q, r);
        return;
    }
    // Digits of n bits with n = bits(b): schoolbook over Burnikel-Ziegler digits. Round n up so
    // that halving stays even for as long as the recursion needs.
    std::size_t n = b.bits(), unit = 1;
    while (n / unit > mp::tuning.bz * 64) unit *= 2;
    std::size_t nn = (n + unit - 1) / unit * unit, sh = nn - n;
    BigInt bb = b << sh, aa = a << sh;
    std::size_t cnt = (aa.bits() + nn - 1) / nn;
    BigInt rem;
    std::vector<u64> qlimbs;
    q = BigInt();
    std::vector<BigInt> qs(cnt);
    for (std::size_t i = cnt; i-- > 0;) {
        BigInt dig = (aa >> (i * nn)).low_bits(nn), qi, ri;
        div2n1n((rem << nn) + dig, bb, nn, qi, ri);
        rem = std::move(ri);
        qs[i] = std::move(qi);
    }
    // combine quotient digits pairwise so that very long quotients stay subquadratic
    std::size_t w = nn;
    while (qs.size() > 1) {
        std::vector<BigInt> nx;
        for (std::size_t i = 0; i < qs.size(); i += 2)
            nx.push_back(i + 1 < qs.size() ? (qs[i + 1] << w) + qs[i] : qs[i]);
        qs = std::move(nx);
        w *= 2;
    }
    q = qs.empty() ? BigInt() : qs[0];
    r = rem >> sh;
}
}  // namespace

void tdivrem(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r) {
    if (b.is_zero()) throw MathError("division by zero");
    bool an = a.neg_, bn = b.neg_;
    BigInt qq, rr;
    div_mag(an ? -a : a, bn ? -b : b, qq, rr);
    q = an != bn ? -qq : qq;
    r = an ? -rr : rr;
}
void fdivrem(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r) {
    BigInt qq, rr;
    tdivrem(a, b, qq, rr);
    if (!rr.is_zero() && rr.is_neg() != b.is_neg()) {
        qq -= BigInt(1);
        rr += b;
    }
    q = std::move(qq);
    r = std::move(rr);
}
BigInt operator/(const BigInt& a, const BigInt& b) {
    if (a.size() == 1 && b.size() == 1) {
        BigInt r(a.d_[0] / b.d_[0]);
        return a.neg_ != b.neg_ ? -r : r;
    }
    BigInt q, r;
    tdivrem(a, b, q, r);
    return q;
}
BigInt operator%(const BigInt& a, const BigInt& b) {
    BigInt q, r;
    tdivrem(a, b, q, r);
    return r;
}
BigInt fdiv(const BigInt& a, const BigInt& b) {
    BigInt q, r;
    fdivrem(a, b, q, r);
    return q;
}
BigInt mod(const BigInt& a, const BigInt& m) {
    if (!a.is_neg() && cmpabs(a, m) < 0) return a;
    BigInt r = a % m;
    return r.is_neg() ? r + m.abs() : r;
}
BigInt smod(const BigInt& a, const BigInt& m) {
    BigInt r = mod(a, m);
    return cmp(r << 1, m) > 0 ? r - m : r;
}

// ---- gcd --------------------------------------------------------------------
namespace {
struct M2 {
    BigInt a{1}, b{0}, c{0}, d{1};
};
M2 mulm(const M2& x, const M2& y) {
    return {x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d};
}
// One Lehmer round on the top 62 bits; false when a plain division step is needed.
bool lehmer(BigInt& a, BigInt& b, M2* m) {
    std::size_t n = a.bits();
    if (n < 64 || b.bits() + 32 < n) return false;
    i64 x = static_cast<i64>((a >> (n - 62)).low()), y = static_cast<i64>((b >> (n - 62)).low());
    i64 A = 1, B = 0, C = 0, D = 1;
    constexpr i64 LIM = i64(1) << 30;
    while (y + C != 0 && y + D != 0) {
        i64 q = (x + A) / (y + C);
        if (q != (x + B) / (y + D)) break;
        if (q > LIM) break;
        i64 T = A - q * C, U = B - q * D;
        if (T > LIM || T < -LIM || U > LIM || U < -LIM) break;
        A = C;
        C = T;
        B = D;
        D = U;
        T = x - q * y;
        x = y;
        y = T;
    }
    if (B == 0) return false;
    BigInt na = BigInt(A) * a + BigInt(B) * b, nb = BigInt(C) * a + BigInt(D) * b;
    a = std::move(na);
    b = std::move(nb);
    if (m) *m = mulm(M2{BigInt(A), BigInt(B), BigInt(C), BigInt(D)}, *m);
    return true;
}
// Restore a >= b >= 0 with unimodular row operations.
void normal(BigInt& a, BigInt& b, M2& m) {
    if (a.is_neg()) {
        a = -a;
        m.a = -m.a;
        m.b = -m.b;
    }
    if (b.is_neg()) {
        b = -b;
        m.c = -m.c;
        m.d = -m.d;
    }
    if (cmpabs(a, b) < 0) {
        std::swap(a, b);
        std::swap(m.a, m.c);
        std::swap(m.b, m.d);
    }
}
void euclid_step(BigInt& a, BigInt& b, M2* m) {
    BigInt q, r;
    tdivrem(a, b, q, r);
    a = std::move(b);
    b = std::move(r);
    if (m) {
        BigInt na = m->a - q * m->c, nb = m->b - q * m->d;
        m->a = std::move(m->c);
        m->b = std::move(m->d);
        m->c = std::move(na);
        m->d = std::move(nb);
    }
}
// Unimodular M such that M*(a,b) has about half the bits. Any unimodular M preserves the gcd, so
// rounding slips in the recursion cost a little progress but never correctness.
M2 hgcd(BigInt a, BigInt b) {
    M2 m;
    std::size_t n = a.bits(), target = n / 2 + 1;
    if (n < mp::tuning.hgcd * 64 / 2) {
        while (b.bits() > target) {
            BigInt sa = a, sb = b;
            M2 sm = m;
            if (!lehmer(a, b, &m)) {
                euclid_step(a, b, &m);
                continue;
            }
            normal(a, b, m);
            if (b.bits() + 2 < target) {  // overshoot: redo with plain steps
                a = std::move(sa);
                b = std::move(sb);
                m = std::move(sm);
                while (b.bits() > target) euclid_step(a, b, &m);
                break;
            }
        }
        return m;
    }
    std::size_t k = n / 2;
    if (b.bits() > k + 64) {
        m = hgcd(a >> k, b >> k);
        BigInt na = m.a * a + m.b * b, nb = m.c * a + m.d * b;
        a = std::move(na);
        b = std::move(nb);
        normal(a, b, m);
    }
    if (b.bits() > target) euclid_step(a, b, &m);
    if (b.bits() > target) {
        std::size_t n2 = a.bits();
        std::size_t k2 = 2 * target > n2 ? 2 * target - n2 : 0;
        if (n2 > k2 + 64 && b.bits() > k2 + 64) {
            M2 m2 = hgcd(a >> k2, b >> k2);
            m = mulm(m2, m);
        }
    }
    return m;
}
BigInt gcd_core(BigInt a, BigInt b, M2* track) {
    M2 dummy;
    M2& m = track ? *track : dummy;
    normal(a, b, m);
    while (!b.is_zero()) {
        if (b.size() >= mp::tuning.hgcd) {
            if (a.bits() > b.bits() + 64) {
                euclid_step(a, b, track);
                continue;
            }
            M2 h = hgcd(a, b);
            if (h.b.is_zero() && h.c.is_zero()) {
                euclid_step(a, b, track);
                continue;
            }
            BigInt na = h.a * a + h.b * b, nb = h.c * a + h.d * b;
            a = std::move(na);
            b = std::move(nb);
            if (track) m = mulm(h, m);
            normal(a, b, m);
        } else if (a.size() <= 1) {
            if (!track) {
                u64 x = a.low(), y = b.low();
                while (y) {
                    u64 t = x % y;
                    x = y;
                    y = t;
                }
                return BigInt(x);
            }
            euclid_step(a, b, track);
        } else if (!lehmer(a, b, track)) {
            euclid_step(a, b, track);
        } else {
            normal(a, b, m);
        }
    }
    return a;
}
}  // namespace

BigInt gcd(const BigInt& a, const BigInt& b) {
    if (a.is_zero()) return b.abs();
    if (b.is_zero()) return a.abs();
    if (a.is_unit() || b.is_unit()) return BigInt(1);
    return gcd_core(a.abs(), b.abs(), nullptr);
}
BigInt gcd_euclid(const BigInt& a, const BigInt& b) {
    BigInt x = a.abs(), y = b.abs();
    while (!y.is_zero()) {
        BigInt t = x % y;
        x = std::move(y);
        y = std::move(t);
    }
    return x;
}
BigInt xgcd(const BigInt& a, const BigInt& b, BigInt& s, BigInt& t) {
    M2 m;
    BigInt g = gcd_core(a.abs(), b.abs(), &m);
    s = a.is_neg() ? -m.a : m.a;
    t = b.is_neg() ? -m.b : m.b;
    if (g.is_neg()) {
        g = -g;
        s = -s;
        t = -t;
    }
    return g;
}
BigInt lcm(const BigInt& a, const BigInt& b) {
    if (a.is_zero() || b.is_zero()) return {};
    return (a / gcd(a, b) * b).abs();
}
BigInt invmod(const BigInt& a, const BigInt& m) {
    BigInt s, t, g = xgcd(mod(a, m), m, s, t);
    if (!g.is_one()) throw MathError("not invertible modulo " + m.str());
    return mod(s, m);
}

// ---- powers, roots, combinatorics -------------------------------------------
BigInt pow(const BigInt& a, u64 e) {
    if (a.is_one() || e == 0) return BigInt(1);
    if (a.bits() * static_cast<double>(e) > 4e9) throw MathError("power is too large");
    BigInt r(1);
    for (int i = 63 - std::countl_zero(e); i >= 0; --i) {
        r = r * r;
        if ((e >> i) & 1) r = r * a;
    }
    return r;
}
BigInt powmod(const BigInt& a, const BigInt& e, const BigInt& m) {
    if (e.is_neg()) return powmod(invmod(a, m), -e, m);
    if (m.is_one()) return {};
    if (m.is_odd() && m.size() < 64) {
        Mont M(m);
        return M.out(M.pow(M.in(a), e));
    }
    BigInt r(1), x = mod(a, m);
    for (std::size_t i = e.bits(); i-- > 0;) {
        r = r * r % m;
        if (e.bit(i)) r = r * x % m;
    }
    return r;
}
BigInt isqrt(const BigInt& a) {
    if (a.is_neg()) throw MathError("square root of a negative integer");
    if (a.is_zero()) return a;
    std::size_t n = a.bits();
    if (n <= 52) return BigInt(static_cast<u64>(std::sqrt(static_cast<double>(a.low()))));
    // recursive: root of the top half, then one Newton step
    std::size_t k = (n - 1) / 4;
    BigInt top = isqrt(a >> (2 * k)), x = top << k;
    x = (x + a / x) >> 1;
    while (cmp(x * x, a) > 0) x -= BigInt(1);
    while (cmp((x + BigInt(1)) * (x + BigInt(1)), a) <= 0) x += BigInt(1);
    return x;
}
BigInt iroot(const BigInt& a, unsigned k) {
    if (k == 0) throw MathError("zeroth root");
    if (k == 1 || a.is_zero()) return a;
    if (k == 2) return isqrt(a);
    if (a.is_neg()) {
        if (k % 2 == 0) throw MathError("even root of a negative integer");
        return -iroot(-a, k);
    }
    BigInt x = BigInt(1) << (a.bits() / k + 1);
    for (;;) {
        BigInt y = (BigInt(k - 1) * x + a / pow(x, k - 1)) / BigInt(k);
        if (cmp(y, x) >= 0) return x;
        x = std::move(y);
    }
}
bool is_square(const BigInt& a, BigInt* root) {
    if (a.is_neg()) return false;
    u64 r = a.low() & 63;
    if (!((0x0202021202030213ull >> r) & 1) && !a.is_zero()) return false;
    BigInt s = isqrt(a);
    if (s * s != a) return false;
    if (root) *root = s;
    return true;
}
static BigInt prod_range(u64 a, u64 b) {
    if (b < a) return BigInt(1);
    if (b - a < 8) {
        BigInt r(a);
        for (u64 i = a + 1; i <= b; ++i) r *= BigInt(i);
        return r;
    }
    u64 m = a + (b - a) / 2;
    return prod_range(a, m) * prod_range(m + 1, b);
}
BigInt factorial(u64 n) {
    if (n > 2000000) throw MathError("factorial argument is too large");
    return prod_range(1, n);
}
BigInt binomial(const BigInt& n, u64 k) {
    BigInt r(1);
    for (u64 i = 0; i < k; ++i) r = r * (n - BigInt(i)) / BigInt(i + 1);
    return r;
}
int jacobi(BigInt a, BigInt n) {
    if (n.is_neg() || !n.is_odd()) throw MathError("Jacobi symbol needs an odd positive modulus");
    a = mod(a, n);
    int r = 1;
    while (!a.is_zero()) {
        std::size_t s = a.ctz();
        a = a >> s;
        u64 n8 = n.low() & 7;
        if ((s & 1) && (n8 == 3 || n8 == 5)) r = -r;
        if ((a.low() & 3) == 3 && (n8 & 3) == 3) r = -r;
        std::swap(a, n);
        a = mod(a, n);
    }
    return n.is_one() ? r : 0;
}
BigInt sqrtmod(const BigInt& a0, const BigInt& p) {
    BigInt a = mod(a0, p), one(1);
    if (a.is_zero() || p == BigInt(2)) return a;
    if (jacobi(a, p) != 1) throw MathError("not a quadratic residue");
    BigInt q = p - one;
    std::size_t s = q.ctz();
    q = q >> s;
    if (s == 1) return powmod(a, (p + one) >> 2, p);
    BigInt z(2);
    while (jacobi(z, p) != -1) z += one;
    BigInt c = powmod(z, q, p), r = powmod(a, (q + one) >> 1, p), t = powmod(a, q, p);
    std::size_t m = s;
    while (!t.is_one()) {
        std::size_t i = 0;
        BigInt u = t;
        while (!u.is_one()) {
            u = u * u % p;
            ++i;
        }
        BigInt b = c;
        for (std::size_t j = 0; j + i + 1 < m; ++j) b = b * b % p;
        m = i;
        c = b * b % p;
        t = t * c % p;
        r = r * b % p;
    }
    return r;
}

// ---- radix conversion ---------------------------------------------------------
namespace {
struct RadixPowers {  // chunk = base^k fitting a limb, squared repeatedly
    u64 chunk = 1;
    int digits = 0;
    std::vector<BigInt> sq;
    RadixPowers(int base) {
        while (chunk <= ~0ull / static_cast<u64>(base)) {
            chunk *= static_cast<u64>(base);
            ++digits;
        }
        sq.push_back(BigInt(chunk));
    }
    const BigInt& get(std::size_t i) {
        while (sq.size() <= i) sq.push_back(sq.back() * sq.back());
        return sq[i];
    }
};
constexpr char DIG[] = "0123456789abcdefghijklmnopqrstuvwxyz";
// Appends exactly (digits << lvl) characters.
void to_chunks(const BigInt& a, int base, RadixPowers& P, int lvl, std::string& out) {
    if (lvl <= 4) {
        std::size_t cnt = static_cast<std::size_t>(P.digits) << lvl, pos = out.size() + cnt;
        out.resize(pos, '0');
        std::vector<u64> v(a.limbs().data(), a.limbs().data() + a.size());
        std::size_t n = v.size();
        while (n) {
            u64 r = mp::divrem1(v.data(), v.data(), n, P.chunk);
            while (n && !v[n - 1]) --n;
            for (int i = 0; i < P.digits; ++i) {
                out[--pos] = DIG[r % static_cast<u64>(base)];
                r /= static_cast<u64>(base);
            }
        }
        return;
    }
    BigInt q, r;
    tdivrem(a, P.get(static_cast<std::size_t>(lvl) - 1), q, r);
    to_chunks(q, base, P, lvl - 1, out);
    to_chunks(r, base, P, lvl - 1, out);
}
BigInt parse_chunks(std::string_view s, int base, RadixPowers& P) {
    std::size_t d = static_cast<std::size_t>(P.digits);
    std::vector<BigInt> v;
    for (std::size_t end = s.size(); end > 0;) {
        std::size_t beg = end > d ? end - d : 0;
        u64 x = 0;
        for (std::size_t i = beg; i < end; ++i) {
            char c = s[i];
            int k = c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'z' ? c - 'a' + 10 : c >= 'A' && c <= 'Z' ? c - 'A' + 10 : 99;
            if (k >= base) throw MathError("bad digit in integer");
            x = x * static_cast<u64>(base) + static_cast<u64>(k);
        }
        v.push_back(BigInt(x));
        end = beg;
    }
    for (std::size_t lvl = 0; v.size() > 1; ++lvl) {
        std::vector<BigInt> nx;
        for (std::size_t i = 0; i < v.size(); i += 2) nx.push_back(i + 1 < v.size() ? v[i + 1] * P.get(lvl) + v[i] : v[i]);
        v = std::move(nx);
    }
    return v.empty() ? BigInt() : v[0];
}
}  // namespace
BigInt::BigInt(std::string_view s, int base) {
    bool neg = false;
    if (!s.empty() && (s[0] == '-' || s[0] == '+')) {
        neg = s[0] == '-';
        s.remove_prefix(1);
    }
    if (s.empty()) throw MathError("empty integer");
    RadixPowers P(base);
    *this = parse_chunks(s, base, P);
    neg_ = neg && !is_zero();
}
std::string BigInt::str(int base) const {
    if (is_zero()) return "0";
    RadixPowers P(base);
    int lvl = 0;
    while (P.get(static_cast<std::size_t>(lvl)).bits() <= bits()) ++lvl;
    std::string s;
    to_chunks(abs(), base, P, lvl, s);
    std::size_t k = s.find_first_not_of('0');
    s.erase(0, k);
    return neg_ ? "-" + s : s;
}

// ---- Montgomery, random --------------------------------------------------------
Mont::Mont(const BigInt& m) : m_(m), n_(m.size()) {
    if (!m.is_odd()) throw MathError("Montgomery modulus must be odd");
    u64 x = m.low(), y = x;
    for (int i = 0; i < 6; ++i) y *= 2 - x * y;
    ni_ = ~y + 1;
    one_ = mod(BigInt(1) << (64 * n_), m_);
    r2_ = one_ * one_ % m_;
}
BigInt Mont::mul(const BigInt& a, const BigInt& b) const {
    u64 buf[130];
    std::vector<u64> big;
    u64* t = buf;
    if (2 * n_ + 2 > 130) {
        big.resize(2 * n_ + 2);
        t = big.data();
    }
    std::size_t an = a.size(), bn = b.size();
    if (!an || !bn) return {};
    mp::mul(t, a.limbs().data(), an, b.limbs().data(), bn);
    for (std::size_t i = an + bn; i < 2 * n_ + 1; ++i) t[i] = 0;
    const u64* m = m_.limbs().data();
    for (std::size_t i = 0; i < n_; ++i) {
        u64 c = mp::addmul1(t + i, m, n_, t[i] * ni_);
        for (std::size_t j = i + n_; c && j < 2 * n_ + 1; ++j) {
            t[j] += c;
            c = t[j] < c;
        }
    }
    u64* r = t + n_;
    if (r[n_] || mp::cmp(r, n_, m, n_) >= 0) r[n_] -= mp::sub(r, r, n_, m, n_);
    return BigInt::from_limbs(r, n_);
}
BigInt Mont::add(const BigInt& a, const BigInt& b) const {
    BigInt s = a + b;
    return cmpabs(s, m_) >= 0 ? s - m_ : s;
}
BigInt Mont::sub(const BigInt& a, const BigInt& b) const {
    BigInt s = a - b;
    return s.is_neg() ? s + m_ : s;
}
BigInt Mont::pow(const BigInt& a, const BigInt& e) const {
    std::vector<BigInt> tab{one_, a};
    for (int i = 2; i < 16; ++i) tab.push_back(mul(tab.back(), a));
    BigInt r = one_;
    std::size_t w = (e.bits() + 3) / 4;
    for (std::size_t i = w; i-- > 0;) {
        for (int k = 0; k < 4; ++k) r = mul(r, r);
        unsigned d = 0;
        for (unsigned k = 0; k < 4; ++k) d |= static_cast<unsigned>(e.bit(4 * i + k)) << k;
        if (d) r = mul(r, tab[d]);
    }
    return r;
}
Rng::Rng(u64 seed) {
    for (auto& x : s_) {
        seed += 0x9e3779b97f4a7c15ull;
        u64 z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
        x = z ^ (z >> 31);
    }
}
u64 Rng::next() {
    u64 r = std::rotl(s_[1] * 5, 7) * 9, t = s_[1] << 17;
    s_[2] ^= s_[0];
    s_[3] ^= s_[1];
    s_[1] ^= s_[2];
    s_[0] ^= s_[3];
    s_[2] ^= t;
    s_[3] = std::rotl(s_[3], 45);
    return r;
}
BigInt Rng::bits(std::size_t n) {
    std::vector<u64> v(n / 64 + 1);
    for (auto& x : v) x = next();
    v[n / 64] &= n % 64 ? (1ull << (n % 64)) - 1 : 0;
    return BigInt::from_limbs(v.data(), v.size());
}
}  // namespace ab
