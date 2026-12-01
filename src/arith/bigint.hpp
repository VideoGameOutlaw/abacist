// Arbitrary-precision signed integers.
#pragma once
#include <compare>
#include <concepts>
#include <functional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

#include "arith/limbs.hpp"

namespace ab {

struct MathError : std::runtime_error {
    using std::runtime_error::runtime_error;
};

class BigInt {
    Limbs d_;
    bool neg_ = false;
    void fix() {
        d_.trim();
        if (d_.empty()) neg_ = false;
    }
    static void add_mag(BigInt& r, const BigInt& a, const BigInt& b);
    static void sub_mag(BigInt& r, const BigInt& a, const BigInt& b);  // |a| >= |b|
    static void addsub(BigInt& r, const BigInt& a, const BigInt& b, bool bneg);

public:
    BigInt() = default;
    template <std::signed_integral T>
    BigInt(T v) {
        i64 x = static_cast<i64>(v);
        if (x) d_.push_back(x < 0 ? ~static_cast<u64>(x) + 1 : static_cast<u64>(x));
        neg_ = x < 0;
    }
    template <std::unsigned_integral T>
    BigInt(T v) {
        if (v) d_.push_back(static_cast<u64>(v));
    }
    explicit BigInt(std::string_view s, int base = 10);
    static BigInt from_limbs(const u64* p, std::size_t n, bool neg = false);
    static BigInt from_double(double v);  // exact truncation toward zero

    const Limbs& limbs() const { return d_; }
    std::size_t size() const { return d_.size(); }
    bool is_zero() const { return d_.empty(); }
    bool is_one() const { return !neg_ && d_.size() == 1 && d_[0] == 1; }
    bool is_unit() const { return d_.size() == 1 && d_[0] == 1; }
    bool is_neg() const { return neg_; }
    bool is_odd() const { return !d_.empty() && (d_[0] & 1); }
    int sign() const { return d_.empty() ? 0 : neg_ ? -1 : 1; }
    std::size_t bits() const;
    bool bit(std::size_t i) const { return i / 64 < d_.size() && ((d_[i / 64] >> (i % 64)) & 1); }
    std::size_t ctz() const;
    bool fits_i64() const;
    bool fits_u64() const { return !neg_ && d_.size() <= 1; }
    i64 to_i64() const;
    u64 low() const { return d_.empty() ? 0 : d_[0]; }
    double to_double() const;
    u64 mod_u64(u64 m) const;  // non-negative residue
    std::string str(int base = 10) const;
    std::size_t hash() const;

    BigInt operator-() const {
        BigInt r = *this;
        if (!r.is_zero()) r.neg_ = !r.neg_;
        return r;
    }
    BigInt abs() const {
        BigInt r = *this;
        r.neg_ = false;
        return r;
    }
    friend int cmp(const BigInt& a, const BigInt& b);
    friend int cmpabs(const BigInt& a, const BigInt& b);
    friend bool operator==(const BigInt& a, const BigInt& b) { return cmp(a, b) == 0; }
    friend std::strong_ordering operator<=>(const BigInt& a, const BigInt& b) { return cmp(a, b) <=> 0; }
    friend BigInt operator+(const BigInt& a, const BigInt& b);
    friend BigInt operator-(const BigInt& a, const BigInt& b);
    friend BigInt operator*(const BigInt& a, const BigInt& b);
    BigInt& operator+=(const BigInt& b) { return *this = *this + b; }
    BigInt& operator-=(const BigInt& b) { return *this = *this - b; }
    BigInt& operator*=(const BigInt& b) { return *this = *this * b; }
    BigInt operator<<(std::size_t s) const;
    BigInt operator>>(std::size_t s) const;  // truncates the magnitude
    BigInt low_bits(std::size_t s) const;    // |x| mod 2^s

    friend void tdivrem(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r);
    friend void fdivrem(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r);
    friend BigInt operator/(const BigInt& a, const BigInt& b);  // truncated
    friend BigInt operator%(const BigInt& a, const BigInt& b);  // truncated
    BigInt& operator/=(const BigInt& b) { return *this = *this / b; }
    BigInt& operator%=(const BigInt& b) { return *this = *this % b; }
};

int cmp(const BigInt& a, const BigInt& b);
int cmpabs(const BigInt& a, const BigInt& b);
void tdivrem(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r);
void fdivrem(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r);
BigInt fdiv(const BigInt& a, const BigInt& b);
BigInt mod(const BigInt& a, const BigInt& m);       // in [0, m)
BigInt smod(const BigInt& a, const BigInt& m);      // symmetric, in (-m/2, m/2]
BigInt gcd(const BigInt& a, const BigInt& b);
BigInt gcd_euclid(const BigInt& a, const BigInt& b);
BigInt xgcd(const BigInt& a, const BigInt& b, BigInt& s, BigInt& t);  // s*a + t*b = g >= 0
BigInt lcm(const BigInt& a, const BigInt& b);
BigInt invmod(const BigInt& a, const BigInt& m);    // throws if not invertible
BigInt powmod(const BigInt& a, const BigInt& e, const BigInt& m);
BigInt pow(const BigInt& a, u64 e);
BigInt isqrt(const BigInt& a);
BigInt iroot(const BigInt& a, unsigned k);
bool is_square(const BigInt& a, BigInt* root = nullptr);
BigInt factorial(u64 n);
BigInt binomial(const BigInt& n, u64 k);
int jacobi(BigInt a, BigInt n);
BigInt sqrtmod(const BigInt& a, const BigInt& p);   // p an odd prime, a a residue

// Montgomery arithmetic for an odd modulus, values kept in Montgomery form.
class Mont {
    BigInt m_;
    std::size_t n_;
    u64 ni_;
    BigInt r2_, one_;

public:
    explicit Mont(const BigInt& m);
    const BigInt& modulus() const { return m_; }
    BigInt mul(const BigInt& a, const BigInt& b) const;
    BigInt in(const BigInt& a) const { return mul(mod(a, m_), r2_); }
    BigInt out(const BigInt& a) const { return mul(a, BigInt(1)); }
    const BigInt& one() const { return one_; }
    BigInt add(const BigInt& a, const BigInt& b) const;
    BigInt sub(const BigInt& a, const BigInt& b) const;
    BigInt pow(const BigInt& a, const BigInt& e) const;
};

class Rng {  // xoshiro256**, fixed seed so every run is reproducible
    u64 s_[4];

public:
    explicit Rng(u64 seed = 1);
    u64 next();
    u64 below(u64 n) { return n ? next() % n : 0; }
    BigInt bits(std::size_t n);
    BigInt below(const BigInt& n) { return mod(bits(n.bits() + 64), n); }
};
}  // namespace ab

template <>
struct std::hash<ab::BigInt> {
    std::size_t operator()(const ab::BigInt& b) const { return b.hash(); }
};
