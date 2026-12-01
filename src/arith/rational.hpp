#pragma once
#include <cmath>

#include "arith/bigint.hpp"

namespace ab {
class Rational {
    BigInt n_, d_{1};

public:
    Rational() = default;
    template <std::integral T>
    Rational(T v) : n_(v) {}
    Rational(BigInt n) : n_(std::move(n)) {}
    Rational(BigInt n, BigInt d) : n_(std::move(n)), d_(std::move(d)) {
        if (d_.is_zero()) throw MathError("division by zero");
        if (d_.is_neg()) {
            n_ = -n_;
            d_ = -d_;
        }
        if (!d_.is_one()) {
            BigInt g = gcd(n_, d_);
            if (!g.is_one()) {
                n_ /= g;
                d_ /= g;
            }
        }
    }
    const BigInt& num() const { return n_; }
    const BigInt& den() const { return d_; }
    bool is_zero() const { return n_.is_zero(); }
    bool is_one() const { return n_.is_one() && d_.is_one(); }
    bool is_int() const { return d_.is_one(); }
    int sign() const { return n_.sign(); }
    Rational inv() const { return Rational(d_, n_); }
    Rational abs() const { return sign() < 0 ? -*this : *this; }
    double to_double() const {
        std::size_t a = n_.bits(), b = d_.bits();
        if (a < 1000 && b < 1000) return n_.to_double() / d_.to_double();
        i64 sh = static_cast<i64>(a) - static_cast<i64>(b) - 64;
        BigInt q = sh < 0 ? (n_ << static_cast<std::size_t>(-sh)) / d_ : n_ / (d_ << static_cast<std::size_t>(sh));
        return std::ldexp(q.to_double(), static_cast<int>(std::clamp<i64>(sh, -4000, 4000)));
    }
    std::string str() const { return d_.is_one() ? n_.str() : n_.str() + "/" + d_.str(); }
    std::size_t hash() const { return n_.hash() * 31 + d_.hash(); }
    Rational operator-() const {
        Rational r = *this;
        r.n_ = -r.n_;
        return r;
    }
    friend Rational operator+(const Rational& a, const Rational& b) {
        if (a.d_.is_one() && b.d_.is_one()) return Rational(a.n_ + b.n_);
        return Rational(a.n_ * b.d_ + b.n_ * a.d_, a.d_ * b.d_);
    }
    friend Rational operator-(const Rational& a, const Rational& b) {
        if (a.d_.is_one() && b.d_.is_one()) return Rational(a.n_ - b.n_);
        return Rational(a.n_ * b.d_ - b.n_ * a.d_, a.d_ * b.d_);
    }
    friend Rational operator*(const Rational& a, const Rational& b) {
        if (a.d_.is_one() && b.d_.is_one()) return Rational(a.n_ * b.n_);
        return Rational(a.n_ * b.n_, a.d_ * b.d_);
    }
    friend Rational operator/(const Rational& a, const Rational& b) { return Rational(a.n_ * b.d_, a.d_ * b.n_); }
    Rational& operator+=(const Rational& b) { return *this = *this + b; }
    Rational& operator-=(const Rational& b) { return *this = *this - b; }
    Rational& operator*=(const Rational& b) { return *this = *this * b; }
    friend bool operator==(const Rational& a, const Rational& b) { return a.n_ == b.n_ && a.d_ == b.d_; }
    friend std::strong_ordering operator<=>(const Rational& a, const Rational& b) {
        return cmp(a.n_ * b.d_, b.n_ * a.d_) <=> 0;
    }
};
inline Rational pow(const Rational& a, i64 e) {
    if (e < 0) return pow(a.inv(), -e);
    return Rational(pow(a.num(), static_cast<u64>(e)), pow(a.den(), static_cast<u64>(e)));
}
}  // namespace ab
