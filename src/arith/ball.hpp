// Midpoint-radius ball arithmetic with rigorous outward rounding.
#pragma once
#include "arith/rational.hpp"

namespace ab {
struct Mag {  // non-negative m * 2^e, m < 2^32, every operation rounds up
    u64 m = 0;
    i64 e = 0;
    static Mag of(u64 m, i64 e);
    static Mag upper(const BigInt& a, i64 e);  // >= |a| 2^e
    bool is_zero() const { return m == 0; }
    BigInt as_big(i64 exp) const;              // ceil(m 2^(e-exp))
};
Mag operator+(const Mag& a, const Mag& b);
Mag operator*(const Mag& a, const Mag& b);

struct Ball {
    BigInt m;
    i64 e = 0;  // midpoint m * 2^e
    Mag r;
    Ball() = default;
    Ball(i64 v) : m(v) {}
    Ball(BigInt v, i64 exp = 0) : m(std::move(v)), e(exp) {}
    Rational mid() const;
    Rational rad() const;
    Rational lo() const { return mid() - rad(); }
    Rational hi() const { return mid() + rad(); }
    bool contains(const Rational& q) const { return lo() <= q && q <= hi(); }
    bool contains_zero() const;
    int sign() const;  // 0 when the ball contains zero
    i64 top() const { return m.is_zero() ? -(i64(1) << 40) : static_cast<i64>(m.bits()) + e; }  // |mid| < 2^top
    Mag mag() const { return Mag::upper(m, e) + r; }
    double to_double() const;
    Ball operator-() const {
        Ball b = *this;
        b.m = -b.m;
        return b;
    }
    Ball shift(i64 k) const;  // times 2^k
    Ball round(i64 prec) const;
    Ball with(const Mag& extra) const {
        Ball b = *this;
        b.r = b.r + extra;
        return b;
    }
    std::string str(int digits) const;  // "d.ddd +/- 1e-k", decimal enclosure
};
Ball from_rational(const Rational& q, i64 prec);
Ball add(const Ball& a, const Ball& b, i64 prec);
Ball sub(const Ball& a, const Ball& b, i64 prec);
Ball mul(const Ball& a, const Ball& b, i64 prec);
Ball div(const Ball& a, const Ball& b, i64 prec);
Ball sqrt(const Ball& a, i64 prec);
Ball powi(const Ball& a, i64 k, i64 prec);
Ball pi(i64 prec);
Ball log2_const(i64 prec);
Ball euler_gamma(i64 prec);
Ball exp(const Ball& a, i64 prec);
Ball log(const Ball& a, i64 prec);
void sincos(const Ball& a, Ball& s, Ball& c, i64 prec);
Ball atan(const Ball& a, i64 prec);
}  // namespace ab
