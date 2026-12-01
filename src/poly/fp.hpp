// Dense polynomials over Fp, p an odd prime below 2^62.
#pragma once
#include "poly/upoly.hpp"

namespace ab {
u64 next_prime_below(u64 p);
struct FpPoly {
    std::vector<u64> c;
    int deg() const { return static_cast<int>(c.size()) - 1; }
    bool is_zero() const { return c.empty(); }
    void trim() {
        while (!c.empty() && !c.back()) c.pop_back();
    }
    bool operator==(const FpPoly&) const = default;
};
struct Fp {
    u64 p;
    FpPoly add(const FpPoly& a, const FpPoly& b) const;
    FpPoly sub(const FpPoly& a, const FpPoly& b) const;
    FpPoly mul(const FpPoly& a, const FpPoly& b) const;
    void divrem(const FpPoly& a, const FpPoly& b, FpPoly& q, FpPoly& r) const;
    FpPoly rem(const FpPoly& a, const FpPoly& b) const;
    FpPoly quo(const FpPoly& a, const FpPoly& b) const;
    FpPoly monic(const FpPoly& a) const;
    FpPoly scale(const FpPoly& a, u64 k) const;
    FpPoly gcd(FpPoly a, FpPoly b) const;
    FpPoly xgcd(const FpPoly& a, const FpPoly& b, FpPoly& s, FpPoly& t) const;
    FpPoly diff(const FpPoly& a) const;
    FpPoly powmod(const FpPoly& a, const BigInt& e, const FpPoly& m) const;
    FpPoly from(const ZPoly& z) const;
    std::vector<std::pair<FpPoly, int>> ddf(const FpPoly& f) const;         // monic square-free
    std::vector<FpPoly> edf(const FpPoly& f, int d, Rng& R) const;          // Cantor-Zassenhaus
    std::vector<FpPoly> factor_sqfree(const FpPoly& f, Rng& R) const;       // monic square-free
    std::vector<std::pair<FpPoly, int>> factor(const FpPoly& f, Rng& R) const;  // any nonzero f
};
}  // namespace ab
