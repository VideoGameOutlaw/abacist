// Primality, factoring and discrete logarithms.
#pragma once
#include <memory>
#include <optional>
#include <utility>
#include <vector>

#include "arith/bigint.hpp"

namespace ab {
const std::vector<u32>& small_primes();  // all primes below 2^20
bool is_prime64(u64 n);
bool strong_probable_prime(const BigInt& n, const BigInt& base);
bool strong_lucas(const BigInt& n);
bool is_prime_bpsw(const BigInt& n);
BigInt next_prime(BigInt n);

// Pocklington / Brillhart-Lehmer-Selfridge certificate. `n < 2^40` is proved by trial division.
// Otherwise n - 1 = F * R with F = prod q_i^e_i, every q_i certified recursively, and for every i
// a_i^(n-1) = 1 and gcd(a_i^((n-1)/q_i) - 1, n) = 1 (mod n). F^2 > n, or F^3 > n plus the
// quadratic-discriminant condition.
struct PrimeCert {
    BigInt n;
    struct Wit {
        BigInt q, a;
        unsigned e;
        std::shared_ptr<PrimeCert> cert;
    };
    std::vector<Wit> wit;
};
std::shared_ptr<PrimeCert> prove_prime(const BigInt& n);  // nullptr: composite; throws if n-1 resists
bool check_cert(const PrimeCert& c);

using Factors = std::vector<std::pair<BigInt, unsigned>>;
Factors factor(const BigInt& n);  // |n|, sorted prime factors
BigInt pollard_rho64(u64 n, u64 seed);
BigInt ecm(const BigInt& n, u64 B1, u64 B2, int curves, u64 seed);  // 1 when nothing was found
struct SiqsStats {
    u32 factor_base = 0, multiplier = 0;
    u64 polys = 0, full = 0, partial = 0, combined = 0;
    double seconds = 0;
    struct Rel {
        BigInt ax_b;
        std::vector<u32> primes;
        u32 large;
    };
    std::vector<Rel> sample;
};
BigInt siqs(const BigInt& n, int threads = 4, SiqsStats* st = nullptr);

BigInt euler_phi(const BigInt& n);
BigInt order_mod(const BigInt& g, const BigInt& p, const Factors& group);
// x with g^x = h (mod p), p prime; nullopt when h is outside <g>.
std::optional<BigInt> dlog(const BigInt& g, const BigInt& h, const BigInt& p, Factors* order_factors = nullptr);
BigInt crt(const BigInt& r1, const BigInt& m1, const BigInt& r2, const BigInt& m2);
}  // namespace ab
