// Timings of the arithmetic core and of a few algorithms; tests/bench.py adds Python's numbers.
#include <chrono>
#include <cstdio>

#include "nt/nt.hpp"
#include "poly/groebner.hpp"
using namespace ab;
template <class F>
static double timed(F f) {
    using C = std::chrono::steady_clock;
    double best = 1e9, total = 0;
    for (int i = 0; i < 200 && (total < 0.15 || i < 2); ++i) {
        auto t = C::now();
        f();
        double d = std::chrono::duration<double>(C::now() - t).count();
        total += d;
        best = std::min(best, d);
    }
    return best;
}
int main(int argc, char**) {
    Rng R(1);
    for (std::size_t digits : {100, 1000, 10000, 100000, 1000000}) {
        std::size_t bits = static_cast<std::size_t>(static_cast<double>(digits) * 3.321928);
        BigInt a = R.bits(bits), b = R.bits(bits), c = a * b + R.bits(bits - 5);
        std::printf("mul %zu %.3e\n", digits, timed([&] { volatile bool z = (a * b).is_zero(); (void)z; }));
        std::printf("div %zu %.3e\n", digits, timed([&] { BigInt q, r; tdivrem(c, a, q, r); }));
        if (digits <= 100000) std::printf("gcd %zu %.3e\n", digits, timed([&] { gcd(a, b); }));
        std::printf("str %zu %.3e\n", digits, timed([&] { a.str(); }));
    }
    if (argc > 1) {
        for (int half : {75, 85, 95, 105, 115}) {
            BigInt p = next_prime(R.bits(static_cast<std::size_t>(half)) + (BigInt(1) << static_cast<std::size_t>(half))),
                   q = next_prime(R.bits(static_cast<std::size_t>(half)) + (BigInt(1) << static_cast<std::size_t>(half)));
            BigInt n = p * q, f;
            double t = timed([&] { f = siqs(n, 4); });
            std::printf("siqs %zu %.3f %d\n", n.str().size(), t, f == p || f == q);
            std::fflush(stdout);
        }
    }
}
