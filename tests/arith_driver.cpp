// Line-oriented arithmetic driver: "op hexa hexb ..." -> hex results. Compared with Python by
// tests/arith_oracle.py. With TINY_THRESHOLDS every algorithm is reached by small operands.
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <sstream>

#include "arith/rational.hpp"
using namespace ab;
int main() {
    if (std::getenv("TINY_THRESHOLDS")) mp::tuning = {4, 10, 24, 4, 6};
    std::ios::sync_with_stdio(false);
    std::string line, op, sa, sb, sc;
    while (std::getline(std::cin, line)) {
        std::istringstream is(line);
        is >> op >> sa >> sb >> sc;
        if (op == "dec") {
            std::cout << BigInt(sa).str(16) << "\n";
            continue;
        }
        BigInt a(sa, 16), b(sb, 16);
        BigInt q, r;
        if (op == "add") std::cout << (a + b).str(16);
        else if (op == "sub") std::cout << (a - b).str(16);
        else if (op == "mul") std::cout << (a * b).str(16);
        else if (op == "ntt") {
            if (a.is_zero() || b.is_zero()) std::cout << "0";
            else {
                std::vector<u64> v(a.size() + b.size());
                mp::mul_ntt(v.data(), a.limbs().data(), a.size(), b.limbs().data(), b.size());
                std::cout << BigInt::from_limbs(v.data(), v.size()).str(16);
            }
        } else if (op == "divmod") {
            fdivrem(a, b, q, r);
            std::cout << q.str(16) << " " << r.str(16);
        } else if (op == "tdiv") {
            tdivrem(a, b, q, r);
            std::cout << q.str(16) << " " << r.str(16);
        } else if (op == "gcd") std::cout << gcd(a, b).str(16);
        else if (op == "xgcd") {
            BigInt g = xgcd(a, b, q, r);
            std::cout << g.str(16) << " " << q.str(16) << " " << r.str(16);
        } else if (op == "pow") std::cout << pow(a, b.low()).str(16);
        else if (op == "powmod") std::cout << powmod(a, b, BigInt(sc, 16)).str(16);
        else if (op == "isqrt") std::cout << isqrt(a).str(16);
        else if (op == "iroot") std::cout << iroot(a, static_cast<unsigned>(b.low())).str(16);
        else if (op == "str") std::cout << a.str(10);
        else if (op == "shl") std::cout << (a << b.low()).str(16);
        else if (op == "shr") std::cout << (a >> b.low()).str(16);
        else if (op == "cmp") std::cout << cmp(a, b);
        else if (op == "modu") std::cout << BigInt(a.mod_u64(b.low())).str(16);
        else if (op == "jacobi") std::cout << jacobi(a, b);
        else if (op == "issq") std::cout << (is_square(a) ? 1 : 0);
        else if (op == "fadd") {
            Rational x = Rational(a, b) + Rational(BigInt(sc, 16), BigInt(b + BigInt(7)));
            std::cout << x.num().str(16) << " " << x.den().str(16);
        } else if (op == "fdiv") {
            Rational x = Rational(a, b) / Rational(BigInt(sc, 16), BigInt(b.abs() + BigInt(7)));
            std::cout << x.num().str(16) << " " << x.den().str(16);
        } else std::cout << "?";
        std::cout << "\n";
    }
}
