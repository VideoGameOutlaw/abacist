// Emits balls for random rational inputs: "fn num den prec midnum midden radnum radden".
// tests/ball_oracle.py checks containment against an independent high-precision evaluation.
#include <iostream>

#include "arith/ball.hpp"
using namespace ab;
int main(int argc, char** argv) {
    int n = argc > 1 ? std::stoi(argv[1]) : 1000;
    Rng R(argc > 2 ? std::stoull(argv[2]) : 1);
    const char* fns[] = {"exp", "log", "sin", "cos", "atan", "sqrt", "div", "mul", "add", "pi", "log2", "gamma", "expw", "sinw", "logw"};
    for (int i = 0; i < n; ++i) {
        std::string f = fns[R.below(std::size(fns))];
        i64 prec = 20 + static_cast<i64>(R.below(i % 20 ? 200 : 900));
        BigInt den = R.bits(1 + R.below(60)) + BigInt(1), num = R.bits(1 + R.below(64));
        if (f == "exp" || f == "expw") num = mod(num, den * BigInt(40)) + BigInt(1);
        if (num.is_zero()) num = BigInt(1);
        bool wide = f.back() == 'w';
        if (f == "log" || f == "sqrt" || f == "logw") num += BigInt(1);
        else if (R.next() & 1) num = -num;
        Rational q(num, den);
        Ball x = from_rational(q, prec + 10), y;
        if (wide) {
            u64 m = 1 + R.below(1000);
            x = x.with(Mag::of(m, x.top() - 20 - static_cast<i64>(R.below(30))));
        }
        // a point of the input ball, not its centre
        Rational pt = x.mid() + x.rad() * Rational(BigInt(static_cast<i64>(R.below(2001)) - 1000), BigInt(1000));
        Ball out, s, c;
        std::string g = wide ? f.substr(0, f.size() - 1) : f;
        if (!wide) pt = q;
        if (f == "gamma") prec = std::min<i64>(prec, 160);
        if (g == "div" && add(x, Ball(3), prec).sign() == 0) continue;
        if (g == "exp") out = exp(x, prec);
        else if (g == "log") out = log(x, prec);
        else if (g == "sin") sincos(x, out, c, prec);
        else if (g == "cos") sincos(x, s, out, prec);
        else if (g == "atan") out = atan(x, prec);
        else if (g == "sqrt") out = sqrt(x, prec);
        else if (g == "div") out = div(Ball(1), add(x, Ball(3), prec), prec);
        else if (g == "mul") out = mul(x, x, prec);
        else if (g == "add") out = add(x, from_rational(Rational(BigInt(1), BigInt(3)), prec), prec);
        else if (g == "pi") out = pi(prec);
        else if (g == "log2") out = log2_const(prec);
        else out = euler_gamma(prec);
        auto P = [](const Rational& r) { return r.num().str() + " " + r.den().str(); };
        std::cout << g << " " << P(pt) << " " << prec << " " << P(out.mid()) << " " << P(out.rad()) << "\n";
    }
}
