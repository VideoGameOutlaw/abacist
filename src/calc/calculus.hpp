// Limits (Gruntz), generalised power series, hypergeometric summation (Gosper, Zeilberger).
#pragma once
#include "calc/risch.hpp"

namespace ab {
struct Ser {
    std::map<Rational, Ex> c;   // exponent -> coefficient
    bool exact = true;
    Rational ord;               // error O(w^ord) unless exact
};
Ser series(Ex e, Ex w, Ex logw, int n);                 // expansion at w = 0+
Ex series_at(Ex f, Ex x, Ex a, int n);                  // truncated polynomial part, as an expression
enum class Side { both, plus, minus };
Ex limit(Ex f, Ex x, Ex a, Side side, std::vector<std::string>* steps = nullptr);
int sign_const(Ex e);                                   // rigorous sign of a constant expression

struct Gosper {
    bool summable = false;
    Ex T = nullptr;     // T(k+1) - T(k) = t(k)
    Ex R = nullptr;     // T = R t
    std::string cert;
};
Gosper gosper(Ex t, Ex k);
struct Zeil {
    bool found = false;
    std::vector<Ex> a;  // sum_j a_j F(n+j, k) = G(n, k+1) - G(n, k)
    Ex R = nullptr;     // G = R F
    std::string cert;
};
Zeil zeilberger(Ex F, Ex n, Ex k, int max_order = 4);
}  // namespace ab
