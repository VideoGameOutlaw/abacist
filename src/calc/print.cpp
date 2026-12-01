// Text, LaTeX and JSON forms of expressions, and the expression parser.
#include <cctype>
#include <cstdio>

#include "calc/expr.hpp"

namespace ab {
namespace {
bool neg_term(Ex e) {
    if (e->k == K::Num) return e->q.sign() < 0;
    return e->k == K::Mul && e->a[0]->k == K::Num && e->a[0]->q.sign() < 0;
}
// Display order for sums: higher polynomial degree first, constants last.
int weight(Ex e) {
    if (e->k == K::Num) return -1;
    if (e->k == K::Pow && is_int(e->a[1]) && e->a[1]->q.num().fits_i64())
        return static_cast<int>(std::clamp<i64>(e->a[1]->q.num().to_i64(), -1000000, 1000000)) * std::max(1, weight(e->a[0]));
    if (e->k == K::Mul) {
        int s = 0;
        for (Ex x : e->a) s += x->k == K::Num ? 0 : weight(x);
        return s;
    }
    if (e->k == K::Sym) return 1;
    if (e->k == K::Pow || e->k == K::Fn) return 1;
    return 0;
}
std::vector<Ex> ordered(Ex e) {
    std::vector<Ex> v = e->a;
    std::stable_sort(v.begin(), v.end(), [](Ex a, Ex b) { return weight(a) > weight(b); });
    return v;
}
int prec(Ex e) {
    if (e->k == K::Add) return 1;
    if (e->k == K::Mul) return 2;
    if (e->k == K::Num) return e->q.sign() < 0 ? 1 : e->q.is_int() ? 9 : 2;
    if (e->k == K::Pow) return is_num(e->a[1]) && e->a[1]->q.sign() < 0 ? 2 : 4;
    return 9;
}
std::string par(const std::string& s, bool p) { return p ? "(" + s + ")" : s; }
void split_frac(Ex e, std::vector<Ex>& n, std::vector<Ex>& d, Rational& c) {
    c = Rational(1);
    std::vector<Ex> parts = e->k == K::Mul ? e->a : std::vector<Ex>{e};
    for (Ex x : parts) {
        if (x->k == K::Num)
            c *= x->q;
        else if (x->k == K::Pow && x->a[0] != E_() && is_num(x->a[1]) && x->a[1]->q.sign() < 0)
            d.push_back(pow(x->a[0], num(-x->a[1]->q)));
        else
            n.push_back(x);
    }
}
}  // namespace
std::string text(Ex e) {
    auto wrap = [](Ex x, int need) { return par(text(x), prec(x) < need); };
    switch (e->k) {
        case K::Num: return e->q.str();
        case K::Sym: return e->s;
        case K::Add: {
            std::string s;
            for (Ex t : ordered(e)) {
                bool n = neg_term(t);
                std::string u = n ? text(neg(t)) : text(t);
                if (n && neg(t)->k == K::Add) u = "(" + u + ")";
                s += s.empty() ? (n ? "-" + u : u) : (n ? " - " : " + ") + u;
            }
            return s;
        }
        case K::Mul: {
            std::vector<Ex> n, d;
            Rational c;
            split_frac(e, n, d, c);
            std::string s;
            bool ng = c.sign() < 0;
            BigInt cn = c.num().abs(), cd = c.den();
            if (!cn.is_one() || n.empty()) s = cn.str();
            for (Ex x : n) s += (s.empty() ? "" : "*") + wrap(x, 3);
            if (!d.empty() || !cd.is_one()) {
                std::string b;
                if (!cd.is_one()) b = cd.str();
                for (Ex x : d) b += (b.empty() ? "" : "*") + wrap(x, 3);
                bool many = d.size() + (cd.is_one() ? 0 : 1) > 1;
                s += "/" + par(b, many);
            }
            return ng ? "-" + s : s;
        }
        case K::Pow: {
            if (e->a[0] == E_()) return "exp(" + text(e->a[1]) + ")";
            if (is_num(e->a[1])) {
                const Rational& q = e->a[1]->q;
                if (q == Rational(BigInt(1), BigInt(2))) return "sqrt(" + text(e->a[0]) + ")";
                if (q.sign() < 0) return "1/" + wrap(pow(e->a[0], num(-q)), 3);
                if (!q.is_int()) return wrap(e->a[0], 5) + "^(" + q.str() + ")";
            }
            return wrap(e->a[0], 5) + "^" + wrap(e->a[1], 5);
        }
        default: break;
    }
    if (e->s == "equation") return text(e->a[0]) + " = " + text(e->a[1]);
    std::string s = e->s + "(";
    if (e->s == "list") s = "[";
    for (std::size_t i = 0; i < e->a.size(); ++i) s += (i ? ", " : "") + text(e->a[i]);
    return s + (e->s == "list" ? "]" : ")");
}
namespace {
std::string lsym(const std::string& s) {
    static const std::set<std::string> greek{"alpha", "beta", "gamma", "delta", "epsilon", "theta", "lambda", "mu", "nu", "xi",
                                             "pi", "rho", "sigma", "tau", "phi", "chi", "psi", "omega", "zeta", "eta", "kappa"};
    if (s == "oo") return "\\infty";
    if (greek.count(s)) return "\\" + s;
    std::size_t i = s.find_first_of("0123456789");
    if (i != std::string::npos && i > 0) return s.substr(0, i) + "_{" + s.substr(i) + "}";
    return s.size() > 1 ? "\\mathrm{" + s + "}" : s;
}
std::string lpar(const std::string& s, bool p) { return p ? "\\left(" + s + "\\right)" : s; }
}  // namespace
std::string latex(Ex e) {
    auto wrap = [](Ex x, int need) { return lpar(latex(x), prec(x) < need); };
    switch (e->k) {
        case K::Num:
            if (e->q.is_int()) return e->q.str();
            return (e->q.sign() < 0 ? "-" : "") + ("\\frac{" + e->q.num().abs().str() + "}{" + e->q.den().str() + "}");
        case K::Sym: return lsym(e->s);
        case K::Add: {
            std::string s;
            for (Ex t : ordered(e)) {
                bool n = neg_term(t);
                std::string u = n ? latex(neg(t)) : latex(t);
                s += s.empty() ? (n ? "-" + u : u) : (n ? " - " : " + ") + u;
            }
            return s;
        }
        case K::Mul: {
            std::vector<Ex> n, d;
            Rational c;
            split_frac(e, n, d, c);
            auto prod = [&](const std::vector<Ex>& v, const BigInt& k) {
                std::string s = k.is_one() && !v.empty() ? "" : k.str();
                for (Ex x : v) {
                    bool digit = x->k == K::Num || (x->k == K::Pow && x->a[0]->k == K::Num && !is_num(x->a[1]));
                    s += (s.empty() ? "" : digit ? " \\cdot " : " ") + (v.size() == 1 && k.is_one() ? latex(x) : wrap(x, 3));
                }
                return s;
            };
            std::string s;
            if (d.empty() && c.den().is_one()) {
                s = c.num().abs().is_one() && n.size() == 1 ? wrap(n[0], 2) : prod(n, c.num().abs());
            } else {
                s = "\\frac{" + prod(n, c.num().abs()) + "}{" + prod(d, c.den()) + "}";
            }
            return c.sign() < 0 ? "-" + s : s;
        }
        case K::Pow: {
            if (e->a[0] == E_()) return "e^{" + latex(e->a[1]) + "}";
            if (is_num(e->a[1])) {
                const Rational& q = e->a[1]->q;
                if (q.sign() < 0) return "\\frac{1}{" + latex(pow(e->a[0], num(-q))) + "}";
                if (q.num().is_one() && q.den() == BigInt(2)) return "\\sqrt{" + latex(e->a[0]) + "}";
                if (q.num().is_one()) return "\\sqrt[" + q.den().str() + "]{" + latex(e->a[0]) + "}";
            }
            return wrap(e->a[0], 5) + "^{" + latex(e->a[1]) + "}";
        }
        default: break;
    }
    auto arg = [&](std::size_t i) { return latex(e->a[i]); };
    if (e->s == "list") {
        std::string s = "\\left[";
        for (std::size_t i = 0; i < e->a.size(); ++i) s += (i ? ", " : "") + arg(i);
        return s + "\\right]";
    }
    if (e->s == "RootSum") return "\\sum_{" + arg(1) + ":\\, " + arg(0) + "=0} " + wrap(e->a[2], 2);
    if (e->s == "binomial") return "\\binom{" + arg(0) + "}{" + arg(1) + "}";
    if (e->s == "factorial") return wrap(e->a[0], 9) + "!";
    if (e->s == "abs") return "\\left|" + arg(0) + "\\right|";
    if (e->s == "equation") return arg(0) + " = " + arg(1);
    if (e->s == "Integral") return "\\int " + wrap(e->a[0], 2) + "\\,d" + arg(1);
    static const std::map<std::string, std::string> names{{"atan", "\\arctan"}, {"asin", "\\arcsin"}, {"acos", "\\arccos"},
        {"log", "\\log"}, {"sin", "\\sin"}, {"cos", "\\cos"}, {"tan", "\\tan"}, {"sinh", "\\sinh"}, {"cosh", "\\cosh"}, {"tanh", "\\tanh"}};
    auto it = names.find(e->s);
    std::string s = (it != names.end() ? it->second : "\\operatorname{" + e->s + "}") + "\\left(";
    for (std::size_t i = 0; i < e->a.size(); ++i) s += (i ? ", " : "") + arg(i);
    return s + "\\right)";
}
std::string jstr(const std::string& s) {
    std::string r = "\"";
    for (char c : s) {
        if (c == '"' || c == '\\') {
            r += '\\';
            r += c;
        } else if (static_cast<unsigned char>(c) < 32 || static_cast<unsigned char>(c) > 126) {
            char b[8];
            std::snprintf(b, sizeof b, "\\u%04x", static_cast<unsigned char>(c));
            r += b;
        } else {
            r += c;
        }
    }
    return r + "\"";
}
std::string json_tree(Ex e) {
    auto list = [&](const std::string& op) {
        std::string s = "[" + jstr(op);
        for (Ex a : e->a) s += "," + json_tree(a);
        return s + "]";
    };
    switch (e->k) {
        case K::Num: return jstr(e->q.str());
        case K::Sym: return "[\"sym\"," + jstr(e->s) + "]";
        case K::Add: return list("+");
        case K::Mul: return list("*");
        case K::Pow: return list("^");
        default: return list(e->s);
    }
}

// ---- parser ----------------------------------------------------------------------
namespace {
class Parser {
    const std::string& s_;
    std::size_t p_ = 0;
    int depth_ = 0;
    struct Guard {
        int& d;
        explicit Guard(int& x) : d(x) {
            if (++d > 400) throw MathError("expression is nested too deeply");
        }
        ~Guard() { --d; }
    };
    void ws() {
        while (p_ < s_.size() && std::isspace(static_cast<unsigned char>(s_[p_]))) ++p_;
    }
    bool eat(char c) {
        ws();
        if (p_ < s_.size() && s_[p_] == c) {
            ++p_;
            return true;
        }
        return false;
    }
    [[noreturn]] void fail(const std::string& m) const {
        throw MathError(m + " at column " + std::to_string(p_ + 1) + " of: " + s_);
    }
    Ex sum() {
        Guard g(depth_);
        std::vector<Ex> v{product()};
        for (;;) {
            if (eat('+'))
                v.push_back(product());
            else if (eat('-'))
                v.push_back(neg(product()));
            else
                return add(v);
        }
    }
    Ex product() {
        Ex r = unary();
        for (;;) {
            ws();
            if (eat('*')) {
                if (eat('*')) fail("use ^ for powers");
                r = mul(r, unary());
            } else if (eat('/')) {
                r = ab::div(r, unary());
            } else {
                return r;
            }
        }
    }
    Ex unary() {
        Guard g(depth_);
        if (eat('-')) return neg(unary());
        if (eat('+')) return unary();
        Ex b = postfix();
        if (eat('^')) {
            Ex e = unary();
            if (is_num(b) && is_int(e) && e->q.num().bits() > 24) throw MathError("exponent is too large");
            return pow(b, e);
        }
        return b;
    }
    Ex postfix() {
        Ex b = primary();
        while (eat('!')) b = fn("factorial", {b});
        return b;
    }
    Ex primary() {
        ws();
        if (p_ >= s_.size()) fail("unexpected end of input");
        char c = s_[p_];
        if (c == '(') {
            ++p_;
            Ex e = equation();
            if (!eat(')')) fail("expected )");
            return e;
        }
        if (c == '[') {
            ++p_;
            std::vector<Ex> v;
            if (!eat(']')) {
                do v.push_back(equation());
                while (eat(','));
                if (!eat(']')) fail("expected ]");
            }
            return fn("list", v);
        }
        if (std::isdigit(static_cast<unsigned char>(c))) {
            std::size_t b = p_;
            while (p_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[p_]))) ++p_;
            BigInt n(std::string_view(s_).substr(b, p_ - b));
            if (p_ + 1 < s_.size() && s_[p_] == '.' && std::isdigit(static_cast<unsigned char>(s_[p_ + 1]))) {
                std::size_t f = ++p_;
                while (p_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[p_]))) ++p_;
                BigInt d = pow(BigInt(10), p_ - f);
                return num(Rational(n * d + BigInt(std::string_view(s_).substr(f, p_ - f)), d));
            }
            return num(Rational(n));
        }
        if (std::isalpha(static_cast<unsigned char>(c)) || c == '_') {
            std::size_t b = p_;
            while (p_ < s_.size() && (std::isalnum(static_cast<unsigned char>(s_[p_])) || s_[p_] == '_' || s_[p_] == '\'')) ++p_;
            std::string id = s_.substr(b, p_ - b);
            if (eat('(')) {
                std::vector<Ex> v;
                if (!eat(')')) {
                    do v.push_back(equation());
                    while (eat(','));
                    if (!eat(')')) fail("expected )");
                }
                return fn(id, v);
            }
            return sym(id);
        }
        fail(std::string("unexpected character '") + c + "'");
    }

public:
    explicit Parser(const std::string& s) : s_(s) {}
    Ex equation() {
        Ex l = sum();
        if (eat('=')) {
            Ex r = sum();
            return fn("equation", {l, r});
        }
        return l;
    }
    Ex all() {
        Ex e = equation();
        ws();
        if (p_ != s_.size()) fail("unexpected text");
        return e;
    }
};
}  // namespace
Ex parse_expr(const std::string& s) {
    Parser p(s);
    return p.all();
}
}  // namespace ab
