// Differential-field view of expressions: every expression becomes a rational function of finitely
// many kernels (symbols, independent exponentials, logarithms of irreducibles, sines, roots).
#pragma once
#include <optional>

#include "calc/expr.hpp"
#include "poly/mpoly.hpp"

namespace ab {
struct Unknown : MathError {  // "this method cannot decide", as opposed to a wrong input
    using MathError::MathError;
};

class Field {
public:
    struct Rel {
        int v;        // algebraic variable
        int q;        // v^q = value
        RatFunc value;
        bool trig;
    };
    std::vector<Ex> ker;
    std::vector<Rel> rels;

    explicit Field(std::vector<Ex> first = {});   // variables placed first, in order
    void prepare(Ex e);                           // register generators before converting
    RatFunc to(Ex e);
    Ex back(const RatFunc& f) const;
    Ex back(const MPoly& p) const;
    RatFunc normal(const RatFunc& f) const;       // reduced modulo the algebraic relations
    bool zero(const RatFunc& f) const { return reduce(f.n).is_zero(); }
    MPoly reduce(const MPoly& p) const;
    RatFunc derive(const RatFunc& f, Ex x);
    RatFunc dvar(int v, Ex x);                    // derivative of kernel v
    int var(Ex k);                                // index of an atomic kernel, created on demand
    int find(Ex k) const {
        auto it = idx_.find(k);
        return it == idx_.end() ? -1 : it->second;
    }
    bool is_exp_var(int v) const;
    bool is_log_var(int v) const { return is_fn(ker[static_cast<std::size_t>(v)], "log"); }
    RatFunc exp_arg(int v) const;
    RatFunc log_of(const RatFunc& f);             // sum of log kernels
    RatFunc trace(const MPoly& q, int zv, const RatFunc& body) const;  // sum of body over the roots of q(z)

private:
    std::map<Ex, int> idx_;
    struct Gen {
        int v, v2;      // exp: v; trig: v = sin, v2 = cos
        RatFunc arg;
        Ex ex;
    };
    std::vector<Gen> exps_, trigs_;
    std::map<std::pair<int, Ex>, RatFunc> dcache_;
    std::map<Ex, int> rootden_;
    std::map<Ex, RatFunc> memo_;
    void collect(const std::vector<RatFunc>& args, std::vector<Gen>& gens, bool trig);
    bool express(const RatFunc& u, const std::vector<Gen>& gens, std::vector<BigInt>& k) const;
    RatFunc exp_of(const RatFunc& u, Ex ex);
    void trig_of(const RatFunc& u, RatFunc& s, RatFunc& c);
    RatFunc strip_logs(const RatFunc& u, RatFunc& factor);
    RatFunc root(const RatFunc& b, const Rational& e, Ex bex);
    RatFunc rootsum(Ex e);
    void scan(Ex e, std::map<int, std::vector<Ex>>& ex, std::map<int, std::vector<Ex>>& tr);
};
bool zero_test(Ex e);
Ex simplify(Ex e);
Ex together(Ex e);   // normal form without choosing the shorter candidate
Ex factor_expr(Ex e);
}  // namespace ab
