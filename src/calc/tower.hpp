// Internal: the tower C(x)(theta_1)...(theta_n) and the Risch differential equation.
#pragma once
#include "calc/risch.hpp"

namespace ab {
using RPoly = UPoly<RatFunc>;
struct LogPart {
    RatFunc c;      // coefficient (a constant), or unused when q is nonzero
    MPoly arg;      // primitive argument
    MPoly q;        // minimal polynomial of the coefficient in z, for RootSum parts
    RatFunc S;      // argument with z
};
struct NotElementary {
    std::string why, cert;
};
struct Parts {
    RatFunc v;
    std::vector<LogPart> logs;
};
class Tower {
public:
    Field& F;
    Ex x;
    std::vector<int> t;        // variable index of each level; t[0] is x
    int z = -1;
    std::vector<std::string> steps;

    Tower(Field& f, Ex x_) : F(f), x(x_) {}
    void build(const RatFunc& f);
    int levels() const { return static_cast<int>(t.size()); }
    int tv(int l) const { return t[static_cast<std::size_t>(l)]; }
    bool is_exp(int l) const { return l > 0 && F.is_exp_var(tv(l)); }
    RatFunc theta(int l) const { return RatFunc(MPoly::var(tv(l))); }
    RatFunc D(const RatFunc& f) { return F.derive(f, x); }
    bool constant(const RatFunc& f) { return D(f).is_zero(); }
    RatFunc eta(int l) { return D(theta(l)) / theta(l); }
    RPoly up(const RatFunc& f, int l) const;       // f must be polynomial in theta_l
    RatFunc down(const RPoly& p, int l) const;
    RPoly DP(const RPoly& p, int l) { return up(D(down(p, l)), l); }
    void numden(const RatFunc& f, int l, RPoly& n, RPoly& d) const;
    std::string show(const RatFunc& f) const { return text(F.back(f)); }
    std::string tree(const RatFunc& f) const { return json_tree(F.back(f)); }

    Parts integrate(const RatFunc& f, int l, int L);               // throws NotElementary or Unknown
    void absorb(Parts& p, int L);                                  // move known logarithms into v
    RatFunc log_derivative(const LogPart& p);
    std::optional<RatFunc> rde(RatFunc f, RatFunc g, int l);       // D y + f y = g in K_l
    // a = D b + c D(theta_l) with b in K_{l-1}, c constant
    bool limited(const RatFunc& a, int l, RatFunc& b, RatFunc& c);
    std::optional<RatFunc> log_deriv(const RatFunc& h, int l);     // u with Du/u = h
private:
    void hermite(RPoly a, RPoly d, int l, RatFunc& g, RPoly& ra, RPoly& rd);
    void residues(const RPoly& a, const RPoly& d, int l, std::vector<LogPart>& out);
    std::optional<RPoly> poly_rde(RPoly b, RPoly c, int n, int l);
    std::optional<RatFunc> rde_top(const RatFunc& f, const RatFunc& g, int l);
    bool exp_special(const RatFunc& alpha, int l, i64& m);         // alpha = m eta + Du/u, u in K_{l-1}
    MPoly clear(const RPoly& p, int l) const;
};
}  // namespace ab
