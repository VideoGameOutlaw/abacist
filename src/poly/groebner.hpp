// Groebner bases by a signature algorithm (GVW), with cofactors back to the generators.
#pragma once
#include "poly/mpoly.hpp"

namespace ab {
struct MonoOrder {
    enum Kind { lex, grlex, grevlex, elim } kind = grevlex;
    int nv = NVARS;    // variables 0..nv-1, variable 0 largest
    int block = 0;     // elim: the first `block` variables are larger than the rest
    int cmp(const Mono& a, const Mono& b) const;
};
template <class C>
struct GbResult {
    std::vector<MPolyT<C>> basis;                  // reduced, monic
    std::vector<std::vector<MPolyT<C>>> cof;       // basis[i] = sum cof[i][j] * gens[j]
    u64 pairs = 0, zero = 0, covered = 0;
};
template <class C>
GbResult<C> groebner(const std::vector<MPolyT<C>>& gens, const MonoOrder& ord, bool cofactors);
// Over Q: runs the algorithm modulo primes, reconstructs basis and cofactors, and accepts only after
// exact verification over Q (membership identity, generators reduce to 0, S-polynomials reduce to 0).
GbResult<Rational> groebner_q(const std::vector<MPoly>& gens, const MonoOrder& ord);
template <class C>
Mono leading(const MPolyT<C>& f, const MonoOrder& ord);
// f = sum q_i g_i + r with no term of r divisible by a leading monomial
template <class C>
MPolyT<C> normal_form(const MPolyT<C>& f, const std::vector<MPolyT<C>>& g, const MonoOrder& ord,
                      std::vector<MPolyT<C>>* q = nullptr);
template <class C>
MPolyT<C> spoly(const MPolyT<C>& a, const MPolyT<C>& b, const MonoOrder& ord);
}  // namespace ab
