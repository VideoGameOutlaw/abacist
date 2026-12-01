// Exact integer linear algebra.
#pragma once
#include <vector>

#include "arith/rational.hpp"

namespace ab {
using ZMat = std::vector<std::vector<BigInt>>;
using QMat = std::vector<std::vector<Rational>>;
ZMat identity(std::size_t n);
ZMat matmul(const ZMat& a, const ZMat& b);
ZMat transpose(const ZMat& a);
BigInt det(ZMat a);                              // Bareiss
std::size_t rref(QMat& a, std::vector<std::size_t>* pivots = nullptr);
bool solve(const QMat& a, const std::vector<Rational>& b, std::vector<Rational>& x,
           std::vector<Rational>* farkas = nullptr);  // farkas: y with yA = 0, y.b = 1 if inconsistent
QMat nullspace(QMat a);
ZMat hnf(const ZMat& a, ZMat* u = nullptr);      // row HNF: u*a = h, u unimodular
void snf(const ZMat& a, ZMat& s, ZMat& u, ZMat& v);  // u*a*v = s
// Integral LLL on the rows of b (delta = 3/4). `gso` receives |b*_i|^2. Rows must be independent.
void lll(ZMat& b, ZMat* u = nullptr, std::vector<Rational>* gso = nullptr);
std::vector<BigInt> charpoly(const ZMat& a);     // det(xI - a), ascending coefficients
}  // namespace ab
