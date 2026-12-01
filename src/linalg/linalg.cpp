#include "linalg/linalg.hpp"

namespace ab {
ZMat identity(std::size_t n) {
    ZMat m(n, std::vector<BigInt>(n));
    for (std::size_t i = 0; i < n; ++i) m[i][i] = BigInt(1);
    return m;
}
ZMat matmul(const ZMat& a, const ZMat& b) {
    if (!a.empty() && a[0].size() != b.size()) throw MathError("matrix shapes do not match");
    std::size_t m = b.empty() ? 0 : b[0].size();
    ZMat r(a.size(), std::vector<BigInt>(m));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t k = 0; k < b.size(); ++k)
            if (!a[i][k].is_zero())
                for (std::size_t j = 0; j < m; ++j) r[i][j] += a[i][k] * b[k][j];
    return r;
}
ZMat transpose(const ZMat& a) {
    ZMat r(a.empty() ? 0 : a[0].size(), std::vector<BigInt>(a.size()));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j) r[j][i] = a[i][j];
    return r;
}
BigInt det(ZMat a) {
    std::size_t n = a.size();
    if (n && a[0].size() != n) throw MathError("determinant of a non-square matrix");
    BigInt prev(1);
    bool neg = false;
    for (std::size_t k = 0; k + 1 < n; ++k) {
        if (a[k][k].is_zero()) {
            std::size_t i = k + 1;
            while (i < n && a[i][k].is_zero()) ++i;
            if (i == n) return {};
            std::swap(a[i], a[k]);
            neg = !neg;
        }
        for (std::size_t i = k + 1; i < n; ++i)
            for (std::size_t j = k + 1; j < n; ++j) a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) / prev;
        prev = a[k][k];
    }
    if (!n) return BigInt(1);
    return neg ? -a[n - 1][n - 1] : a[n - 1][n - 1];
}
std::size_t rref(QMat& a, std::vector<std::size_t>* pivots) {
    std::size_t r = 0, m = a.empty() ? 0 : a[0].size();
    for (std::size_t c = 0; c < m && r < a.size(); ++c) {
        std::size_t p = r;
        while (p < a.size() && a[p][c].is_zero()) ++p;
        if (p == a.size()) continue;
        std::swap(a[p], a[r]);
        Rational inv = a[r][c].inv();
        for (std::size_t j = c; j < m; ++j) a[r][j] *= inv;
        for (std::size_t i = 0; i < a.size(); ++i) {
            if (i == r || a[i][c].is_zero()) continue;
            Rational k = a[i][c];
            for (std::size_t j = c; j < m; ++j)
                if (!a[r][j].is_zero()) a[i][j] -= k * a[r][j];
        }
        if (pivots) pivots->push_back(c);
        ++r;
    }
    return r;
}
bool solve(const QMat& a, const std::vector<Rational>& b, std::vector<Rational>& x, std::vector<Rational>* farkas) {
    std::size_t n = a.size(), m = n ? a[0].size() : 0;
    QMat t(n, std::vector<Rational>(m + 1 + (farkas ? n : 0)));
    for (std::size_t i = 0; i < n; ++i) {
        for (std::size_t j = 0; j < m; ++j) t[i][j] = a[i][j];
        t[i][m] = b[i];
        if (farkas) t[i][m + 1 + i] = Rational(1);
    }
    std::size_t r = 0;
    std::vector<std::size_t> piv;
    for (std::size_t c = 0; c < m && r < n; ++c) {
        std::size_t p = r;
        while (p < n && t[p][c].is_zero()) ++p;
        if (p == n) continue;
        std::swap(t[p], t[r]);
        Rational inv = t[r][c].inv();
        for (auto& v : t[r]) v *= inv;
        for (std::size_t i = 0; i < n; ++i) {
            if (i == r || t[i][c].is_zero()) continue;
            Rational k = t[i][c];
            for (std::size_t j = 0; j < t[i].size(); ++j)
                if (!t[r][j].is_zero()) t[i][j] -= k * t[r][j];
        }
        piv.push_back(c);
        ++r;
    }
    for (std::size_t i = r; i < n; ++i)
        if (!t[i][m].is_zero()) {
            if (farkas) {
                Rational k = t[i][m].inv();
                farkas->assign(n, Rational());
                for (std::size_t j = 0; j < n; ++j) (*farkas)[j] = t[i][m + 1 + j] * k;
            }
            return false;
        }
    x.assign(m, Rational());
    for (std::size_t i = 0; i < r; ++i) x[piv[i]] = t[i][m];
    return true;
}
QMat nullspace(QMat a) {
    std::vector<std::size_t> piv;
    std::size_t m = a.empty() ? 0 : a[0].size();
    rref(a, &piv);
    std::vector<char> isp(m, 0);
    for (auto p : piv) isp[p] = 1;
    QMat out;
    for (std::size_t f = 0; f < m; ++f) {
        if (isp[f]) continue;
        std::vector<Rational> v(m);
        v[f] = Rational(1);
        for (std::size_t i = 0; i < piv.size(); ++i) v[piv[i]] = -a[i][f];
        out.push_back(v);
    }
    return out;
}
namespace {
void row_axpy(std::vector<BigInt>& a, const BigInt& k, const std::vector<BigInt>& b) {  // a -= k b
    if (k.is_zero()) return;
    for (std::size_t j = 0; j < a.size(); ++j)
        if (!b[j].is_zero()) a[j] -= k * b[j];
}
void row_neg(std::vector<BigInt>& a) {
    for (auto& x : a) x = -x;
}
}  // namespace
ZMat hnf(const ZMat& a, ZMat* u) {
    ZMat h = a, U = identity(a.size());
    std::size_t n = h.size(), m = n ? h[0].size() : 0, r = 0;
    for (std::size_t c = 0; c < m && r < n; ++c) {
        for (;;) {  // bring the smallest nonzero entry up, reduce the rest
            std::size_t p = n;
            for (std::size_t i = r; i < n; ++i)
                if (!h[i][c].is_zero() && (p == n || cmpabs(h[i][c], h[p][c]) < 0)) p = i;
            if (p == n) break;
            std::swap(h[p], h[r]);
            std::swap(U[p], U[r]);
            bool done = true;
            for (std::size_t i = r + 1; i < n; ++i) {
                if (h[i][c].is_zero()) continue;
                BigInt q = h[i][c] / h[r][c];
                row_axpy(h[i], q, h[r]);
                row_axpy(U[i], q, U[r]);
                done &= h[i][c].is_zero();
            }
            if (done) break;
        }
        if (h[r][c].is_zero()) continue;
        if (h[r][c].is_neg()) {
            row_neg(h[r]);
            row_neg(U[r]);
        }
        for (std::size_t i = 0; i < r; ++i) {
            BigInt q = fdiv(h[i][c], h[r][c]);
            row_axpy(h[i], q, h[r]);
            row_axpy(U[i], q, U[r]);
        }
        ++r;
    }
    if (u) *u = U;
    return h;
}
void snf(const ZMat& a, ZMat& s, ZMat& u, ZMat& v) {
    s = a;
    std::size_t n = a.size(), m = n ? a[0].size() : 0;
    u = identity(n);
    ZMat vt = identity(m);  // transposed column transform
    auto col_axpy = [&](std::size_t j, const BigInt& k, std::size_t c) {
        if (k.is_zero()) return;
        for (auto& row : s) row[j] -= k * row[c];
        row_axpy(vt[j], k, vt[c]);
    };
    auto col_swap = [&](std::size_t i, std::size_t j) {
        if (i == j) return;
        for (auto& row : s) std::swap(row[i], row[j]);
        std::swap(vt[i], vt[j]);
    };
    for (std::size_t t = 0; t < std::min(n, m); ++t) {
        for (;;) {
            std::size_t pi = n, pj = m;
            for (std::size_t i = t; i < n; ++i)
                for (std::size_t j = t; j < m; ++j)
                    if (!s[i][j].is_zero() && (pi == n || cmpabs(s[i][j], s[pi][pj]) < 0)) pi = i, pj = j;
            if (pi == n) break;
            std::swap(s[pi], s[t]);
            std::swap(u[pi], u[t]);
            col_swap(pj, t);
            bool clean = true;
            for (std::size_t i = t + 1; i < n; ++i) {
                BigInt q = s[i][t] / s[t][t];
                row_axpy(s[i], q, s[t]);
                row_axpy(u[i], q, u[t]);
                clean &= s[i][t].is_zero();
            }
            for (std::size_t j = t + 1; j < m; ++j) {
                col_axpy(j, s[t][j] / s[t][t], t);
                clean &= s[t][j].is_zero();
            }
            if (!clean) continue;
            bool div = true;
            for (std::size_t i = t + 1; i < n && div; ++i)
                for (std::size_t j = t + 1; j < m; ++j)
                    if (!(s[i][j] % s[t][t]).is_zero()) {
                        row_axpy(s[t], BigInt(-1), s[i]);
                        row_axpy(u[t], BigInt(-1), u[i]);
                        div = false;
                        break;
                    }
            if (div) break;
        }
        if (s[t][t].is_neg()) {
            row_neg(s[t]);
            row_neg(u[t]);
        }
    }
    v = transpose(vt);
}

// Cohen, Algorithm 2.6.7: all Gram-Schmidt data kept as integers d_i and lambda_ij.
void lll(ZMat& b, ZMat* u, std::vector<Rational>* gso) {
    std::size_t n = b.size();
    if (!n) return;
    ZMat U = identity(n);
    std::vector<BigInt> d(n + 1);
    d[0] = BigInt(1);
    ZMat L(n, std::vector<BigInt>(n));
    auto dot = [&](const std::vector<BigInt>& x, const std::vector<BigInt>& y) {
        BigInt s;
        for (std::size_t i = 0; i < x.size(); ++i)
            if (!x[i].is_zero() && !y[i].is_zero()) s += x[i] * y[i];
        return s;
    };
    std::size_t k = 0, kmax = 0;
    bool first = true;
    auto gs = [&](std::size_t kk) {
        for (std::size_t j = 0; j <= kk; ++j) {
            BigInt t = dot(b[kk], b[j]);
            for (std::size_t i = 0; i < j; ++i) t = (d[i + 1] * t - L[kk][i] * L[j][i]) / d[i];
            if (j < kk)
                L[kk][j] = t;
            else {
                if (t.is_zero()) throw MathError("LLL needs linearly independent rows");
                d[kk + 1] = t;
            }
        }
    };
    auto red = [&](std::size_t kk, std::size_t l) {
        BigInt two = L[kk][l] << 1;
        if (cmpabs(two, d[l + 1]) <= 0) return;
        BigInt q = fdiv(two + d[l + 1], d[l + 1] << 1);
        row_axpy(b[kk], q, b[l]);
        row_axpy(U[kk], q, U[l]);
        L[kk][l] -= q * d[l + 1];
        for (std::size_t i = 0; i < l; ++i) L[kk][i] -= q * L[l][i];
    };
    while (k < n) {
        if (first || k > kmax) {
            kmax = k;
            gs(k);
            first = false;
        }
        if (k == 0) {
            ++k;
            continue;
        }
        red(k, k - 1);
        // Lovasz: d_{k+1} d_{k-1} >= 3/4 d_k^2 - lambda^2
        BigInt lhs = BigInt(4) * (d[k + 1] * d[k - 1] + L[k][k - 1] * L[k][k - 1]), rhs = BigInt(3) * d[k] * d[k];
        if (lhs < rhs) {
            std::swap(b[k], b[k - 1]);
            std::swap(U[k], U[k - 1]);
            for (std::size_t j = 0; j + 1 < k; ++j) std::swap(L[k][j], L[k - 1][j]);
            BigInt lam = L[k][k - 1], B = (d[k - 1] * d[k + 1] + lam * lam) / d[k];
            for (std::size_t i = k + 1; i <= kmax; ++i) {
                BigInt t = L[i][k];
                L[i][k] = (d[k + 1] * L[i][k - 1] - lam * t) / d[k];
                L[i][k - 1] = (B * t + lam * L[i][k]) / d[k + 1];
            }
            d[k] = B;
            if (k > 1) --k;
        } else {
            for (std::size_t l = k - 1; l-- > 0;) red(k, l);
            ++k;
        }
    }
    if (u) *u = U;
    if (gso) {
        gso->clear();
        for (std::size_t i = 0; i < n; ++i) gso->push_back(Rational(d[i + 1], d[i]));
    }
}
// Faddeev-LeVerrier with exact division.
std::vector<BigInt> charpoly(const ZMat& a) {
    std::size_t n = a.size();
    if (n && a[0].size() != n) throw MathError("characteristic polynomial of a non-square matrix");
    std::vector<BigInt> c(n + 1);
    c[n] = BigInt(1);
    ZMat m(n, std::vector<BigInt>(n));
    for (std::size_t k = 1; k <= n; ++k) {
        m = matmul(a, m);
        for (std::size_t i = 0; i < n; ++i) m[i][i] += c[n - k + 1];
        ZMat am = matmul(a, m);
        BigInt tr;
        for (std::size_t i = 0; i < n; ++i) tr += am[i][i];
        c[n - k] = -(tr / BigInt(k));
    }
    return c;
}
}  // namespace ab
