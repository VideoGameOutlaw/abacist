// Transcendental Risch integration over towers of exponentials and logarithms.
#pragma once
#include "calc/field.hpp"

namespace ab {
struct Integral {
    enum Status { elementary, nonelementary, unknown } st = unknown;
    Ex F = nullptr;                   // the antiderivative (elementary)
    std::string reason;               // why not, in words
    std::string cert;                 // JSON certificate
    std::vector<std::string> steps;   // derivation log
    bool verified = false;            // derivative re-checked by zero testing
};
Integral integrate(Ex f, Ex x);
// Definite integral over [a, b] by certified antiderivative, numeric only (tanh-sinh double), for tests.
double quadrature(Ex f, Ex x, double a, double b);
}  // namespace ab
