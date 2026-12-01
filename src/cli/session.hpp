// The command language: evaluates statements and produces values, notes, steps and certificates.
#pragma once
#include "calc/calculus.hpp"

namespace ab {
struct Answer {
    Ex value = nullptr;
    std::string plain;                // used instead of value when set
    std::vector<std::string> notes;
    std::vector<std::string> steps;
    std::string cert;                 // JSON object or empty
    std::string latex_out() const;
    std::string text_out() const;
};
class Session {
    std::map<Ex, Ex> vars_;

public:
    Answer eval(const std::string& statement);
    static const char* help();
};
}  // namespace ab
