#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>

#include "cli/session.hpp"

using namespace ab;
namespace {
enum class Mode { text, latex, json };
bool run(Session& s, const std::string& st, Mode mode, bool steps, std::ostream* certs) {
    std::size_t b = st.find_first_not_of(" \t\r\n");
    if (b == std::string::npos || st[b] == '#') return true;
    try {
        Answer r = s.eval(st);
        if (mode == Mode::json) {
            std::cout << "{\"input\":" << jstr(st.substr(b)) << ",\"text\":" << jstr(r.text_out()) << ",\"latex\":" << jstr(r.latex_out()) << ",\"tree\":" << (r.value && r.plain.empty() ? json_tree(r.value) : "null") << ",\"notes\":[";
            for (std::size_t i = 0; i < r.notes.size(); ++i) std::cout << (i ? "," : "") << jstr(r.notes[i]);
            std::cout << "],\"steps\":[";
            for (std::size_t i = 0; i < r.steps.size(); ++i) std::cout << (i ? "," : "") << jstr(r.steps[i]);
            std::cout << "],\"certificate\":" << (r.cert.empty() ? "null" : r.cert) << "}\n";
        } else {
            std::cout << (mode == Mode::latex ? r.latex_out() : r.text_out()) << "\n";
            if (steps)
                for (auto& x : r.steps) std::cout << "  . " << x << "\n";
            for (auto& x : r.notes) std::cout << "  # " << x << "\n";
        }
        if (certs && !r.cert.empty()) *certs << r.cert << "\n";
        std::cout.flush();
        return true;
    } catch (const std::exception& e) {
        if (mode == Mode::json)
            std::cout << "{\"input\":" << jstr(st.substr(b)) << ",\"error\":" << jstr(e.what()) << "}\n";
        else
            std::cerr << "error: " << e.what() << "\n";
        std::cout.flush();
        return false;
    }
}
int usage(int rc) {
    (rc ? std::cerr : std::cout) << "usage: abacist [--format text|latex|json] [--steps] [--cert FILE] [-e STATEMENT]... [SCRIPT | -]\n"
                                    "With no statement and no script, starts an interactive session.\n\n"
                                 << Session::help();
    return rc;
}
}  // namespace
int main(int argc, char** argv) {
    Mode mode = Mode::text;
    bool steps = false;
    std::vector<std::string> st;
    std::string script;
    std::ofstream certs;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto next = [&]() -> std::string {
            if (++i >= argc) std::exit(usage(2));
            return argv[i];
        };
        if (a == "--help" || a == "-h") return usage(0);
        if (a == "--steps") steps = true;
        else if (a == "-e") st.push_back(next());
        else if (a == "--format") {
            std::string f = next();
            if (f == "text") mode = Mode::text;
            else if (f == "latex") mode = Mode::latex;
            else if (f == "json") mode = Mode::json;
            else return usage(2);
        } else if (a == "--cert") {
            certs.open(next());
            if (!certs) {
                std::cerr << "error: cannot write the certificate file\n";
                return 2;
            }
        } else if (a.size() > 1 && a[0] == '-') return usage(2);
        else script = a;
    }
    Session s;
    std::ostream* c = certs.is_open() ? &certs : nullptr;
    bool ok = true;
    auto all = [&](std::istream& in, bool prompt) {
        std::string line;
        if (prompt) std::cout << "abacist> " << std::flush;
        while (std::getline(in, line)) {
            if (prompt && (line == "quit" || line == "exit")) break;
            if (prompt && line == "help") {
                std::cout << Session::help();
            } else {
                std::istringstream parts(line);
                std::string p;
                if (line.find_first_not_of(" \t") != std::string::npos && line[line.find_first_not_of(" \t")] == '#') p.clear();
                else
                    while (std::getline(parts, p, ';')) ok &= run(s, p, mode, steps, c);
            }
            if (prompt) std::cout << "abacist> " << std::flush;
        }
    };
    for (auto& x : st) ok &= run(s, x, mode, steps, c);
    if (!script.empty() && script != "-") {
        std::ifstream f(script);
        if (!f) {
            std::cerr << "error: cannot read " << script << "\n";
            return 2;
        }
        all(f, false);
    } else if (script == "-") {
        all(std::cin, false);
    } else if (st.empty()) {
        all(std::cin, true);
        std::cout << "\n";
    }
    return ok ? 0 : 1;
}
