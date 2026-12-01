// Hash-consed symbolic expressions in automatic canonical form. Equal canonical forms are the same pointer.
#pragma once
#include <functional>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "arith/ball.hpp"

namespace ab {
enum class K : u8 { Num, Sym, Add, Mul, Pow, Fn };
struct Node {
    K k;
    Rational q;                    // Num
    std::string s;                 // Sym, Fn
    std::vector<const Node*> a;
    std::size_t h;
    u32 id;
};
using Ex = const Node*;

Ex num(const Rational& q);
Ex sym(const std::string& s);
Ex add(std::vector<Ex> v);
Ex mul(std::vector<Ex> v);
Ex pow(Ex b, Ex e);
Ex fn(const std::string& name, std::vector<Ex> a);
inline Ex add(Ex a, Ex b) { return add(std::vector<Ex>{a, b}); }
inline Ex mul(Ex a, Ex b) { return mul(std::vector<Ex>{a, b}); }
Ex neg(Ex a);
Ex sub(Ex a, Ex b);
Ex div(Ex a, Ex b);
Ex exp_(Ex a);
Ex log_(Ex a);
Ex sqrt_(Ex a);
inline Ex num(i64 v) { return num(Rational(v)); }
const Ex& E_();   // Euler's number, the symbol "e"
const Ex& PI_();
const Ex& OO();   // positive infinity, the symbol "oo"

bool is_num(Ex e);
bool is_int(Ex e);
bool is_zero(Ex e);
bool is_one(Ex e);
bool is_fn(Ex e, const char* name);
bool is_exp(Ex e);               // e^something
bool depends(Ex e, Ex x);
bool is_const(Ex e);             // no free symbols apart from e and pi
std::set<std::string> free_symbols(Ex e);
Ex subs(Ex e, const std::map<Ex, Ex>& m);
Ex subs(Ex e, Ex x, Ex v);
Ex diff(Ex e, Ex x);
Ex expand(Ex e);
void split_coeff(Ex e, Rational& c, Ex& rest);  // e = c * rest
bool ex_less(Ex a, Ex b);                       // canonical display order
std::size_t node_count();

// Rigorous numerical value; free symbols are looked up in env.
Ball eval_ball(Ex e, i64 prec, const std::map<Ex, Ball>& env = {});
double eval_double(Ex e, const std::map<Ex, double>& env);

// Printing
std::string text(Ex e);
std::string latex(Ex e);
std::string json_tree(Ex e);     // nested arrays, the certificate format
std::string jstr(const std::string& s);
// Parsing a single expression.
Ex parse_expr(const std::string& s);
}  // namespace ab
