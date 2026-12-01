"""Black-box tests of the command line against known truths and against direct numerical evaluation.

usage: known.py ABACIST
"""
import json, math, subprocess, sys
from fractions import Fraction

exe = sys.argv[1]
fails = []
count = 0


def run(stmts):
    p = subprocess.run([exe, "--format", "json", "-"], input="\n".join(stmts) + "\n", capture_output=True, text=True, timeout=300)
    assert p.returncode in (0, 1), (p.returncode, p.stderr[-500:])
    out = [json.loads(l) for l in p.stdout.splitlines()]
    assert len(out) == len(stmts), (len(out), len(stmts))
    return out


def expect(stmt, want, field="text"):
    table.append((stmt, want, field))


def ok(cond, msg):
    global count
    count += 1
    if not cond: fails.append(msg)


table = []
# integers
expect("factor(2^128+1)", "59649589127497217 * 5704689200685129054721")
expect("factor(2^64-1)", "3 * 5 * 17 * 257 * 641 * 65537 * 6700417")
expect("isprime(3825123056546413051)", "false")
expect("isprime(2^521-1)", "true")
expect("prove_prime(2^89-1)", "true")
expect("prove_prime(2^89-3)", "false")
expect("gcd(2^200-1, 2^150-1)", str(2**50 - 1))
expect("powmod(3, 10^30, 10^9+7)", str(pow(3, 10**30, 10**9 + 7)))
expect("phi(10^12)", "400000000000")
# polynomials
expect("factor(x^4+4)", "(x^2 - 2*x + 2)*(x^2 + 2*x + 2)")
expect("factor(x^10-1)", "(x - 1)*(x + 1)*(x^4 + x^3 + x^2 + x + 1)*(x^4 - x^3 + x^2 - x + 1)")
expect("factor(a^3+b^3+c^3-3*a*b*c)", "(a + b + c)*(a^2 + b^2 + c^2 - a*b - a*c - b*c)")
expect("resultant(x^2-y, x^2+x*y-1, x)", "-y^3 + y^2 - 2*y + 1")
expect("discriminant(a*x^2+b*x+c, x)", "b^2 - 4*a*c")
expect("gcd(x^6-1, x^4-1)", "x^2 - 1")
expect("eliminate([x-t^2, y-t^3], [t], [x,y])", "[x^3 - y^2]")
expect("member(x^3*y-x, [x*y-1, x^2-x], [x,y])", "true")
expect("member(x+y, [x*y-1, x^2-x], [x,y])", "false")
# calculus
for f, F in {"integrate(1/(x^2+1),x)": "atan(x)", "integrate(log(x),x)": "x*log(x) - x", "integrate(exp(x)*(1/x-1/x^2),x)": "exp(x)/x",
             "integrate(x^x*(log(x)+1),x)": "x^x", "integrate(1/(x*log(x)),x)": "log(log(x))"}.items(): expect(f, F)
for f in ["exp(-x^2)", "exp(x)/x", "1/log(x)", "log(log(x))", "exp(exp(x))", "x^x", "exp(x)*log(x)", "log(x)/(x+1)", "exp(1/x)", "1/(x+exp(x))", "exp(x^3)*x", "1/(exp(x)+x^2)",
          "exp(x^2)*(x^2+1)", "log(x)^2/(x-1)", "exp(x)/(x+1)^2"]:
    expect(f"integrate({f},x)", "proved not elementary", "note")
for f in ["exp(x^2)*(2*x^2+1)", "exp(x)*x/(x+1)^2", "(log(x)-1)/log(x)^2", "exp(x)*(log(x)+1/x)", "exp(x+exp(x))", "(1-log(x))/x^2", "exp(1/x)/x^2",
          "1/(x^5-x-1)", "x/(x^4+1)", "1/(exp(2*x)+1)", "tan(x)^2", "1/(1+sin(x))", "x^2*cos(3*x)", "exp(-x)*sin(2*x)^2", "exp(a*x)*x^2", "sinh(x)^3"]:
    expect(f"integrate({f},x)", "verified:", "note")
expect("integrate(sin(x)/x,x)", "no decision", "note")
for f, v in {"limit(sin(x)/x,x,0)": "1", "limit((1+a/x)^x,x,oo)": "exp(a)", "limit(x^x,x,0,plus)": "1", "limit(log(x)/x^(1/10),x,oo)": "0",
             "limit((exp(1/x-exp(-x))-exp(1/x))*exp(x),x,oo)": "-1", "limit(exp(x)/exp(log(x)^2),x,oo)": "oo",
             "limit(log(log(x*exp(x*exp(x))+1))-exp(exp(log(log(x))+1/x)),x,oo)": "0", "limit(x^2*exp(-x),x,oo)": "0", "limit(1/x,x,0,minus)": "-oo",
             "limit((x+exp(x)*sin(1/x))/exp(x)*x,x,oo)": "1"}.items(): expect(f, v)
for f, v in {"limit(abs(x),x,0)": "0", "limit(abs(x)/x,x,0,minus)": "-1", "limit(abs(x-2)*x/abs(x^2-4),x,2)": "1/2", "limit(exp(abs(x)-x),x,oo)": "1"}.items(): expect(f, v)
expect("limit(abs(x)/x,x,0)", None, "error")
expect("limit(sin(x),x,oo)", None, "error")
expect("limit(1/x,x,0)", None, "error")
expect("series(1/(1-x-x^2),x,0,7)", "13*x^6 + 8*x^5 + 5*x^4 + 3*x^3 + 2*x^2 + x + 1")
expect("series(x/(exp(x)-1),x,0,6)", "-x^4/720 + x^2/12 - x/2 + 1")
expect("sum(k*factorial(k),k)", "factorial(k)")
expect("sum(1/k,k)", "no hypergeometric antidifference", "note")
expect("sum(k^3,k,1,n)", "n^2*(n + 1)^2/4")
for e in ["sin(x)^2+cos(x)^2-1", "exp(2*x)-exp(x)^2", "log(x^2-1)-log(x-1)-log(x+1)", "1/(sqrt(2)+sqrt(3))-sqrt(3)+sqrt(2)", "tan(x)-sin(2*x)/(1+cos(2*x))",
          "sin(x+pi/3)-sin(x)/2-sqrt(3)/2*cos(x)", "cosh(2*x)-2*sinh(x)^2-1", "exp(x)*(log(x*exp(2*x))-log(x)-2*x)", "exp(2*x+exp(x))-exp(x)^2*exp(exp(x))", "RootSum(z^2-2,z,z/(x-z))-4/(x^2-2)"]:
    expect(f"iszero({e})", "true")
for e in ["sin(x)^2+cos(x)^2-2", "exp(2*x)-exp(x)", "sqrt(2)+sqrt(3)-sqrt(5)", "log(x^2-1)-log(x-1)"]: expect(f"iszero({e})", "false")
expect("det([[2,4,4],[-6,6,12],[10,4,16]])", "624")
expect("snf([[2,4,4],[-6,6,12],[10,4,16]])", "[[2, 0, 0], [0, 2, 0], [0, 0, 156]]")
expect("1/0", None, "error")
expect("factor(", None, "error")
expect("integrate(x)", None, "error")
expect("exp(1000000)^1000000*0", "0")
# infinity is not a number, a telescoped sum must not cross a pole, and malformed arguments are named
for e, v in {"1/oo": "0", "2*oo+3": "oo", "-oo-5": "-oo", "(-oo)^3": "-oo"}.items(): expect(e, v)
for e in ["oo-oo", "0*oo", "oo/oo", "oo+x", "integrate(oo,x)", "sum(1/(k*(k+1)),k,-5,5)", "sum(1/(k*(k+1)),k,5,-5)", "sum(k,k,5)", "sum(factorial(k-100000)/factorial(k),k)",
          "groebner([x-y],[x,x])", "eliminate([x-y],[x],[x])", "realroots(5)", "factormod(7,5)"]: expect(e, None, "error")
expect("sum(1/(k*(k+1)),k,-5,n)", "pole of the summand at k = 0", "note")
expect("sum(1/(k*(k+1)),k,1,n)", "n/(n + 1)")
for e, v in {"sum((-2)^k,k,1,7)": "-86", "sum((5+5*k)*3^k,k,-1,-1)": "0", "sum((5+5*k)*3^k,k,-1,3)": "710", "sum(1/(k*(k+3)),k,-1,-1)": "-1/2"}.items(): expect(e, v)
for (stmt, want, field), r in zip(table, run([t[0] for t in table])):
    if field == "error": ok("error" in r, f"{stmt}: expected an error, got {r}")
    elif field == "note": ok(any(want in n for n in r.get("notes", [])), f"{stmt}: expected note '{want}', got {r}")
    else: ok(r.get("text") == want, f"{stmt}: expected {want}, got {r.get('text', r.get('error'))}")

# pi and e to 60 digits from Machin's formula and the exponential series with Python fractions
def machin(d):
    def at(n):
        t = 10 ** (d + 10) // n; s = 0; k = 1; sg = 1
        while t: s += sg * (t // k); t //= n * n; k += 2; sg = -sg
        return s
    return str(4 * (4 * at(5) - at(239)))[: d + 1]
p = run(["N(pi, 60)", "N(exp(1), 60)", "N(log(2)+sqrt(2), 30)"])
ok(p[0]["text"].replace(".", "")[:59] == machin(60)[:59], "pi digits")
e = sum(Fraction(1, math.factorial(k)) for k in range(80))
ok(p[1]["text"].replace(".", "")[:59] == str(e.numerator * 10**70 // e.denominator)[:59], "e digits")
ok(abs(float(p[2]["text"].split()[0]) - (math.log(2) + 2**0.5)) < 1e-14, "log(2)+sqrt(2)")

# recurrences from creative telescoping, tested against directly computed sums
C = math.comb
def frac_eval(tree, env):
    if isinstance(tree, str): return Fraction(tree)
    h, *a = tree
    if h == "sym": return env[a[0]]
    v = [frac_eval(t, env) for t in a]
    if h == "+": return sum(v)
    if h == "*": return math.prod(v)
    if h == "^": return v[0] ** int(v[1])
    raise ValueError(h)
cases = {"binomial(n,k)": lambda n, k: C(n, k), "binomial(n,k)^2": lambda n, k: C(n, k) ** 2, "binomial(n,k)^3": lambda n, k: C(n, k) ** 3,
         "binomial(n,k)^2*binomial(n+k,k)^2": lambda n, k: C(n, k) ** 2 * C(n + k, k) ** 2, "(-1)^k*binomial(n,k)*binomial(2*k,k)": lambda n, k: (-1) ** k * C(n, k) * C(2 * k, k),
         "binomial(n,k)*3^k": lambda n, k: C(n, k) * 3**k, "binomial(n,k)*binomial(n+k,k)": lambda n, k: C(n, k) * C(n + k, k)}
for (f, g), r in zip(cases.items(), run([f"zeilberger({f},n,k)" for f in cases])):
    S = lambda n: sum(g(n, k) for k in range(n + 1))
    for n in range(0, 14):
        v = sum(frac_eval(a, {"n": Fraction(n)}) * S(n + j) for j, a in enumerate(r["certificate"]["a"]))
        ok(v == 0, f"{f}: recurrence fails at n={n}")
# Gosper sums against direct summation
for t, f, lo in [("k^2*2^k", lambda k: k * k * 2**k, 0), ("1/(k*(k+2))", lambda k: Fraction(1, k * (k + 2)), 1), ("k*factorial(k)", lambda k: k * math.factorial(k), 1),
                 ("binomial(2*k,k)/4^k", lambda k: Fraction(C(2 * k, k), 4**k), 0)]:
    for hi in (5, 9):
        r = run([f"sum({t},k,{lo},{hi})"])[0]
        ok(Fraction(r["text"]) == sum(Fraction(f(k)) for k in range(lo, hi + 1)), f"sum {t} to {hi}: {r['text']}")
print(f"{count} black-box checks, {len(fails)} failures")
for f in fails: print("FAIL", f)
sys.exit(bool(fails))
