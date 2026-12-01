"""Parser and evaluator fuzzing: random and mutated statements must end in an answer or a clean error.

usage: fuzz.py ABACIST [STATEMENTS]
"""
import random, subprocess, sys

exe, n = sys.argv[1], int((sys.argv[2:] + ["6000"])[0])
R = random.Random(11)
atoms = ["x", "y", "n", "k", "pi", "e", "oo", "0", "1", "2", "-3", "7/5", "0.25", "12345678901234567890", "(", ")", "[", "]", ",", "+", "-", "*", "/", "^", "!", "=", ":=", ";",
         "sin(", "exp(", "log(", "sqrt(", "factor(", "gcd(", "diff(", "simplify(", "expand(", "limit(", "series(", "sum(", "groebner(", "det(", "hnf(", "snf(", "lll(", "N(", "realroots(",
         "integrate(", "RootSum(", "binomial(", "factorial(", "iszero(", "\\", "\"", "'", "é", "\t", "#", "@", "_"]
seeds = ["integrate(1/(x^3+1),x)", "factor(x^4-1)", "limit(sin(x)/x,x,0)", "series(tan(x),x,0,5)", "groebner([x^2+y,x*y-1],[x,y],lex)", "snf([[1,2],[3,4]])", "sum(k^2,k,1,n)",
         "N(sqrt(2)+pi,20)", "gcd(x^2-1,x-1)", "realroots(x^3-2)", "a:=3", "simplify(exp(x)^2)", "zeilberger(binomial(n,k),n,k)", "dlog(2,5,101)", "factormod(x^3+1,5)"]
lines = []
for i in range(n):
    if i % 2:
        lines.append("".join(R.choice(atoms) for _ in range(R.randint(1, 14))))
    else:
        s = list(R.choice(seeds))
        for _ in range(R.randint(1, 3)):
            p = R.randrange(len(s) + 1)
            k = R.random()
            if k < 0.35 and p < len(s): s.pop(p)
            elif k < 0.7: s.insert(p, R.choice("()[],+-*/^!xyk01239= "))
            elif s: s[R.randrange(len(s))] = R.choice("()[],+-*/^!xyk01239= ")
        lines.append("".join(s))
lines += ["(" * 5000, "-" * 5000 + "1", "[" * 3000, "x^" * 500 + "2", "!" * 100, "1" * 3000, "sin(" * 390 + "x" + ")" * 390, "2^2^2^2^2^2", "x^100000", "(x+y)^999", "999999999!", "-1^(1/2)"]
bad = 0
for i in range(0, len(lines), 100):
    chunk = lines[i : i + 100]
    try:
        p = subprocess.run([exe, "--format", "json", "-"], input="\n".join(chunk) + "\n", capture_output=True, text=True, timeout=60)
        rc = p.returncode
    except subprocess.TimeoutExpired:
        rc = "timeout"
    if rc not in (0, 1):
        for l in chunk:
            try:
                r = subprocess.run([exe, "--format", "json", "-"], input=l + "\n", capture_output=True, text=True, timeout=10).returncode
            except subprocess.TimeoutExpired:
                r = "timeout"
            if r not in (0, 1):
                bad += 1
                print("BAD", r, repr(l[:200]))
print(f"{len(lines)} fuzzed statements, {bad} crashes or hangs")
sys.exit(bool(bad))
