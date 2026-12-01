"""Records the runs shown on the site. Every entry is produced by the program; nothing is edited by hand.

usage: record.py ABACIST [--check]    (--check compares with site/data.json instead of writing it)
"""
import json, pathlib, subprocess, sys

RUNS = [
    ("integral", "A rational function by Hermite and Lazard, Rioboo, Trager", "integrate((x^4-3*x^2+6)/(x^6-5*x^4+5*x^2+4),x)"),
    ("integral", "Residues over an algebraic extension", "integrate(1/(x^5-x-1),x)"),
    ("integral", "A tower of two logarithms", "integrate(1/(x*log(x)),x)"),
    ("integral", "An exponential over an exponential", "integrate(exp(x+exp(x)),x)"),
    ("never", "The Gaussian has no elementary antiderivative", "integrate(exp(-x^2),x)"),
    ("never", "Nor has the logarithmic integral", "integrate(1/log(x),x)"),
    ("never", "Nor the exponential integral", "integrate(exp(x)/x,x)"),
    ("never", "Nor the integral of x to the x", "integrate(x^x,x)"),
    ("limit", "Gruntz's method on a cancelling pair of exponentials", "limit((exp(1/x-exp(-x))-exp(1/x))*exp(x),x,oo)"),
    ("sum", "The recurrence of the Apery numbers", "zeilberger(binomial(n,k)^2*binomial(n+k,k)^2,n,k)"),
    ("sum", "A sum Gosper's algorithm telescopes", "sum(k*factorial(k),k)"),
    ("factor", "A Mersenne number with certified prime factors", "factor(2^67-1)"),
    ("factor", "A cyclotomic factorisation", "factor(x^15-1)"),
    ("factor", "A cubic form in three variables", "factor(a^3+b^3+c^3-3*a*b*c)"),
    ("prime", "A Mersenne prime with its Pocklington chain", "prove_prime(2^127-1)"),
    ("groebner", "Two conics", "groebner([x^2+x*y+y^2-3, x^2-x*y+2*y-1],[x,y],grevlex)"),
    ("groebner", "The same ideal in lexicographic order", "groebner([x^2+x*y+y^2-3, x^2-x*y+2*y-1],[x,y],lex)"),
    ("groebner", "Three binomials and a longer staircase", "groebner([x^5-y^2, x^2*y^2-x*y, y^5-x^3],[x,y],grevlex)"),
    ("roots", "Real roots isolated by Vincent, Collins and Akritas", "realroots(x^5-5*x^3+4*x-1)"),
    ("sieve", "Relations of a quadratic sieve", "sieve((2^40+15)*(2^41+27))"),
    ("lattice", "A reduced lattice basis", "lll([[201,37],[1648,297]])"),
    ("lattice", "A Smith normal form", "snf([[2,4,4],[-6,6,12],[10,4,16]])"),
]
root = pathlib.Path(__file__).resolve().parent.parent
p = subprocess.run([sys.argv[1], "--format", "json", "-"], input="\n".join(r[2] for r in RUNS) + "\n", capture_output=True, text=True, check=True)
out = []
for (kind, title, stmt), line in zip(RUNS, p.stdout.splitlines(), strict=True):
    r = json.loads(line)
    assert "error" not in r, (stmt, r)
    del r["latex"]
    out.append({"section": kind, "title": title, **r})
text = json.dumps(out, separators=(",", ":"), ensure_ascii=True) + "\n"
path = root / "site/data.json"
if "--check" in sys.argv:
    sys.exit(0 if path.read_text() == text else "recorded runs differ from a fresh run")
path.write_text(text)
print(f"recorded {len(out)} runs, {len(text)} bytes")
