"""A slow, independent Buchberger algorithm with Python Fractions, compared with abacist's reduced bases.

usage: buchberger.py ABACIST [CASES]
"""
import json, random, subprocess, sys
from fractions import Fraction as F

exe, cases = sys.argv[1], int((sys.argv[2:] + ["60"])[0])
R = random.Random(5)
V = ["x", "y", "z"]
KEY = {"lex": lambda m: m, "grlex": lambda m: (sum(m), m), "grevlex": lambda m: (sum(m), tuple(-e for e in reversed(m)))}


def lm(p, k): return max(p, key=k)
def axpy(p, c, sh, g):
    for m, a in g.items():
        n = tuple(i + j for i, j in zip(m, sh))
        v = p.get(n, 0) - c * a
        if v: p[n] = v
        else: p.pop(n, None)
def nf(p, G, k):
    p, r = dict(p), {}
    while p:
        m = lm(p, k)
        for g in G:
            gm = lm(g, k)
            if all(a <= b for a, b in zip(gm, m)):
                axpy(p, p[m] / g[gm], tuple(b - a for a, b in zip(gm, m)), g)
                break
        else:
            r[m] = p.pop(m)
    return r
def buchberger(gens, k):
    G = [dict(g) for g in gens if g]
    P = [(i, j) for i in range(len(G)) for j in range(i)]
    while P:
        i, j = P.pop(0)
        a, b = lm(G[i], k), lm(G[j], k)
        l = tuple(map(max, a, b))
        s = {}
        axpy(s, -1 / G[i][a], tuple(x - y for x, y in zip(l, a)), G[i])
        axpy(s, 1 / G[j][b], tuple(x - y for x, y in zip(l, b)), G[j])
        r = nf(s, G, k)
        if r:
            P += [(len(G), t) for t in range(len(G))]
            G.append(r)
    G.sort(key=lambda g: k(lm(g, k)))
    out = []
    for i, g in enumerate(G):
        m = lm(g, k)
        if any(all(a <= b for a, b in zip(lm(h, k), m)) for h in out): continue
        out.append(g)
    out = [nf(g, [h for h in out if h is not g], k) for g in out]
    return sorted(([(m, c / g[lm(g, k)]) for m, c in sorted(g.items())] for g in out))


done = 0
for _ in range(cases):
    gens = []
    for _ in range(R.randint(2, 3)):
        p = {}
        for _ in range(R.randint(2, 4)):
            m = [0, 0, 0]
            for _ in range(R.randint(0, 2)): m[R.randrange(3)] += 1
            p[tuple(m)] = F(R.randint(-5, 5))
        gens.append({m: c for m, c in p.items() if c})
    gens = [g for g in gens if g]
    if not gens: continue
    for o in KEY:
        txt = "[" + ",".join("+".join(f"({c})*" + "*".join(f"{v}^{e}" for v, e in zip(V, m)) for m, c in g.items()) for g in gens) + "]"
        p = subprocess.run([exe, "--format", "json", "-e", f"groebner({txt},[x,y,z],{o})"], capture_output=True, text=True, timeout=120)
        basis = json.loads(p.stdout)["certificate"]["basis"]
        got = sorted(sorted((tuple(m), F(c)) for c, m in b) for b in basis)
        assert got == buchberger(gens, KEY[o]), (o, txt, got)
        done += 1
print(f"{done} reduced Groebner bases equal the independent Buchberger computation")
