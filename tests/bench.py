"""Python integer timings beside abacist's, and a check that large results agree exactly.

usage: bench.py BENCH ARITH_DRIVER [--siqs]
"""
import math, random, subprocess, sys, time

sys.set_int_max_str_digits(0)
R = random.Random(1)


def timed(f):
    best, total, i = 1e9, 0, 0
    while i < 2 or (total < 0.15 and i < 200):
        t = time.perf_counter(); f(); d = time.perf_counter() - t
        best = min(best, d); total += d; i += 1
    return best


# exactness at sizes where every algorithm threshold has been crossed
for bits in (20000, 200000, 1500000):
    a, b, c = R.getrandbits(bits), R.getrandbits(bits), R.getrandbits(2 * bits)
    g = R.getrandbits(bits // 3)
    lines = [f"mul {a:x} {b:x}", f"divmod {c:x} {a:x}", f"str {a:x} 0"] + ([f"gcd {a*g:x} {b*g:x}"] if bits < 1000000 else [])
    out = subprocess.run([sys.argv[2]], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True).stdout.splitlines()
    q, r = (int(v, 16) for v in out[1].split())
    assert int(out[0], 16) == a * b and (q, r) == divmod(c, a) and out[2] == str(a)
    if bits < 1000000: assert int(out[3], 16) == math.gcd(a * g, b * g)
print("large results agree with Python: 20,000, 200,000 and 1,500,000 bits")
rows = {}
p = subprocess.run([sys.argv[1]] + sys.argv[3:], capture_output=True, text=True, check=True)
for l in p.stdout.splitlines():
    f = l.split()
    if f[0] == "siqs":
        print(f"SIQS, 4 threads: {f[1]} digits in {float(f[2]):.2f} s, factor correct: {f[3] == '1'}")
        continue
    rows[f[0], int(f[1])] = float(f[2])
print(f"{'op':4} {'digits':>8} {'abacist':>12} {'Python':>12} {'ratio':>7}")
for (op, d), t in sorted(rows.items()):
    bits = int(d * 3.321928)
    a, b = R.getrandbits(bits), R.getrandbits(bits)
    c = a * b + 1
    if d >= 1000000 and op in ("div", "str"):
        print(f"{op:4} {d:8} {t:12.3e} {'not timed':>12}")
        continue
    py = timed({"mul": lambda: a * b, "div": lambda: divmod(c, a), "gcd": lambda: math.gcd(a, b), "str": lambda: str(a)}[op])
    print(f"{op:4} {d:8} {t:12.3e} {py:12.3e} {py / t:7.1f}")
