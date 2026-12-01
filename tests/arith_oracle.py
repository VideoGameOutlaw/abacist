"""Compare the C++ integer and rational arithmetic with Python's int and Fraction.

usage: arith_oracle.py DRIVER [--cases N] [--seed S]
"""
import argparse, math, os, random, subprocess, sys
from fractions import Fraction

sys.set_int_max_str_digits(0)
ap = argparse.ArgumentParser()
ap.add_argument("driver")
ap.add_argument("--cases", type=int, default=200000)
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--max-bits", type=int, default=4000)
a = ap.parse_args()
R = random.Random(a.seed)


def h(x):
    return ("-" if x < 0 else "") + format(abs(x), "x")


def operand(bits=None):
    """Random and adversarial integers: runs of ones and zeros, powers of two +-1, limb edges."""
    n = bits or int(R.expovariate(1 / 250)) + 1 if R.random() < 0.9 else R.randint(1, a.max_bits)
    n = min(n, a.max_bits)
    k = R.random()
    if k < 0.4:
        x = R.getrandbits(n)
    elif k < 0.55:
        x = (1 << n) + R.choice([-2, -1, 0, 1, 2])
    elif k < 0.75:
        x = 0
        while x.bit_length() < n:
            r = R.randint(1, 130)
            x = (x << r) | (((1 << r) - 1) if R.random() < 0.5 else 0)
            x = x or 1
    elif k < 0.85:
        x = 0
        for _ in range(n // 64 + 1):
            x = (x << 64) | R.choice([0, 1, 2**64 - 1, 2**63, 2**63 - 1, 2**64 - 2, 2**32, 2**32 - 1])
    elif k < 0.9:
        x = R.choice([0, 1, 2, 3, 2**63, 2**64, 2**64 - 1, 2**128 - 1])
    else:
        x = R.getrandbits(n) * R.getrandbits(max(1, n // 3))
    return -x if R.random() < 0.3 else x


def nz(f=operand):
    while True:
        x = f()
        if x:
            return x


def case():
    op = R.choice("add sub mul mul ntt divmod divmod tdiv gcd gcd xgcd pow powmod isqrt iroot str dec shl shr cmp modu jacobi issq fadd fdiv".split())
    x, y = operand(), operand()
    if op == "add": return [op, x, y], [x + y]
    if op == "sub": return [op, x, y], [x - y]
    if op == "mul": return [op, x, y], [x * y]
    if op == "ntt": return [op, abs(x), abs(y)], [abs(x) * abs(y)]
    if op in ("divmod", "tdiv"):
        y = nz()
        if R.random() < 0.25:
            x = y * operand() + R.choice([0, -1, 1, abs(y) - 1])
        if op == "divmod":
            return [op, x, y], list(divmod(x, y))
        q = abs(x) // abs(y)
        q = -q if (x < 0) != (y < 0) else q
        return [op, x, y], [q, x - q * y]
    if op in ("gcd", "xgcd"):
        if R.random() < 0.4:
            g = operand(); x *= g; y *= g
        if R.random() < 0.1:
            n = R.randint(5, 900); u, v = 1, 1
            for _ in range(n): u, v = u + v, u
            x, y = u, v
        return [op, x, y], [math.gcd(x, y)]
    if op == "pow":
        e = R.randint(0, 40)
        x = operand(300)
        return [op, x, e], [x**e]
    if op == "powmod":
        x, e, m = operand(), abs(operand(200)), abs(nz())
        return [op, x, e, m], [pow(x, e, m)]
    if op == "isqrt":
        x = abs(x)
        if R.random() < 0.4: x = max(0, x * x + R.choice([-1, 0, 1]))
        return [op, x, 0], [math.isqrt(x)]
    if op == "iroot":
        k = R.randint(3, 9); r = abs(operand(200))
        x = max(0, r**k + R.choice([-1, 0, 1]))
        return [op, x, k], [("root", x, k)]
    if op == "str": return [op, x, 0], [("text", str(x))]
    if op == "dec": return ["dec", ("text", str(x)), 0], [x]
    if op == "shl":
        k = R.randint(0, 300); return [op, x, k], [x << k if x >= 0 else -(-x << k)]
    if op == "shr":
        k = R.randint(0, 300); return [op, x, k], [x >> k if x >= 0 else -(-x >> k)]
    if op == "cmp": return [op, x, y], [(x > y) - (x < y)]
    if op == "modu":
        m = R.getrandbits(R.randint(1, 64)) or 1; return [op, x, m], [x % m]
    if op == "jacobi":
        n = abs(y) | 1; return [op, x, n], [jac(x, n)]
    if op == "issq":
        x = abs(x)
        if R.random() < 0.5: x = x * x
        return [op, x, 0], [int(math.isqrt(x) ** 2 == x)]
    if op == "fadd":
        z = operand(); y = nz()
        if y == -7: y = 1
        f = Fraction(x, y) + Fraction(z, y + 7)
        return [op, x, y, z], [f.numerator, f.denominator]
    z = nz(); y = nz()
    f = Fraction(x, y) / Fraction(z, abs(y) + 7)
    return [op, x, y, z], [f.numerator, f.denominator]


def jac(x, n):
    x %= n; r = 1
    while x:
        while x % 2 == 0:
            x //= 2
            if n % 8 in (3, 5): r = -r
        x, n = n, x
        if x % 4 == 3 and n % 4 == 3: r = -r
        x %= n
    return r if n == 1 else 0


def run(env):
    done = 0
    while done < a.cases:
        batch = [case() for _ in range(min(20000, a.cases - done))]
        text = "\n".join(" ".join([c[0][0]] + [v[1] if isinstance(v, tuple) else h(v) for v in c[0][1:]]) for c in batch) + "\n"
        out = subprocess.run([a.driver], input=text, capture_output=True, text=True, env={**os.environ, **env})
        if out.returncode:
            sys.exit(f"driver crashed: {out.returncode}\n{out.stderr[-2000:]}")
        lines = out.stdout.splitlines()
        assert len(lines) == len(batch), (len(lines), len(batch))
        for (args, want), got in zip(batch, lines):
            f = got.split()
            if args[0] == "xgcd":
                g, s, t = (int(v, 16) for v in f)
                ok = g == want[0] and s * args[1] + t * args[2] == g
            elif args[0] == "iroot":
                r = int(f[0], 16); _, x, k = want[0]
                ok = r**k <= x < (r + 1) ** k
            elif args[0] == "str":
                ok = got == want[0][1]
            elif args[0] in ("cmp", "jacobi", "issq"):
                ok = int(got) == want[0]
            else:
                ok = [int(v, 16) for v in f] == want
            if not ok:
                sys.exit(f"MISMATCH {env}\n{args}\nwant {want}\ngot {got}")
        done += len(batch)
    print(f"{done} cases agree with Python ({'tiny thresholds' if env else 'default thresholds'})")


run({})
run({"TINY_THRESHOLDS": "1"})
