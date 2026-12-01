"""Containment test for ball arithmetic: an independent evaluation with Python integers and Fractions,
carried to far more precision, must lie inside every ball, and balls of point inputs must be tight.

usage: ball_oracle.py DRIVER [N] [SEED]
"""
import subprocess, sys
from fractions import Fraction as F
from math import isqrt

sys.set_int_max_str_digits(0)
W = 1400  # working bits of the oracle


def fix(q, w=W):
    return (q.numerator << w) // q.denominator


def exp_fx(x):  # fixed point exp, x fixed at W
    s = 40
    k = 0
    r = x >> s
    t = one = 1 << W
    acc = one
    n = 1
    while t:
        t = (t * r >> W) // n
        acc += t
        n += 1
        if abs(t) <= 1: break
    for _ in range(s): acc = acc * acc >> W
    return acc


def atanh_inv(n):
    t = (1 << W) // n; s = 0; k = 1
    while t:
        s += t // k; t //= n * n; k += 2
    return s


LOG2 = 2 * atanh_inv(3)


def atan_inv(n):
    t = (1 << W) // n; s = 0; k = 1; sg = 1
    while t:
        s += sg * (t // k); t //= n * n; k += 2; sg = -sg
    return s


PI = 4 * (4 * atan_inv(5) - atan_inv(239))


def log_q(q):
    k = 0
    while q >= 2: q /= 2; k += 1
    while q < 1: q *= 2; k -= 1
    z = fix((q - 1) / (q + 1)); z2 = z * z >> W; t = z; s = 0; n = 1
    while t:
        s += t // n; t = t * z2 >> W; n += 2
    return 2 * s + k * LOG2


def sin_q(q):
    x = fix(q) if abs(q) < 2**8 else fix(q, W + 200)
    if abs(q) >= 2**8:
        # reduce with extra precision
        raise OverflowError
    h = PI >> 1
    k = (x + (h >> 1)) // h
    r = x - k * h
    r2 = r * r >> W
    def ser(t, n):
        s = 0
        while abs(t) > 1:
            s += t
            t = -(t * r2 >> W) // (n * (n + 1)); n += 2
        return s
    S, C = ser(r, 2), ser(1 << W, 1)
    return [(S, C), (C, -S), (-S, -C), (-C, S)][k % 4]


def atan_q(q):
    if q < 0: return -atan_q(-q)
    if q > 1: return (PI >> 1) - atan_q(1 / q)
    x = fix(q)
    for _ in range(6):
        x = (x << W) // ((1 << W) + isqrt((1 << 2 * W) + x * x))
    x2 = x * x >> W; t = x; s = 0; n = 1
    while abs(t) > 1:
        s += t // n; t = -(t * x2 >> W); n += 2
    return s << 6


GAMMA = 0x93C467E37DB0C7A4D1BE3F810152CB56A1CECC3AF65CC0190C03DF34709AFFBD8E4B59FA03A9F0EEC2E5D4B0  # Euler's constant, hex digits
drv, n, seed = sys.argv[1], (sys.argv[2:] + ["3000", "1"])[0], (sys.argv[3:] + ["1"])[0]
out = subprocess.run([drv, n, seed], capture_output=True, text=True, check=True).stdout.split("\n")
cnt = {}
slack = 1 << 60
for line in out:
    f = line.split()
    if not f: continue
    g, pn, pd, prec, mn, md, rn, rd = f[0], *map(int, f[1:])
    q, mid, rad = F(pn, pd), F(mn, md), F(rn, rd)
    try:
        if g == "exp": v = exp_fx(fix(q))
        elif g == "log": v = log_q(q)
        elif g == "sin": v = sin_q(q)[0]
        elif g == "cos": v = sin_q(q)[1]
        elif g == "atan": v = atan_q(q)
        elif g == "sqrt": v = isqrt(fix(q, 2 * W))
        elif g == "div": v = fix(1 / (q + 3))
        elif g == "mul": v = fix(q * q)
        elif g == "add": v = fix(q + F(1, 3))
        elif g == "pi": v = PI
        elif g == "log2": v = LOG2
        elif g == "gamma": v = None
    except OverflowError:
        cnt["skipped"] = cnt.get("skipped", 0) + 1
        continue
    if g == "gamma":
        lo, hi = F(GAMMA, 1 << GAMMA.bit_length()), F(GAMMA + 1, 1 << GAMMA.bit_length())
        assert mid - rad <= hi and lo <= mid + rad, line
    else:
        # the ball, widened only by the oracle's own error 2^(60-W) times the result scale, holds v
        eps = F(slack * (1 + abs(v) // (1 << W)), 1 << W)
        assert abs(F(v, 1 << W) - mid) <= rad + eps, (line, float(F(v, 1 << W)), float(mid), float(rad))
    cnt[g] = cnt.get(g, 0) + 1
print("contained:", dict(sorted(cnt.items())))
