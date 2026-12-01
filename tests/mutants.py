"""Planted-bug runs: each mutation of the sources must be caught by the tests named beside it.

usage: mutants.py SCRATCH_DIR [CXX] [extra link flags...]
Needs object-level rebuilds only: each mutant recompiles one file and relinks. ONLY=text restricts the run to files
whose path contains the text.
"""
import os, pathlib, shutil, signal, subprocess, sys

root = pathlib.Path(__file__).resolve().parent.parent
out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
cxx = sys.argv[2] if len(sys.argv) > 2 else "c++"
link = sys.argv[3:]
py = sys.executable
M = [
    ("src/arith/mul.cpp", "if (sa == sb)\n", "if (sa != sb)\n", "arith"),
    ("src/arith/mul.cpp", "u64 y2 = M2.mul(M2.sub(t, y1 % p2), i12);", "u64 y2 = M2.mul(t, i12);", "arith"),
    ("src/arith/bigint.cpp", "while (!over) {", "while (false) {", "arith"),
    ("src/arith/bigint.cpp", "u[j + n] += mp::add(&u[j], &u[j], n, v.data(), n);", "", "arith"),
    ("src/arith/ball.cpp", "    q.r = r + ulp(q.e);\n", "    q.r = r;\n", "ball"),
    ("src/arith/ball.cpp", "sum = sum.with(sum.mag() * (a.r * Mag::of(2, 0)));", "", "ball"),
    ("src/nt/prime.cpp", "return strong_probable_prime(n, BigInt(2)) && strong_lucas(n);", "return strong_probable_prime(n, BigInt(2));", "unit integers"),
    ("src/nt/prime.cpp", "return (nm % F).is_zero() && bls_condition(c.n, F);", "return true;", "unit integers"),
    ("src/poly/zfactor.cpp", "if (M.size() == 1) return {f};", "if (M.size() <= 2) return {f};", "unit univariate"),
    ("src/poly/zfactor.cpp", "return best * BigInt(f.deg());", "return BigInt(1);", "unit univariate"),
    ("src/poly/zpoly.cpp", "if (v == 1) {", "if (v <= 2) {", "unit univariate"),
    ("src/poly/mfactor.cpp", "r = r.subst(x, MPoly::var(x) * L);", "", "unit multivariate"),
    ("src/poly/groebner.cpp", "if (c) add_syz(c > 0 ? a : b);", "add_syz(c > 0 ? b : a);", "unit multivariate"),
    ("src/linalg/linalg.cpp", "BigInt q = fdiv(h[i][c], h[r][c]);", "BigInt q = h[i][c] / h[r][c];", "checker"),
    ("src/linalg/linalg.cpp", "if (cmpabs(two, d[l + 1]) <= 0) return;", "return;", "checker"),
    ("src/calc/tower.cpp", "g = g + down(b, l) / pow(down(v, l), j);", "g = g + down(b, l) / pow(down(v, l), j + 1);", "unit risch"),
    ("src/calc/rde.cpp", "n = std::max(0, dc - std::max(db, da - 1));", "n = std::max(0, dc - std::max(db, da));", "unit risch"),
    ("src/calc/rde.cpp", "if (!wn.is_const()) {", "if (false) {", "unit risch"),
    ("src/calc/limit.cpp", "if (sgn(lim(t)) > 0) t = neg(t);", "t = neg(t);", "unit limits"),
    ("src/calc/sum.cpp", "d = dc - da + 1;", "d = dc - da;", "known"),
    ("src/calc/field.cpp", "r = r + exp_arg(v) * RatFunc(e);", "r = r + exp_arg(v);", "known"),
    ("src/calc/expr.cpp", 'else if (f == "cos") g = neg(fn("sin", {u}));', 'else if (f == "cos") g = fn("sin", {u});', "unit risch"),
]
only = os.environ.get("ONLY", "")
M = [m for m in M if only in m[0]]
flags = ["-std=c++20", "-O1", "-I" + str(root / "src")]
srcs = [s for s in sorted((root / "src").rglob("*.cpp")) if s.name != "main.cpp"]


def compile_(src, obj, inc=None):
    subprocess.run(["nice", "-n", "10", cxx, *(["-I" + str(inc)] if inc else []), *flags, "-c", str(src), "-o", str(obj)], check=True)


objs = {}
todo = [(s, out / (s.stem + ".o")) for s in srcs] + [(root / "src/cli/main.cpp", out / "main.o")] + [(root / f"tests/{t}.cpp", out / f"{t}.o") for t in ("unit", "arith_driver", "ball_driver")]
procs = []
for s, o in todo:
    if not o.exists() or o.stat().st_mtime < s.stat().st_mtime:
        procs.append(subprocess.Popen(["nice", "-n", "10", cxx, *flags, "-c", str(s), "-o", str(o)]))
        if len(procs) == 4:
            for p in procs: assert p.wait() == 0
            procs = []
for p in procs: assert p.wait() == 0
for s, o in todo: objs[s] = o


def build(kind, override, tag):
    extra = {"unit": "unit", "arith": "arith_driver", "ball": "ball_driver"}.get(kind, "main")
    exe = out / f"{kind}-{tag}"
    use = [str(override.get(s, objs[s])) for s in srcs] + [str(out / f"{extra}.o")]
    subprocess.run([cxx, *link, *use, "-o", str(exe), "-pthread"], check=True)
    return exe


def run(test, override, tag):
    kind = test.split()[0]
    exe = build(kind if kind in ("unit", "arith", "ball") else "cli", override, tag)
    T = root / "tests"
    if kind == "unit": cmds = [[str(exe), *test.split()[1:]]]
    elif kind == "arith": cmds = [[py, str(T / "arith_oracle.py"), str(exe), "--cases", "6000"]]
    elif kind == "ball": cmds = [[py, str(T / "ball_oracle.py"), str(exe), "2500", "3"]]
    elif kind == "known": cmds = [[py, str(T / "known.py"), str(exe)]]
    else:
        cert = out / "m.jsonl"
        cmds = [[str(exe), "--cert", str(cert), str(T / "corpus.abc")], ["node", "--no-warnings", str(root / "checker/src/cli.ts"), str(cert), "--quiet"]]
    res = False
    for c in cmds:
        try:
            r = subprocess.Popen(c, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
            res = r.wait(timeout=90) != 0
        except subprocess.TimeoutExpired:
            os.killpg(r.pid, signal.SIGKILL)  # the test and any driver it started
            r.wait()
            res = True
    exe.unlink()
    return res  # True: the test noticed


for t in sorted({m[3] for m in M}):
    assert not run(t, {}, "clean"), f"{t} fails on the unmodified sources"
print("all tests pass on unmodified sources", flush=True)
caught = 0
for i, (f, a, b, t) in enumerate(M):
    text = (root / f).read_text()
    assert text.count(a) >= 1, (f, a)
    d = out / f"m{i}"; d.mkdir(exist_ok=True)
    src = d / pathlib.Path(f).name
    src.write_text(text.replace(a, b, 1))
    o = d / "x.o"
    compile_(src, o)
    hit = run(t, {root / f: o}, f"m{i}")
    shutil.rmtree(d)
    caught += hit
    print(("caught  " if hit else "MISSED  ") + f"{f}: {a.strip()[:70]!r} by {t}", flush=True)
print(f"{caught} of {len(M)} planted bugs caught")
sys.exit(caught != len(M))
