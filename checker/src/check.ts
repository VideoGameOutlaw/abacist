// One verification routine per certificate kind. Each returns a sentence saying what was verified,
// or throws Reject. "full" means the certificate settles the claim; "partial" names what is left.
import { abs, gcd, isqrt, mod, need, parseQ, powmod, q, Q0, Q1, qadd, qcmp, qdiv, qmul, qsub, smallPrime, solvable, type Q } from "./num.ts";
import * as po from "./poly.ts";
import { atPoints, checkTree, occurs, P, Retry, type Tree, type World } from "./expr.ts";

export type Verdict = { level: "full" | "partial"; text: string };
type Obj = Record<string, unknown>;
const full = (text: string): Verdict => ({ level: "full", text });
const obj = (v: unknown): Obj => {
  need(typeof v === "object" && v !== null && !Array.isArray(v), "object expected");
  return v as Obj;
};
const arr = (v: unknown): unknown[] => {
  need(Array.isArray(v), "array expected");
  return v as unknown[];
};
const str = (v: unknown): string => {
  need(typeof v === "string", "string expected");
  return v as string;
};
const big = (v: unknown): bigint => {
  const s = str(v);
  need(/^-?\d+$/.test(s), "integer expected");
  return BigInt(s);
};
const tree = (v: unknown): Tree => {
  checkTree(v);
  return v;
};
const int = (v: unknown): number => {
  need(typeof v === "number" && Number.isInteger(v), "small integer expected");
  return v as number;
};

// ---- number theory ----------------------------------------------------------------
function prime(v: unknown, depth = 0): bigint {
  need(depth < 60, "certificate recursion too deep");
  const c = obj(v);
  const n = big(c.n);
  need(n > 1n, "a prime exceeds 1");
  const wit = arr(c.witnesses);
  if (n < 1n << 40n && wit.length === 0) {
    need(smallPrime(n), `${n} is not prime`);
    return n;
  }
  let F = 1n;
  const seen = new Set<bigint>();
  for (const w0 of wit) {
    const w = obj(w0);
    const l = big(w.q);
    need(prime(w.proof, depth + 1) === l, "proof is for another number");
    need(!seen.has(l), "repeated prime factor");
    seen.add(l);
    const e = int(w.e);
    need(e >= 1 && e < 4096, "bad exponent");
    F *= l ** BigInt(e);
    const a = big(w.a);
    need(powmod(a, n - 1n, n) === 1n, "Fermat condition fails");
    need(gcd(powmod(a, (n - 1n) / l, n) - 1n, n) === 1n, "Pocklington condition fails");
  }
  need((n - 1n) % F === 0n, "factored part does not divide n-1");
  if (F * F <= n) {
    need(F * F * F > n, "factored part too small");
    const R = (n - 1n) / F;
    const [c2, c1] = [R / F, R % F];
    const disc = c1 * c1 - 4n * c2;
    need(disc < 0n || isqrt(disc) ** 2n !== disc, "discriminant is a square");
  }
  return n;
}
function ifactor(c: Obj): Verdict {
  let r = 1n;
  let open = 0;
  for (const f0 of arr(c.factors)) {
    const [p, e, proof] = arr(f0);
    r *= big(p) ** BigInt(int(e));
    if (proof === null) open++;
    else need(prime(proof) === big(p), "proof is for another number");
  }
  need(r === abs(big(c.n)), "product does not match");
  return open ? { level: "partial", text: `product matches; ${open} factor(s) lack a primality proof` } : full("product matches and every factor is proved prime");
}
function dlog(c: Obj): Verdict {
  const p = big(c.p);
  need(p > 2n && powmod(big(c.g), big(c.x), p) === mod(big(c.h), p), "g^x is not h");
  return full("g^x = h modulo p");
}
function sieve(c: Obj): Verdict {
  const [n, f] = [big(c.n), big(c.f)];
  need(f > 1n && f < n && n % f === 0n, "not a proper factor");
  const rs = arr(c.relations);
  for (const r0 of rs) {
    const [v, sg, ps] = arr(r0);
    need(arr(ps).every((p) => smallPrime(BigInt(int(p)))) && (sg === 1 || sg === -1), "relation is not a product of primes");
    const prod = arr(ps).reduce<bigint>((s, p) => (s * BigInt(int(p))) % n, BigInt(int(sg)));
    need(mod(big(v) ** 2n, n) === mod(prod, n), "relation is not a congruence of squares and smooth numbers");
  }
  return full(`${rs.length} sampled relations v^2 = product of small primes (mod n) hold, and the factor divides n`);
}
function igcd(c: Obj): Verdict {
  const [a, b, g, s, t] = [big(c.a), big(c.b), big(c.g), big(c.s), big(c.t)];
  need(g >= 0n && s * a + t * b === g, "Bezout identity fails");
  need(g === 0n ? a === 0n && b === 0n : a % g === 0n && b % g === 0n, "not a common divisor");
  return full("common divisor with a Bezout identity, hence the gcd");
}

// ---- polynomials ------------------------------------------------------------------
const vars = (c: Obj): string[] => arr(c.vars).map(str);
function toZ(p: po.Poly): po.Z1 {
  const r: bigint[] = [];
  let d = 1n;
  for (const { c } of p.values()) d = (d / gcd(d, c.d)) * c.d;
  for (const { m, c } of p.values()) {
    const i = m[0] as number;
    while (r.length <= i) r.push(0n);
    r[i] = c.n * (d / c.d);
  }
  return po.primitive1(r);
}
function polyfactor(c: Obj): Verdict {
  const vs = vars(c);
  const zero = vs.map(() => 0);
  let r: po.Poly = new Map([[zero.join(","), { m: zero, c: parseQ(str(c.content)) }]]);
  let open = 0;
  for (const f0 of arr(c.factors)) {
    const [g, e, irr] = arr(f0);
    const pg = po.readPoly(g, vs.length);
    need(pg.size > 0, "zero factor");
    for (let i = 0; i < int(e); i++) r = po.mul(r, pg);
    if (irr === null) {
      open++;
      continue;
    }
    need(vs.length === 1, "degree patterns apply to one variable only");
    const z = toZ(pg);
    const n = z.length - 1;
    need(n > 0, "constant factor");
    if (n === 1) continue;
    // the true factor degrees are subset sums of the degrees modulo every listed prime
    let possible: boolean[] = new Array<boolean>(n + 1).fill(true);
    for (const p0 of arr(irr)) {
      const p = BigInt(int(p0));
      need(smallPrime(p) && (z[n] as bigint) % p !== 0n, "bad prime");
      const f = po.pf(z, p);
      need(po.pgcd(f, po.pf(po.diff1(z), p), p).length === 1, "not square-free modulo p");
      const sums: boolean[] = new Array<boolean>(n + 1).fill(false);
      sums[0] = true;
      for (const d of po.factorDegrees(f, p)) for (let k = n; k >= d; k--) if (sums[k - d]) sums[k] = true;
      possible = possible.map((v, k) => v && (sums[k] as boolean));
    }
    need(possible.every((v, k) => !v || k === 0 || k === n), "degree patterns do not prove irreducibility");
  }
  need(po.equal(r, po.readPoly(c.f, vs.length)), "product does not match");
  return open ? { level: "partial", text: `product matches; irreducibility of ${open} factor(s) is not certified` } : full("product matches and every factor is proved irreducible by degree patterns");
}
function pgcdCheck(c: Obj): Verdict {
  const [a, b, g, s, t] = [c.a, c.b, c.g, c.s, c.t].map((x) => po.readPoly(x, 1)) as [po.Poly, po.Poly, po.Poly, po.Poly, po.Poly];
  need(po.equal(po.sumProducts([[s, a], [t, b]]), g), "Bezout identity fails");
  for (const f of [a, b]) need(po.prem(toZ(f), toZ(g)).length === 0, "not a common divisor");
  return full("common divisor with a Bezout identity, hence the gcd");
}
function fpfactor(c: Obj): Verdict {
  const p = big(c.p);
  need(p < 1n << 40n && smallPrime(p), "p is not prime");
  const f = arr(c.f).map(big);
  let r: po.Z1 = [f[f.length - 1] as bigint];
  for (const g0 of arr(c.factors)) {
    const [cs, e] = arr(g0);
    const g = arr(cs).map(big);
    const n = g.length - 1;
    need(n > 0 && g.every((v) => v >= 0n && v < p) && g[n] !== 0n, "factor is not a reduced nonconstant polynomial");
    for (let i = 0; i < int(e); i++) r = po.pmul(r, g, p);
    // Rabin: x^(p^n) = x mod g and gcd(x^(p^(n/l)) - x, g) = 1
    let h: po.Z1 = po.pdivmod([0n, 1n], g, p)[1];
    const x = h;
    const ls = Array.from({ length: n }, (_, i) => i + 1).filter((l) => l > 1 && n % l === 0 && smallPrime(BigInt(l)));
    for (let k = 1; k <= n; k++) {
      h = po.ppow(h, p, g, p);
      const dlt = po.pf(Array.from({ length: Math.max(h.length, x.length) }, (_, i) => (h[i] ?? 0n) - (x[i] ?? 0n)), p);
      if (k === n) need(dlt.length === 0, "factor is not irreducible");
      else if (ls.some((l) => n / l === k)) need(po.pgcd(g, dlt, p).length === 1, "factor is not irreducible");
    }
  }
  need(r.length === f.length && r.every((v, i) => v === mod(f[i] as bigint, p)), "product does not match");
  return full("product matches and every factor passes Rabin's irreducibility test");
}
function groebner(c: Obj): { vs: string[]; gens: po.Poly[]; basis: po.Poly[]; zb: po.ZTerms[] } {
  const vs = vars(c);
  const o = po.order(str(c.order));
  const gens = arr(c.gens).map((g) => po.readPoly(g, vs.length));
  const basis = arr(c.basis).map((g) => po.readPoly(g, vs.length));
  const cof = arr(c.cofactors).map((r) => arr(r).map((g) => po.readPoly(g, vs.length)));
  need(cof.length === basis.length, "cofactor rows missing");
  basis.forEach((b, i) => {
    const row = cof[i] as po.Poly[];
    need(row.length === gens.length, "cofactor row has the wrong length");
    need(po.equal(po.sumProducts(row.map((h, j) => [h, gens[j] as po.Poly])), b), `basis element ${i + 1} is not the stated combination`);
  });
  const zb = basis.map((b) => po.ztermsOf(b, o));
  need(zb.every((b) => b.length > 0), "zero basis element");
  for (const g of gens) need(po.reducesToZero(po.ztermsOf(g, o), zb, o), "a generator does not reduce to zero");
  const n = zb.length;
  const done = new Set<string>();
  for (let i = 0; i < n; i++)
    for (let j = 0; j < i; j++) {
      const [a, b] = [zb[i]![0]!.m, zb[j]![0]!.m];
      const l = a.map((e, k) => Math.max(e, b[k] as number));
      const coprime = a.every((e, k) => e === 0 || b[k] === 0);
      const chain = zb.some((h, k) => k !== i && k !== j && po.divides(h[0]!.m, l) && done.has(`${Math.max(i, k)},${Math.min(i, k)}`) && done.has(`${Math.max(j, k)},${Math.min(j, k)}`));
      if (!coprime && !chain) need(po.reducesToZero(po.spoly(zb[i]!, zb[j]!, o), zb, o), `S-polynomial (${i + 1},${j + 1}) does not reduce to zero`);
      done.add(`${i},${j}`);
    }
  return { vs, gens, basis, zb };
}
function member(c: Obj): Verdict {
  const { vs, gens, zb } = groebner(c);
  const f = po.readPoly(c.f, vs.length);
  const rem = po.readPoly(c.remainder, vs.length);
  const cof = arr(c.fcof).map((h) => po.readPoly(h, vs.length));
  const s = po.sumProducts(cof.map((h, j) => [h, gens[j] as po.Poly]));
  need(po.equal(po.addScaled(s, rem, Q1), f), "f is not the stated combination plus remainder");
  for (const { m } of rem.values()) need(!zb.some((b) => po.divides(b[0]!.m, m)), "remainder is not reduced");
  return full(rem.size ? "f minus an ideal element is a nonzero normal form: f is not in the ideal" : "f equals the stated combination of the generators");
}
function realroots(c: Obj): Verdict {
  const f = arr(c.f).map(big);
  const ch = po.sturm(f); // works for non-square-free input too: counts distinct roots
  const total = po.changes(ch, "-inf") - po.changes(ch, "+inf");
  const iv = arr(c.intervals).map((t) => {
    const [a, b, m] = arr(t);
    return { a: parseQ(str(a)), b: parseQ(str(b)), m: int(m) };
  });
  need(iv.length === total, `expected ${total} real roots`);
  let mult: po.Z1 = f;
  const at: { chain: po.Z1[]; k: number }[] = [];
  for (let k = 1; mult.length > 1 && k < 400; k++) {
    at.push({ chain: po.sturm(mult), k });
    mult = po.primitive1(at[at.length - 1]!.chain[at[at.length - 1]!.chain.length - 1]!); // gcd(f, f')
  }
  const count = (chain: po.Z1[], a: Q, b: Q): number => {
    const g = chain[0] as po.Z1;
    if (qcmp(a, b) === 0) return po.signAt(g, a) === 0 ? 1 : 0;
    return po.changes(chain, a) - po.changes(chain, b);
  };
  iv.forEach((t, i) => {
    need(qcmp(t.a, t.b) <= 0, "reversed interval");
    const nx = iv[i + 1];
    if (nx) need(qcmp(t.b, nx.a) < 0, "intervals overlap");
    const sign = po.signAt(f, t.a) !== 0 || qcmp(t.a, t.b) === 0;
    need(sign, "interval starts at a root");
    need(count(ch, t.a, t.b) === 1, "interval does not hold exactly one root");
    const m = at.filter((s) => count(s.chain, t.a, t.b) === 1).length;
    need(m === t.m, `multiplicity should be ${m}`);
  });
  return full(`Sturm's theorem gives ${total} distinct real root(s), one per interval, multiplicities match`);
}

// ---- linear algebra ---------------------------------------------------------------
type Mat = bigint[][];
const mat = (v: unknown): Mat => {
  const m = arr(v).map((r) => arr(r).map(big));
  need(m.length > 0 && m.every((r) => r.length === m[0]!.length), "ragged matrix");
  return m;
};
const mm = (a: Mat, b: Mat): Mat => {
  need(a[0]!.length === b.length, "shape mismatch");
  return a.map((r) => b[0]!.map((_, j) => r.reduce((s, x, k) => s + x * (b[k]![j] as bigint), 0n)));
};
const meq = (a: Mat, b: Mat): boolean => a.length === b.length && a.every((r, i) => r.length === b[i]!.length && r.every((x, j) => x === b[i]![j]));
const isId = (a: Mat): boolean => a.every((r, i) => r.length === a.length && r.every((x, j) => x === (i === j ? 1n : 0n)));
// Both square: a rectangular U with a one-sided inverse would drop rows.
const unimodular = (u: Mat, ui: Mat): boolean => u.length === u[0]!.length && ui.length === u.length && ui[0]!.length === u.length && isId(mm(u, ui));
function detQ(a: Mat): bigint {
  const m = a.map((r) => r.slice());
  let prev = 1n;
  let s = 1n;
  const n = m.length;
  for (let k = 0; k + 1 < n; k++) {
    if (m[k]![k] === 0n) {
      const i = m.findIndex((r, t) => t > k && r[k] !== 0n);
      if (i < 0) return 0n;
      [m[i], m[k]] = [m[k]!, m[i]!];
      s = -s;
    }
    for (let i = k + 1; i < n; i++)
      for (let j = k + 1; j < n; j++) m[i]![j] = ((m[i]![j] as bigint) * (m[k]![k] as bigint) - (m[i]![k] as bigint) * (m[k]![j] as bigint)) / prev;
    prev = m[k]![k] as bigint;
  }
  return s * (m[n - 1]![n - 1] as bigint);
}
function hnf(c: Obj): Verdict {
  const [a, h, u, ui] = [mat(c.a), mat(c.h), mat(c.u), mat(c.uinv)];
  need(unimodular(u, ui), "U is not unimodular");
  need(meq(mm(u, a), h), "UA is not H");
  let last = -1;
  h.forEach((row, i) => {
    const p = row.findIndex((x) => x !== 0n);
    if (p < 0) {
      last = row.length;
      return;
    }
    need(p > last && (row[p] as bigint) > 0n, "not in echelon form");
    last = p;
    for (let k = 0; k < i; k++) need((h[k]![p] as bigint) >= 0n && (h[k]![p] as bigint) < (row[p] as bigint), "entry above a pivot is not reduced");
  });
  return full("UA = H with U unimodular and H in Hermite form");
}
function snf(c: Obj): Verdict {
  const [a, s, u, v, ui, vi] = [mat(c.a), mat(c.s), mat(c.u), mat(c.v), mat(c.uinv), mat(c.vinv)];
  need(unimodular(u, ui) && unimodular(v, vi), "transforms are not unimodular");
  need(meq(mm(mm(u, a), v), s), "UAV is not S");
  let prev = 1n;
  s.forEach((r, i) =>
    r.forEach((x, j) => {
      if (i !== j) return need(x === 0n, "not diagonal");
      need(x >= 0n && (prev === 0n ? x === 0n : x % prev === 0n), "divisibility chain broken");
      prev = x;
    }),
  );
  return full("UAV = S with U, V unimodular and S in Smith form");
}
function lll(c: Obj): Verdict {
  const [a, b, u, ui] = [mat(c.a), mat(c.b), mat(c.u), mat(c.uinv)];
  need(unimodular(u, ui) && meq(mm(u, a), b), "not a unimodular change of basis");
  const dot = (x: Q[], y: Q[]): Q => x.reduce((s, v, i) => qadd(s, qmul(v, y[i] as Q)), Q0);
  const bs: Q[][] = [];
  const nn: Q[] = [];
  b.forEach((row, k) => {
    const r = row.map((x) => q(x));
    let v = r;
    let muPrev = Q0;
    for (let j = 0; j < k; j++) {
      const mu = qdiv(dot(r, bs[j]!), nn[j]!);
      need(qcmp(qmul(mu, mu), q(1n, 4n)) <= 0, "not size-reduced");
      v = v.map((x, i) => qsub(x, qmul(mu, bs[j]![i] as Q)));
      muPrev = mu;
    }
    const n = dot(v, v);
    need(n.n > 0n, "dependent rows");
    if (k) need(qcmp(n, qmul(qsub(q(3n, 4n), qmul(muPrev, muPrev)), nn[k - 1]!)) >= 0, "Lovasz condition fails");
    bs.push(v);
    nn.push(n);
  });
  return full("a basis of the same lattice, LLL-reduced with delta = 3/4 (exact Gram-Schmidt)");
}
function charpoly(c: Obj): Verdict {
  const a = mat(c.a);
  const p = arr(c.p).map(big);
  const n = a.length;
  need(p.length === n + 1 && a[0]!.length === n, "wrong degree");
  for (let t = 0; t <= n; t++) {
    const x = BigInt(t);
    const d = detQ(a.map((r, i) => r.map((v, j) => (i === j ? x - v : -v))));
    need(p.reduceRight((s, k) => s * x + k, 0n) === d, "value mismatch");
  }
  return full("agrees with det(xI - A) at n+1 points");
}

// ---- calculus ---------------------------------------------------------------------
function antiderivative(c: Obj): Verdict {
  const [f, F, x] = [tree(c.integrand), tree(c.F), str(c.x)];
  atPoints(x, [f, F], 3, (w) => need(w.ev(F).d === w.ev(f).v, "the derivative differs from the integrand"));
  return full("the derivative equals the integrand at 3 random points of a 127-bit prime field");
}
const X = (n: string): Tree => ["sym", n];
function laurentCoeff(w: World, f: Tree, theta: Tree, power: number): bigint {
  // coefficient of theta^power of f, by interpolation in the generator
  const key = w.thetaKey(theta);
  const tp = w.thetaPower(theta);
  const K = 12;
  const pts: bigint[] = [];
  const vals: bigint[] = [];
  for (let i = 0; i < 2 * K + 3; i++) {
    const t = BigInt(i + 3) * 1000003n;
    w.override = { key, v: t };
    const th = tp < 0n ? powmod(t, P - 1n + tp, P) : powmod(t, tp, P);
    pts.push(th);
    vals.push((w.ev(f).v * powmod(th, BigInt(K), P)) % P);
  }
  w.override = null;
  let coef: bigint[] = [0n];
  let basis: bigint[] = [1n];
  const at = (p: bigint[], y: bigint): bigint => p.reduceRight((s, k) => (s * y + k) % P, 0n);
  pts.forEach((y, i) => {
    const k = mod(((vals[i] as bigint) - at(coef, y)) * powmod(at(basis, y), P - 2n, P), P);
    coef = Array.from({ length: Math.max(coef.length, basis.length) }, (_, j) => mod((coef[j] ?? 0n) + k * (basis[j] ?? 0n), P));
    basis = po.pmul(basis, [P - y, 1n], P);
  });
  for (let j = 2 * K + 1; j < coef.length; j++) need(coef[j] === 0n, "integrand is not a small Laurent polynomial in theta");
  return coef[power + K] ?? 0n;
}
function ratOf(t: Tree, x: string): [Q[], Q[]] | null {
  // numerator and denominator in Q[x]
  const add = (a: Q[], b: Q[]): Q[] => Array.from({ length: Math.max(a.length, b.length) }, (_, i) => qadd(a[i] ?? Q0, b[i] ?? Q0));
  const mul = (a: Q[], b: Q[]): Q[] => {
    const r = new Array<Q>(a.length + b.length - 1).fill(Q0);
    a.forEach((u, i) => b.forEach((v, j) => (r[i + j] = qadd(r[i + j] as Q, qmul(u, v)))));
    return r;
  };
  if (typeof t === "string") return [[parseQ(t)], [Q1]];
  if (t[0] === "sym") return t[1] === x ? [[Q0, Q1], [Q1]] : null;
  const a = t.slice(1) as Tree[];
  if (t[0] === "+" || t[0] === "*") {
    let r: [Q[], Q[]] = t[0] === "+" ? [[Q0], [Q1]] : [[Q1], [Q1]];
    for (const y of a) {
      const s = ratOf(y, x);
      if (!s) return null;
      r = t[0] === "+" ? [add(mul(r[0], s[1]), mul(s[0], r[1])), mul(r[1], s[1])] : [mul(r[0], s[0]), mul(r[1], s[1])];
    }
    return r;
  }
  if (t[0] === "^" && typeof a[1] === "string" && /^-?\d+$/.test(a[1])) {
    const s = ratOf(a[0] as Tree, x);
    if (!s) return null;
    const k = Number(a[1]);
    let r: [Q[], Q[]] = [[Q1], [Q1]];
    for (let i = 0; i < Math.abs(k); i++) r = [mul(r[0], k > 0 ? s[0] : s[1]), mul(r[1], k > 0 ? s[1] : s[0])];
    return r;
  }
  return null;
}
const qtrim = (a: Q[]): Q[] => {
  a = a.slice();
  while (a.length && a[a.length - 1]!.n === 0n) a.pop();
  return a;
};
const asZ = (a: Q[]): po.Z1 => {
  let d = 1n;
  for (const c of a) d = (d / gcd(d, c.d)) * c.d;
  return po.primitive1(a.map((c) => c.n * (d / c.d)));
};
// y' + f y = g has no solution in Q(x): denominators and degrees are bounded by the local orders
// (no cancellation is possible because f has no simple poles and deg f is not -1), then linear algebra.
function rdeUnsolvable(f: Tree, g: Tree, x: string): string | null {
  const [rf, rg] = [ratOf(f, x), ratOf(g, x)];
  if (!rf || !rg) return "coefficients are not rational functions over Q";
  const [fn, fd, gn, gd] = [...rf, ...rg].map(qtrim) as [Q[], Q[], Q[], Q[]];
  // reduce f by its gcd, then require a denominator without simple factors
  const zg = (a: po.Z1, b: po.Z1): po.Z1 => {
    while (b.length) [a, b] = [b, po.prem(a, b)];
    return a;
  };
  const quo = (a: Q[], b: po.Z1): Q[] => {
    const r = a.slice();
    const out = new Array<Q>(Math.max(0, r.length - b.length + 1)).fill(Q0);
    for (let i = r.length - b.length; i >= 0; i--) {
      const k = qdiv(r[i + b.length - 1]!, q(b[b.length - 1]!));
      out[i] = k;
      b.forEach((c, j) => (r[i + j] = qsub(r[i + j]!, qmul(k, q(c)))));
    }
    return out;
  };
  const h = zg(asZ(fn), asZ(fd));
  const [F, D] = [qtrim(quo(fn, h)), qtrim(quo(fd, h))];
  const dz = asZ(D);
  if (dz.length > 1) {
    const g1 = zg(dz, po.diff1(dz)); // product of p^(k-1)
    const g2 = zg(g1, asZ(qtrim(quo(D, g1)))); // primes with k >= 2
    if (asZ(qtrim(quo(D, g1))).length !== g2.length) return "f has simple poles";
  }
  const degF = F.length - D.length;
  if (degF === -1) return "deg f = -1 allows cancellation at infinity";
  const degG = gn.length - gd.length;
  const N = Math.max(0, degG + 1, degG - degF) + gd.length - 1; // deg q where y = q / gd
  if (N > 120) return "degree bound too large";
  const mulq = (a: Q[], b: Q[]): Q[] => {
    const r = new Array<Q>(Math.max(0, a.length + b.length - 1)).fill(Q0);
    a.forEach((u, i) => b.forEach((v, j) => (r[i + j] = qadd(r[i + j]!, qmul(u, v)))));
    return r;
  };
  const dq = (a: Q[]): Q[] => a.slice(1).map((c, i) => qmul(c, q(BigInt(i + 1))));
  const cols: Q[][] = [];
  for (let i = 0; i <= N; i++) {
    const m = [...new Array<Q>(i).fill(Q0), Q1];
    const t1 = mulq(mulq(dq(m), gd), D);
    const t2 = mulq(mulq(m, dq(gd)), D);
    const t3 = mulq(mulq(F, m), gd);
    cols.push(Array.from({ length: Math.max(t1.length, t2.length, t3.length) }, (_, k) => qadd(qsub(t1[k] ?? Q0, t2[k] ?? Q0), t3[k] ?? Q0)));
  }
  const rhs = mulq(mulq(gn, gd), D);
  const rows = Math.max(rhs.length, ...cols.map((c) => c.length));
  const A = Array.from({ length: rows }, (_, r) => cols.map((c) => c[r] ?? Q0));
  need(!solvable(A, Array.from({ length: rows }, (_, r) => rhs[r] ?? Q0)), "the Risch equation does have a rational solution");
  return null;
}
function nonelementary(c: Obj): Verdict {
  const [f, x, reason] = [tree(c.integrand), str(c.x), str(c.reason)];
  const tower = arr(c.tower).map(tree);
  const same = (a: Tree, b: Tree): boolean => {
    let ok = true;
    atPoints(x, [a, b], 2, (w) => {
      if (w.ev(a).v !== w.ev(b).v) ok = false;
    });
    return ok;
  };
  if (reason === "rde") {
    const [theta, ff, g] = [tree(c.theta), tree(c.f), tree(c.g)];
    const e = int(c.power);
    const why = rdeUnsolvable(ff, g, x);
    if (why) return { level: "partial", text: `Risch equation not re-decided here: ${why}` };
    need(Array.isArray(theta) && theta[0] === "^", "theta is not an exponential");
    const arg = theta[2] as Tree;
    need(e !== 0, "the constant coefficient has no Risch equation");
    atPoints(x, [f, theta, ff, g, arg], 2, (w) => {
      need(w.ev(arg).d !== 0n, "theta is constant");
      need(w.ev(ff).v === mod(BigInt(e) * w.ev(arg).d, P), "f is not i times the derivative of the exponent");
      need(laurentCoeff(w, f, theta, e) === w.ev(g).v, "g is not the stated coefficient of the integrand");
    });
    return tower.length === 1
      ? full("the coefficient equation y' + f y = g has no rational solution, so by Liouville's theorem no elementary antiderivative exists")
      : { level: "partial", text: "the coefficient equation has no rational solution; larger tower not re-derived" };
  }
  if (reason === "residue") {
    const [theta, a, d, dp, fac, piece, g, rest] = [c.theta, c.a, c.d, c.dprime, c.factor, c.piece, c.g, c.rest].map(tree) as Tree[];
    const trees = [f, a, d, dp, fac, piece, g, rest, theta, ["log", X(x)] as Tree] as Tree[];
    atPoints(x, trees, 2, (w) => {
      need(w.ev(d as Tree).d === w.ev(dp as Tree).v, "d' is not the derivative of d");
      const i = powmod(w.ev(d as Tree).v, P - 2n, P);
      const lhs = w.ev(piece as Tree).v;
      need(lhs === mod(w.ev(g as Tree).d + w.ev(a as Tree).v * i + w.ev(rest as Tree).v, P), "reduction identity fails");
    });
    // the claimed residue polynomial has degree 1 in _R in the certificates checked here: r = -c0/c1
    let varies = false;
    atPoints(x, [...trees], 1, (w) => {
      const lin = (t: Tree, v: string): Tree => JSON.parse(JSON.stringify(t).split('["sym","_R"]').join(JSON.stringify(v))) as Tree;
      const p0 = w.ev(lin(fac as Tree, "0"));
      const p1 = w.ev(lin(fac as Tree, "1"));
      const p2 = w.ev(lin(fac as Tree, "2"));
      need(mod(p2.v - 2n * p1.v + p0.v, P) === 0n, "residue factor is not linear");
      const c1 = { v: mod(p1.v - p0.v, P), d: mod(p1.d - p0.d, P) };
      if (!c1.v) throw new Retry("degenerate");
      // derivative of c0/c1
      varies = mod(p0.d * c1.v - p0.v * c1.d, P) !== 0n;
      const th = theta as Tree;
      if (Array.isArray(th) && th[0] === "log") {
        // d linear in theta: its root makes a/d' equal to the residue
        const L = JSON.stringify(th);
        const sub = (t: Tree, v: Tree): Tree => JSON.parse(JSON.stringify(t).split(L).join(JSON.stringify(v))) as Tree;
        const [d0, d1] = [w.ev(sub(d as Tree, "0")).v, w.ev(sub(d as Tree, "1")).v];
        const d2 = w.ev(sub(d as Tree, "2")).v;
        if (mod(d2 - 2n * d1 + d0, P) === 0n && d1 !== d0) {
          const root = mod(-d0 * powmod(mod(d1 - d0, P), P - 2n, P), P).toString();
          const res = mod(w.ev(sub(a as Tree, root)).v * powmod(w.ev(sub(dp as Tree, root)).v, P - 2n, P), P);
          need(mod(p0.v + res * c1.v, P) === 0n, "stated residue is wrong");
        }
      }
    });
    need(varies, "the residue is constant after all");
    const d0 = JSON.stringify(d);
    const isLog = Array.isArray(theta) && theta[0] === "log";
    // a/theta is the whole logarithmic part only when theta is the log of a rational function and no pole hides in the rest
    const rational = (t: Tree): boolean => ratOf(t, x) !== null;
    const complete = tower.length === 1 && isLog && d0 === JSON.stringify(theta) && same(f, piece as Tree) && rational((theta as Tree[])[1] as Tree) && rational(a as Tree) && rational(rest as Tree);
    return complete
      ? full("the integrand has a non-constant residue on the logarithmic kernel, so no elementary antiderivative exists")
      : { level: "partial", text: "reduction identity and a non-constant residue verified; square-freeness of d not re-derived" };
  }
  return { level: "partial", text: "the limited-integration obstruction is reported but not re-derived" };
}
// Shift quotient of a hypergeometric term, evaluated as a field element: t(k+s)/t(k).
function shiftQuot(w: World, t: Tree, k: string, ev: (t: Tree) => bigint): bigint {
  const up = (y: Tree): Tree => JSON.parse(JSON.stringify(y).split(JSON.stringify(X(k))).join(JSON.stringify(["+", X(k), "1"]))) as Tree;
  const inv = (v: bigint): bigint => {
    if (!v) throw new Retry("pole");
    return powmod(v, P - 2n, P);
  };
  if (!occurs(t, k)) return 1n;
  const a = (Array.isArray(t) ? t.slice(1) : []) as Tree[];
  const slope = (u: Tree): bigint => {
    const s = mod(ev(up(u)) - ev(u), P);
    const v = s > P / 2n ? s - P : s;
    need(abs(v) < 60n, "not hypergeometric");
    return v;
  };
  const fact = (u: Tree): bigint => {
    const s = slope(u);
    const b = ev(u);
    let r = 1n;
    for (let j = 1n; j <= s; j++) r = mod(r * (b + j), P);
    for (let j = 0n; j < -s; j++) r = mod(r * inv(mod(b - j, P)), P);
    return r;
  };
  switch (Array.isArray(t) ? t[0] : "") {
    case "*":
      return a.reduce((s, y) => (s * shiftQuot(w, y, k, ev)) % P, 1n);
    case "factorial":
      return fact(a[0] as Tree);
    case "binomial": {
      const [n, b] = a as [Tree, Tree];
      return mod(fact(n) * inv(fact(b)) * inv(fact(["+", n, ["*", "-1", b]] as Tree)), P);
    }
    case "^": {
      const [b, e] = a as [Tree, Tree];
      if (typeof e === "string" && /^-?\d+$/.test(e)) {
        const s = shiftQuot(w, b, k, ev);
        return e.startsWith("-") ? powmod(inv(s), BigInt(e.slice(1)), P) : powmod(s, BigInt(e), P);
      }
      need(!occurs(b, k), "not hypergeometric");
      const s = slope(e);
      const v = ev(b);
      return s < 0n ? powmod(inv(v), -s, P) : powmod(v, s, P);
    }
    default:
      return mod(ev(up(t)) * inv(ev(t)), P);
  }
}
const shiftTree = (t: Tree, v: string, n: number): Tree =>
  n === 0 ? t : (JSON.parse(JSON.stringify(t).split(JSON.stringify(X(v))).join(JSON.stringify(["+", X(v), String(n)]))) as Tree);
function gosper(c: Obj): Verdict {
  const [t, R, k] = [tree(c.term), tree(c.R), str(c.k)];
  atPoints("_none", [t, R], 3, (w) => {
    const ev = (y: Tree): bigint => w.ev(y).v;
    const r = shiftQuot(w, t, k, ev);
    need(mod(ev(shiftTree(R, k, 1)) * r - ev(R), P) === 1n, "telescoping identity fails");
  });
  return full("R(k+1) t(k+1)/t(k) - R(k) = 1 at 3 random points");
}
function zeilberger(c: Obj): Verdict {
  const [F, R, n, k] = [tree(c.term), tree(c.R), str(c.n), str(c.k)];
  const as = arr(c.a).map(tree);
  need(as.length > 0 && as.every((a) => !occurs(a, k)), "recurrence coefficients must not involve k");
  atPoints("_none", [F, R, ...as], 3, (w) => {
    const ev = (y: Tree): bigint => w.ev(y).v;
    need(as.some((a) => ev(a) !== 0n), "every coefficient vanishes");
    let lhs = 0n;
    let q0 = 1n;
    as.forEach((a, j) => {
      lhs = mod(lhs + ev(a) * q0, P);
      q0 = (q0 * shiftQuot(w, shiftTree(F, n, j), n, ev)) % P;
    });
    const r = shiftQuot(w, F, k, ev);
    need(lhs === mod(ev(shiftTree(R, k, 1)) * r - ev(R), P), "creative telescoping identity fails");
  });
  return full("the recurrence identity holds at 3 random points of a 127-bit prime field");
}

export function check(v: unknown): Verdict {
  const c = obj(v);
  switch (c.kind) {
    case "prime":
      return full(`${prime(c.proof)} is prime (Pocklington chain)`);
    case "ifactor":
      return ifactor(c);
    case "sieve":
      return sieve(c);
    case "dlog":
      return dlog(c);
    case "igcd":
      return igcd(c);
    case "pgcd":
      return pgcdCheck(c);
    case "polyfactor":
      return polyfactor(c);
    case "fpfactor":
      return fpfactor(c);
    case "groebner": {
      const g = groebner(c);
      return full(`${g.basis.length} elements lie in the ideal, all generators and S-polynomials reduce to zero`);
    }
    case "member":
      return member(c);
    case "realroots":
      return realroots(c);
    case "hnf":
      return hnf(c);
    case "snf":
      return snf(c);
    case "lll":
      return lll(c);
    case "charpoly":
      return charpoly(c);
    case "antiderivative":
      return antiderivative(c);
    case "nonelementary":
      return nonelementary(c);
    case "gosper":
      return gosper(c);
    case "zeilberger":
      return zeilberger(c);
    default:
      need(false, "unknown certificate kind " + String(c.kind));
  }
}
