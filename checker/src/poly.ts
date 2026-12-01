// Sparse multivariate polynomials over Q and dense univariate ones over Z and Fp.
import { need, parseQ, q, Q0, qadd, qeq, qmul, mod, invmod, gcd, abs, type Q } from "./num.ts";

export type Mono = number[];
export type Poly = Map<string, { m: Mono; c: Q }>;
const key = (m: Mono): string => m.join(",");
export function readPoly(j: unknown, nv: number): Poly {
  need(Array.isArray(j), "polynomial must be an array");
  const p: Poly = new Map();
  for (const t of j as unknown[]) {
    need(Array.isArray(t) && t.length === 2 && typeof t[0] === "string" && Array.isArray(t[1]) && t[1].length === nv, "bad term");
    const m = (t[1] as unknown[]).map((e) => {
      need(typeof e === "number" && Number.isInteger(e) && e >= 0, "bad exponent");
      return e;
    });
    need(!p.has(key(m)), "repeated monomial");
    const c = parseQ(t[0] as string);
    if (c.n !== 0n) p.set(key(m), { m, c });
  }
  return p;
}
export function addScaled(a: Poly, b: Poly, s: Q, shift: Mono | null = null): Poly {
  const r: Poly = new Map(a);
  for (const { m, c } of b.values()) {
    const mm = shift ? m.map((e, i) => e + (shift[i] as number)) : m;
    const k = key(mm);
    const v = qadd(r.get(k)?.c ?? Q0, qmul(c, s));
    if (v.n === 0n) r.delete(k);
    else r.set(k, { m: mm, c: v });
  }
  return r;
}
// Products accumulate over a common denominator so that the BigInt work stays integral.
function ints(p: Poly): { d: bigint; t: { m: Mono; n: bigint }[] } {
  let d = 1n;
  for (const { c } of p.values()) d = (d / gcd(d, c.d)) * c.d;
  return { d, t: [...p.values()].map(({ m, c }) => ({ m, n: c.n * (d / c.d) })) };
}
export function sumProducts(pairs: [Poly, Poly][]): Poly {
  const acc = new Map<string, { m: Mono; n: bigint }>();
  const parts = pairs.map(([a, b]) => [ints(a), ints(b)] as const);
  let D = 1n;
  for (const [a, b] of parts) {
    const e = a.d * b.d;
    D = (D / gcd(D, e)) * e;
  }
  for (const [a, b] of parts) {
    const k = D / (a.d * b.d);
    for (const x of a.t)
      for (const y of b.t) {
        const m = x.m.map((e, i) => e + (y.m[i] as number));
        const s = key(m);
        const o = acc.get(s);
        if (o) o.n += x.n * y.n * k;
        else acc.set(s, { m, n: x.n * y.n * k });
      }
  }
  const r: Poly = new Map();
  for (const [s, { m, n }] of acc) if (n !== 0n) r.set(s, { m, c: q(n, D) });
  return r;
}
export const mul = (a: Poly, b: Poly): Poly => sumProducts([[a, b]]);
export function equal(a: Poly, b: Poly): boolean {
  if (a.size !== b.size) return false;
  for (const [k, { c }] of a) {
    const o = b.get(k);
    if (!o || !qeq(o.c, c)) return false;
  }
  return true;
}
export type Order = (a: Mono, b: Mono) => number;
export function order(name: string): Order {
  const deg = (m: Mono): number => m.reduce((s, e) => s + e, 0);
  const lex: Order = (a, b) => {
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return (a[i] as number) - (b[i] as number);
    return 0;
  };
  if (name === "lex") return lex;
  if (name === "grlex") return (a, b) => deg(a) - deg(b) || lex(a, b);
  need(name === "grevlex", "unknown order " + name);
  return (a, b) => {
    const d = deg(a) - deg(b);
    if (d) return d;
    for (let i = a.length - 1; i >= 0; i--) if (a[i] !== b[i]) return (b[i] as number) - (a[i] as number);
    return 0;
  };
}
// Integer-coefficient vectors sorted by the order, for fraction-free reduction.
export type ZTerms = { m: Mono; n: bigint }[];
export function ztermsOf(p: Poly, o: Order): ZTerms {
  const t = ints(p).t.map((x) => ({ m: x.m, n: x.n }));
  t.sort((a, b) => o(b.m, a.m));
  let g = 0n;
  for (const x of t) g = gcd(g, x.n);
  if (g > 1n) for (const x of t) x.n /= g;
  return t;
}
export const divides = (a: Mono, b: Mono): boolean => a.every((e, i) => e <= (b[i] as number));
function combine(a: ZTerms, sa: bigint, b: ZTerms, sb: bigint, shift: Mono, o: Order): ZTerms {
  const r: ZTerms = [];
  let i = 0;
  let j = 0;
  while (i < a.length || j < b.length) {
    const bt = b[j];
    const bm = bt ? bt.m.map((e, k) => e + (shift[k] as number)) : null;
    const at = a[i];
    const c = !bm ? 1 : !at ? -1 : o(at.m, bm);
    if (c > 0) {
      r.push({ m: at!.m, n: at!.n * sa });
      i++;
    } else if (c < 0) {
      r.push({ m: bm!, n: -bt!.n * sb });
      j++;
    } else {
      const n = at!.n * sa - bt!.n * sb;
      if (n !== 0n) r.push({ m: bm!, n });
      i++;
      j++;
    }
  }
  return r;
}
export function reducesToZero(f: ZTerms, G: ZTerms[], o: Order): boolean {
  let steps = 0;
  while (f.length) {
    const lead = f[0]!;
    const g = G.find((h) => divides(h[0]!.m, lead.m));
    if (!g) return false;
    const gl = g[0]!;
    const c = gcd(lead.n, gl.n);
    const shift = lead.m.map((e, i) => e - (gl.m[i] as number));
    f = combine(f, gl.n / c, g, lead.n / c, shift, o);
    if (++steps % 6 === 0) {
      let k = 0n;
      for (const t of f) {
        k = gcd(k, t.n);
        if (k === 1n) break;
      }
      if (k > 1n) for (const t of f) t.n /= k;
    }
  }
  return true;
}
export function spoly(a: ZTerms, b: ZTerms, o: Order): ZTerms {
  const [x, y] = [a[0]!, b[0]!];
  const l = x.m.map((e, i) => Math.max(e, y.m[i] as number));
  const sx = l.map((e, i) => e - (x.m[i] as number));
  const sy = l.map((e, i) => e - (y.m[i] as number));
  return combine(a.map((t) => ({ m: t.m.map((e, i) => e + (sx[i] as number)), n: t.n })), y.n, b, x.n, sy, o);
}

// ---- univariate ------------------------------------------------------------------
export type Z1 = bigint[]; // ascending
export function trim<T extends bigint[]>(a: T): T {
  while (a.length && a[a.length - 1] === 0n) a.pop();
  return a;
}
export const diff1 = (a: Z1): Z1 => trim(a.slice(1).map((c, i) => c * BigInt(i + 1)));
export function primitive1(a: Z1): Z1 {
  let g = 0n;
  for (const c of a) g = gcd(g, c);
  return g > 1n ? a.map((c) => c / g) : a.slice();
}
// remainder of a mod b up to a positive factor
export function prem(a: Z1, b: Z1): Z1 {
  let r = a.slice();
  const lb = b[b.length - 1] as bigint;
  while (r.length >= b.length) {
    const k = r[r.length - 1] as bigint;
    const off = r.length - b.length;
    const s = abs(lb);
    const t = lb < 0n ? -k : k;
    r = r.map((c) => c * s);
    for (let i = 0; i < b.length; i++) r[off + i] = (r[off + i] as bigint) - t * (b[i] as bigint);
    trim(r);
    r = primitive1(r);
  }
  return r;
}
export function signAt(f: Z1, x: Q): number {
  let r = 0n;
  let w = 1n;
  for (let i = f.length - 1; i >= 0; i--) {
    r = r * x.n + (f[i] as bigint) * w;
    w *= x.d;
  }
  return r > 0n ? 1 : r < 0n ? -1 : 0;
}
export function sturm(f: Z1): Z1[] {
  const s = [primitive1(f), primitive1(diff1(f))];
  for (;;) {
    const r = prem(s[s.length - 2]!, s[s.length - 1]!);
    if (!r.length) return s;
    s.push(r.map((c) => -c));
  }
}
export function changes(chain: Z1[], x: Q | "-inf" | "+inf"): number {
  let v = 0;
  let last = 0;
  for (const f of chain) {
    const lc = f[f.length - 1] as bigint;
    const s = x === "+inf" ? (lc > 0n ? 1 : -1) : x === "-inf" ? (lc > 0n) === (f.length % 2 === 1) ? 1 : -1 : signAt(f, x);
    if (s && last && s !== last) v++;
    if (s) last = s;
  }
  return v;
}
// ---- Fp[x] -----------------------------------------------------------------------
export const pf = (a: Z1, p: bigint): Z1 => trim(a.map((c) => mod(c, p)));
export function pmul(a: Z1, b: Z1, p: bigint): Z1 {
  if (!a.length || !b.length) return [];
  const r: bigint[] = new Array<bigint>(a.length + b.length - 1).fill(0n);
  a.forEach((x, i) => b.forEach((y, j) => (r[i + j] = (r[i + j] as bigint) + x * y)));
  return pf(r, p);
}
export function pdivmod(a: Z1, b: Z1, p: bigint): [Z1, Z1] {
  const r = a.slice();
  const quo: bigint[] = new Array<bigint>(Math.max(0, a.length - b.length + 1)).fill(0n);
  const inv = invmod(b[b.length - 1] as bigint, p);
  for (let i = a.length - b.length; i >= 0; i--) {
    const k = mod((r[i + b.length - 1] as bigint) * inv, p);
    quo[i] = k;
    if (k) b.forEach((c, j) => (r[i + j] = mod((r[i + j] as bigint) - k * c, p)));
  }
  return [trim(quo), trim(r)];
}
export function pgcd(a: Z1, b: Z1, p: bigint): Z1 {
  while (b.length) [a, b] = [b, pdivmod(a, b, p)[1]];
  const inv = a.length ? invmod(a[a.length - 1] as bigint, p) : 0n;
  return a.map((c) => (c * inv) % p);
}
export function ppow(a: Z1, e: bigint, m: Z1, p: bigint): Z1 {
  let r: Z1 = pdivmod([1n], m, p)[1];
  a = pdivmod(a, m, p)[1];
  for (; e > 0n; e >>= 1n) {
    if (e & 1n) r = pdivmod(pmul(r, a, p), m, p)[1];
    a = pdivmod(pmul(a, a, p), m, p)[1];
  }
  return r;
}
const psub = (a: Z1, b: Z1, p: bigint): Z1 =>
  pf(Array.from({ length: Math.max(a.length, b.length) }, (_, i) => (a[i] ?? 0n) - (b[i] ?? 0n)), p);
// degrees of the irreducible factors of a square-free polynomial
export function factorDegrees(f: Z1, p: bigint): number[] {
  const out: number[] = [];
  let h: Z1 = pdivmod([0n, 1n], f, p)[1];
  for (let d = 1; 2 * d <= f.length - 1; d++) {
    h = ppow(h, p, f, p);
    const g = pgcd(f, psub(h, [0n, 1n], p), p);
    if (g.length > 1) {
      for (let k = 0; k < (g.length - 1) / d; k++) out.push(d);
      f = pdivmod(f, g, p)[0];
      h = f.length > 1 ? pdivmod(h, f, p)[1] : [];
    }
  }
  if (f.length > 1) out.push(f.length - 1);
  return out;
}
