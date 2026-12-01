// Expressions evaluated over a large prime field with dual numbers: kernels that are algebraically
// independent get independent random values, so equality at random points proves an identity
// up to a Schwartz-Zippel error far below 2^-80 per point. Relations that the evaluator does not
// know about can only cause a rejection, never a false acceptance.
import { gcd, invmod, mod, need, parseQ, powmod, type Q } from "./num.ts";
import { pdivmod, pmul, trim, type Z1 } from "./poly.ts";

export type Tree = string | [string, ...Tree[]];
// Primes 2^127 - k, all = 3 mod 4 (easy square roots) and with odd roots of index 3, 5, 7 unique.
// The evaluation cycles through them, since a constant such as sqrt(5) exists modulo only half.
const OFFSETS = [801, 2589, 2601, 2721, 2901, 3045, 3381, 3489, 3801, 5325, 5985, 7305, 7725, 8085, 9405, 9525, 10041, 11325, 12345, 12549, 12765, 13341, 15249, 15729];
export let P = (1n << 127n) - BigInt(OFFSETS[0] as number);
export type Dual = { v: bigint; d: bigint };

export function checkTree(t: unknown, depth = 0): asserts t is Tree {
  need(depth < 200, "expression too deep");
  if (typeof t === "string") return;
  need(Array.isArray(t) && t.length >= 2 && typeof t[0] === "string", "bad expression node");
  if (t[0] === "sym") {
    need(t.length === 2 && typeof t[1] === "string", "bad symbol");
    return;
  }
  for (const a of t.slice(1)) checkTree(a, depth + 1);
}
export class Retry extends Error {} // unlucky random point: a root did not exist or a pole was hit
const sym = (s: string): Tree => ["sym", s];
const name = (t: Tree): string | null => (Array.isArray(t) && t[0] === "sym" ? (t[1] as string) : null);
const isNum = (t: Tree): t is string => typeof t === "string";
const args = (t: Tree): Tree[] => (Array.isArray(t) ? (t.slice(1) as Tree[]) : []);
export const occurs = (t: Tree, x: string): boolean => name(t) === x || (Array.isArray(t) && t[0] !== "sym" && args(t).some((a) => occurs(a, x)));

// u = sum of rational coefficients times keyed terms
function linear(u: Tree): Map<string, { c: Q; t: Tree }> {
  const out = new Map<string, { c: Q; t: Tree }>();
  const put = (c: Q, t: Tree): void => {
    const k = JSON.stringify(t);
    const o = out.get(k);
    const n = o ? o.c.n * c.d + c.n * o.c.d : c.n;
    const d = o ? o.c.d * c.d : c.d;
    const g = gcd(n, d) || 1n;
    out.set(k, { c: { n: n / g, d: d / g }, t });
  };
  const go = (t: Tree, c: Q): void => {
    if (isNum(t)) {
      const v = parseQ(t);
      put({ n: c.n * v.n, d: c.d * v.d }, "1");
    } else if (t[0] === "+") {
      for (const a of args(t)) go(a, c);
    } else if (t[0] === "*") {
      let k = c;
      const rest: Tree[] = [];
      for (const a of args(t))
        if (isNum(a)) {
          const v = parseQ(a);
          k = { n: k.n * v.n, d: k.d * v.d };
        } else rest.push(a);
      if (rest.length === 0) put(k, "1");
      else if (rest.length === 1) go(rest[0] as Tree, k);
      else put(k, ["*", ...rest] as Tree);
    } else put(c, t);
  };
  go(u, { n: 1n, d: 1n });
  for (const [k, v] of out) if (v.c.n === 0n) out.delete(k);
  return out;
}
const lcm = (a: bigint, b: bigint): bigint => (a / gcd(a, b)) * b;

export class World {
  private gens = new Map<string, bigint>();
  private dens = new Map<string, bigint>();
  private state: bigint;
  override: { key: string; v: bigint } | null = null;
  x: string;
  // Logarithm relations: products among the log arguments that occur
  private logRel = new Map<string, { k: string; e: number }[]>();
  private logArgs = new Map<string, Tree>();
  constructor(x: string, seed: number, trees: Tree[]) {
    this.x = x;
    this.state = BigInt(seed) * 0x9e3779b97f4a7c15f39cc0605cedc835n + 0x2545f4914f6cdd1dn;
    for (const t of trees) this.scan(t);
    this.relate();
  }
  private rnd(): bigint {
    this.state = mod(this.state * 0xda942042e4dd58b5n + 0x5851f42d4c957f2d14057b7ef767814fn, 1n << 192n);
    const r = mod(this.state >> 40n, P);
    return r < 2n ? 5n : r;
  }
  private gen(k: string): bigint {
    if (this.override && this.override.key === k) return this.override.v;
    let g = this.gens.get(k);
    if (g === undefined) {
      g = this.rnd();
      this.gens.set(k, g);
    }
    return g;
  }
  private den(k: string, d: bigint): void {
    this.dens.set(k, lcm(this.dens.get(k) ?? 1n, d));
  }
  private powKeys(b: Tree, e: Tree): void {
    const base = JSON.stringify(b);
    for (const [k, { c }] of linear(e)) this.den(`pow|${base}|${k}`, c.d);
  }
  private scan(t: Tree): void {
    if (isNum(t) || t[0] === "sym") return;
    for (const a of args(t)) this.scan(a);
    const a = args(t);
    if (t[0] === "^") this.powKeys(a[0] as Tree, a[1] as Tree);
    if (t[0] === "sinh" || t[0] === "cosh" || t[0] === "tanh") this.powKeys(sym("e"), a[0] as Tree);
    if (t[0] === "sin" || t[0] === "cos" || t[0] === "tan") for (const [k, { c }] of linear(a[0] as Tree)) this.den(`trig|${k}`, c.d);
    if (t[0] === "log" && !occurs(t, "_R")) this.logArgs.set(JSON.stringify(a[0]), a[0] as Tree);
  }
  private relate(): void {
    const keys = [...this.logArgs.keys()];
    const val = new Map<string, bigint>();
    for (const k of keys) {
      try {
        val.set(k, this.ev(this.logArgs.get(k) as Tree).v);
      } catch {
        return;
      }
    }
    keys.sort((a, b) => b.length - a.length);
    for (const k of keys)
      for (const a of keys) {
        if (this.logRel.has(k) || a === k) continue;
        for (const b of keys) {
          if (this.logRel.has(k) || b === k || a === b) continue;
          for (const [e, f] of [[1, 1], [2, 1], [1, 2], [2, 2], [1, -1], [1, 0], [2, 0], [3, 0]] as [number, number][]) {
            const pw = (v: bigint, n: number): bigint => (n < 0 ? powmod(invmod(v, P), BigInt(-n), P) : powmod(v, BigInt(n), P));
            if ((pw(val.get(a) as bigint, e) * pw(val.get(b) as bigint, f)) % P === val.get(k) && !this.logRel.has(a) && !this.logRel.has(b)) {
              this.logRel.set(k, [{ k: a, e }, { k: b, e: f }]);
              break;
            }
          }
        }
      }
  }
  private logGen(k: string): bigint {
    const r = this.logRel.get(k);
    if (!r) return this.gen("log|" + k);
    return r.reduce((s, { k: kk, e }) => mod(s + BigInt(e) * this.logGen(kk), P), 0n);
  }
  thetaKey(t: Tree): string {
    // generator key of exp(u) with a single-term argument
    need(Array.isArray(t) && t[0] === "^" && name(t[1] as Tree) === "e", "theta is not an exponential");
    const l = [...linear(t[2] as Tree)];
    need(l.length === 1 && l[0]![1].c.d === 1n, "theta argument has several terms");
    return `pow|${JSON.stringify(t[1])}|${l[0]![0]}`;
  }
  thetaPower(t: Tree): bigint {
    return [...linear((t as [string, Tree, Tree])[2])][0]![1].c.n;
  }
  ev(t: Tree): Dual {
    if (isNum(t)) {
      const r = parseQ(t);
      return { v: mod(r.n * invmod(r.d, P), P), d: 0n };
    }
    const M = (a: Dual, b: Dual): Dual => ({ v: (a.v * b.v) % P, d: (a.v * b.d + a.d * b.v) % P });
    const inv = (a: Dual): Dual => {
      if (!a.v) throw new Retry("pole");
      const i = invmod(a.v, P);
      return { v: i, d: mod(-a.d * i * i, P) };
    };
    const a = args(t);
    const E = (i: number): Dual => this.ev(a[i] as Tree);
    switch (t[0]) {
      case "sym": {
        const s = t[1] as string;
        if (s === this.x) return { v: this.gen("sym|" + s), d: 1n };
        if (s === "e") return { v: this.pow(sym("e"), "1").v, d: 0n };
        return { v: this.gen("sym|" + s), d: 0n };
      }
      case "+":
        return a.map((y) => this.ev(y)).reduce((s, y) => ({ v: (s.v + y.v) % P, d: (s.d + y.d) % P }), { v: 0n, d: 0n });
      case "*":
        return a.map((y) => this.ev(y)).reduce(M, { v: 1n, d: 0n });
      case "^":
        return this.pow(a[0] as Tree, a[1] as Tree);
      case "log": {
        const u = E(0);
        if (!u.v) throw new Retry("log pole");
        return { v: this.logGen(JSON.stringify(a[0])), d: mod(u.d * invmod(u.v, P), P) };
      }
      case "sinh":
      case "cosh":
      case "tanh": {
        const p = this.pow(sym("e"), a[0] as Tree);
        const m = inv(p);
        const h = invmod(2n, P);
        const sh = { v: mod((p.v - m.v) * h, P), d: mod((p.d - m.d) * h, P) };
        const ch = { v: mod((p.v + m.v) * h, P), d: mod((p.d + m.d) * h, P) };
        return t[0] === "sinh" ? sh : t[0] === "cosh" ? ch : M(sh, inv(ch));
      }
      case "sin":
      case "cos":
      case "tan": {
        const [s, c] = this.sincos(a[0] as Tree);
        const u = E(0);
        const S = { v: s, d: mod(c * u.d, P) };
        const C = { v: c, d: mod(-s * u.d, P) };
        return t[0] === "sin" ? S : t[0] === "cos" ? C : M(S, inv(C));
      }
      case "atan":
      case "asin":
      case "acos": {
        const u = E(0);
        const k = this.gen(t[0] + "|" + JSON.stringify(a[0]));
        if (t[0] === "atan") return { v: k, d: mod(u.d * invmod(1n + u.v * u.v, P), P) };
        const r = this.pow(["+", "1", ["*", "-1", ["^", a[0] as Tree, "2"]]] as Tree, "-1/2");
        return { v: k, d: mod((t[0] === "asin" ? 1n : -1n) * u.d * r.v, P) };
      }
      case "erf": {
        const u = E(0);
        const g = this.pow(sym("e"), ["*", "-1", ["^", a[0] as Tree, "2"]] as Tree);
        const s = this.pow(sym("pi"), "-1/2");
        return { v: this.gen("erf|" + JSON.stringify(a[0])), d: mod(2n * s.v * g.v * u.d, P) };
      }
      case "RootSum":
        return this.rootSum(a);
      default: {
        need(!occurs(t, this.x), "unknown function " + t[0]);
        return { v: this.gen("fn|" + JSON.stringify(t)), d: 0n };
      }
    }
  }
  private sincos(u: Tree): [bigint, bigint] {
    let [s, c] = [0n, 1n];
    for (const [k, { c: co }] of linear(u)) {
      const unit = this.gen("trig|" + k);
      const w = invmod(1n + unit * unit, P);
      let [us, uc] = [mod(2n * unit * w, P), mod((1n - unit * unit) * w, P)];
      let n = co.n * ((this.dens.get("trig|" + k) ?? co.d) / co.d);
      if (n < 0n) {
        us = mod(-us, P);
        n = -n;
      }
      for (; n > 0n; n >>= 1n) {
        if (n & 1n) [s, c] = [mod(s * uc + c * us, P), mod(c * uc - s * us, P)];
        [us, uc] = [mod(2n * us * uc, P), mod(uc * uc - us * us, P)];
      }
    }
    return [s, c];
  }
  private pow(b: Tree, e: Tree): Dual {
    const isE = name(b) === "e";
    if (isNum(e) && !isE) {
      const r = parseQ(e);
      const base = this.ev(b);
      let y = base;
      if (r.d !== 1n) {
        const key = `pow|${JSON.stringify(b)}|"1"`;
        const D = this.dens.get(key) ?? r.d;
        const root = this.root(base.v, D, key);
        const exp = r.n * (D / r.d);
        const v = exp < 0n ? powmod(invmod(root, P), -exp, P) : powmod(root, exp, P);
        if (!base.v) throw new Retry("branch point");
        const coef = mod(r.n * invmod(r.d, P), P);
        return { v, d: mod(coef * v * base.d * invmod(base.v, P), P) };
      }
      let n = r.n;
      if (n < 0n) {
        if (!y.v) throw new Retry("pole");
        const i = invmod(y.v, P);
        y = { v: i, d: mod(-y.d * i * i, P) };
        n = -n;
      }
      if (n === 0n) return { v: 1n, d: 0n };
      const pm = powmod(y.v, n - 1n, P);
      return { v: (pm * y.v) % P, d: mod(n * pm * y.d, P) };
    }
    // b^(sum c_i m_i): one generator per (base, m_i)
    let v = 1n;
    const bj = JSON.stringify(b);
    const bv: Dual = isE ? { v: 1n, d: 0n } : this.ev(b);
    for (const [k, { c }] of linear(e)) {
      const key = `pow|${bj}|${k}`;
      const D = this.dens.get(key) ?? c.d;
      const n = c.n * (D / c.d);
      let g: bigint;
      if (!isE && k === '"1"') g = D === 1n ? bv.v : this.root(bv.v, D, key);
      else if (isE && this.logIn(k) !== null) g = this.ev(this.logIn(k) as Tree).v; // e^(n log w) = w^n
      else g = this.gen(key);
      if (isE && this.logIn(k) !== null && D !== 1n) throw new Retry("fractional power of a logarithm argument");
      v = (v * (n < 0n ? powmod(invmod(g, P), -n, P) : powmod(g, n, P))) % P;
    }
    const ue = this.ev(e);
    if (isE) return { v, d: (v * ue.d) % P };
    const L = occurs(e, this.x) ? this.ev(["log", b] as Tree).v : 0n;
    if (!bv.v) throw new Retry("pole");
    return { v, d: mod(v * (ue.d * L + ue.v * bv.d * invmod(bv.v, P)), P) };
  }
  private logIn(k: string): Tree | null {
    const t = JSON.parse(k) as Tree;
    return Array.isArray(t) && t[0] === "log" ? (t[1] as Tree) : null;
  }
  private root(v: bigint, D: bigint, key: string): bigint {
    // D-th root in Fp; may not exist at this point
    const cached = this.gens.get("root|" + key + "|" + v);
    if (cached !== undefined) return cached;
    let r = v;
    let m = D;
    while (m % 2n === 0n) {
      const s = powmod(r, (P + 1n) / 4n, P);
      if ((s * s) % P !== r) throw new Retry("no square root at this point");
      // pick the square root that is itself a square when further roots follow
      r = powmod(s, (P - 1n) / 2n, P) === 1n ? s : P - s;
      m /= 2n;
    }
    if (m > 1n) {
      need(gcd(m, P - 1n) === 1n, "unsupported root index");
      r = powmod(r, invmod(m, P - 1n), P);
    }
    this.gens.set("root|" + key + "|" + v, r);
    return r;
  }
  // Sum over the roots of q(z): evaluate in Fp[z]/q and take the trace.
  private rootSum(a: Tree[]): Dual {
    const z = name(a[1] as Tree) as string;
    const coeffs = this.polyIn(a[0] as Tree, z);
    const n = coeffs.length - 1;
    need(n >= 1, "constant RootSum polynomial");
    const li = invmod(coeffs[n] as bigint, P);
    const Qz = coeffs.map((c) => (c * li) % P);
    const body = this.ring(a[2] as Tree, z, Qz);
    const tr = (f: Z1): bigint => {
      let s = 0n;
      for (let i = 0; i < n; i++) {
        const row = pdivmod(pmul(f, [...new Array<bigint>(i).fill(0n), 1n], P), Qz, P)[1];
        s = (s + (row[i] ?? 0n)) % P;
      }
      return s;
    };
    return { v: body.v === null ? this.gen("rs|" + JSON.stringify(a)) : tr(body.v), d: tr(body.d) };
  }
  private polyIn(t: Tree, z: string): Z1 {
    // coefficients in z by evaluating the tree as a polynomial
    if (!occurs(t, z)) return trim([this.ev(t).v]);
    if (name(t) === z) return [0n, 1n];
    const a = args(t);
    if (t[0] === "+")
      return a.map((y) => this.polyIn(y, z)).reduce((s, y) => trim(Array.from({ length: Math.max(s.length, y.length) }, (_, i) => mod((s[i] ?? 0n) + (y[i] ?? 0n), P))), [] as Z1);
    if (t[0] === "*") return a.map((y) => this.polyIn(y, z)).reduce((s, y) => pmul(s, y, P), [1n] as Z1);
    need(t[0] === "^" && isNum(a[1] as Tree) && /^\d+$/.test(a[1] as string) && Number(a[1]) < 200, "RootSum polynomial expected");
    let r: Z1 = [1n];
    const b = this.polyIn(a[0] as Tree, z);
    for (let i = 0; i < Number(a[1]); i++) r = pmul(r, b, P);
    return r;
  }
  private ring(t: Tree, z: string, Qz: Z1): { v: Z1 | null; d: Z1 } {
    const red = (f: Z1): Z1 => (f.length >= Qz.length ? pdivmod(f, Qz, P)[1] : f);
    const m = (x: Z1, y: Z1): Z1 => red(pmul(x, y, P));
    const ad = (x: Z1, y: Z1): Z1 => trim(Array.from({ length: Math.max(x.length, y.length) }, (_, i) => mod((x[i] ?? 0n) + (y[i] ?? 0n), P)));
    const inv = (f: Z1): Z1 => {
      let [r0, r1, s0, s1]: Z1[] = [Qz, f, [], [1n]] as Z1[];
      while ((r1 as Z1).length) {
        const [k, r] = pdivmod(r0 as Z1, r1 as Z1, P);
        [r0, r1] = [r1, r];
        [s0, s1] = [s1, ad(s0 as Z1, pmul(pmul(k, s1 as Z1, P), [P - 1n], P))];
      }
      if ((r0 as Z1).length !== 1) throw new Retry("pole at a root");
      const i = invmod((r0 as Z1)[0] as bigint, P);
      return red(pmul(s0 as Z1, [i], P));
    };
    const go = (y: Tree): { v: Z1 | null; d: Z1 } => {
      if (!occurs(y, z)) {
        const e = this.ev(y);
        return { v: trim([e.v]), d: trim([e.d]) };
      }
      if (name(y) === z) return { v: red([0n, 1n]), d: [] };
      const a = args(y);
      if (y[0] === "+") return a.map(go).reduce((s, w) => ({ v: s.v && w.v ? ad(s.v, w.v) : null, d: ad(s.d, w.d) }));
      if (y[0] === "*")
        return a.map(go).reduce((s, w) => {
          // an opaque factor (a logarithm) may only meet factors that are constant in x
          need((s.v !== null || w.d.length === 0) && (w.v !== null || s.d.length === 0), "opaque product in RootSum");
          const d = ad(s.v ? m(s.v, w.d) : [], w.v ? m(s.d, w.v) : []);
          return { v: s.v && w.v ? m(s.v, w.v) : null, d };
        });
      if (y[0] === "log") {
        const u = go(a[0] as Tree);
        need(u.v !== null, "nested logarithm in RootSum");
        return { v: null, d: m(u.d, inv(u.v as Z1)) };
      }
      need(y[0] === "^" && isNum(a[1] as Tree) && /^-?\d+$/.test(a[1] as string), "unsupported RootSum body");
      let k = Number(a[1]);
      let b = go(a[0] as Tree);
      need(b.v !== null, "power of a logarithm in RootSum");
      if (k < 0) {
        const i = inv(b.v as Z1);
        b = { v: i, d: pmul(m(b.d, m(i, i)), [P - 1n], P) };
        k = -k;
      }
      let r: { v: Z1 | null; d: Z1 } = { v: [1n], d: [] };
      for (let i = 0; i < k; i++) r = { v: m(r.v as Z1, b.v as Z1), d: ad(m(r.v as Z1, b.d), m(r.d, b.v as Z1)) };
      return r;
    };
    return go(t);
  }
}
// Runs `body` at several random worlds, skipping unlucky points.
export function atPoints(x: string, trees: Tree[], points: number, body: (w: World) => void): void {
  let done = 0;
  for (let seed = 1; done < points; seed++) {
    need(seed < 4000, "no suitable evaluation point");
    P = (1n << 127n) - BigInt(OFFSETS[seed % OFFSETS.length] as number);
    try {
      body(new World(x, seed, trees));
      done++;
    } catch (e) {
      if (!(e instanceof Retry)) throw e;
    }
  }
}
