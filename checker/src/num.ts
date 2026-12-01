// Exact rationals, integer helpers and arithmetic modulo a prime. Shares nothing with the C++ code.
export type Q = { readonly n: bigint; readonly d: bigint };

export class Reject extends Error {}
export function need(cond: boolean, why: string): asserts cond {
  if (!cond) throw new Reject(why);
}
export const abs = (a: bigint): bigint => (a < 0n ? -a : a);
export function gcd(a: bigint, b: bigint): bigint {
  a = abs(a);
  b = abs(b);
  while (b) [a, b] = [b, a % b];
  return a;
}
export const mod = (a: bigint, m: bigint): bigint => ((a % m) + m) % m;
export function powmod(a: bigint, e: bigint, m: bigint): bigint {
  let r = 1n % m;
  a = mod(a, m);
  for (; e > 0n; e >>= 1n) {
    if (e & 1n) r = (r * a) % m;
    a = (a * a) % m;
  }
  return r;
}
export function invmod(a: bigint, m: bigint): bigint {
  let [r0, r1, s0, s1] = [m, mod(a, m), 0n, 1n];
  while (r1) {
    const q = r0 / r1;
    [r0, r1] = [r1, r0 - q * r1];
    [s0, s1] = [s1, s0 - q * s1];
  }
  need(r0 === 1n, "not invertible");
  return mod(s0, m);
}
export function isqrt(n: bigint): bigint {
  need(n >= 0n, "negative square root");
  if (n < 2n) return n;
  let x = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
}
export function q(n: bigint, d = 1n): Q {
  need(d !== 0n, "zero denominator");
  if (d < 0n) [n, d] = [-n, -d];
  if (d === 1n) return { n, d };
  const g = gcd(n, d);
  return { n: n / g, d: d / g };
}
export function parseQ(s: string): Q {
  need(/^-?\d+(\/\d+)?$/.test(s), "bad rational " + s);
  const [a, b] = s.split("/");
  return q(BigInt(a as string), b === undefined ? 1n : BigInt(b));
}
export const Q0 = q(0n);
export const Q1 = q(1n);
export const qadd = (a: Q, b: Q): Q => q(a.n * b.d + b.n * a.d, a.d * b.d);
export const qsub = (a: Q, b: Q): Q => q(a.n * b.d - b.n * a.d, a.d * b.d);
export const qmul = (a: Q, b: Q): Q => q(a.n * b.n, a.d * b.d);
export const qdiv = (a: Q, b: Q): Q => q(a.n * b.d, a.d * b.n);
export const qcmp = (a: Q, b: Q): number => {
  const t = a.n * b.d - b.n * a.d;
  return t < 0n ? -1 : t > 0n ? 1 : 0;
};
export const qeq = (a: Q, b: Q): boolean => a.n === b.n && a.d === b.d;
// Trial division proof, used only for small numbers.
export function smallPrime(n: bigint): boolean {
  if (n < 2n) return false;
  const m = Number(n);
  if (m % 2 === 0) return m === 2;
  for (let d = 3; d * d <= m; d += 2) if (m % d === 0) return false;
  return true;
}
// Is A x = b solvable over Q? Plain Gaussian elimination.
export function solvable(A: Q[][], b: Q[]): boolean {
  const rows = A.map((r, i) => [...r, b[i] as Q]);
  const m = A[0]?.length ?? 0;
  let r = 0;
  for (let c = 0; c < m && r < rows.length; c++) {
    let p = r;
    while (p < rows.length && (rows[p]![c] as Q).n === 0n) p++;
    if (p === rows.length) continue;
    [rows[p], rows[r]] = [rows[r]!, rows[p]!];
    const top = rows[r]!;
    for (let i = r + 1; i < rows.length; i++) {
      const row = rows[i]!;
      if ((row[c] as Q).n === 0n) continue;
      const k = qdiv(row[c] as Q, top[c] as Q);
      for (let j = c; j <= m; j++) row[j] = qsub(row[j] as Q, qmul(k, top[j] as Q));
    }
    r++;
  }
  for (let i = r; i < rows.length; i++) if ((rows[i]![m] as Q).n !== 0n) return false;
  return true;
}
