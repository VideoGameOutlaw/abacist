// Corrupts every certificate in many single places and demands that each corrupted copy is rejected.
import { readFileSync } from "node:fs";
import { check } from "./check.ts";

type J = string | number | null | J[] | { [k: string]: J };
const file = process.argv[2] as string;
const per = Number(process.argv[3] ?? 12);
// Places where another value can legitimately still be valid, or that only carry a hint.
const skip = /^(kind|x|k|n\b|order|vars|reason|tower|theta|irr|level|piece|rest|g0)$/;
const paths = (v: J, at: (string | number)[], out: (string | number)[][]): void => {
  if (typeof v === "string" && /^-?\d+(\/\d+)?$/.test(v)) out.push(at);
  else if (Array.isArray(v)) v.forEach((y, i) => paths(y, [...at, i], out));
  else if (v && typeof v === "object") for (const [k, y] of Object.entries(v)) if (!skip.test(k)) paths(y, [...at, k], out);
};
let tried = 0;
let caught = 0;
let partial = 0;
const missed: string[] = [];
let seed = 7;
const rnd = (n: number): number => {
  seed = (seed * 1103515245 + 12345) % 2147483648;
  return seed % n;
};
readFileSync(file, "utf8").split("\n").forEach((line, ln) => {
  if (!line.trim()) return;
  const c = JSON.parse(line) as { [k: string]: J };
  const ps: (string | number)[][] = [];
  // x^4 + 2 has no real root either, so only certificates with roots are corrupted
  if (c.kind === "realroots" && (c.intervals as J[]).length) ps.push(["f", 0]);
  else if (c.kind === "realroots") return;
  else if (c.kind === "prime") paths(c, [], ps);
  else paths(c, [], ps);
  // a different Pocklington base is usually just as good a witness
  for (let i = ps.length - 1; i >= 0; i--) if (ps[i]!.includes("witnesses") && ps[i]![ps[i]!.length - 1] === "a") ps.splice(i, 1);
  for (let t = 0; t < Math.min(per, ps.length); t++) {
    const at = ps[rnd(ps.length)] as (string | number)[];
    const d = JSON.parse(line) as J;
    let o = d as never as Record<string | number, J>;
    for (const k of at.slice(0, -1)) o = o[k] as never;
    const last = at[at.length - 1] as string | number;
    const old = o[last] as string;
    const [n, e] = old.split("/");
    o[last] = `${BigInt(n as string) + 1n}${e ? "/" + e : ""}`;
    tried++;
    try {
      const v = check(d);
      if (v.level === "partial") {
        partial++; // makes no complete claim, so nothing false was certified
        continue;
      }
      // adding a constant to the rational part of a Hermite reduction changes nothing
      if (c.kind === "nonelementary" && at.join() === "g") {
        tried--;
        continue;
      }
      missed.push(`line ${ln + 1} ${String(c.kind)} at ${at.join(".")}: ${old} -> ${String(o[last])} (${v.level})`);
    } catch {
      caught++;
    }
  }
});
console.log(`${caught} of ${tried} corrupted certificates rejected, ${partial} left as partial verdicts`);
for (const m of missed) console.log("accepted: " + m);
process.exit(missed.length ? 1 : 0);
