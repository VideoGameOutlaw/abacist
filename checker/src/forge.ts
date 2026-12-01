// False claims dressed up as certificates. Every one must be rejected or left as a partial verdict.
import { check } from "./check.ts";

const x = ["sym", "x"];
const ex = ["^", ["sym", "e"], x];
const log = ["log", x];
const inv = (t: unknown): unknown => ["^", t, "-1"];
const rde = { kind: "nonelementary", x: "x", reason: "rde" };
const residue = { kind: "nonelementary", x: "x", reason: "residue", tower: [log], theta: log, d: log, dprime: inv(x), g: "0" };
const forged: [string, unknown][] = [
  ["1 is prime", { kind: "prime", proof: { n: "1", witnesses: [{ q: "2", e: 1, a: "3", proof: { n: "2", witnesses: [] } }] } }],
  ["x*y is irreducible", { kind: "polyfactor", vars: ["x", "y"], f: [["1", [1, 1]]], content: "1", factors: [[[["1", [1, 1]]], 1, []]] }],
  ["2 is an irreducible polynomial", { kind: "polyfactor", vars: ["x"], f: [["2", [1]]], content: "1", factors: [[[["2", [0]]], 1, []], [[["1", [1]]], 1, []]] }],
  ["the constant 2 is irreducible modulo 5", { kind: "fpfactor", p: "5", f: ["0", "1"], factors: [[["2"], 1], [["0", "3"], 1]] }],
  ["x^2 is irreducible modulo 5 (leading zeros)", { kind: "fpfactor", p: "5", f: ["0", "0", "1", "0"], factors: [[["0", "0", "1", "0"], 1]] }],
  ["the Hermite form of a column drops a row", { kind: "hnf", a: [["2"], ["3"]], h: [["2"]], u: [["1", "0"]], uinv: [["1"], ["0"]] }],
  ["the Smith form of a column drops a row", { kind: "snf", a: [["2"], ["3"]], s: [["2"]], u: [["1", "0"]], uinv: [["1"], ["0"]], v: [["1"]], vinv: [["1"]] }],
  ["a sublattice is the lattice", { kind: "lll", a: [["1", "0"], ["0", "1"]], b: [["1", "0"]], u: [["1", "0"]], uinv: [["1"], ["0"]] }],
  ["1/x is not elementary (power 0 of exp(x))", { ...rde, integrand: inv(x), tower: [ex], theta: ex, power: 0, f: "0", g: inv(x) }],
  ["e^2/x is not elementary", { ...rde, integrand: ["*", ["^", ["sym", "e"], "2"], inv(x)], tower: [["^", ["sym", "e"], "2"]], theta: ["^", ["sym", "e"], "2"], power: 1, f: "0", g: inv(x) }],
  ["x is not elementary (pole hidden in the rest)", { ...residue, integrand: x, a: "1", factor: ["+", x, ["*", "-1", ["sym", "_R"]]], piece: x, rest: ["+", x, ["*", "-1", inv(log)]] }],
  ["x is not elementary (the same logarithm written twice)", { ...residue, integrand: x, a: "1", factor: ["+", x, ["*", "-1", ["sym", "_R"]]], piece: x, rest: ["+", x, ["*", "-2", inv(["log", ["^", x, "2"]])]] }],
  ["0 is not elementary (dependent exponentials)", { ...rde, integrand: ["+", ["*", ex, inv(x)], ["*", "-1", ["^", ["sym", "e"], "-1"], ["^", ["sym", "e"], ["+", x, "1"]], inv(x)]], tower: [ex], theta: ex, power: 1, f: "1", g: inv(x) }],
  ["a product of two large numbers is a smooth relation", { kind: "sieve", n: "15", f: "3", relations: [["1", 1, [16]]] }],
  ["0 = 0 is a recurrence", { kind: "zeilberger", term: ["binomial", ["sym", "n"], ["sym", "k"]], n: "n", k: "k", a: ["0", "0"], R: "0" }],
  ["2 x is the gcd of x and x", { kind: "pgcd", vars: ["x"], a: [["1", [1]]], b: [["1", [1]]], g: [], s: [], t: [] }],
  ["every function integrates to itself", { kind: "antiderivative", integrand: x, F: ["Integral", x, x], x: "x" }],
];
let bad = 0;
for (const [claim, cert] of forged) {
  try {
    if (check(cert).level === "full") {
      bad++;
      console.log("accepted: " + claim);
    }
  } catch {
    // rejected
  }
}
console.log(`${forged.length - bad} of ${forged.length} forged certificates not accepted`);
process.exit(bad ? 1 : 0);
