// Renders the recorded runs and verifies their certificates in the page.
import { check } from "./check.ts";
import type { Tree } from "./expr.ts";
import { parseQ } from "./num.ts";

type Json = string | number | null | Json[] | { [k: string]: Json };
type Cert = { [k: string]: Json };
type Run = { section: string; title: string; input: string; text: string; tree: Tree | null; notes: string[]; steps: string[]; certificate: Cert | null };

const SVG = "http://www.w3.org/2000/svg";
const MML = "http://www.w3.org/1998/Math/MathML";
const sections: [string, string, string][] = [
  ["integral", "Integrals found", "The program builds a tower of logarithms and exponentials, reduces by Hermite's method and reads the logarithmic part from residues. The checker differentiates the answer."],
  ["never", "Integrals that do not exist", "When the method ends without an answer, that is a proof. The checker re-decides the obstruction where it can and says so where it cannot."],
  ["limit", "Limits", "Gruntz's method compares growth rates and expands in the fastest one. Limits carry a derivation, not a certificate."],
  ["sum", "Sums", "Gosper and Zeilberger produce a rational function that telescopes; the checker tests the identity."],
  ["factor", "Factorisations", "Products are multiplied out again; primality and irreducibility are proved separately."],
  ["prime", "Primes", "A chain of Pocklington certificates ends in numbers small enough for trial division."],
  ["groebner", "Groebner bases", "Each basis element is written in the generators, and every S-polynomial is reduced again."],
  ["roots", "Real roots", "Intervals come from sign variations after Moebius maps; the checker counts with Sturm's theorem instead."],
  ["sieve", "A sieve", "Squares that are smooth modulo n, drawn by which small primes divide them."],
  ["lattice", "Lattices and normal forms", "The transformation matrix comes with its inverse, so unimodularity is a multiplication."],
];
function el<K extends keyof HTMLElementTagNameMap>(tag: K, text = "", cls = ""): HTMLElementTagNameMap[K] {
  const e = document.createElement(tag);
  if (text) e.textContent = text;
  if (cls) e.className = cls;
  return e;
}
function sv(tag: string, at: Record<string, string | number>, text = ""): SVGElement {
  const e = document.createElementNS(SVG, tag);
  for (const [k, v] of Object.entries(at)) e.setAttribute(k, String(v));
  if (text) e.textContent = text;
  return e;
}

// ---- expression trees as MathML ---------------------------------------------------
function ml(tag: string, ...kids: (Element | string)[]): Element {
  const e = document.createElementNS(MML, tag);
  for (const k of kids) e.append(k);
  return e;
}
const op = (s: string): Element => ml("mo", s);
const row = (...k: Element[]): Element => (k.length === 1 ? (k[0] as Element) : ml("mrow", ...k));
const paren = (e: Element): Element => row(op("("), e, op(")"));
function number(s: string): Element {
  const q = parseQ(s);
  const n = q.n < 0n ? -q.n : q.n;
  const body = q.d === 1n ? ml("mn", n.toString()) : ml("mfrac", ml("mn", n.toString()), ml("mn", q.d.toString()));
  return q.n < 0n ? row(op("−"), body) : body;
}
const negative = (t: Tree): boolean => (typeof t === "string" ? t.startsWith("-") : t[0] === "*" && typeof t[1] === "string" && t[1].startsWith("-"));
function negate(t: Tree): Tree {
  if (typeof t === "string") return t.slice(1);
  const c = (t[1] as string).slice(1);
  const rest = t.slice(2) as Tree[];
  if (c !== "1") return ["*", c, ...rest];
  return rest.length === 1 ? (rest[0] as Tree) : (["*", ...rest] as Tree);
}
function degree(t: Tree): number {
  if (typeof t === "string") return -1;
  if (t[0] === "^" && typeof t[2] === "string" && /^-?\d+$/.test(t[2])) return Number(t[2]) * Math.max(1, degree(t[1] as Tree));
  if (t[0] === "*") return (t.slice(1) as Tree[]).reduce((s, a) => s + (typeof a === "string" ? 0 : degree(a)), 0);
  return 1;
}
function math(t: Tree): Element {
  if (typeof t === "string") return number(t);
  const a = t.slice(1) as Tree[];
  const inner = (x: Tree): Element => (typeof x !== "string" && (x[0] === "+" || x[0] === "equation") ? paren(math(x)) : typeof x === "string" && /[-/]/.test(x) ? paren(math(x)) : math(x));
  switch (t[0]) {
    case "sym": {
      const s = t[1] as string;
      const name = { pi: "π", oo: "∞", _R: "ρ" }[s] ?? s;
      return ml("mi", name);
    }
    case "+": {
      const out: Element[] = [];
      [...a].sort((x, y) => degree(y) - degree(x)).forEach((x, i) => {
        if (negative(x)) out.push(op("−"), inner(negate(x)));
        else {
          if (i) out.push(op("+"));
          out.push(math(x));
        }
      });
      return row(...out);
    }
    case "*": {
      const up: Element[] = [];
      const dn: Element[] = [];
      let neg = false;
      const ones: Tree[] = [];
      const upT: Tree[] = [];
      for (const x of a) {
        if (typeof x === "string") {
          const q = parseQ(x);
          neg = q.n < 0n;
          const n = neg ? -q.n : q.n;
          if (n !== 1n) upT.push(n.toString());
          if (q.d !== 1n) ones.push(q.d.toString());
        } else if (x[0] === "^" && typeof x[2] === "string" && x[2].startsWith("-")) {
          const e = x[2].slice(1);
          ones.push(e === "1" ? (x[1] as Tree) : ["^", x[1] as Tree, e]);
        } else upT.push(x);
      }
      for (const x of upT) up.push(upT.length === 1 && ones.length ? math(x) : inner(x));
      for (const x of ones) dn.push(ones.length === 1 ? math(x) : inner(x));
      if (!up.length) up.push(ml("mn", "1"));
      const join = (v: Element[]): Element => {
        const k: Element[] = [];
        v.forEach((y, i) => (i ? k.push(op("⁢"), y) : k.push(y)));
        return row(...k);
      };
      const body = dn.length ? ml("mfrac", join(up), join(dn)) : join(up);
      return neg ? row(op("−"), body) : body;
    }
    case "^": {
      const [b, e] = a as [Tree, Tree];
      if (e === "1/2") return ml("msqrt", math(b));
      if (typeof e === "string" && e.startsWith("-")) return ml("mfrac", ml("mn", "1"), e === "-1" ? math(b) : math(["^", b, e.slice(1)]));
      const base = typeof b !== "string" && b[0] === "sym" ? math(b) : typeof b === "string" && !/[-/]/.test(b) ? math(b) : paren(math(b));
      return ml("msup", base, row(math(e)));
    }
    case "equation":
      return row(math(a[0] as Tree), op("="), math(a[1] as Tree));
    case "Integral":
      return row(op("∫"), inner(a[0] as Tree), ml("mi", "d"), math(a[1] as Tree));
    case "RootSum":
      return row(ml("munder", op("∑"), row(math(a[0] as Tree), op("="), ml("mn", "0"))), math(a[2] as Tree));
    case "list": {
      const k: Element[] = [op("[")];
      a.forEach((x, i) => {
        if (i) k.push(op(","));
        k.push(math(x));
      });
      return row(...k, op("]"));
    }
    default: {
      const k: Element[] = [ml("mi", t[0] as string), op("⁡"), op("(")];
      a.forEach((x, i) => {
        if (i) k.push(op(","));
        k.push(math(x));
      });
      return row(...k, op(")"));
    }
  }
}

// ---- figures ----------------------------------------------------------------------
function figure(node: Element, caption: string): HTMLElement {
  const f = el("figure");
  f.append(node, el("figcaption", caption));
  return f;
}
function staircase(c: Cert): HTMLElement | null {
  const basis = c.basis as [string, number[]][][];
  const lex = c.order === "lex";
  const deg = (m: number[]): number => (m[0] as number) + (m[1] as number);
  const bigger = (a: number[], b: number[]): boolean =>
    lex ? a[0] !== b[0] ? (a[0] as number) > (b[0] as number) : (a[1] as number) > (b[1] as number) : deg(a) !== deg(b) ? deg(a) > deg(b) : (a[1] as number) < (b[1] as number);
  const lead = basis.map((p) => p.map((t) => t[1]).reduce((a, b) => (bigger(b, a) ? b : a)));
  const N = Math.max(5, ...lead.map((m) => Math.max(...m))) + 2;
  const u = 32;
  const o = 30;
  const s = sv("svg", { viewBox: `0 0 ${o + N * u + 14} ${o + N * u + 14}`, role: "img", "aria-label": `Leading monomials ${lead.map((m) => `x^${m[0]} y^${m[1]}`).join(", ")}`, width: 360 });
  const Y = (y: number): number => 8 + (N - y) * u;
  let count = 0;
  for (let i = 0; i < N; i++)
    for (let j = 0; j < N; j++) {
      const inside = lead.some((m) => i >= (m[0] as number) && j >= (m[1] as number));
      if (inside) s.append(sv("rect", { x: o + i * u, y: Y(j + 1), width: u, height: u, fill: "#d9cba6", stroke: "#f4efe2" }));
      else {
        count++;
        s.append(sv("circle", { cx: o + (i + 0.5) * u, cy: Y(j + 0.5), r: 4, fill: "#211d17" }));
      }
    }
  for (const m of lead) s.append(sv("circle", { cx: o + ((m[0] as number) + 0.5) * u, cy: Y((m[1] as number) + 0.5), r: 8, fill: "#a3301f" }));
  s.append(sv("path", { d: `M${o} ${Y(N)}V${Y(0)}H${o + N * u}`, fill: "none", stroke: "#211d17", "stroke-width": 2 }));
  const v = c.vars as string[];
  for (let i = 0; i < N; i++) {
    s.append(sv("text", { x: o + (i + 0.5) * u, y: Y(0) + 18, "text-anchor": "middle", "font-size": 13 }, i ? `${v[0]}${i > 1 ? sup(i) : ""}` : "1"));
    if (i) s.append(sv("text", { x: o - 6, y: Y(i + 0.5) + 4, "text-anchor": "end", "font-size": 13 }, `${v[1]}${i > 1 ? sup(i) : ""}`));
  }
  const finite = lead.some((m) => m[0] === 0) && lead.some((m) => m[1] === 0);
  return figure(s, finite ? `Red: leading monomials. Shaded: the leading ideal. The ${count} black counters are a basis of the quotient, so the system has ${count} solutions counted with multiplicity.` : "Red: leading monomials. Shaded: the leading ideal. Black counters: standard monomials in view.");
}
const sup = (n: number): string => [...String(n)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[Number(d)]).join("");
function rootsFigure(c: Cert): HTMLElement {
  const f = (c.f as string[]).map(Number);
  const val = (s: string): number => {
    const q = parseQ(s);
    return Number(q.n) / Number(q.d);
  };
  const iv = (c.intervals as [string, string, number][]).map((t) => (val(t[0]) + val(t[1])) / 2);
  const a = Math.min(...iv) - 0.5;
  const b = Math.max(...iv) + 0.5;
  const ev = (x: number): number => f.reduceRight((s, k) => s * x + k, 0);
  const n = 240;
  const ys = Array.from({ length: n + 1 }, (_, i) => ev(a + ((b - a) * i) / n));
  const inner = ys.slice(24, -24);
  const m = Math.max(...inner.map(Math.abs)) * 1.15;
  const X = (x: number): number => 10 + (340 * (x - a)) / (b - a);
  const Y = (y: number): number => 110 - (96 * Math.max(-1.1, Math.min(1.1, y / m)));
  const s = sv("svg", { viewBox: "0 0 360 236", role: "img", "aria-label": `Graph with real roots near ${iv.map((r) => r.toFixed(3)).join(", ")}`, width: 480 });
  s.append(sv("path", { d: `M10 110H350`, stroke: "#b9ad93" }));
  s.append(sv("path", { d: "M" + ys.map((y, i) => `${X(a + ((b - a) * i) / n).toFixed(1)} ${Y(y).toFixed(1)}`).join("L"), fill: "none", stroke: "#211d17", "stroke-width": 1.6 }));
  iv.forEach((r, i) => {
    s.append(sv("circle", { cx: X(r), cy: 110, r: 5, fill: "#a3301f" }));
    s.append(sv("text", { x: X(r), y: i % 2 ? 228 : 212, "text-anchor": "middle", "font-size": 12 }, r.toFixed(4)));
    s.append(sv("path", { d: `M${X(r)} 116V${i % 2 ? 216 : 200}`, stroke: "#a3301f", "stroke-dasharray": "2 3" }));
  });
  return figure(s, "One counter per certified interval. Every interval is narrower than one millionth.");
}
function sieveFigure(c: Cert): HTMLElement {
  const rel = c.relations as [string, number, number[]][];
  const primes = [...new Set(rel.flatMap((r) => r[2]))].sort((x, y) => x - y).slice(0, 60);
  const cv = document.createElement("canvas");
  const u = 11;
  cv.width = primes.length * u + 2;
  cv.height = rel.length * u + 2;
  cv.setAttribute("role", "img");
  cv.setAttribute("aria-label", `Exponent matrix of ${rel.length} relations over ${primes.length} primes`);
  const g = cv.getContext("2d");
  if (g) {
    g.fillStyle = "#f4efe2";
    g.fillRect(0, 0, cv.width, cv.height);
    rel.forEach((r, i) => {
      g.fillStyle = "#ddd2b8";
      g.fillRect(0, i * u + u / 2, cv.width, 1);
      primes.forEach((p, j) => {
        const e = r[2].filter((x) => x === p).length;
        if (!e) return;
        g.beginPath();
        g.arc(j * u + u / 2 + 1, i * u + u / 2, 4, 0, 7);
        g.fillStyle = e % 2 ? "#a3301f" : "#211d17";
        g.fill();
      });
    });
  }
  return figure(cv, `Rows: ${rel.length} relations v² = ± product of primes (mod n). Columns: primes ${primes[0]} to ${primes[primes.length - 1]}. Red counters are odd exponents, black are even; a set of rows whose red counters cancel gives a congruence of squares.`);
}
// A counting board in the manner of a medieval reckoning table: one line per power of ten, fives between.
function board(n: number): void {
  const s = document.getElementById("board");
  if (!s) return;
  s.setAttribute("viewBox", "0 0 320 118");
  for (let i = 0; i < 4; i++) {
    const y = 100 - i * 28;
    s.append(sv("path", { d: `M10 ${y}H310`, stroke: "#211d17", "stroke-width": 1.5 }));
    const d = Math.floor(n / 10 ** i) % 10;
    for (let k = 0; k < d % 5; k++) s.append(sv("circle", { cx: 130 + k * 22, cy: y, r: 8, fill: "#211d17" }));
    if (d >= 5) s.append(sv("circle", { cx: 141, cy: y - 14, r: 8, fill: "#a3301f" }));
  }
}

// ---- assembly ---------------------------------------------------------------------
type Entry = { run: Run; out: HTMLElement };
const entries: Entry[] = [];
function verify(e: Entry, cert: Cert, altered: boolean): "full" | "partial" | "no" {
  e.out.className = "verdict";
  try {
    const v = check(cert);
    e.out.classList.add(v.level === "full" ? "ok" : "part");
    e.out.textContent = `${v.level === "full" ? "Verified" : "Verified in part"}${altered ? " even after the change" : ""}: ${v.text}.`;
    return v.level;
  } catch (x) {
    e.out.classList.add("no");
    e.out.textContent = `${altered ? "The altered certificate is rejected" : "Rejected"}: ${(x as Error).message}.`;
    return "no";
  }
}
// Change one digit of the claim the certificate supports.
function alter(c: Cert): Cert {
  const d = JSON.parse(JSON.stringify(c)) as Cert;
  const bump = (s: string): string => {
    const [n, q] = s.split("/");
    return `${BigInt(n as string) + 1n}${q ? "/" + q : ""}`;
  };
  const keys: Record<string, string> = { antiderivative: "F", groebner: "basis", polyfactor: "factors", zeilberger: "a", gosper: "R", realroots: "f", sieve: "relations", lll: "b", snf: "s", ifactor: "factors", prime: "proof", nonelementary: "f" };
  const k = keys[c.kind as string] ?? "n";
  const go = (v: Json): [Json, boolean] => {
    if (typeof v === "string" && /^-?\d+(\/\d+)?$/.test(v)) return [bump(v), true];
    if (Array.isArray(v)) {
      for (let i = 0; i < v.length; i++) {
        const [w, done] = go(v[i] as Json);
        if (done) return [v.map((y, j) => (j === i ? w : y)), true];
      }
    } else if (v && typeof v === "object")
      for (const [kk, y] of Object.entries(v)) {
        const [w, done] = go(y);
        if (done) return [{ ...v, [kk]: w }, true];
      }
    return [v, false];
  };
  const target = d[k] === undefined ? (d.reason === "residue" ? "a" : "n") : k;
  const [w, done] = go(d[target] as Json);
  d[target] = done ? w : ["*", "2", d[target] as Json]; // an expression without numbers is doubled
  return d;
}
function article(run: Run, no: number): HTMLElement {
  const a = el("article");
  a.id = `run-${no}`;
  const h = el("h3");
  h.append(el("span", `${no}.`, "no"), run.title);
  a.append(h, el("p", run.input, "in"));
  const body = el("div");
  a.append(body);
  if (run.tree) {
    const sc = el("div", "", "scroll");
    sc.tabIndex = 0;
    sc.setAttribute("role", "region");
    sc.setAttribute("aria-label", "Result");
    const m = ml("math", math(run.tree));
    m.setAttribute("display", "block");
    m.setAttribute("alttext", run.text);
    sc.append(m);
    body.append(sc);
  } else body.append(el("p", run.text, "plain"));
  if (run.notes.length) {
    const ul = el("ul", "", "notes");
    for (const n of run.notes) ul.append(el("li", n[0] ? (n[0] as string).toUpperCase() + n.slice(1) + "." : n));
    body.append(ul);
  }
  if (run.steps.length) {
    const ol = el("ol", "", "steps");
    for (const s of run.steps) ol.append(el("li", s));
    body.append(ol);
  }
  const c = run.certificate;
  if (c) {
    const out = el("p", "", "verdict");
    out.hidden = true;
    out.setAttribute("role", "status");
    const e: Entry = { run, out };
    entries.push(e);
    const tools = el("div", "", "tools");
    const b1 = el("button", "Check the certificate");
    const b2 = el("button", "Alter it, then check");
    b1.type = b2.type = "button";
    b1.addEventListener("click", () => {
      out.hidden = false;
      verify(e, c, false);
    });
    b2.addEventListener("click", () => {
      out.hidden = false;
      verify(e, alter(c), true);
    });
    tools.append(b1);
    // altering a certificate that is only checked in part would show nothing
    if (c.kind !== "nonelementary" || check(c).level === "full") tools.append(b2);
    const d = el("details");
    d.append(el("summary", "The certificate"), el("pre", JSON.stringify(c)));
    body.append(d, tools, out);
    let fig: HTMLElement | null = null;
    if (c.kind === "groebner" && (c.vars as string[]).length === 2) fig = staircase(c);
    if (c.kind === "realroots") fig = rootsFigure(c);
    if (c.kind === "sieve") fig = sieveFigure(c);
    if (fig) {
      a.classList.add("wide");
      a.append(fig);
    }
  }
  return a;
}
async function main(): Promise<void> {
  const runs = (await (await fetch("data.json")).json()) as Run[];
  const host = document.getElementById("articles") as HTMLElement;
  const toc = document.getElementById("toc") as HTMLElement;
  let no = 0;
  for (const [key, title, lede] of sections) {
    const mine = runs.filter((r) => r.section === key);
    if (!mine.length) continue;
    const sec = el("section");
    sec.id = key;
    sec.append(el("h2", title), el("p", lede, "lede"));
    for (const r of mine) sec.append(article(r, ++no));
    host.append(sec);
    const li = el("li");
    const link = el("a", title);
    link.href = `#${key}`;
    li.append(link);
    toc.append(li);
  }
  board(entries.length);
  const all = document.getElementById("checkall") as HTMLButtonElement;
  const tally = document.getElementById("tally") as HTMLElement;
  all.addEventListener("click", () => {
    const n = { full: 0, partial: 0, no: 0 };
    for (const e of entries) {
      e.out.hidden = false;
      n[verify(e, e.run.certificate as Cert, false)]++;
    }
    tally.textContent = `${entries.length} certificates: ${n.full} verified in full, ${n.partial} in part, ${n.no} rejected.`;
  });
}
main().catch((e: unknown) => {
  const t = document.getElementById("tally");
  if (t) t.textContent = `The recorded runs could not be loaded: ${(e as Error).message}`;
});
