// node checker/src/cli.ts FILE.jsonl [--expect-reject] : verifies one certificate per line.
import { readFileSync } from "node:fs";
import { check } from "./check.ts";

const args = process.argv.slice(2);
const quiet = args.includes("--quiet");
const file = args.find((a) => !a.startsWith("--"));
if (!file) {
  console.error("usage: node checker/src/cli.ts FILE.jsonl [--quiet]");
  process.exit(2);
}
let bad = 0;
const count = { full: 0, partial: 0 };
readFileSync(file, "utf8").split("\n").forEach((line, i) => {
  if (!line.trim()) return;
  let kind = "?";
  try {
    const c = JSON.parse(line) as { kind?: string };
    kind = c.kind ?? "?";
    const v = check(c);
    count[v.level]++;
    if (!quiet) console.log(`${i + 1} ${kind} ${v.level}: ${v.text}`);
  } catch (e) {
    bad++;
    console.log(`${i + 1} ${kind} REJECTED: ${(e as Error).message}`);
  }
});
console.log(`${count.full} verified in full, ${count.partial} in part, ${bad} rejected`);
process.exit(bad ? 1 : 0);
