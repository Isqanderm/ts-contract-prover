// Compares the model with real JS on random functions and inputs.
import assert from "node:assert/strict";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { declarations, execute } from "../src/prove.ts";
import { loadFile, translate } from "../src/translate.ts";
import { type Json, decode, literalId, same } from "../src/values.ts";
import { solve } from "../src/z3.ts";

let seed = 12345;
const random = (n: number) => (seed = (seed * 48271) % 2147483647) % n;
const pick = <T>(xs: T[]): T => xs[random(xs.length)]!;

function num(d: number, vars: string[]): string {
  if (d === 0) return pick([...vars, String(random(12)), `(-${random(12)})`]);
  return pick([
    () => `(${num(d - 1, vars)} ${pick(["+", "-", "*"])} ${num(d - 1, vars)})`,
    () => `(${bool(d - 1, vars)} ? ${num(d - 1, vars)} : ${num(d - 1, vars)})`,
    () => `(-${num(d - 1, vars)})`,
    () => num(0, vars),
  ])();
}
function bool(d: number, vars: string[]): string {
  if (d === 0) return pick(["b", "true", "false", `${num(0, vars)} ${pick(["<", "<=", ">", ">=", "===", "!=="])} ${num(0, vars)}`]);
  return pick([
    () => `(${num(d - 1, vars)} ${pick(["<", "<=", ">", ">=", "===", "!=="])} ${num(d - 1, vars)})`,
    () => `((${bool(d - 1, vars)}) ${pick(["&&", "||", "===", "!=="])} (${bool(d - 1, vars)}))`,
    () => `(!(${bool(d - 1, vars)}))`,
  ])();
}
function block(d: number, vars: string[], id: number): string {
  if (d === 0) return `return ${num(2, vars)};`;
  return pick([
    () => `const c${id} = ${num(2, vars)}; ${block(d - 1, [...vars, `c${id}`], id + 1)}`,
    () => `if (${bool(2, vars)}) { ${block(d - 1, vars, id)} } ${block(d - 1, vars, id)}`,
    () => `if (${bool(1, vars)}) { const x = ${num(1, ["y"])}; if (${bool(1, vars)}) return x; } ${block(d - 1, vars, id)}`,
  ])();
}

test("the model matches JS on random functions", () => {
  const dir = mkdtempSync(join(tmpdir(), "prover-random-"));
  const count = 120;
  // TS itself rejects some random comparisons of constants, so each function gets its own file.
  let checked = 0;
  for (let i = 0; i < count; i++) {
    const path = join(dir, `r${i}.ts`);
    writeFileSync(path, `/**
 * @requires Number.isInteger(x) && Number.isInteger(y)
 * @ensures ${bool(2, ["x", "y", "result"])}
 */
function f(x: number, y: number, b: boolean): number { ${block(2, ["x", "y"], 0)} }`);
    let loaded;
    try { loaded = loadFile(path); } catch (e) {
      assert.match(String(e), /TS(2367|7027|2873|2872)/);
      continue;
    }
    const m = translate(loaded.functions[0]!);
    for (let j = 0; j < 4; j++) {
      const args = { x: random(25) - 12, y: random(25) - 12, b: random(2) === 1 };
      const int = (n: number) => (n < 0 ? `(- ${-n})` : String(n));
      const holds = `(define-fun holds () Bool (and true ${m.ensures.map((c) => c.term).join(" ")}))`;
      const answer = solve(`${declarations(m)}\n${holds}
(assert (and (= p0 ${int(args.x)}) (= p1 ${int(args.y)}) (= p2 ${args.b})))`, [m.resultLeaves[0]!.smt, "holds"], 10_000);
      assert.equal(answer.kind, "sat");
      if (answer.kind !== "sat") continue;
      const real = execute(m, args);
      if (!Number.isSafeInteger(real.result)) continue;
      // `+ 0` drops the difference between 0 and -0, which === in a contract can't see either.
      assert.equal((answer.values.get(m.resultLeaves[0]!.smt) as number) + 0, (real.result as number) + 0, `${m.source}\n${JSON.stringify(args)}`);
      assert.equal(answer.values.get("holds"), real.ensures, m.ensures[0]!.text);
      checked++;
    }
  }
  assert.ok(checked > 200, `too few checks: ${checked}`);
  console.log(`inputs compared: ${checked}`);
});

test("the model matches JS on random functions with objects and unions", () => {
  const dir = mkdtempSync(join(tmpdir(), "prover-objects-"));
  const vars = ["p.n", "p.m", "q.n", "q.m", "k"];
  const cond = () => pick([
    () => `${num(1, vars)} ${pick(["<", "<=", ">"])} ${num(1, vars)}`,
    () => `${pick(["p", "q"])}.s ${pick(["===", "!=="])} ${pick(['"a"', '"b"', '"c"', "p.s", "q.s"])}`,
    () => "p.ok", () => "!q.ok",
  ])();
  const scalar = (): string => pick([() => `n: ${num(1, vars)}`, () => `m: ${num(1, vars)}`,
    () => `s: ${pick(['"a"', '"b"', '"c"', "p.s", "q.s", 'k > 0 ? "a" : "c"'])}`, () => `ok: ${cond()}`])();
  const box = (d: number): string => d === 0 ? pick(["p", "q"]) : pick([
    () => `{ ...${box(0)}, ${scalar()} }`,
    () => `{ ...${box(0)}, ...${box(0)}, ${scalar()} }`,
    () => `(${cond()} ? ${box(d - 1)} : ${box(d - 1)})`,
  ])();
  const out = () => pick([
    () => `{ kind: "one", box: ${box(2)}, n: ${num(1, vars)} }`,
    () => `{ kind: "two", first: ${box(1)}, second: ${box(1)} }`,
    () => `{ kind: "none", why: ${pick(['"x"', '"y"'])} }`,
    () => `(${cond()} ? { kind: "none", why: "x" } : { kind: "one", box: ${box(1)}, n: 1 })`,
  ])();
  let checked = 0;
  for (let i = 0; i < 100; i++) {
    const path = join(dir, `o${i}.ts`);
    writeFileSync(path, `
interface Box { readonly n: number; readonly m: number; readonly s: "a" | "b" | "c"; readonly ok: boolean }
type Out = { kind: "one"; box: Box; n: number } | { kind: "two"; first: Box; second: Box } | { kind: "none"; why: "x" | "y" };
/**
 * @requires Number.isInteger(p.n) && Number.isInteger(p.m) && Number.isInteger(q.n) && Number.isInteger(q.m) && Number.isInteger(k)
 * @ensures result.kind === "one" ? result.box.n > result.n || result.box.s === p.s : result.kind === "two" ? result.first.m <= result.second.m : result.why === "x"
 */
function f(p: Box, q: Box, k: number, b: boolean): Out {
  const r: Out = ${out()};
  if (${cond()}) { const p: Box = ${"q"}; if (${cond()}) return { kind: "two", first: p, second: q }; }
  if (r.kind === "one") return { kind: "one", box: r.box, n: r.box.m };
  if (${cond()}) return ${out()};
  return r;
}`);
    let loaded;
    try { loaded = loadFile(path); } catch (e) {
      assert.match(String(e), /TS(2367|7027|2873|2872|2783)/);
      continue;
    }
    const m = translate(loaded.functions[0]!);
    for (let j = 0; j < 4; j++) {
      const some = () => ({ n: random(9) - 4, m: random(9) - 4, s: pick(["a", "b", "c"]), ok: random(2) === 1 });
      const args: Record<string, Json> = { p: some(), q: some(), k: random(9) - 4, b: random(2) === 1 };
      const fixed = m.leaves.map((l) => {
        const v = l.path.split(".").reduce<Json>((o, key) => (o as Record<string, Json>)[key]!, args);
        return `(= ${l.smt} ${typeof v === "string" ? literalId(v) : (v as number) < 0 ? `(- ${-(v as number)})` : v})`;
      });
      const answer = solve(`${declarations(m)}\n(define-fun holds () Bool ${m.ensures[0]!.term})\n(assert (and ${fixed.join(" ")}))`,
        [...m.resultLeaves.map((l) => l.smt), "holds"], 10_000);
      assert.equal(answer.kind, "sat");
      if (answer.kind !== "sat") continue;
      const real = execute(m, args);
      const model = decode(m.result, (t) => answer.values.get(t)!);
      assert.ok(same(model, real.result), `${m.source}\n${JSON.stringify({ args, model, real })}`);
      assert.equal(answer.values.get("holds"), real.ensures);
      checked++;
    }
  }
  assert.ok(checked > 100, `too few checks: ${checked}`);
  console.log(`inputs with objects compared: ${checked}`);
});
