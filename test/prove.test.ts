import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { proveFile } from "../src/prove.ts";

const dir = mkdtempSync(join(tmpdir(), "prover-"));
let count = 0;
function file(source: string): string {
  const path = join(dir, `case${count++}.ts`);
  writeFileSync(path, source);
  return path;
}
const prove = (source: string) => proveFile(file(source));
function one(source: string) {
  const reports = prove(source);
  assert.equal(reports.length, 1);
  return reports[0]!;
}
/** A function of x within 0..100. */
const fn = (body: string, ensures = "result === result", requires = "Number.isInteger(x) && 0 <= x && x <= 100") =>
  `/**\n * @requires ${requires}\n * @ensures ${ensures}\n */\nexport function f(x: number): number { ${body} }\n`;
const status = (source: string) => one(source).status;

test("examples are proved", () => {
  for (const path of ["examples/shipping.ts", "examples/basics.ts"])
    for (const r of proveFile(path)) assert.equal(r.status, "proved", JSON.stringify(r));
});

test("the boundary bug is found and confirmed on JS", () => {
  const [r] = proveFile("examples/shipping-bug.ts");
  assert.equal(r!.status, "violated");
  assert.deepEqual(r!.counterexample, { order: 5000 });
  assert.equal(r!.result, 499);
});

test("branches and scopes", () => {
  assert.equal(status(fn("const y = 1; { const y = 2; } return y;", "result === 1")), "proved");
  assert.equal(status(fn("const y = 1; if (x > 5) { const y = 2; } return y;", "result === 1")), "proved");
  assert.equal(status(fn("if (x > 5) { if (x > 7) return 2; } else return 1; return 3;",
    "result === (x > 7 ? 2 : x > 5 ? 3 : 1)")), "proved");
});

test("overflow", () => {
  const wide = "Number.isInteger(x) && 0 <= x && x <= 9007199254740991";
  assert.equal(status(fn("return x + 1;", undefined, wide)), "violated");
  assert.equal(status(fn("return x < 9007199254740991 ? x + 1 : x;", undefined, wide)), "proved");
  assert.equal(status(fn("const ok = x < 10 && x * x < 100; return ok ? 1 : 0;", undefined, wide)), "proved");
  assert.equal(status(fn("const big = x >= 10 || x * x < 100; return big ? 1 : 0;", undefined, wide)), "proved");
  assert.equal(status(fn("return 0;", "x + 1 > x", wide)), "violated");
  assert.equal(status(fn("return x;", undefined, "Number.isInteger(x)")), "violated");
  assert.equal(status(fn("return x;", undefined, "Number.isInteger(x) && x + 1 < 10 && 0 <= x")), "violated");
});

test("an unsatisfiable @requires proves nothing", () => {
  assert.equal(status(fn("return 0;", "result === 1", "Number.isInteger(x) && x > 5 && x < 5")), "not-proved");
});

test("a timeout is not a success", () => {
  const cubes = `/**
 * @requires Number.isInteger(a) && 0 < a && a < 60000 && Number.isInteger(b) && 0 < b && b < 60000 && Number.isInteger(c) && 0 < c && c < 60000
 * @ensures a * a * a + b * b * b !== c * c * c
 */
function f(a: number, b: number, c: number): number { return 0; }`;
  const [r] = proveFile(file(cubes), { timeoutMs: 300 });
  assert.equal(r!.status, "not-proved");
});

test("unsupported code is refused", () => {
  const bodies = [
    "while (x > 0) {} return x;", "for (;;) {}", "let y = x; return y;", "return x / 2;", "return x % 2;",
    "return f(x);", "return Math.abs(x);", "return x as number;", "return (x as any);", "return 1.5;",
    "return +x;", "return ~x;", "return x!;", "return [x].length;", "return 'a'.length;", "return x ** 2;",
    "return 9007199254740993;", "return x | 0;", "const {a} = {a: x}; return a;", "throw 1;", "x = 2; return x;",
    "return NaN;", "return x ? 1 : 0;", "return x == 1 ? 1 : 0;",
  ];
  for (const b of bodies) {
    const r = one(fn(b));
    assert.equal(r.status, "unsupported", `${b}: ${JSON.stringify(r)}`);
    assert.equal(r.line, 5, b);
  }
});

test("unsupported signatures are refused", () => {
  const doc = "/** @requires Number.isInteger(x) && x === 1\n * @ensures true */\n";
  for (const head of [
    "async function f(x: number): Promise<number> { return x; }", "function f(x: number) { return x; }",
    "function f(x: number = 1): number { return x; }", "function f(x?: number): number { return 1; }",
    "function f(x: any): number { return 1; }", "function f<T>(x: number): number { return x; }",
    "function f(...x: number[]): number { return 1; }", "export default function (x: number): number { return x; }", "function* f(x: number): Generator<number> { yield x; }",
  ]) assert.equal(status(doc + head), "unsupported", head);
});

test("a contract may span lines", () => {
  const r = one("/**\n * @requires Number.isInteger(x) &&\n *   0 <= x && x <= 9\n * @ensures result === x\n *   * 2\n */\nfunction f(x: number): number { return x + x; }");
  assert.equal(r.status, "proved", r.message);
});

test("bad contracts are refused", () => {
  const ok = "Number.isInteger(x) && 0 <= x && x <= 9";
  assert.equal(status(fn("return x;", "true", "0 <= x && x <= 9")), "unsupported"); // no isInteger
  assert.equal(status(fn("return x;", "true", "Number.isInteger(x) || x <= 9")), "unsupported");
  assert.equal(status(fn("return x;", "result", ok)), "unsupported");
  assert.equal(status(fn("return x;", "result === true", ok)), "unsupported");
  assert.equal(status(fn("return x;", "y === 1", ok)), "unsupported");
  assert.equal(status(fn("return x;", "result ===", ok)), "unsupported");
  assert.equal(status(fn("return x;", "true) || (false", ok)), "unsupported");
  assert.equal(status(fn("return x;", "true", ok + " && result === 1")), "unsupported");
  assert.equal(status("/** @requires Number.isInteger(x) && x === 1 */\nfunction f(x: number): number { return x; }"), "unsupported");
});

test("a contract never vanishes silently", () => {
  assert.throws(() => prove(fn("return x;").replace("@ensures", "@ensure")), /@requires.*@ensures/);
  assert.throws(() => prove("/** @ensures result === 1 */\nexport const f = (): number => 2;"), /@requires.*@ensures/);
  assert.throws(() => prove("class A { /** @ensures result === 1 */ f(): number { return 2; } }"), /@requires.*@ensures/);
  assert.throws(() => prove("export const a = 1;"), /no functions with a contract/);
});

test("type errors, and suppressing them, stop the check", () => {
  assert.throws(() => prove(fn("return x;") + "const s: string = 1;"), /TS2322/);
  assert.throws(() => prove(fn("return x;") + "// @ts-ignore\nconst s: string = 1;"), /@ts-/);
});

test("top-level code never runs", () => {
  const marker = join(dir, "marker");
  const path = file("");
  writeFileSync(path, `declare const process: { getBuiltinModule(n: string): any };\nprocess.getBuiltinModule("fs").writeFileSync(${JSON.stringify(marker)}, "");\n` + fn("return x;", "result > x"));
  assert.equal(proveFile(path)[0]!.status, "violated");
  assert.equal(existsSync(marker), false);
});

test("CLI: output and exit codes", () => {
  const cli = (...args: string[]) => spawnSync("node", ["src/cli.ts", ...args], { encoding: "utf8" });
  assert.equal(cli("examples/shipping.ts").status, 0);
  const bug = cli("examples/shipping-bug.ts");
  assert.equal(bug.status, 1);
  assert.match(bug.stdout, /order = 5000, result = 499/);
  assert.equal(cli(file(fn("return x / 2;"))).status, 2);
  assert.equal(cli("no-such-file.ts").status, 2);
  assert.equal(cli().status, 2);
  assert.match(cli("--show-smt", "examples/shipping.ts").stdout, /check-sat/);
  const noZ3 = spawnSync(process.execPath, ["src/cli.ts", "examples/shipping.ts"], { encoding: "utf8", env: { PATH: "/nowhere" } });
  assert.equal(noZ3.status, 2);
  assert.match(noZ3.stderr, /z3/);
});
