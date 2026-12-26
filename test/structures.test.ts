import assert from "node:assert/strict";
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { type Report, confirm, proveFile } from "../src/prove.ts";
import { loadFile, translate } from "../src/translate.ts";

const dir = mkdtempSync(join(tmpdir(), "prover-structures-"));
let count = 0;
function one(source: string): Report {
  const path = join(dir, `case${count++}.ts`);
  writeFileSync(path, source);
  const reports = proveFile(path);
  assert.equal(reports.length, 1);
  return reports[0]!;
}
const original = readFileSync("examples/transfer.ts", "utf8");
function changed(from: string, to: string): Report {
  assert.equal(original.split(from).length, 2, `the example must contain exactly one: ${from}`);
  return one(original.replace(from, to));
}
type Account = { id: number; balance: number; limit: number; status: string };
type Input = { from: Account; to: Account; amount: number };

test("the transfer is proved", () => {
  const [r] = proveFile("examples/transfer.ts");
  assert.equal(r!.status, "proved", r!.message);
});

test("a frozen recipient is found, with a nested counterexample", () => {
  const [r] = proveFile("examples/transfer-bug.ts");
  assert.equal(r!.status, "violated");
  const { from, to } = r!.counterexample as unknown as Input;
  assert.equal(from.status, "active");
  assert.equal(to.status, "frozen");
  assert.equal((r!.result as { kind: string }).kind, "done");
});

test("bugs in the transfer are caught", () => {
  const self = changed('  if (from.id === to.id) return { kind: "rejected", reason: "same-account" };\n', "");
  assert.equal(self.status, "violated");
  const input = self.counterexample as unknown as Input;
  assert.equal(input.from.id, input.to.id);
  const poor = changed('  if (amount > from.balance) return { kind: "rejected", reason: "insufficient" };\n', "");
  assert.equal(poor.status, "violated");
  assert.match(poor.message, /0 <= result\.from\.balance/);
  assert.equal(changed("to.balance + amount }", "to.balance }").status, "violated");
  assert.equal(changed("if (amount > from.limit)", "if (amount >= from.limit)").status, "violated");
  assert.equal(changed("to: { ...to,", "to: { ...from,").status, "violated");
  assert.equal(changed("if (from.id === to.id) return", "if (amount > 0) return").status, "violated");
});

const box = (body: string, ensures: string, extra = "") => `
type Box = { readonly n: number; readonly s: "a" | "b" };
type R = { kind: "one"; n: number; box: Box } | { kind: "two"; flag: boolean };
${extra}
/**
 * @requires Number.isInteger(x.n) && 0 <= x.n && x.n <= 9
 * @ensures ${ensures}
 */
function f(x: Box): ${body.includes("kind") ? "R" : "Box"} { ${body} }`;

test("objects: field order, shorthand, constants, conditions", () => {
  const proved = (body: string, ensures: string) => {
    const r = one(box(body, ensures));
    assert.equal(r.status, "proved", `${body}: ${r.message}`);
  };
  proved("return { ...x, n: 1 };", "result.n === 1 && result.s === x.s");
  proved('const y: Box = { n: 1, s: "b" }; return { ...x, ...y };', 'result.n === 1 && result.s === "b"');
  proved("const n = x.n + 1; return { ...x, n };", "result.n === x.n + 1");
  proved('return x.n > 5 ? { n: 0, s: "a" } : x;', "result.n <= 5");
  proved('return { n: x.n, s: x.s === "a" ? "b" : "a" };', "result.s !== x.s");
  proved('if (x.n > 5) return { kind: "two", flag: true }; return { kind: "one", n: 7, box: x };',
    'result.kind === "two" ? x.n > 5 && result.flag : result.box.n <= 5 && result.n === 7');
  proved('const r: R = x.n > 5 ? { kind: "two", flag: true } : { kind: "one", n: x.n, box: x }; if (r.kind === "one") return { kind: "one", n: r.box.n, box: x }; return r;',
    'result.kind === "two" || result.n === x.n');
});

test("reading a field of the wrong variant", () => {
  const r = one(box('return { kind: "two", flag: true };', "result.n === 0 || result.n !== 0"));
  assert.equal(r.status, "violated");
  assert.match(r.message, /no such field/);
});

test("a contract may mention a variant that is never returned", () => {
  const r = one(box('return { kind: "two", flag: true };', 'result.kind !== "one" || result.box.n > 100'));
  assert.equal(r.status, "proved", r.message);
});

test("a typo in a contract's literal is refused", () => {
  const r = one(box("return x;", 'result.s !== "aa"'));
  assert.equal(r.status, "unsupported");
  assert.match(r.message, /aa/);
});

test("unsupported objects are refused", () => {
  for (const [body, extra] of [
    ["return x === x ? x : x;", ""],
    ['return { ["n"]: 1, s: "a" };', ""],
    ['return { get n() { return 1; }, s: "a" };', ""],
    ['const y = { __proto__: x, n: 1 }; return { ...x, n: y.n };', ""],
    ["return x as Box;", ""],
    ['const r: R = x.n > 5 ? { kind: "two", flag: true } : { kind: "one", n: 1, box: x }; if (r.kind === "one") return { ...r }; return r;', ""],
    ["return g(x);", "function g(b: Box): Box { return b; }"],
  ] as const) {
    const r = one(box(body, "true", extra));
    assert.equal(r.status, "unsupported", `${body}: ${r.message}`);
  }
  const doc = "/** @ensures true */\n";
  for (const type of [
    "{ n?: boolean }", "boolean[]", "[boolean]", "boolean | null", "{ f(): boolean }", "{ [k: string]: boolean }", "{ a: boolean; [k: string]: boolean }",
    "string", "1 | 2", "Date", "C", "Tree", "{ f: () => boolean }", "'a' | true", "{ k: 'a' } | { j: 'b' }", "{}", "E",
    "{ k: 'a'; n: number } | { k: 'b' }",
  ]) {
    const r = one(`class C { a = true; }\ninterface Tree { t: Tree }\nenum E { A = "a" }\n${doc}function f(x: ${type}): boolean { return true; }`);
    assert.equal(r.status, "unsupported", `${type}: ${r.message}`);
  }
});

test("a refusal gives its reason", () => {
  const reason = (type: string) => one(`interface Tree { t: Tree }\n/** @ensures true */\nfunction f(x: ${type}): boolean { return true; }`).message;
  assert.match(reason("{ k: 'a'; n: number } | { k: 'b' }"), /numbers inside a union/);
  assert.match(reason("Tree"), /recursive/);
  assert.match(reason("{ n?: boolean }"), /field n/);
  assert.match(reason("{ get n(): boolean }"), /field n/);
});

test("a mismatch between the model and JS is never reported as an answer", () => {
  const m = translate(loadFile("examples/shipping-bug.ts").functions[0]!);
  confirm(m, { order: 5000 }, 499);
  assert.throws(() => confirm(m, { order: 5000 }, 0), /Tool bug/);
  assert.throws(() => confirm(m, { order: 1 }, 499), /Tool bug/); // the contract holds here
  assert.throws(() => confirm(m, { order: -1 }, undefined), /Tool bug/); // breaks @requires
});

test("a numeric field without Number.isInteger is refused", () => {
  const r = one(box("return x;", "true").replace("Number.isInteger(x.n) && ", ""));
  assert.equal(r.status, "unsupported");
  assert.match(r.message, /Number\.isInteger\(x\.n\)/);
});

test("text from the checked file cannot add commands for z3", () => {
  const marker = join(dir, "injected");
  for (const command of ["(assert false)", `(set-option :regular-output-channel \\"${marker}\\")`]) {
    for (const eol of ["\\n", "\\r", "\\r\\n"]) {
      // A false contract. An injected `(assert false)` would make it look proved.
      const member = one(`/** @ensures result === "a" */\nfunction f(x: "a" | "b${eol}${command}"): "a" | "b${eol}${command}" { return x; }`);
      assert.equal(member.status, "violated", member.message);
      const field = one(`/** @ensures result === true */\nfunction f(x: { "a${eol}${command}": boolean; b: boolean }): boolean { return x.b; }`);
      assert.equal(field.status, "unsupported", field.message);
      assert.match(field.message, /^type .* is not supported/s);
    }
  }
  assert.equal(existsSync(marker), false);
});
