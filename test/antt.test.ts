import assert from "node:assert/strict";
import { test } from "node:test";
import { check, theorem } from "../src/antt.ts";
import { proveFile } from "../src/prove.ts";
import { solve } from "../src/z3.ts";

const home = process.env["ANTT_HOME"];
const skip = home ? false : "ANTT_HOME is not set";

test("a formula becomes a theorem about the same condition", () => {
  const text = theorem({ title: "t", smt: "(declare-const p0 Int) ; order\n(assert (and (<= 1 p0) (>= (- 5) p0)))" });
  assert.match(text, /\(leb \(of_nat 1\) p0\) ≡ true →\n    \(leb p0 \(neg_of_nat 5\)\) ≡ true → ⊥/);
});

test("an unknown operation is an error, not a guess", () => {
  for (const smt of ["(assert (xor true false))", "(assert (= 1 true))", "(assert 1)", "(assert q)", "(push)", "(assert true"]) {
    assert.throws(() => theorem({ title: "t", smt }), /Tool bug/, smt);
  }
});

// Each false fact must be refutable and each true one must not be, or a symbol has the wrong meaning.
test("every operation means the same to z3 and AnTT", { skip }, () => {
  const facts = [
    "(< 2 2)", "(< 1 2)", "(<= 3 2)", "(<= 2 2)", "(> 2 2)", "(> 3 2)", "(>= 2 3)", "(>= 2 2)", "(= 1 2)", "(= 2 2)",
    "(= (- 3 5) 2)", "(= (- 3 5) (- 2))", "(= (- 9 3 2) 8)", "(= (- 9 3 2) 4)", "(= (+ 1 2 3) 5)", "(= (+ 1 2 3) 6)",
    "(= (* (- 2) 3) 6)", "(= (* (- 2) 3) (- 6))", "(= (- (+ 1 1)) 2)", "(= (- (+ 1 1)) (- 2))",
    "(= (ite (< 1 2) 7 8) 8)", "(= (ite (< 1 2) 7 8) 7)", "(= (< 1 2) (< 2 1))", "(= (< 1 2) (< 2 3))",
    "(and (< 1 2) (< 2 1))", "(or (< 2 1) (< 3 1))", "(or (< 2 1) (< 1 3))", "(not (< 1 2))", "(not (< 2 1))",
  ];
  let impossible = 0;
  for (const fact of facts) {
    const smt = `(assert ${fact})`;
    const z3 = solve(smt, [], 10_000).kind;
    if (z3 === "unsat") impossible++;
    assert.equal(check([{ title: fact, smt }], home!).kind, z3 === "unsat" ? "proved" : "refused", fact);
  }
  assert.ok(impossible > 10 && facts.length - impossible > 10);
});

test("AnTT confirms the examples", { skip }, () => {
  for (const file of ["shipping", "basics", "transfer"]) {
    for (const r of proveFile(`examples/${file}.ts`, { anttHome: home })) {
      assert.equal(r.status, "proved", r.message);
      assert.match(r.message, /AnTT checked [1-9]\d* theorems/);
    }
  }
});

test("AnTT refuses the rule that the buggy transfer breaks", { skip }, () => {
  const asked: { title: string; smt: string }[] = [];
  const [report] = proveFile("examples/transfer-bug.ts", { onSmt: (title, smt) => asked.push({ title, smt }) });
  assert.equal(report!.status, "violated");
  const last = asked.at(-1)!;
  const answer = check([asked.at(-2)!, last], home!);
  assert.equal(answer.kind, "refused");
  assert.equal(answer.kind === "refused" && answer.message, `AnTT found no proof for: ${last.title}`);
});

test("without a working AnTT nothing is proved", () => {
  const [report] = proveFile("examples/shipping.ts", { anttHome: "/nonexistent" });
  assert.equal(report!.status, "not-proved", report!.message);
});
