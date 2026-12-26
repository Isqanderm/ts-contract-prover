import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

/** Something z3 found impossible, in the same SMT-LIB text z3 was given. */
export interface Goal { title: string; smt: string }
export type Checked = { kind: "proved" } | { kind: "refused"; message: string };

type Sexp = string | Sexp[];
type Sort = "Int" | "Bool";
interface Term { text: string; sort: Sort }

function parse(smt: string): Sexp[] {
  const top: Sexp[] = [];
  const stack = [top];
  for (const token of smt.replace(/;.*/g, "").match(/[()]|[^\s()]+/g) ?? []) {
    if (token === "(") {
      const list: Sexp[] = [];
      stack.at(-1)!.push(list);
      stack.push(list);
    } else if (token === ")") {
      stack.pop();
      if (stack.length === 0) throw new Error("Tool bug: unbalanced formula");
    } else stack.at(-1)!.push(token);
  }
  if (stack.length !== 1) throw new Error("Tool bug: unbalanced formula");
  return top;
}

const COMPARE: Record<string, (a: string, b: string) => string> = {
  "<": (a, b) => `(ltb ${a} ${b})`, "<=": (a, b) => `(leb ${a} ${b})`,
  ">": (a, b) => `(ltb ${b} ${a})`, ">=": (a, b) => `(leb ${b} ${a})`,
};

/** Anything this does not know is an error: a wrong translation could prove the wrong theorem. */
function term(e: Sexp, env: Map<string, Term>): Term {
  if (typeof e === "string") {
    if (e === "true" || e === "false") return { text: e, sort: "Bool" };
    if (/^\d+$/.test(e)) return { text: `(of_nat ${e})`, sort: "Int" };
    const known = env.get(e);
    if (known) return known;
    throw new Error(`Tool bug: no AnTT translation for ${e}`);
  }
  const [op, ...rest] = e;
  if (op === "-" && rest.length === 1 && typeof rest[0] === "string" && /^\d+$/.test(rest[0])) {
    return { text: `(neg_of_nat ${rest[0]})`, sort: "Int" };
  }
  const args = rest.map((a) => term(a, env));
  const all = (sort: Sort, count?: number) => args.length > 0 && args.every((a) => a.sort === sort) && (count ?? args.length) === args.length;
  const texts = args.map((a) => a.text);
  const chain = (symbol: string) => texts.reduce((a, b) => `(${a} ${symbol} ${b})`);
  if (op === "not" && all("Bool", 1)) return { text: `(not ${texts[0]})`, sort: "Bool" };
  if (op === "and" && all("Bool")) return { text: chain("&&"), sort: "Bool" };
  if (op === "or" && all("Bool")) return { text: chain("||"), sort: "Bool" };
  if (op === "ite" && args.length === 3 && args[0]!.sort === "Bool" && args[1]!.sort === args[2]!.sort) {
    return { text: `(cond ${texts.join(" ")})`, sort: args[1]!.sort };
  }
  if (op === "=" && all("Int", 2)) return { text: `(eqb ${texts.join(" ")})`, sort: "Bool" };
  if (op === "=" && all("Bool", 2)) return { text: `(beq ${texts.join(" ")})`, sort: "Bool" };
  if (typeof op === "string" && COMPARE[op] && all("Int", 2)) return { text: COMPARE[op](texts[0]!, texts[1]!), sort: "Bool" };
  if (op === "-" && all("Int", 1)) return { text: `(neg ${texts[0]})`, sort: "Int" };
  if ((op === "+" || op === "-" || op === "*") && all("Int")) return { text: chain(op), sort: "Int" };
  throw new Error(`Tool bug: no AnTT translation for ${JSON.stringify(e)}`);
}

const conjuncts = (e: Sexp): Sexp[] => (Array.isArray(e) && e[0] === "and" ? e.slice(1).flatMap(conjuncts) : [e]);

/** "z3 found no input that meets all of these" as a theorem: together they lead to a contradiction. */
export function theorem(goal: Goal): string {
  const env = new Map<string, Term>();
  const TYPE = { Int: "ℤ", Bool: "Bool" };
  const params: { name: string; sort: Sort }[] = [];
  const definitions: string[] = [];
  const names: string[] = [];
  const facts: string[] = [];
  const signature = () => params.map((p) => `(${p.name} : ${TYPE[p.sort]}) → `).join("");
  const applied = () => params.map((p) => ` ${p.name}`).join("");
  for (const command of parse(goal.smt)) {
    const [head, name, a, b, c] = command as [Sexp, string, Sexp, Sexp, Sexp];
    if (head === "declare-const") {
      params.push({ name, sort: a as Sort });
      env.set(name, { text: name, sort: a as Sort });
    } else if (head === "define-fun") {
      const body = term(c, env);
      if (body.sort !== b) throw new Error(`Tool bug: ${name} is not ${String(b)}`);
      definitions.push(`${name} : ${signature()}${TYPE[body.sort]}\n${name}${applied()} = ${body.text}\n`);
      names.push(name);
      env.set(name, { text: params.length ? `(${name}${applied()})` : name, sort: body.sort });
    } else if (head === "assert") {
      for (const part of conjuncts(name)) {
        const fact = term(part, env);
        if (fact.sort !== "Bool") throw new Error("Tool bug: an assertion is not a condition");
        if (fact.text !== "true") facts.push(fact.text);
      }
    } else throw new Error(`Tool bug: no AnTT translation for ${String(head)}`);
  }
  const hypotheses = facts.map((_, i) => ` h${i}`).join("");
  return `from native.Int use eqb, leb, linear, ltb, neg, neg_of_nat, of_nat, ℤ, ◌*◌, ◌+◌, ◌-◌
from std.Bool use Bool, beq, cond, false, not, true, ◌&&◌, ◌||◌
from std.Path use ◌≡◌

${definitions.join("\n")}
impossible : ${signature()}${facts.map((f) => `\n    ${f} ≡ true →`).join("")} ⊥
${names.length ? `unfolding ${names.join(" ")}\n` : ""}impossible${applied()}${hypotheses} = grind linear
`;
}

/** Has AnTT prove every goal. `home` is the antt folder of the Rattle repository, already built. */
export function check(goals: Goal[], home: string): Checked {
  const dir = mkdtempSync(join(tmpdir(), "contracts-antt-"));
  try {
    mkdirSync(join(dir, "src"));
    writeFileSync(join(dir, "antt-project.json"), JSON.stringify({
      name: "contracts",
      mounts: { std: join(home, "lib"), native: join(home, "lib/native") },
      "native-extensions": ["nat"],
    }));
    writeFileSync(join(dir, "src/Lib.antt"), goals.map((_, i) => `pub mod Goal${i}\n`).join(""));
    goals.forEach((g, i) => writeFileSync(join(dir, `src/Goal${i}.antt`), theorem(g)));
    const run = spawnSync(join(home, "target/release/antt"), ["check", "src"],
      { cwd: dir, encoding: "utf8", timeout: 600_000, maxBuffer: 1 << 26 });
    if (run.error) return { kind: "refused", message: `AnTT did not run: ${run.error.message}` };
    if (run.status === 0) return { kind: "proved" };
    const output = run.stdout + run.stderr;
    const failed = [...new Set([...output.matchAll(/Goal(\d+)\.antt:\d+:\d+: (?!warning|note)/g)].map((m) => goals[Number(m[1])]?.title))];
    return { kind: "refused", message: `AnTT found no proof${failed.length ? ` for: ${failed.join(", ")}` : `: ${output.slice(-500)}`}` };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}
