import vm from "node:vm";
import ts from "typescript";
import { type Model, type Obligation, Unsupported, loadFile, translate, unsafe } from "./translate.ts";
import { type Json, decode, literalId, same } from "./values.ts";
import { type Goal, check } from "./antt.ts";
import { comment, solve } from "./z3.ts";

export interface Report {
  name: string;
  line: number;
  status: "proved" | "violated" | "not-proved" | "unsupported";
  message: string;
  counterexample?: Record<string, Json>;
  result?: Json;
}
export interface Options { timeoutMs?: number; anttHome?: string; onSmt?: (title: string, smt: string) => void }

export function proveFile(path: string, options: Options = {}): Report[] {
  return loadFile(path).functions.map((fn) => {
    try {
      return { name: fn.name, line: fn.line, ...prove(translate(fn), options) };
    } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      return { name: fn.name, line: e.line, status: "unsupported" as const, message: e.message };
    }
  });
}

type Verdict = Omit<Report, "name" | "line">;

export function declarations(m: Model): string {
  return [
    ...m.leaves.map((l) => `(declare-const ${l.smt} ${l.sort}) ${comment(l.path)}`),
    // TS types are trusted: a string literal field has no other values.
    ...m.leaves.flatMap((l) => l.members
      ? [`(assert (or false ${l.members.map((x) => `(= ${l.smt} ${literalId(x)})`).join(" ")})) ${comment(l.members.join(" | "))}`] : []),
    ...m.definitions,
  ].join("\n");
}

function prove(m: Model, { timeoutMs = 10_000, anttHome, onSmt }: Options): Verdict {
  const refuted: Goal[] = [];
  const head = declarations(m);
  const names = [...m.leaves, ...m.resultLeaves].map((l) => l.smt);
  const ask = (title: string, ...assertions: string[]) => {
    const smt = [head, ...assertions.map((a) => `(assert ${a})`)].join("\n");
    onSmt?.(`${m.name}: ${title}`, smt);
    const answer = solve(smt, names, timeoutMs);
    if (answer.kind === "unsat") refuted.push({ title, smt });
    return answer;
  };
  const unknown = (what: string): Verdict => ({ status: "not-proved", message: `z3 gave no answer: ${what}` });

  /** Looks for an input that meets every `assumed` condition and makes `bad` happen. */
  const refute = (title: string, message: string, bad: string, assumed: string[], replay?: "requires" | "ensures"): Verdict | undefined => {
    const answer = ask(title, ...assumed, bad);
    if (answer.kind === "unsat") return undefined;
    if (answer.kind === "unknown") return unknown(title);
    const read = (term: string) => answer.values.get(term)!;
    const counterexample = Object.fromEntries(m.params.map((p) => [p.name, decode(p.value, read)]));
    const verdict: Verdict = { status: "violated", message, counterexample };
    if (replay) {
      const result = decode(m.result, read);
      confirm(m, counterexample, replay === "ensures" ? result : undefined);
      if (replay === "ensures") verdict.result = result;
    }
    return verdict;
  };
  const discharge = (o: Obligation, assumed: string[], replay?: "requires") =>
    refute(o.title, o.message, o.bad, [...assumed, o.path], replay);

  for (const o of m.inRequires) {
    const v = discharge(o, []);
    if (v) return v;
  }
  const satisfiable = ask("satisfiability of @requires", m.requires.term);
  if (satisfiable.kind === "unknown") return unknown("satisfiability of @requires");
  if (satisfiable.kind === "unsat") {
    return { status: "not-proved", message: "@requires is unsatisfiable: no input meets it" };
  }
  const given = [m.requires.term];
  for (const l of m.leaves) {
    if (l.sort !== "Int" || l.members) continue;
    const v = refute(`range of ${l.path}`,
      `@requires must keep ${l.path} within safe integers, for example 0 <= ${l.path} && ${l.path} <= 1000`,
      unsafe(l.smt), given);
    if (v) return v;
  }
  for (const o of [...m.inBody, ...m.inEnsures]) {
    const v = discharge(o, given, "requires");
    if (v) return v;
  }
  for (const c of m.ensures) {
    const v = refute(`@ensures at line ${c.line}`, `violated @ensures: ${c.text}`, `(not ${c.term})`, given, "ensures");
    if (v) return v;
  }
  if (anttHome) {
    const second = check(refuted, anttHome);
    if (second.kind === "refused") return { status: "not-proved", message: `z3 found no counterexample, but ${second.message}` };
    return { status: "proved", message: `the contract holds for every allowed input; AnTT checked ${refuted.length} theorems` };
  }
  return { status: "proved", message: "the contract holds for every allowed input" };
}

/** Runs only the function and its contract on real JS, never the whole file. */
export function execute(m: Model, args: Record<string, Json>): { requires: boolean; result: Json; ensures: boolean } {
  const js = ts.transpileModule(m.source.replace(/^export\s+(default\s+)?/, ""), {
    compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext },
  }).outputText;
  const names = m.params.map((p) => p.name);
  const f = vm.runInNewContext(`${js}\n;(${m.name})`) as (...a: Json[]) => Json;
  const values = names.map((n) => args[n]!);
  const check = (text: string, extra: string[], a: Json[]) =>
    vm.runInNewContext(`(function (${[...names, ...extra].join(", ")}) { return (${text}\n); })`)(...a) as boolean;
  const result = f(...values);
  return {
    requires: m.requires.text === "" || check(m.requires.text, [], values),
    result,
    ensures: m.ensures.every((c) => check(c.text, ["result"], [...values, result])),
  };
}

/** Replays a counterexample on JS. A mismatch with the model is a bug in this tool. */
export function confirm(m: Model, args: Record<string, Json>, violated: Json | undefined): void {
  const real = execute(m, args);
  if (!real.requires || (violated !== undefined && (!same(violated, real.result) || real.ensures))) {
    throw new Error(`Tool bug: the model and JS disagree in ${m.name} on ${show(args)}`);
  }
}

export const show = (value: Json): string =>
  JSON.stringify(value, (_, v: unknown) => (typeof v === "bigint" ? String(v) : v))
    .replace(/"([A-Za-z_$][\w$]*)":/g, " $1: ").replace(/,(?= )/g, ",").replace(/\}/g, " }");
