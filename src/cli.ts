import { parseArgs } from "node:util";
import { type Report, proveFile, show } from "./prove.ts";
import { loadFile } from "./translate.ts";
import { comment } from "./z3.ts";

const MARK: Record<Report["status"], string> = { proved: "✓", violated: "✗", "not-proved": "?", unsupported: "–" };
const TITLE: Record<Report["status"], string> = {
  proved: "proved", violated: "contract violated", "not-proved": "not proved", unsupported: "not supported",
};

function main(): number {
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: { "show-smt": { type: "boolean" }, antt: { type: "boolean" }, timeout: { type: "string", default: "10000" } },
  });
  const timeoutMs = Number(values.timeout);
  if (positionals.length === 0 || !Number.isSafeInteger(timeoutMs) || timeoutMs <= 0) {
    console.error("Usage: npm run prove -- [--show-smt] [--antt] [--timeout MS] FILE.ts ...");
    return 2;
  }
  const anttHome = values.antt ? process.env["ANTT_HOME"] : undefined;
  if (values.antt && !anttHome) {
    console.error("--antt needs ANTT_HOME: the path to the built antt folder of github.com/anthropics/rattle");
    return 2;
  }
  const statuses = new Set<Report["status"]>();
  for (const path of positionals) {
    const onSmt = values["show-smt"] ? (title: string, smt: string) => console.log(`${comment(title)}\n${smt}\n(check-sat)\n`) : undefined;
    for (const r of proveFile(path, { timeoutMs, anttHome, onSmt })) {
      statuses.add(r.status);
      console.log(`${MARK[r.status]} ${r.name} (${path}:${r.line}): ${TITLE[r.status]}`);
      if (r.status !== "proved" || anttHome) console.log(`  ${r.message}`);
      if (r.counterexample) {
        const shown = Object.entries(r.counterexample);
        if (r.result !== undefined) shown.push(["result", r.result]);
        const lines = shown.map(([k, v]) => `${k} = ${show(v)}`);
        console.log(shown.some(([, v]) => typeof v === "object") ? lines.map((l) => `  ${l}`).join("\n") : `  ${lines.join(", ")}`);
      }
    }
    for (const name of loadFile(path).withoutContract) console.log(`  ${name}: no contract, not checked`);
  }
  if (statuses.has("violated") || statuses.has("not-proved")) return 1;
  return statuses.has("unsupported") ? 2 : 0;
}

try {
  process.exitCode = main();
} catch (e) {
  console.error(e instanceof Error ? e.message : e);
  process.exitCode = 2;
}
