import { spawnSync } from "node:child_process";

export type Scalar = number | bigint | boolean;
export type Answer =
  | { kind: "unsat" }
  | { kind: "sat"; values: Map<string, Scalar> }
  | { kind: "unknown" };

/**
 * A comment in a formula. The text comes from the checked file, so it must not be able to end the line:
 * whatever follows a line break would run as a z3 command.
 */
export const comment = (text: string): string =>
  `; ${text.replace(/[\p{C}\p{Zl}\p{Zp}]/gu, (c) => `\\u{${c.codePointAt(0)!.toString(16)}}`)}`;

/** Runs z3. `names` are the constants to read back when the answer is sat. */
export function solve(smt: string, names: string[], timeoutMs: number): Answer {
  const input = `${smt}\n(check-sat)\n${names.length ? `(get-value (${names.join(" ")}))\n` : ""}`;
  const run = spawnSync("z3", ["-in", `-t:${timeoutMs}`], { input, encoding: "utf8", timeout: timeoutMs + 5000 });
  const code = (run.error as NodeJS.ErrnoException | undefined)?.code;
  if (code === "ETIMEDOUT") return { kind: "unknown" };
  if (run.error) {
    throw new Error(code === "ENOENT" ? "z3 was not found. On a Mac: brew install z3" : `z3: ${run.error.message}`);
  }
  const [verdict = "", ...rest] = run.stdout.split("\n");
  if (verdict === "unsat") return { kind: "unsat" };
  if (verdict === "unknown" || verdict === "timeout") return { kind: "unknown" };
  if (verdict !== "sat") throw new Error(`Unexpected answer from z3: ${run.stdout}${run.stderr}`);

  const values = new Map<string, Scalar>();
  for (const [, name, raw] of rest.join("\n").matchAll(/\(([a-z]\w*)\s+(\(- \d+\)|\d+|true|false)\)/g)) {
    values.set(name!, raw === "true" || raw === "false" ? raw === "true" : integer(raw!));
  }
  for (const n of names) if (!values.has(n)) throw new Error(`z3 returned no value for ${n}: ${run.stdout}`);
  return { kind: "sat", values };
}

function integer(raw: string): number | bigint {
  const n = BigInt(raw.replace(/[() ]/g, ""));
  return Number.isSafeInteger(Number(n)) ? Number(n) : n;
}
