// Translates a TS function and its contract into SMT-LIB formulas.
// The main rule: whatever is not explicitly recognised is refused with Unsupported.
import ts from "typescript";
import { readFileSync } from "node:fs";
import { type Shape, type Value, coerce, fresh, literalId, mapScalars, merge, shapeOf } from "./values.ts";
import { comment } from "./z3.ts";

/** One variable of the formula: a number, a boolean, or the id of a string literal. */
export interface Leaf { smt: string; path: string; sort: "Int" | "Bool"; members?: string[] }
/** Something that must never happen: `bad` on the path `path`. */
export interface Obligation { path: string; bad: string; title: string; message: string }
export interface Clause { term: string; text: string; line: number }

export interface Model {
  name: string;
  params: { name: string; value: Value }[];
  leaves: Leaf[];
  result: Value;
  resultLeaves: Leaf[];
  requires: Clause;
  ensures: Clause[];
  /** Definitions of each `const` and of the result, in order. */
  definitions: string[];
  inRequires: Obligation[];
  inBody: Obligation[];
  inEnsures: Obligation[];
  /** The text of the function alone, without the rest of the file. */
  source: string;
}

export interface ContractFunction {
  name: string; line: number; node: ts.FunctionDeclaration; file: ts.SourceFile; checker: ts.TypeChecker;
}
export interface LoadedFile { functions: ContractFunction[]; withoutContract: string[] }

export class Unsupported extends Error {
  line: number;
  constructor(message: string, line: number) {
    super(message);
    this.line = line;
  }
}

const K = ts.SyntaxKind;
const lineOf = (file: ts.SourceFile, pos: number) => file.getLineAndCharacterOfPosition(pos).line + 1;

function contractTags(node: ts.Node): ts.JSDocTag[] {
  return ts.getJSDocTags(node).filter((t) => t.tagName.text === "requires" || t.tagName.text === "ensures");
}

export function loadFile(path: string): LoadedFile {
  const text = readFileSync(path, "utf8");
  if (/@ts-(ignore|expect-error|nocheck)/.test(text)) {
    throw new Error("The file suppresses type errors with @ts-..., so it is not checked.");
  }
  const program = ts.createProgram([path], {
    strict: true, noEmit: true, target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler, allowImportingTsExtensions: true,
    noImplicitReturns: true, allowUnreachableCode: false, types: [],
  });
  const file = program.getSourceFile(path);
  if (!file) throw new Error(`Cannot read ${path}`);
  const errors = [...program.getSyntacticDiagnostics(file), ...program.getSemanticDiagnostics(file)];
  if (errors.length > 0) {
    throw new Error("Fix the TypeScript errors first:\n" + errors.map((d) =>
      `  line ${lineOf(file, d.start ?? 0)}: TS${d.code} ${ts.flattenDiagnosticMessageText(d.messageText, " ")}`).join("\n"));
  }

  const checker = program.getTypeChecker();
  const functions: ContractFunction[] = [];
  const withoutContract: string[] = [];
  let used = 0;
  for (const node of file.statements) {
    if (!ts.isFunctionDeclaration(node)) continue;
    const name = node.name?.text ?? "default";
    const tags = contractTags(node);
    used += tags.length;
    if (tags.length === 0) withoutContract.push(name);
    else functions.push({ name, line: lineOf(file, node.getStart(file)), node, file, checker });
  }
  // A typo, or a contract in an unsupported place, must not vanish silently.
  const written = text.match(/@(requires?|ensures?)\b/gi)?.length ?? 0;
  if (written !== used) {
    throw new Error("Some contracts were not recognised. Use exactly @requires and @ensures, " +
      "in the last JSDoc before a top-level function.");
  }
  if (functions.length === 0) throw new Error("The file has no functions with a contract.");
  return { functions, withoutContract };
}

type Env = ReadonlyMap<string, Value>;
type ShapeOf = (node: ts.TypeNode) => Shape;

const MAX = String(Number.MAX_SAFE_INTEGER);
export const unsafe = (term: string) => `(not (and (<= (- ${MAX}) ${term}) (<= ${term} ${MAX})))`;
const number = (term: string): Value => ({ kind: "number", term });
const boolean = (term: string): Value => ({ kind: "boolean", term });

/** Translates expressions and collects obligations: overflows, and reads of a field the variant lacks. */
class Expressions {
  obligations: Obligation[] = [];
  file: ts.SourceFile;
  contract: boolean;
  line: (node: ts.Node) => number;
  constructor(file: ts.SourceFile, contract: boolean, line: (node: ts.Node) => number) {
    this.file = file;
    this.contract = contract;
    this.line = line;
  }

  fail(node: ts.Node, message = "not supported"): never {
    throw new Unsupported(`${message}: ${node.getText(this.file)}`, this.line(node));
  }

  /** Turns a refusal from values.ts into one with a line number. */
  at<T>(node: ts.Node, action: () => T): T {
    try {
      return action();
    } catch (e) {
      if (e instanceof TypeError || !(e instanceof Error) || e instanceof Unsupported) throw e;
      return this.fail(node, e.message);
    }
  }

  typed(node: ts.Expression, env: Env, path: string, type: "number" | "boolean"): string {
    const v = this.value(node, env, path);
    return v.kind === type ? v.term : this.fail(node, `expected ${type}`);
  }

  value(node: ts.Expression, env: Env, path: string, expected?: Shape): Value {
    const v = this.raw(node, env, path, expected);
    return expected ? this.at(node, () => coerce(v, expected)) : v;
  }

  raw(node: ts.Expression, env: Env, path: string, expected?: Shape): Value {
    if (ts.isParenthesizedExpression(node)) return this.value(node.expression, env, path, expected);
    if (node.kind === K.TrueKeyword) return boolean("true");
    if (node.kind === K.FalseKeyword) return boolean("false");
    if (ts.isStringLiteral(node)) return { kind: "literal", members: [node.text], term: literalId(node.text) };
    if (ts.isNumericLiteral(node)) {
      const n = Number(node.text);
      if (!Number.isSafeInteger(n)) this.fail(node, "a safe integer literal is required");
      return number(String(n));
    }
    if (ts.isIdentifier(node)) return env.get(node.text) ?? this.fail(node, "unknown name");
    if (ts.isPrefixUnaryExpression(node)) {
      if (node.operator === K.ExclamationToken) return boolean(`(not ${this.typed(node.operand, env, path, "boolean")})`);
      if (node.operator === K.MinusToken) return number(`(- ${this.typed(node.operand, env, path, "number")})`);
    }
    if (ts.isConditionalExpression(node)) {
      const c = this.typed(node.condition, env, path, "boolean");
      const yes = this.value(node.whenTrue, env, and(path, c), expected);
      const no = this.value(node.whenFalse, env, and(path, `(not ${c})`), expected);
      return this.at(node, () => merge(c, yes, no));
    }
    // Number.isInteger(x) is true for every x here, because translate() demands it in @requires.
    if (this.contract && isIntegerCall(node) && !env.has("Number")) {
      this.typed(node.arguments[0]!, env, path, "number");
      return boolean("true");
    }
    if (ts.isPropertyAccessExpression(node) && !node.questionDotToken) return this.property(node, env, path);
    if (ts.isObjectLiteralExpression(node)) return this.object(node, env, path, expected);
    if (ts.isBinaryExpression(node)) return this.binary(node, env, path);
    return this.fail(node);
  }

  property(node: ts.PropertyAccessExpression, env: Env, path: string): Value {
    const owner = this.value(node.expression, env, path);
    const name = node.name.text;
    if (owner.kind === "object") return owner.fields.get(name) ?? this.fail(node, "unknown field");
    if (owner.kind !== "union") return this.fail(node);
    if (name === owner.tag) return { kind: "literal", members: [...owner.variants.keys()], term: owner.term };

    // Not every variant has the field, so the right variant has to be proved.
    const having = [...owner.variants].flatMap(([variant, fields]) => {
      const v = fields.get(name);
      return v ? [{ is: `(= ${owner.term} ${literalId(variant)})`, v }] : [];
    });
    if (having.length === 0) this.fail(node, "unknown field");
    if (having.length < owner.variants.size) {
      const text = node.getText(this.file);
      this.obligations.push({
        path, bad: `(not (or false ${having.map((h) => h.is).join(" ")}))`, title: `variant with field ${text}`,
        message: `line ${this.line(node)}: ${text} is read when the variant has no such field`,
      });
    }
    return having.map((h) => h.v).reduceRight((rest, v, i) => this.at(node, () => merge(having[i]!.is, v, rest)));
  }

  object(node: ts.ObjectLiteralExpression, env: Env, path: string, expected?: Shape): Value {
    let shapes: ReadonlyMap<string, Shape> | undefined;
    if (expected?.kind === "object") shapes = expected.fields;
    if (expected?.kind === "union") {
      for (const p of node.properties) {
        if (ts.isPropertyAssignment(p) && ts.isIdentifier(p.name) && p.name.text === expected.tag
          && ts.isStringLiteral(p.initializer)) shapes = expected.variants.get(p.initializer.text);
      }
    }
    const fields = new Map<string, Value>();
    for (const p of node.properties) {
      if (ts.isSpreadAssignment(p)) {
        const v = this.value(p.expression, env, path);
        if (v.kind !== "object") return this.fail(p);
        for (const [k, field] of v.fields) fields.set(k, field);
        continue;
      }
      if (!p.name || !ts.isIdentifier(p.name) || p.name.text === "__proto__") return this.fail(p);
      const name = p.name.text;
      if (ts.isPropertyAssignment(p)) fields.set(name, this.value(p.initializer, env, path, shapes?.get(name)));
      else if (ts.isShorthandPropertyAssignment(p)) fields.set(name, this.value(p.name, env, path, shapes?.get(name)));
      else this.fail(p);
    }
    return { kind: "object", fields };
  }

  binary(node: ts.BinaryExpression, env: Env, path: string): Value {
    const { left, right } = node;
    const numbers = () => `${this.typed(left, env, path, "number")} ${this.typed(right, env, path, "number")}`;
    const operator = node.operatorToken.kind;
    switch (operator) {
      case K.AmpersandAmpersandToken: {
        const l = this.typed(left, env, path, "boolean");
        return boolean(`(and ${l} ${this.typed(right, env, and(path, l), "boolean")})`);
      }
      case K.BarBarToken: {
        const l = this.typed(left, env, path, "boolean");
        return boolean(`(or ${l} ${this.typed(right, env, and(path, `(not ${l})`), "boolean")})`);
      }
      case K.EqualsEqualsEqualsToken:
      case K.ExclamationEqualsEqualsToken: {
        const equal = this.equal(node, this.value(left, env, path), this.value(right, env, path));
        return boolean(operator === K.EqualsEqualsEqualsToken ? equal : `(not ${equal})`);
      }
      case K.LessThanToken: return boolean(`(< ${numbers()})`);
      case K.LessThanEqualsToken: return boolean(`(<= ${numbers()})`);
      case K.GreaterThanToken: return boolean(`(> ${numbers()})`);
      case K.GreaterThanEqualsToken: return boolean(`(>= ${numbers()})`);
      case K.PlusToken: return this.arithmetic("+", node, numbers(), path);
      case K.MinusToken: return this.arithmetic("-", node, numbers(), path);
      case K.AsteriskToken: return this.arithmetic("*", node, numbers(), path);
      default: return this.fail(node);
    }
  }

  equal(node: ts.Node, l: Value, r: Value): string {
    // === compares objects by reference, and the model knows only their contents.
    if (l.kind === "object" || l.kind === "union" || r.kind === "object" || r.kind === "union") {
      return this.fail(node, "objects cannot be compared, compare their fields");
    }
    if (l.kind !== r.kind) return this.fail(node, "comparing different types");
    if (l.kind === "literal" && r.kind === "literal" && !l.members.some((m) => r.members.includes(m))) {
      return this.fail(node, "no such value exists, probably a typo");
    }
    return `(= ${l.term} ${r.term})`;
  }

  arithmetic(op: string, node: ts.Node, args: string, path: string): Value {
    const term = `(${op} ${args})`;
    const text = node.getText(this.file);
    this.obligations.push({
      path, bad: unsafe(term), title: `overflow in ${text}`,
      message: `line ${this.line(node)}: ${text} may leave the safe integer range (2^53 - 1)`,
    });
    return number(term);
  }
}

const and = (a: string, b: string) => (a === "true" ? b : `(and ${a} ${b})`);

function isIntegerCall(node: ts.Expression): node is ts.CallExpression {
  return ts.isCallExpression(node) && !node.questionDotToken && node.arguments.length === 1 && !node.typeArguments
    && ts.isPropertyAccessExpression(node.expression) && !node.expression.questionDotToken
    && ts.isIdentifier(node.expression.expression) && node.expression.expression.text === "Number"
    && node.expression.name.text === "isInteger";
}

export function translate({ name, node, file, line, checker }: ContractFunction): Model {
  const at = (n: ts.Node) => lineOf(file, n.getStart(file));
  const refuse = (message: string, n: ts.Node = node): never => {
    throw new Unsupported(message, n === node ? line : at(n));
  };

  if (!node.name) refuse("the function needs a name");
  if (!node.body) refuse("a function without a body is not supported");
  if (node.asteriskToken) refuse("generators are not supported");
  if (node.typeParameters) refuse("generic functions are not supported");
  for (const m of node.modifiers ?? []) {
    if (m.kind !== K.ExportKeyword && m.kind !== K.DefaultKeyword) refuse(`modifier ${m.getText(file)} is not supported`);
  }
  const shape: ShapeOf = (t) => {
    try {
      return shapeOf(checker.getTypeFromTypeNode(t), checker, t);
    } catch (e) {
      return refuse(`type ${t.getText(file)} is not supported: ${(e as Error).message}`, t);
    }
  };
  const resultShape = shape(node.type ?? refuse("an explicit result type is required"));

  const leaves: Leaf[] = [];
  const params = node.parameters.map((p) => {
    if (!ts.isIdentifier(p.name) || !p.type || p.questionToken || p.dotDotDotToken || p.initializer) {
      return refuse(`a parameter must look like "name: type": ${p.getText(file)}`, p);
    }
    const name = p.name.text;
    if (name === "result") return refuse("the parameter name result is reserved for contracts", p);
    const type = shape(p.type);
    if (hasNumberInUnion(type)) return refuse(`numbers inside a union parameter are not supported: ${p.getText(file)}`, p);
    return { name, value: fresh(type, name, "p", leaves) };
  });
  const paramEnv: Env = new Map(params.map((p) => [p.name, p.value]));

  // The contract
  const parsed = contractTags(node).map((tag) => {
    const text = (ts.getTextOfJSDocComment(tag.comment) ?? "").trim();
    const tagLine = at(tag);
    const source = ts.createSourceFile("contract.ts", `(${text}\n)`, ts.ScriptTarget.ES2022, true);
    const errors = (source as unknown as { parseDiagnostics: unknown[] }).parseDiagnostics;
    const only = source.statements[0];
    if (errors.length > 0 || source.statements.length !== 1 || !only || !ts.isExpressionStatement(only)
      || !ts.isParenthesizedExpression(only.expression)) {
      throw new Unsupported(`cannot parse @${tag.tagName.text}: ${text}`, tagLine);
    }
    return { kind: tag.tagName.text, text, line: tagLine, source, expression: only.expression.expression };
  });
  const requires = parsed.filter((c) => c.kind === "requires");
  const ensures = parsed.filter((c) => c.kind === "ensures");
  if (ensures.length === 0) refuse("no @ensures: nothing to prove");

  const inRequires: Obligation[] = [];
  let precondition = "true";
  const integers = new Set<string>();
  for (const c of requires) {
    const ex = new Expressions(c.source, true, () => c.line);
    const term = ex.typed(c.expression, paramEnv, precondition, "boolean");
    precondition = and(precondition, term);
    inRequires.push(...ex.obligations);
    collectIntegers(c.expression, integers);
  }
  for (const leaf of leaves) {
    if (leaf.sort === "Int" && !leaf.members && !integers.has(leaf.path)) {
      refuse(`@requires must include Number.isInteger(${leaf.path}), otherwise NaN and fractions are possible`);
    }
  }

  // The body: every path must end in return, so it folds into a single expression.
  const definitions: string[] = [];
  const body = new Expressions(file, false, at);
  type Rest = (path: string) => Value;
  const run = (statements: readonly ts.Statement[], env: Env, path: string, rest: Rest): Value => {
    const [first, ...others] = statements;
    if (!first) return rest(path);
    if (ts.isReturnStatement(first)) {
      if (others.length > 0) refuse("code after return", others[0]);
      if (!first.expression) return refuse("return without a value", first);
      return body.value(first.expression, env, path, resultShape);
    }
    if (ts.isBlock(first)) return run(first.statements, env, path, (p) => run(others, env, p, rest));
    if (ts.isIfStatement(first)) {
      const c = body.typed(first.expression, env, path, "boolean");
      const after: Rest = (p) => run(others, env, p, rest);
      const yes = run([first.thenStatement], env, and(path, c), after);
      const no = run(first.elseStatement ? [first.elseStatement] : [], env, and(path, `(not ${c})`), after);
      return body.at(first, () => merge(c, yes, no));
    }
    if (ts.isVariableStatement(first) && (first.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const
      && !first.modifiers) {
      const next = new Map(env);
      for (const d of first.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || !d.initializer) return refuse(`not supported: ${d.getText(file)}`, d);
        const v = body.value(d.initializer, next, path, d.type && shape(d.type));
        next.set(d.name.text, define(v, d.name.text, "c", definitions));
      }
      return run(others, next, path, rest);
    }
    return refuse(`not supported: ${first.getText(file)}`, first);
  };
  const resultLeaves: Leaf[] = [];
  const result = define(run(node.body!.statements, paramEnv, "true", () => refuse("not every path ends in return")),
    "result", "r", definitions, resultLeaves);

  const ensuresEnv: Env = new Map([...paramEnv, ["result", result]]);
  const inEnsures: Obligation[] = [];
  const ensuresClauses = ensures.map((c): Clause => {
    const ex = new Expressions(c.source, true, () => c.line);
    const term = ex.typed(c.expression, ensuresEnv, "true", "boolean");
    inEnsures.push(...ex.obligations);
    return { term, text: c.text, line: c.line };
  });

  return {
    name, params, leaves, result, resultLeaves, definitions, inRequires, inEnsures, inBody: body.obligations,
    requires: { term: precondition, text: requires.map((c) => `(${c.text}\n)`).join(" && "), line },
    ensures: ensuresClauses, source: node.getText(file),
  };
}

/** Names every field of a value, so that formulas do not blow up. */
function define(value: Value, path: string, prefix: string, definitions: string[], leaves: Leaf[] = []): Value {
  return mapScalars(value, path, (term, at, sort, members) => {
    const smt = `${prefix}${definitions.length}`;
    definitions.push(`(define-fun ${smt} () ${sort} ${term}) ${comment(at)}`);
    leaves.push({ smt, path: at, sort, ...(members && { members }) });
    return smt;
  });
}

function hasNumberInUnion(shape: Shape, inside = false): boolean {
  if (shape.kind === "number") return inside;
  if (shape.kind === "object") return [...shape.fields.values()].some((f) => hasNumberInUnion(f, inside));
  if (shape.kind === "union") return [...shape.variants.values()].some((v) => [...v.values()].some((f) => hasNumberInUnion(f, true)));
  return false;
}

/** Paths from each Number.isInteger(a.b) directly in the && chain (not under ||, ! or ?:). */
function collectIntegers(node: ts.Expression, out: Set<string>): void {
  if (ts.isParenthesizedExpression(node)) return collectIntegers(node.expression, out);
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === K.AmpersandAmpersandToken) {
    collectIntegers(node.left, out);
    collectIntegers(node.right, out);
  } else if (isIntegerCall(node)) {
    const path = pathOf(node.arguments[0]!);
    if (path) out.add(path);
  }
}

function pathOf(node: ts.Expression): string | undefined {
  if (ts.isIdentifier(node)) return node.text;
  if (!ts.isPropertyAccessExpression(node)) return undefined;
  const owner = pathOf(node.expression);
  return owner && `${owner}.${node.name.text}`;
}
