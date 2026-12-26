// Compound values: an object is a set of separate formulas, one per field.
// This is sound while a function neither mutates objects nor compares references. translate.ts refuses both.
import ts from "typescript";

export type Shape =
  | { kind: "number" } | { kind: "boolean" }
  | { kind: "literal"; members: string[] }
  | { kind: "object"; fields: ReadonlyMap<string, Shape> }
  /** Variants by the value of the tag field. The tag itself is not among a variant's fields. */
  | { kind: "union"; tag: string; variants: ReadonlyMap<string, ReadonlyMap<string, Shape>> };

type Fields = ReadonlyMap<string, Value>;
export type Value =
  | { kind: "number"; term: string } | { kind: "boolean"; term: string }
  | { kind: "literal"; members: string[]; term: string }
  | { kind: "object"; fields: Fields }
  | { kind: "union"; tag: string; term: string; variants: ReadonlyMap<string, Fields> };

export type Json = number | bigint | boolean | string | { [key: string]: Json };
type Sort = "Int" | "Bool";

const literals: string[] = [];
/** In formulas a string literal is its id. Equal strings get the same id. */
export function literalId(text: string): string {
  if (!literals.includes(text)) literals.push(text);
  return String(literals.indexOf(text));
}

export function shapeOf(type: ts.Type, checker: ts.TypeChecker, at: ts.Node, outer: ts.Type[] = []): Shape {
  const F = ts.TypeFlags;
  if (type.flags & F.Number) return { kind: "number" };
  if (type.flags & F.Boolean) return { kind: "boolean" };
  const isLiteral = (t: ts.Type): t is ts.StringLiteralType => t.isStringLiteral() && !(t.flags & F.EnumLiteral);
  if (isLiteral(type)) return { kind: "literal", members: [type.value] };
  if (outer.includes(type)) throw new Error("recursive type");

  const properties = (t: ts.Type): Map<string, Shape> => {
    if (!(t.flags & F.Object) || t.isClass()
      || t.getCallSignatures().length || t.getConstructSignatures().length || checker.getIndexInfosOfType(t).length) {
      throw new Error("expected number, boolean, string literals or an object of these");
    }
    const fields = new Map<string, Shape>();
    for (const p of t.getProperties()) {
      if (!(p.flags & ts.SymbolFlags.Property) || p.flags & ts.SymbolFlags.Optional || p.name === "__proto__"
        || !/^[\p{ID_Start}$_][\p{ID_Continue}$]*$/u.test(p.name)) {
        throw new Error(`field ${p.name}`);
      }
      fields.set(p.name, shapeOf(checker.getTypeOfSymbolAtLocation(p, at), checker, at, [...outer, type]));
    }
    if (fields.size === 0) throw new Error("empty object");
    return fields;
  };

  if (!type.isUnion()) return { kind: "object", fields: properties(type) };
  if (type.types.every(isLiteral)) return { kind: "literal", members: type.types.map((t) => t.value) };

  const variants = type.types.map(properties);
  for (const tag of variants[0]!.keys()) {
    const names = variants.map((v) => {
      const s = v.get(tag);
      return s?.kind === "literal" && s.members.length === 1 ? s.members[0]! : undefined;
    });
    if (names.includes(undefined) || new Set(names).size !== names.length) continue;
    return {
      kind: "union", tag,
      variants: new Map(variants.map((v, i) => [names[i]!, new Map([...v].filter(([k]) => k !== tag))])),
    };
  }
  throw new Error("a union needs a shared tag field with its own string literal in each variant");
}

/** Converts a value to its declared type. TS has checked that it fits, and this checks again. */
export function coerce(value: Value, shape: Shape): Value {
  const wrong = (): never => { throw new Error("the type of the value was not recognised"); };
  if (shape.kind === "number" || shape.kind === "boolean") return value.kind === shape.kind ? value : wrong();
  if (shape.kind === "literal") {
    if (value.kind !== "literal" || !value.members.every((m) => shape.members.includes(m))) return wrong();
    return { ...value, members: shape.members };
  }
  const all = (fields: Fields, shapes: ReadonlyMap<string, Shape>): Fields =>
    new Map([...shapes].map(([k, s]) => [k, coerce(fields.get(k) ?? wrong(), s)]));
  if (shape.kind === "object") return value.kind === "object" ? { kind: "object", fields: all(value.fields, shape.fields) } : wrong();

  // Fields of other variants get placeholders: the tag rules them out, and a read has to prove the variant.
  const complete = (known: ReadonlyMap<string, Fields>) => new Map([...shape.variants].map(([k, shapes]) =>
    [k, known.has(k) ? all(known.get(k)!, shapes) : placeholders(shapes)]));
  if (value.kind === "object") {
    const tag = value.fields.get(shape.tag);
    if (tag?.kind !== "literal" || tag.members.length !== 1) return wrong();
    const name = tag.members[0]!;
    if (!shape.variants.has(name)) return wrong();
    return { kind: "union", tag: shape.tag, term: tag.term, variants: complete(new Map([[name, value.fields]])) };
  }
  if (value.kind !== "union" || value.tag !== shape.tag) return wrong();
  if ([...value.variants.keys()].some((k) => !shape.variants.has(k))) return wrong();
  return { ...value, variants: complete(value.variants) };
}

/** The value of `c ? a : b`. */
export function merge(c: string, a: Value, b: Value): Value {
  const wrong = (): never => { throw new Error("the branches have different types, annotate the type"); };
  const both = (x: Fields, y: Fields): Fields => {
    if (x.size !== y.size) return wrong();
    return new Map([...x].map(([k, v]) => [k, merge(c, v, y.get(k) ?? wrong())]));
  };
  if (a.kind === "object") return b.kind === "object" ? { kind: "object", fields: both(a.fields, b.fields) } : wrong();
  if (b.kind === "object") return wrong();
  const term = `(ite ${c} ${a.term} ${b.term})`;
  if (a.kind === "union") {
    if (b.kind !== "union" || a.tag !== b.tag || a.variants.size !== b.variants.size) return wrong();
    const variants = new Map([...a.variants].map(([k, f]) => [k, both(f, b.variants.get(k) ?? wrong())]));
    return { ...a, term, variants };
  }
  if (a.kind === "literal") return b.kind === "literal" ? { ...a, term, members: [...new Set([...a.members, ...b.members])] } : wrong();
  return a.kind === b.kind ? { ...a, term } : wrong();
}

type OnScalar = (term: string, path: string, sort: Sort, members?: string[]) => string;

/** Replaces every formula inside a value. */
export function mapScalars(value: Value, path: string, f: OnScalar): Value {
  const all = (fields: Fields, at: string): Fields => new Map([...fields].map(([k, v]) => [k, mapScalars(v, `${at}.${k}`, f)]));
  switch (value.kind) {
    case "number": return { ...value, term: f(value.term, path, "Int") };
    case "boolean": return { ...value, term: f(value.term, path, "Bool") };
    case "literal": return { ...value, term: f(value.term, path, "Int", value.members) };
    case "object": return { ...value, fields: all(value.fields, path) };
    case "union": return {
      ...value, term: f(value.term, `${path}.${value.tag}`, "Int", [...value.variants.keys()]),
      variants: new Map([...value.variants].map(([k, v]) => [k, all(v, path)])),
    };
  }
}

const placeholders = (shapes: ReadonlyMap<string, Shape>): Fields => new Map([...shapes].map(([k, s]) => [k, placeholder(s)]));
function placeholder(s: Shape): Value {
  if (s.kind === "object") return { kind: "object", fields: placeholders(s.fields) };
  if (s.kind === "union") return { ...s, term: "0", variants: new Map([...s.variants].map(([k, v]) => [k, placeholders(v)])) };
  return { ...s, term: s.kind === "boolean" ? "false" : "0" };
}

/** An unknown value of a type: a new variable for each field. */
export function fresh(shape: Shape, path: string, prefix: string, leaves: { smt: string; path: string; sort: Sort; members?: string[] }[]): Value {
  return mapScalars(placeholder(shape), path, (_, at, sort, members) => {
    const smt = `${prefix}${leaves.length}`;
    leaves.push({ smt, path: at, sort, ...(members && { members }) });
    return smt;
  });
}

/** Builds a plain JS value from z3's answer. */
export function decode(value: Value, read: (term: string) => number | bigint | boolean): Json {
  const all = (fields: Fields) => Object.fromEntries([...fields].map(([k, v]) => [k, decode(v, read)]));
  switch (value.kind) {
    case "number": case "boolean": return read(value.term);
    case "literal": return literals[Number(read(value.term))]!;
    case "object": return all(value.fields);
    case "union": {
      const variant = literals[Number(read(value.term))]!;
      return { [value.tag]: variant, ...all(value.variants.get(variant)!) };
    }
  }
}

/** Whether the real result matches the model. Extra fields that the type omits are ignored. */
export function same(model: Json, real: Json): boolean {
  if (typeof model !== "object") return model === real;
  return typeof real === "object" && real !== null && Object.entries(model).every(([k, v]) => same(v, real[k]!));
}
