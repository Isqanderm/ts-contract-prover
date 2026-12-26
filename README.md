# ts-contract-prover

A small experiment: write a contract next to a TypeScript function, and either get a proof that it holds for
**every** allowed input, or get an input that breaks it.

<img src="media/demo.gif" width="480" alt="A test passes, but the prover finds a transfer to a frozen account. After the fix, the contract is proved.">

```console
$ npm run prove -- examples/transfer-bug.ts
✗ transfer (examples/transfer-bug.ts:42): contract violated
  violated @ensures: result.kind !== "done" || (from.status === "active" && to.status === "active")
  from = { id: 0, balance: 1, limit: 1, status: "active" }
  to = { id: 1, balance: 0, limit: 0, status: "frozen" }
  amount = 1
  result = { kind: "done", ... }
```

The function forgot to check that the recipient's account is frozen. No test had to guess that case.

## Try it

You need Node 22.18+ and [Z3](https://github.com/Z3Prover/z3) (`brew install z3`, or `pip install z3-solver`).

```sh
npm install
npm run prove -- examples/transfer.ts             # proved
npm run prove -- examples/transfer-bug.ts         # counterexample
npm run prove -- --show-smt examples/shipping.ts  # print the formulas
npm test
```

## A contract

```ts
/**
 * @requires Number.isInteger(order) && 0 <= order && order <= 65535
 * @ensures (order < 5000 && result === 499) || (5000 <= order && result === 0)
 */
export function shippingCents(order: number): number {
  return order >= 5000 ? 0 : 499;
}
```

`@requires` is what the caller promises, and `@ensures` is what the function promises back.

## How it works

1. The TypeScript compiler parses and type-checks the file.
2. The function and its contract become formulas. An object becomes one variable per field.
3. Z3 looks for an input that meets `@requires` and breaks `@ensures`. If none exists, the contract is proved.
4. A counterexample to `@ensures` is replayed on real JavaScript before it is reported.

It also proves that arithmetic stays within safe integers, and it refuses a `@requires` that no input can meet.
If Z3 gives no answer, the result is "not proved", never "proved".

## A second opinion from AnTT

By default you trust Z3 when it says that no counterexample exists. With `--antt`, every such answer is
also turned into a theorem in [AnTT](https://github.com/anthropics/rattle), the proof language behind Rattle.
AnTT builds a proof and its kernel checks it:

```sh
export ANTT_HOME=/path/to/rattle/antt   # built with: cargo build --release -p antt
npm run prove -- --antt examples/transfer.ts
```

Z3 still looks for counterexamples; AnTT only confirms that there are none. If AnTT finds no proof, the result
is "not proved". You still trust the translation from TypeScript, and AnTT itself with its built-in natural numbers.
The check that `@requires` can be met at all relies on Z3 alone. CI doesn't build AnTT, so its tests run only
where `ANTT_HOME` is set.

## What it supports

- integers, `boolean`, string literals (`"active" | "frozen"`)
- objects with required fields, and unions of objects with a tag field (`kind`)
- `const`, `if/else`, `return`, `?:`, `&&`, `||`, `!`, `===`, `!==`, comparisons, `+`, `-`, `*`
- reading a field, object literals, `{ ...a, field: x }`

Anything else is refused with a line number: arrays, loops, calls, mutation, `null`, optional fields, classes, `switch`.

Exit codes: 0 when everything is proved, 1 when a contract is violated or not proved, 2 when something is unsupported or fails.

## What a proof does not tell you

- **Only the written contract is proved.** A weak or wrong contract lets bugs through.
- **`@requires` is not checked at run time.** Validate outside data before it reaches the function.
- **You trust this tool.** The translation in `src/translate.ts` and `src/values.ts` is tested against real JavaScript,
  not proved. You also trust Z3, the TypeScript compiler, the JavaScript engine, and that objects match their types
  and have no getters or proxies.
- **The transfer is a pure function in memory.** Databases, concurrent transfers and crashes halfway are out of scope.

This is a demo, not something to rely on in production.

## Background

The idea is not new: Dafny, Frama-C, SPARK, Verus and others do this for real. This demo was inspired by
[Rattle](https://github.com/anthropics/rattle), a research language with contracts built in. The `.rt` files in
`examples/` are Rattle twins of the TypeScript ones. This project is not affiliated with Rattle or its authors.

## License

[MIT](LICENSE)
