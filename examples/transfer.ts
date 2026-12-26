// A transfer between two accounts. The twin is transfer.rt.

export type Status = "active" | "frozen";

export interface Account {
  readonly id: number;
  readonly balance: number;
  readonly limit: number;
  readonly status: Status;
}

export type Outcome =
  | { readonly kind: "done"; readonly from: Account; readonly to: Account }
  | { readonly kind: "rejected"; readonly reason: "same-account" | "not-active" | "over-limit" | "insufficient" };

/**
 * The contract, in order: money is conserved; exactly amount is taken; the balance is never negative;
 * other fields are unchanged; only an allowed transfer is done; the reason for a refusal is always true.
 * In Rattle the type u32 bounds the fields, and in TS we have to require it.
 *
 * @requires Number.isInteger(from.id) && Number.isInteger(to.id)
 * @requires 0 <= from.id && from.id <= 4294967295 && 0 <= to.id && to.id <= 4294967295
 * @requires Number.isInteger(from.limit) && 0 <= from.limit && from.limit <= 4294967295
 * @requires Number.isInteger(to.limit) && 0 <= to.limit && to.limit <= 4294967295
 * @requires Number.isInteger(from.balance) && 0 <= from.balance && from.balance <= 1000000000
 * @requires Number.isInteger(to.balance) && 0 <= to.balance && to.balance <= 1000000000
 * @requires Number.isInteger(amount) && 1 <= amount && amount <= 1000000000
 * @ensures result.kind !== "done" || result.from.balance + result.to.balance === from.balance + to.balance
 * @ensures result.kind !== "done" || result.from.balance + amount === from.balance
 * @ensures result.kind !== "done" || 0 <= result.from.balance
 * @ensures result.kind !== "done" || (result.from.id === from.id && result.to.id === to.id)
 * @ensures result.kind !== "done" || (result.from.limit === from.limit && result.to.limit === to.limit)
 * @ensures result.kind !== "done" || (result.from.status === from.status && result.to.status === to.status)
 * @ensures result.kind !== "done" || (from.id !== to.id && amount <= from.limit)
 * @ensures result.kind !== "done" || (from.status === "active" && to.status === "active")
 * @ensures result.kind !== "rejected" || (
 *   result.reason === "same-account" ? from.id === to.id :
 *   result.reason === "not-active" ? from.status === "frozen" || to.status === "frozen" :
 *   result.reason === "over-limit" ? from.limit < amount :
 *   from.balance < amount)
 */
export function transfer(from: Account, to: Account, amount: number): Outcome {
  if (from.id === to.id) return { kind: "rejected", reason: "same-account" };
  if (from.status === "frozen") return { kind: "rejected", reason: "not-active" };
  if (to.status === "frozen") return { kind: "rejected", reason: "not-active" };
  if (amount > from.limit) return { kind: "rejected", reason: "over-limit" };
  if (amount > from.balance) return { kind: "rejected", reason: "insufficient" };
  return {
    kind: "done",
    from: { ...from, balance: from.balance - amount },
    to: { ...to, balance: to.balance + amount },
  };
}
