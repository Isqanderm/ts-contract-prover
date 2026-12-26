/**
 * Orders of 5000 cents or more ship free. Deliberate bug: > instead of >=.
 *
 * @requires Number.isInteger(order) && 0 <= order && order <= 65535
 * @ensures (order < 5000 && result === 499) || (5000 <= order && result === 0)
 */
export function shippingCents(order: number): number {
  return order > 5000 ? 0 : 499;
}
