/**
 * @requires Number.isInteger(a) && -1000 <= a && a <= 1000
 * @requires Number.isInteger(b) && -1000 <= b && b <= 1000
 * @ensures result >= a && result >= b
 * @ensures result === a || result === b
 */
export function max(a: number, b: number): number {
  if (a < b) return b;
  return a;
}

/**
 * Damage never takes health below zero.
 *
 * @requires Number.isInteger(health) && 0 <= health && health <= 100
 * @requires Number.isInteger(damage) && 0 <= damage && damage <= 1000000
 * @ensures 0 <= result && result <= health
 * @ensures damage > health || result === health - damage
 */
export function healthAfterHit(health: number, damage: number): number {
  const left = health - damage;
  if (left < 0) {
    return 0;
  }
  return left;
}

/**
 * @requires Number.isInteger(age) && 0 <= age && age <= 150
 * @ensures result === (isOwner || (age >= 18 && !isBlocked))
 */
export function canOpen(age: number, isOwner: boolean, isBlocked: boolean): boolean {
  if (isOwner) return true;
  return isBlocked ? false : age >= 18;
}
