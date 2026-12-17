import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The integer conditions of Sections 5 and 6 (split endpoint theorem)

`Tuple c k s p q` collects the necessary conditions on the parameters of a minimal
counterexample that are proved in Lemmas 4.4, 5.2–5.4 and 6.1, in the notation of
Section 5 of the paper:

`a = k - 2c`, `m = k - s`, `D = k - 2s`, `e = k - p`, `g = e - s`, `j = p - c`,
`v = p - q`, `u = g - v`, `L = max 0 (c - e)`.

The tests are those of `verify_fstar_split.py`, together with `s - u ≤ 4` (for
`c ≥ 5`). The conclusion `p = c ∧ u = 0` is the equality configuration of
Lemma 6.2.
-/

namespace W199

structure Tuple (c k s p q : ℤ) : Prop where
  s1 : 1 ≤ s
  alo : -s ≤ k - 2 * c
  ahi : k - 2 * c ≤ 2 * s
  m3 : c + 3 ≤ k - s
  pc : c ≤ p
  pD : p ≤ k - 2 * s
  q1 : 1 ≤ q
  qp : q < p
  u0 : 0 ≤ (k - p - s) - (p - q)
  g2 : 2 ≤ k - p - s
  /-- Lemma 6.1 for `a ≥ 0`. -/
  apos : 0 ≤ k - 2 * c → c ≤ k - p ∧ 4 * (k - p) * (p - c) ≤ (k - 2 * c) ^ 2 ∧
    (k - 2 * s) * (k - c) ≤ k * (c - 1)
  /-- `(c+1) D ≥ c p + (c-2) v`. -/
  cap : c * p + (c - 2) * (p - q) ≤ (c + 1) * (k - 2 * s)
  /-- (2): `c p g ≤ p k + 2 c e v`. -/
  rows : c * p * (k - p - s) ≤ p * k + 2 * c * (k - p) * (p - q)
  /-- `s - u ≤ 4` for `c ≥ 5`. -/
  su : 5 ≤ c → s - ((k - p - s) - (p - q)) ≤ 4
  /-- (3) and (4), with the actual excess `E`. -/
  cross : ∃ E : ℤ, 0 ≤ E ∧
    E ≤ p - c * (k - p - s) + (k - p) * (2 * (p - q) + ((k - p - s) - (p - q))) ∧
    E ≤ (c + 1) * (k - 2 * s) + 2 * (p - q) + 2 * s * ((k - p - s) - (p - q)) - c * (k - s) ∧
    E ≤ (2 * (p - q) + ((k - p - s) - (p - q))) * (p - c) ∧
    (2 * (p - q) + ((k - p - s) - (p - q))) * (4 * (k - p) * (p - c) - (k - 2 * c) ^ 2) +
        4 * c * (k - p) * ((k - p - s) - (p - q)) ≤ 4 * max 0 (c - (k - p)) * E

end W199
