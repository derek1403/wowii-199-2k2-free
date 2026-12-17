import W199.Split.Numeric
import Mathlib.Tactic.Linarith

/-!
# Computational Fact 6.3: the range `3 ≤ c ≤ 31`

A kernel-checked boolean sweep reproducing `verify_fstar_split.py`.
-/

namespace W199
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def sweep (lo hi : ℤ) (f : ℤ → Bool) : Bool :=
  (List.range (hi+1-lo).toNat).all fun i => f (lo + i)

private theorem take_at {lo hi i : ℤ} {f : ℤ → Bool} (h : sweep lo hi f = true)
    (l : lo ≤ i) (u : i ≤ hi) : f i = true := by
  have t := List.all_eq_true.mp h (i-lo).toNat (List.mem_range.mpr (by omega))
  change f (lo + ↑(i-lo).toNat) = true at t
  rwa [show lo + ↑(i-lo).toNat = i by omega] at t

private theorem of_ite {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then b else true) = true) (hP : P) : b = true := by
  rwa [if_pos hP] at h

/-- The innermost test: the `q`-level conditions force the equality configuration. -/
def inner (c k s p q : ℤ) : Bool :=
  decide (c * p + (c - 2) * (p - q) ≤ (c + 1) * (k - 2 * s) →
    c * p * (k - p - s) ≤ p * k + 2 * c * (k - p) * (p - q) →
    0 ≤ min (min (p - c * (k - p - s) + (k - p) * (2 * (p - q) + ((k - p - s) - (p - q))))
        ((c + 1) * (k - 2 * s) + 2 * (p - q) + 2 * s * ((k - p - s) - (p - q)) - c * (k - s)))
        ((2 * (p - q) + ((k - p - s) - (p - q))) * (p - c)) →
    (2 * (p - q) + ((k - p - s) - (p - q))) *
        (4 * (k - p) * (p - c) - (k - 2 * c) * (k - 2 * c)) +
        4 * c * (k - p) * ((k - p - s) - (p - q)) ≤
      4 * max 0 (c - (k - p)) *
        min (min (p - c * (k - p - s) + (k - p) * (2 * (p - q) + ((k - p - s) - (p - q))))
        ((c + 1) * (k - 2 * s) + 2 * (p - q) + 2 * s * ((k - p - s) - (p - q)) - c * (k - s)))
        ((2 * (p - q) + ((k - p - s) - (p - q))) * (p - c)) →
    (p = c ∧ (k - p - s) - (p - q) = 0))

def checkC (c : ℤ) : Bool :=
  sweep (c + 4) (c * c) fun k =>
  sweep (max 1 (max (2 * c - k) ((k - 2 * c + 1) / 2))) ((k - c) / 2) fun s =>
  if c + 3 ≤ k - s ∧ (0 ≤ k - 2 * c → (k - 2 * s) * (k - c) ≤ k * (c - 1)) then
    sweep c (k - 2 * s) fun p =>
    if 2 ≤ k - p - s ∧ (0 ≤ k - 2 * c → c ≤ k - p ∧
        4 * (k - p) * (p - c) ≤ (k - 2 * c) * (k - 2 * c)) then
      sweep (max 1 (2 * p - (k - s))) (p - 1) fun q => inner c k s p q
    else true
  else true

private theorem inner_sound {c k s p q : ℤ} (h : inner c k s p q = true)
    (T : Tuple c k s p q) : p = c ∧ (k - p - s) - (p - q) = 0 := by
  obtain ⟨E, hE0, h1, h2, h3, h4⟩ := T.cross
  have hEF := le_min (le_min h1 h2) h3
  have hF0 := le_trans hE0 hEF
  have hL : (0:ℤ) ≤ 4 * max 0 (c - (k - p)) := mul_nonneg (by norm_num) (le_max_left _ _)
  have hF4 := le_trans h4 (mul_le_mul_of_nonneg_left hEF hL)
  rw [pow_two] at hF4
  exact of_decide_eq_true h T.cap T.rows hF0 hF4

private theorem sound {c k s p q : ℤ} (hc : 3 ≤ c) (h : checkC c = true)
    (T : Tuple c k s p q) : p = c ∧ (k - p - s) - (p - q) = 0 := by
  have s1 := T.s1
  have alo := T.alo
  have ahi := T.ahi
  have m3 := T.m3
  have pc := T.pc
  have pD := T.pD
  have q1 := T.q1
  have qp := T.qp
  have u0 := T.u0
  have kc : k ≤ c * c := by
    by_cases ha : 0 ≤ k - 2 * c
    · have h3 := (T.apos ha).2.2
      have h4 : c * (k - c) ≤ (k - 2 * s) * (k - c) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith
    · nlinarith
  have ok := take_at (take_at h (by omega : c + 4 ≤ k) kc)
    (by omega : max 1 (max (2 * c - k) ((k - 2 * c + 1) / 2)) ≤ s) (by omega : s ≤ (k - c) / 2)
  have ok2 := take_at (of_ite ok ⟨m3, fun ha => (T.apos ha).2.2⟩) pc pD
  have ok3 := of_ite ok2 ⟨T.g2, fun ha => ⟨(T.apos ha).1, by
    have := (T.apos ha).2.1
    rwa [pow_two] at this⟩⟩
  exact inner_sound (take_at ok3 (by omega : max 1 (2 * p - (k - s)) ≤ q) (by omega)) T

private theorem checked1 : sweep 3 15 checkC = true := by decide +kernel
private theorem checked2 : sweep 16 23 checkC = true := by decide +kernel
private theorem checked3 : sweep 24 27 checkC = true := by decide +kernel
private theorem checked4 : sweep 28 31 checkC = true := by decide +kernel

/-- Computational Fact 6.3: the range `3 ≤ c ≤ 31`. -/
theorem tuple_small' {c k s p q : ℤ} (hc : 3 ≤ c) (hc' : c ≤ 31) (T : Tuple c k s p q) :
    p = c ∧ (k - p - s) - (p - q) = 0 := by
  by_cases h1 : c ≤ 15
  · exact sound hc (take_at checked1 hc h1) T
  by_cases h2 : c ≤ 23
  · exact sound hc (take_at checked2 (by omega) h2) T
  by_cases h3 : c ≤ 27
  · exact sound hc (take_at checked3 (by omega) h3) T
  · exact sound hc (take_at checked4 (by omega) hc') T

end W199

#print axioms W199.tuple_small'
