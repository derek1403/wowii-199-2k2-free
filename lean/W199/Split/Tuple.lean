import W199.Split.Forest

/-!
# Lemmas 5.2–5.4 and 6.1: the forest parameters satisfy the integer conditions

Sections 5 and 6 of the paper. Notation: `k = |K|`, `m = |I|`, `s = k - m`,
`A = outer G F`, `B = K \ A`, `e = |A|`, `p = |B|`, `Q = layer G F 0`, `q = |Q|`,
`C = layer G F 1` (caps), `T = layer G F 2` (doubles), `t = |T|`, `h = P.length`.
-/

namespace W199.Split

open Finset
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {c : ℤ} {G : SplitGraph V} {x : V} {F P : List (Block V)}

/-! ## Integer part -/

/-- The linear relations between the forest parameters. -/
structure Rel (c k m e p q t h : ℤ) : Prop where
  h01 : h = 0 ∨ h = 1
  pk : p = k - e
  mc : m = q + 2 * (p - q + 1 - h) + t
  ec : e = (p - q + 1 - h) + t + (k - m + 1 - h)
  t0 : 0 ≤ t
  q1 : 1 ≤ q
  qp : q + 1 ≤ p
  s1 : 1 ≤ k - m
  e2 : 2 * (k - m + 1 - h) ≤ e
  cp : c ≤ p

section numeric
variable {k m e p q t h : ℤ}

theorem Rel.pD (R : Rel c k m e p q t h) : p ≤ k - 2 * (k - m) := by
  obtain ⟨h01, pk, mc, ec, t0, q1, qp, s1, e2, cp⟩ := R
  omega

theorem Rel.u0 (R : Rel c k m e p q t h) : 0 ≤ (k - p - (k - m)) - (p - q) := by
  obtain ⟨h01, pk, mc, ec, t0, q1, qp, s1, e2, cp⟩ := R
  omega

/-- `(c+1) D ≥ c p + (c-2) v` from the first inequality of (1). -/
theorem Rel.cap (R : Rel c k m e p q t h) (hc : 3 ≤ c)
    (ca : c * (m - t) ≤ (c + 1) * (k - 2 * (k - m + 1 - h)) + 2 * (p - q + 1 - h)) :
    c * p + (c - 2) * (p - q) ≤ (c + 1) * (k - 2 * (k - m)) := by
  obtain ⟨h01, pk, mc, ec, t0, q1, qp, s1, e2, cp⟩ := R
  have mt : m - t = q + 2 * (p - q + 1 - h) := by omega
  rw [mt] at ca
  rcases h01 with rfl | rfl <;> linarith

theorem Rel.rows (R : Rel c k m e p q t h)
    (rw' : p * c * m ≤ p * ((c + 1) * p + e) + 2 * c * e * (p - q)) :
    c * p * (k - p - (k - m)) ≤ p * k + 2 * c * (k - p) * (p - q) := by
  obtain ⟨h01, pk, mc, ec, t0, q1, qp, s1, e2, cp⟩ := R
  have he : e = k - p := by omega
  subst he
  linarith

/-- `a ≤ 2s` from the global distance count. -/
theorem Rel.ahi (R : Rel c k m e p q t h) (hc : 3 ≤ c)
    (H : 2 * m * (c * (k - c)) - 2 * max 0 (c - (k - m)) * (k + c * (k - m)) ≤
      c * k * (k - 1)) :
    k - 2 * c ≤ 2 * (k - m) := by
  obtain ⟨h01, pk, mc, ec, t0, q1, qp, s1, e2, cp⟩ := R
  by_contra hn
  push Not at hn
  have kpos : 0 < k := by omega
  have a0 : 0 ≤ k - 2 * c - 2 * (k - m) - 1 := by omega
  have h1 : 0 ≤ c * k * (k - 2 * c - 2 * (k - m) - 1) :=
    mul_nonneg (mul_nonneg (by omega) kpos.le) a0
  have cs : 0 < c * (k - m) := mul_pos (by omega) (by omega)
  rcases le_total (c - (k - m)) 0 with z | z
  · rw [max_eq_left z] at H
    have h2 : 0 < c * (k + c * (k - m)) := mul_pos (by omega) (by linarith)
    linarith
  · rw [max_eq_right z] at H
    have h2 : 0 < (k - m) * (k + c * (k - m)) := mul_pos (by omega) (by linarith)
    linarith

/-- `s - u ≤ 4` for `c ≥ 5`. -/
theorem Rel.su (R : Rel c k m e p q t h) (hc : 5 ≤ c)
    (ca : c * (m - t) ≤ (c + 1) * (k - 2 * (k - m + 1 - h)) + 2 * (p - q + 1 - h))
    (ahi : k - 2 * c ≤ 2 * (k - m)) :
    (k - m) - ((k - p - (k - m)) - (p - q)) ≤ 4 := by
  obtain ⟨h01, pk, mc, ec, t0, q1, qp, s1, e2, cp⟩ := R
  by_contra hn
  push Not at hn
  have mt : m - t = q + 2 * (p - q + 1 - h) := by omega
  rw [mt] at ca
  have key : (c - 1) * ((k - m) - ((k - p - (k - m)) - (p - q))) ≤ 4 * c - 1 := by
    rcases h01 with rfl | rfl <;> linarith
  have low : (c - 1) * 5 ≤ (c - 1) * ((k - m) - ((k - p - (k - m)) - (p - q))) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  linarith

/-- (3) and (4) in the form of `Tuple.cross`. -/
theorem Rel.cross (R : Rel c k m e p q t h) (hc : 3 ≤ c) (ahi : k - 2 * c ≤ 2 * (k - m))
    {X : ℤ} (X0 : 0 ≤ X)
    (X1 : X ≤ (c + 1) * p - c * q + (e - c) * (m - q))
    (X2 : X ≤ (c + 1) * (k - 2 * (k - m + 1 - h)) + 2 * (p - q + 1 - h) +
      2 * (k - m + 1 - h) * t - m * c)
    (X3 : X ≤ (m - q) * (p - c))
    (X4 : (m - q) * (4 * c * (k - c) - (e - p) ^ 2) ≤
      4 * max 0 (c - e) * X + 8 * c * e * (p - q)) :
    0 ≤ X ∧
    X ≤ p - c * (k - p - (k - m)) + (k - p) * (2 * (p - q) + ((k - p - (k - m)) - (p - q))) ∧
    X ≤ (c + 1) * (k - 2 * (k - m)) + 2 * (p - q) +
      2 * (k - m) * ((k - p - (k - m)) - (p - q)) - c * (k - (k - m)) ∧
    X ≤ (2 * (p - q) + ((k - p - (k - m)) - (p - q))) * (p - c) ∧
    (2 * (p - q) + ((k - p - (k - m)) - (p - q))) * (4 * (k - p) * (p - c) - (k - 2 * c) ^ 2) +
        4 * c * (k - p) * ((k - p - (k - m)) - (p - q)) ≤ 4 * max 0 (c - (k - p)) * X := by
  obtain ⟨h01, pk, mc, ec, t0, q1, qp, s1, e2, cp⟩ := R
  have he : e = k - p := by omega
  subst he
  have ht : t = m - q - 2 * (p - q + 1 - h) := by omega
  subst ht
  refine ⟨X0, by linarith, ?_, by linarith, by linarith⟩
  rcases h01 with rfl | rfl <;> linarith

/-- Section 4, second paragraph: for `a ≥ 0`, `e ≥ c` and `4ej ≤ a²`. -/
theorem Rel.apos (R : Rel c k m e p q t h) (hc : 3 ≤ c) (ahi : k - 2 * c ≤ 2 * (k - m))
    (g2 : 2 ≤ k - p - (k - m)) {X : ℤ}
    (X1 : X ≤ p - c * (k - p - (k - m)) +
      (k - p) * (2 * (p - q) + ((k - p - (k - m)) - (p - q))))
    (X4 : (2 * (p - q) + ((k - p - (k - m)) - (p - q))) *
        (4 * (k - p) * (p - c) - (k - 2 * c) ^ 2) +
        4 * c * (k - p) * ((k - p - (k - m)) - (p - q)) ≤ 4 * max 0 (c - (k - p)) * X)
    (a0 : 0 ≤ k - 2 * c) :
    c ≤ k - p ∧ 4 * (k - p) * (p - c) ≤ (k - 2 * c) ^ 2 := by
  obtain ⟨h01, pk, mc, ec, t0, q1, qp, s1, e2, cp⟩ := R
  have X1' : X ≤ p - c * (m - p) + (k - p) * (m - q) := by linarith
  have X4' : (m - q) * (4 * (k - p) * (p - c) - (k - 2 * c) ^ 2) +
      4 * (c * (k - p) * (m - 2 * p + q)) ≤ 4 * max 0 (c - (k - p)) * X := by linarith
  have t2 : 0 ≤ c * (k - p) * (m - 2 * p + q) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have ce : c ≤ k - p := by
    by_contra hn
    push Not at hn
    rw [max_eq_right (by omega)] at X4'
    have hX : (c - (k - p)) * X ≤ (c - (k - p)) * (p - c * (m - p) + (k - p) * (m - q)) :=
      mul_le_mul_of_nonneg_left X1' (by omega)
    have key : (m - q) * ((k - 2 * c) * (4 * (k - p) - (k - 2 * c))) +
        4 * (c * (k - p) * (m - 2 * p + q)) +
        4 * ((c - (k - p)) * (c * (m - p) - p)) ≤ 0 := by linarith
    have cg : 2 * c ≤ c * (m - p) := by
      have := mul_le_mul_of_nonneg_left (show 2 ≤ m - p by omega) (show 0 ≤ c by omega)
      linarith
    by_cases hp : p < c * (m - p)
    · have t3 : 0 < (c - (k - p)) * (c * (m - p) - p) := mul_pos (by omega) (by linarith)
      have t1 : 0 ≤ (m - q) * ((k - 2 * c) * (4 * (k - p) - (k - 2 * c))) :=
        mul_nonneg (by omega) (mul_nonneg a0 (by omega))
      linarith
    · push Not at hp
      have p2 : 2 * c ≤ p := by linarith
      have z : c * (m - p) - p = 0 := by
        have : p ≤ 2 * c := by omega
        linarith
      have t3 : (c - (k - p)) * (c * (m - p) - p) = 0 := by rw [z, mul_zero]
      have t1 : 0 < (m - q) * ((k - 2 * c) * (4 * (k - p) - (k - 2 * c))) :=
        mul_pos (by omega) (mul_pos (by omega) (by omega))
      linarith
  refine ⟨ce, ?_⟩
  rw [max_eq_left (by omega)] at X4'
  by_contra hn
  push Not at hn
  have t1 : 0 < (m - q) * (4 * (k - p) * (p - c) - (k - 2 * c) ^ 2) :=
    mul_pos (by omega) (by linarith)
  linarith

end numeric

/-! ## Counting lemmas in the split graph -/

section graph
variable {A B Q E C T : Finset V}

/-- Global distance count with all degrees in `[c, m]` (start of Section 3). -/
theorem plot_low (s : ClassF G c) (du : ∀ i ∈ G.I, deg G G.K i ≤ num G.I) :
    2 * num G.I * (c * (num G.K - c)) -
      2 * max 0 (c - (num G.K - num G.I)) * (num G.K + c * (num G.K - num G.I))
      ≤ c * num G.K * (num G.K - 1) := by
  have point : ∀ i ∈ G.I, c * (num G.K - c) -
      max 0 (c - (num G.K - num G.I)) * (deg G G.K i - c) ≤
      deg G G.K i * (num G.K - deg G G.K i) := by
    intro i hi
    have a := du i hi
    have b := degree_lower s hi
    have l : c - (num G.K - num G.I) ≤ max 0 (c - (num G.K - num G.I)) := le_max_right _ _
    linarith only [mul_nonneg (sub_nonneg.mpr b)
      (show 0 ≤ num G.K - c - deg G G.K i + max 0 (c - (num G.K - num G.I)) by linarith)]
  have a := sum_le_sum point
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at a
  have b := mul_le_mul_of_nonneg_left (excess_sum s (Subset.refl G.I))
    (show 0 ≤ max 0 (c - (num G.K - num G.I)) from le_max_left _ _)
  change num G.I * _ - _ ≤ _ at a
  linarith only [a, b, plot_sum s]

/-- Global distance count with all degrees in `[c, k - c]` (Section 4). -/
theorem plot_mid (s : ClassF G c) (du : ∀ i ∈ G.I, deg G G.K i ≤ num G.K - c) :
    2 * num G.I * (c * (num G.K - c)) ≤ c * num G.K * (num G.K - 1) := by
  have point : ∀ i ∈ G.I, c * (num G.K - c) ≤ deg G G.K i * (num G.K - deg G G.K i) := by
    intro i hi
    linarith only [mul_nonneg (sub_nonneg.mpr (degree_lower s hi)) (sub_nonneg.mpr (du i hi))]
  have a := lower point
  linarith only [a, plot_sum s]

/-- Second inequality of (1): the total degree. -/
theorem degree_total (s : ClassF G c) (ek : E ⊆ G.K) (ci : C ⊆ G.I) (ti : T ⊆ G.I)
    (ends : ∀ i ∈ G.I, i ∉ T → deg G E i ≤ if i ∈ C then 1 else 0) :
    ∑ i ∈ G.I, deg G G.K i ≤ (c + 1) * (num G.K - num E) + num C + num E * num T := by
  have a : (∑ i ∈ G.I \ T, deg G E i) ≤ num C := by
    have b := sum_le_sum (s := G.I \ T) (f := deg G E)
      (g := fun i => if i ∈ C then (1 : ℤ) else 0)
      (fun i hi => ends i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
    rw [sum_boole, filter_mem_eq_inter] at b
    exact b.trans (Int.ofNat_le.mpr (card_le_card inter_subset_right))
  have dd : ∀ i ∈ T, deg G E i ≤ num E := by
    intro i _
    rw [deg_card]
    exact Int.ofNat_le.mpr (card_filter_le _ _)
  have b := bound (S := G.K \ E) (f := row G G.I) (c := c + 1)
    (fun u h => row_upper s (mem_sdiff.mp h).1)
  rw [num_sub ek] at b
  have e1 := sum_sdiff (f := row G G.I) ek
  have e2 := sum_rows G G.K G.I
  have e3 := sum_rows G E G.I
  linarith only [a, bound dd, b, e1, e2, e3, sum_sdiff (f := deg G E) ti]

/-- First bound of (3). -/
theorem excess1 (s : ClassF G c) (d : Cut G A B Q) :
    (∑ i ∈ G.I \ Q, (deg G G.K i - c)) ≤
      (c + 1) * num B - c * num Q + (num A - c) * (num G.I - num Q) := by
  have h1 : ∑ i ∈ G.I \ Q, deg G A i ≤ num (G.I \ Q) * num A :=
    bound (fun i _ => by rw [deg_card]; exact Int.ofNat_le.mpr (card_filter_le _ _))
  rw [num_sub d.qi] at h1
  have h2 : ∑ i ∈ G.I, deg G B i ≤ num B * (c + 1) := by
    rw [sum_rows]
    exact bound fun u hu => row_upper s (d.bsub hu)
  have h3 : num Q * c ≤ ∑ i ∈ Q, deg G B i :=
    lower fun i hi => by rw [(d.onQ hi).2]; exact degree_lower s (d.qi hi)
  have h4 := sum_sdiff (f := deg G B) d.qi
  have h5 : ∀ i ∈ G.I \ Q, deg G G.K i - c = deg G B i + deg G A i - c :=
    fun i _ => by rw [d.split i]
  rw [sum_congr rfl h5, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    show ((G.I \ Q).card : ℤ) = num G.I - num Q from num_sub d.qi]
  linarith only [h1, h2, h3, h4]

/-- (4) before rearrangement: the cross-distance count with loss `max 0 (c - e)`,
using `d(y) ≤ p` for all points. -/
theorem cross' (s : ClassF G c) (d : Cut G A B Q)
    (du : ∀ i ∈ G.I, deg G G.K i ≤ num B) :
    (num G.I - num Q) * (4 * c * (num G.K - c) - (num A - num B) ^ 2) ≤
    4 * max 0 (c - num A) * (∑ i ∈ G.I \ Q, (deg G G.K i - c)) +
      8 * c * num A * (num B - num Q) := by
  have an : 0 ≤ num A := by unfold num; omega
  have all : (∑ i ∈ G.I, sep G A B i) ≤ num B * (num A * c) := by
    unfold sep
    rw [← pair_count]
    exact bound fun u hu => bound fun v hv => diff_upper s (d.bsub hu) (d.ak hv)
  have q := lower (S := Q) (f := sep G A B) (c := num A * c) (by
    intro i h
    unfold sep
    rw [(d.onQ h).1, (d.onQ h).2]
    simpa using mul_le_mul_of_nonneg_left (degree_lower s (d.qi h)) an)
  have w : num G.K = num B + num A := by rw [d.bk, num_sub d.ak]; omega
  have point : ∀ i ∈ G.I \ Q,
      4 * c * (num G.K - c) - (num A - num B) ^ 2 -
        4 * max 0 (c - num A) * (deg G G.K i - c) ≤ 8 * sep G A B i := by
    intro i hi
    have a := du i (mem_sdiff.mp hi).1
    have b := degree_lower s (mem_sdiff.mp hi).1
    have l : c - num A ≤ max 0 (c - num A) := le_max_right _ _
    have z : c * (num G.K - c) - max 0 (c - num A) * (deg G G.K i - c) ≤
        deg G G.K i * (num G.K - deg G G.K i) := by
      linarith only [mul_nonneg (sub_nonneg.mpr b)
        (show 0 ≤ num G.K - c - deg G G.K i + max 0 (c - num A) by linarith)]
    have sq := sq_nonneg (2 * deg G B i - 2 * deg G A i + num A - num B)
    unfold sep
    rw [w, ← d.split i] at z ⊢
    linarith only [sq, z]
  have a := sum_le_sum point
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum] at a
  rw [show ((G.I \ Q).card : ℤ) = num G.I - num Q from num_sub d.qi] at a
  linarith only [a, all, q, sum_sdiff (f := sep G A B) d.qi]

/-- The case `g = 1` of Section 4: if `A` consists of two rows and each of the two
points outside `Q` sees exactly one of them, then every `B` row has at most `c - 1`
points of `Q`. -/
theorem g_one_bound (s : ClassF G c) (d : Cut G A B Q)
    (one : ∀ i ∈ G.I, i ∉ Q → deg G A i = 1) (hA : num A = 2)
    (hm : num G.I - num Q = 2) :
    num Q * c ≤ num B * (c - 1) := by
  have qr : num Q * c ≤ ∑ u ∈ B, row G Q u := by
    rw [← sum_rows]
    exact lower fun i hi => by rw [(d.onQ hi).2]; exact degree_lower s (d.qi hi)
  refine qr.trans (bound fun u hu => ?_)
  have up : ∑ v ∈ A, ∑ i ∈ G.I, diff G u v i ≤ num A * c :=
    bound fun v hv => diff_upper s (d.bsub hu) (d.ak hv)
  rw [sum_comm, hA] at up
  have low : ∑ i ∈ G.I, (2 * (if i ∈ Q then bit G u i else 0) +
      (1 - if i ∈ Q then (1 : ℤ) else 0)) ≤ ∑ i ∈ G.I, ∑ v ∈ A, diff G u v i := by
    refine sum_le_sum fun i hi => ?_
    have e : ∑ v ∈ A, diff G u v i =
        num A * bit G u i + deg G A i - 2 * bit G u i * deg G A i := by
      simp only [diff, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        deg, num]
    rw [e, hA]
    by_cases h : i ∈ Q
    · rw [if_pos h, if_pos h, (d.onQ h).1]
      linarith
    · rw [if_neg h, if_neg h, one i hi h]
      rcases bit01 G u i with z | z <;> rw [z] <;> norm_num
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr d.qi,
    sum_sub_distrib, sum_const, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr d.qi,
    nsmul_eq_mul, mul_one] at low
  unfold row
  unfold num at hm
  linarith only [low, up, hm]

end graph

/-! ## Forest part -/

theorem layer_cases (old : Legal G x (F ++ P)) (y : V) :
    mass y (mark G F) F = 0 ∨ mass y (mark G F) F = 1 ∨ mass y (mark G F) F = 2 := by
  by_cases m : pt y ∈ flat F
  · exact slot_cases old m
  · exact Or.inl (mass_absent (fun B b => old.1 B (List.mem_append_left P b)) m)

/-- The basic facts about the forest of a minimal counterexample (Section 2). -/
structure Core (c : ℤ) (G : SplitGraph V) (x : V) (F P : List (Block V)) : Prop where
  s : ClassF G c
  nt : ¬KTrace G
  old : Legal G x (F ++ P)
  pr : Protected G x P
  ct : Cut G (outer G F) (G.K \ outer G F) (layer G F 0)
  rel : Rel c (num G.K) (num G.I) (num (outer G F)) (num (G.K \ outer G F))
    (num (layer G F 0)) (num (layer G F 2)) (P.length : ℤ)
  cn : num (layer G F 1) =
    2 * (num (G.K \ outer G F) - num (layer G F 0) + 1 - (P.length : ℤ))
  ee : num (endRows G F) = 2 * (num G.K - num G.I + 1 - (P.length : ℤ))
  dmax : ∀ i ∈ G.I, deg G G.K i ≤ num (G.K \ outer G F)

theorem core (d : Data c G x F P) : Core c G x F P := by
  have s := d.mi.1
  have nt := d.mi.2.1
  have old := d.old
  have pr := d.pr
  have ct : Cut G (outer G F) (G.K \ outer G F) (layer G F 0) := cut_data old pr nt
  have all := full d.mi old pr d.opt
  have ee := end_card old pr nt all
  have fl : (P.length : ℤ) = 0 ∨ (P.length : ℤ) = 1 := by
    rcases pr with ⟨a, _⟩ | ⟨D, a, _⟩ <;> simp [a]
  have pk := num_sub ct.ak
  have cts := counts old pr nt
  dsimp only at cts
  rw [← layer_num, ← layer_num, ← layer_num, ← outer_num] at cts
  obtain ⟨_, fr, cn, mc, ec⟩ := cts
  have ea : num (endRows G F) ≤ num (outer G F) :=
    Int.ofNat_le.mpr (card_le_card end_sub)
  have qi : x ∈ layer G F 0 := x_layer old pr nt
  have q1 : 1 ≤ num (layer G F 0) := by
    have a := card_pos.mpr (show (layer G F 0).Nonempty from ⟨_, qi⟩)
    unfold num; omega
  have qp' : (layer G F 0).card + 1 ≤ (G.K \ outer G F).card :=
    (s.hall (layer G F 0) ct.qi ⟨x, qi⟩).trans (card_le_card (fun u hu => by
      obtain ⟨uk, y, yq, e⟩ := mem_filter.mp hu
      exact base_neighbors ct yq (mem_filter.mpr ⟨uk, e⟩)))
  have qp : num (layer G F 0) + 1 ≤ num (G.K \ outer G F) := by unfold num; omega
  have s1' : G.I.card + 1 ≤ G.K.card :=
    (s.hall G.I (Subset.refl _) ⟨x, d.xi⟩).trans (card_filter_le _ _)
  have s1 : 1 ≤ num G.K - num G.I := by unfold num; omega
  have cp : c ≤ num (G.K \ outer G F) := by
    have z := s.deg x d.xi
    have b := card_le_card (base_neighbors ct qi)
    unfold num; omega
  have t0 : 0 ≤ num (layer G F 2) := by unfold num; omega
  have dmax : ∀ i ∈ G.I, deg G G.K i ≤ num (G.K \ outer G F) := by
    intro i hi
    refine (d.xmax i hi).trans ?_
    rw [← (ct.onQ qi).2, deg_card]
    exact Int.ofNat_le.mpr (card_filter_le _ _)
  refine ⟨s, nt, old, pr, ct, ⟨fl, pk, ?_, ?_, t0, q1, qp, s1, ?_, cp⟩, ?_, ?_, dmax⟩
  all_goals (unfold num at *; omega)

/-- (1): the two end counts. -/
theorem Core.caps (K : Core c G x F P) :
    c * (num G.I - num (layer G F 2)) ≤
      (c + 1) * (num G.K - num (endRows G F)) + num (layer G F 1) ∧
    ∑ i ∈ G.I, deg G G.K i ≤ (c + 1) * (num G.K - num (endRows G F)) + num (layer G F 1) +
      num (endRows G F) * num (layer G F 2) := by
  have ek : endRows G F ⊆ G.K := end_sub.trans K.ct.ak
  have ci : layer G F 1 ⊆ G.I := filter_subset _ _
  have ti : layer G F 2 ⊆ G.I := filter_subset _ _
  exact ⟨(cap_all K.s ek ci ti (cap_total_edges K.old K.pr K.nt)).1,
    degree_total K.s ek ci ti (cap_total_edges K.old K.pr K.nt)⟩

theorem Core.cap1 (K : Core c G x F P) :
    c * (num G.I - num (layer G F 2)) ≤
      (c + 1) * (num G.K - 2 * (num G.K - num G.I + 1 - (P.length : ℤ))) +
      2 * (num (G.K \ outer G F) - num (layer G F 0) + 1 - (P.length : ℤ)) := by
  have a := K.caps.1
  rwa [K.ee, K.cn] at a

/-! ## The fields of `Tuple` -/

theorem field_ahi (K : Core c G x F P) (hc : 3 ≤ c) :
    num G.K - 2 * c ≤ 2 * (num G.K - num G.I) := by
  have pD := K.rel.pD
  have s1 := K.rel.s1
  exact K.rel.ahi hc (plot_low K.s (fun i hi => (K.dmax i hi).trans (by linarith)))

theorem field_cap (K : Core c G x F P) (hc : 3 ≤ c) :
    c * num (G.K \ outer G F) + (c - 2) * (num (G.K \ outer G F) - num (layer G F 0)) ≤
      (c + 1) * (num G.K - 2 * (num G.K - num G.I)) :=
  K.rel.cap hc K.cap1

theorem field_rows (K : Core c G x F P) :
    c * num (G.K \ outer G F) * (num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) ≤
      num (G.K \ outer G F) * num G.K +
        2 * c * (num G.K - num (G.K \ outer G F)) *
          (num (G.K \ outer G F) - num (layer G F 0)) :=
  K.rel.rows (rows K.s K.ct)

theorem field_su (K : Core c G x F P) (hc : 3 ≤ c) (h5 : 5 ≤ c) :
    (num G.K - num G.I) - ((num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) -
      (num (G.K \ outer G F) - num (layer G F 0))) ≤ 4 :=
  K.rel.su h5 K.cap1 (field_ahi K hc)

theorem field_cross (K : Core c G x F P) (hc : 3 ≤ c) :
    ∃ X : ℤ, 0 ≤ X ∧
    X ≤ num (G.K \ outer G F) - c * (num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) +
      (num G.K - num (G.K \ outer G F)) * (2 * (num (G.K \ outer G F) - num (layer G F 0)) +
        ((num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) -
          (num (G.K \ outer G F) - num (layer G F 0)))) ∧
    X ≤ (c + 1) * (num G.K - 2 * (num G.K - num G.I)) +
      2 * (num (G.K \ outer G F) - num (layer G F 0)) +
      2 * (num G.K - num G.I) * ((num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) -
        (num (G.K \ outer G F) - num (layer G F 0))) - c * (num G.K - (num G.K - num G.I)) ∧
    X ≤ (2 * (num (G.K \ outer G F) - num (layer G F 0)) +
      ((num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) -
        (num (G.K \ outer G F) - num (layer G F 0)))) * (num (G.K \ outer G F) - c) ∧
    (2 * (num (G.K \ outer G F) - num (layer G F 0)) +
      ((num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) -
        (num (G.K \ outer G F) - num (layer G F 0)))) *
      (4 * (num G.K - num (G.K \ outer G F)) * (num (G.K \ outer G F) - c) -
        (num G.K - 2 * c) ^ 2) +
      4 * c * (num G.K - num (G.K \ outer G F)) *
        ((num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) -
          (num (G.K \ outer G F) - num (layer G F 0))) ≤
      4 * max 0 (c - (num G.K - num (G.K \ outer G F))) * X := by
  refine ⟨∑ i ∈ G.I \ layer G F 0, (deg G G.K i - c), ?_⟩
  have X0 : 0 ≤ ∑ i ∈ G.I \ layer G F 0, (deg G G.K i - c) :=
    sum_nonneg fun i hi => sub_nonneg.mpr (degree_lower K.s (mem_sdiff.mp hi).1)
  have X1 := excess1 K.s K.ct
  have X2 : ∑ i ∈ G.I \ layer G F 0, (deg G G.K i - c) ≤
      (c + 1) * (num G.K - 2 * (num G.K - num G.I + 1 - (P.length : ℤ))) +
      2 * (num (G.K \ outer G F) - num (layer G F 0) + 1 - (P.length : ℤ)) +
      2 * (num G.K - num G.I + 1 - (P.length : ℤ)) * num (layer G F 2) - num G.I * c := by
    have a := sum_le_sum_of_subset_of_nonneg (sdiff_subset : G.I \ layer G F 0 ⊆ G.I)
      (f := fun i => deg G G.K i - c) (fun i hi _ => sub_nonneg.mpr (degree_lower K.s hi))
    have a' : ∑ i ∈ G.I, (deg G G.K i - c) = ∑ i ∈ G.I, deg G G.K i - num G.I * c := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      rfl
    have b := K.caps.2
    rw [K.ee, K.cn] at b
    linarith only [a, a', b]
  have X3 : ∑ i ∈ G.I \ layer G F 0, (deg G G.K i - c) ≤
      (num G.I - num (layer G F 0)) * (num (G.K \ outer G F) - c) := by
    have a := bound (S := G.I \ layer G F 0) (f := fun i => deg G G.K i - c)
      (c := num (G.K \ outer G F) - c)
      (fun i hi => sub_le_sub_right (K.dmax i (mem_sdiff.mp hi).1) c)
    rwa [num_sub K.ct.qi] at a
  have X4 := cross' K.s K.ct K.dmax
  exact K.rel.cross hc (field_ahi K hc) X0 X1 X2 X3 X4

theorem field_g2 (K : Core c G x F P) (hc : 3 ≤ c) (hm : c + 3 ≤ num G.I) :
    2 ≤ num G.K - num (G.K \ outer G F) - (num G.K - num G.I) := by
  by_contra hn
  push Not at hn
  obtain ⟨h01, pk, mc, ec, t0, q1, qp, s1, e2, cp⟩ := K.rel
  have ee := K.ee
  have ea : num (endRows G F) ≤ num (outer G F) :=
    Int.ofNat_le.mpr (card_le_card end_sub)
  have ht : num (layer G F 2) = 0 := by omega
  have hmq : num G.I - num (layer G F 0) = 2 := by omega
  have hA : num (outer G F) = 2 := by omega
  have hE : num (endRows G F) = 2 := by omega
  have EA : endRows G F = outer G F :=
    eq_of_subset_of_card_le end_sub (by unfold num at hA hE; omega)
  have one : ∀ i ∈ G.I, i ∉ layer G F 0 → deg G (outer G F) i = 1 := by
    intro i hi nq
    have m1 : mass i (mark G F) F = 1 := by
      rcases layer_cases K.old i with z | z | z
      · exact (nq (mem_filter.mpr ⟨hi, z⟩)).elim
      · exact z
      · have i2 : i ∈ layer G F 2 := mem_filter.mpr ⟨hi, z⟩
        have := card_pos.mpr ⟨i, i2⟩
        unfold num at ht; omega
    have up := cap_row K.old m1
    rw [EA] at up
    have nf : ¬ OutFree G F i := fun f => by
      have := (outside_zero_iff K.old K.pr K.nt hi).mpr f
      omega
    unfold OutFree at nf
    push Not at nf
    obtain ⟨v, ov, sv⟩ := nf
    have vk := clique_of_outside K.old K.pr K.nt ov
    have vA : v ∈ outer G F := by classical exact mem_filter.mpr ⟨vk, ov⟩
    have lowr : 1 ≤ deg G (outer G F) i := by
      rw [deg_card]
      have : 0 < ((outer G F).filter (fun u => G.edge i u)).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨vA, sv⟩⟩
      unfold num; omega
    omega
  have b := g_one_bound K.s K.ct one hA hmq
  have hq : num (layer G F 0) = num (G.K \ outer G F) - 1 := by omega
  rw [hq] at b
  have : num G.I ≤ num (G.K \ outer G F) + 1 := by omega
  linarith

theorem field_apos (K : Core c G x F P) (hc : 3 ≤ c) (hm : c + 3 ≤ num G.I)
    (a0 : 0 ≤ num G.K - 2 * c) :
    c ≤ num G.K - num (G.K \ outer G F) ∧
    4 * (num G.K - num (G.K \ outer G F)) * (num (G.K \ outer G F) - c) ≤
      (num G.K - 2 * c) ^ 2 ∧
    (num G.K - 2 * (num G.K - num G.I)) * (num G.K - c) ≤ num G.K * (c - 1) := by
  obtain ⟨X, X0, X1, X2, X3, X4⟩ := field_cross K hc
  obtain ⟨ce, sq⟩ := K.rel.apos hc (field_ahi K hc) (field_g2 K hc hm) X1 X4 a0
  refine ⟨ce, sq, ?_⟩
  have du : ∀ i ∈ G.I, deg G G.K i ≤ num G.K - c :=
    fun i hi => (K.dmax i hi).trans (by linarith)
  have pm := plot_mid K.s du
  have h1 : c * (2 * num G.I * (num G.K - c)) ≤ c * (num G.K * (num G.K - 1)) := by
    linarith
  have h2 := le_of_mul_le_mul_left h1 (by omega : 0 < c)
  linarith

theorem tuple_of_data' (hc : 3 ≤ c) (d : Data c G x F P) (hm : c + 3 ≤ num G.I)
    (ha : -(num G.K - num G.I) ≤ num G.K - 2 * c) :
    Tuple c (num G.K) (num G.K - num G.I) (num (G.K \ outer G F)) (num (layer G F 0)) := by
  have K := core d
  have R := K.rel
  exact
    { s1 := R.s1
      alo := ha
      ahi := field_ahi K hc
      m3 := by linarith
      pc := R.cp
      pD := R.pD
      q1 := R.q1
      qp := by have := R.qp; omega
      u0 := R.u0
      g2 := field_g2 K hc hm
      apos := field_apos K hc hm
      cap := field_cap K hc
      rows := field_rows K
      su := field_su K hc
      cross := field_cross K hc }

end W199.Split
