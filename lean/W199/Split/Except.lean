import W199.Split.Forest
import W199.Split.Closure

/-!
# Excluding the equality configuration `j = u = 0` (Lemma 6.2)

* `cap_count`: the end count `n (q + s - 2) ≤ q - 1`.
* `except_struct`: the forest data force `q = s = 1`, `k = 2c`, `m = 2c - 1`,
  `N(x) = B` and a row `b ∈ B` with `R_b = {x}`.
* `hadamard_false`: such a configuration is impossible. All rows are pairwise at
  distance exactly `c`; a second-moment count gives `2 |N(y) ∩ B| = c` for `y ≠ x`;
  the closure then fills every row except `b`, and `universal_ktrace` gives a
  clique-ended Hamiltonian path of the closure.
-/

namespace W199.Split

open List

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {c : ℤ} {G : SplitGraph V} {x : V} {F P : List (Block V)}

/-! ## Small helpers -/

theorem deg_split {S B : Finset V} (h : B ⊆ S) (i : V) :
    deg G (S \ B) i + deg G B i = deg G S i := Finset.sum_sdiff h

theorem deg_erase {S : Finset V} {b : V} (h : b ∈ S) (i : V) :
    bit G b i + deg G (S.erase b) i = deg G S i :=
  Finset.add_sum_erase S (fun u => bit G u i) h

theorem row_erase {S : Finset V} {y : V} (h : y ∈ S) (u : V) :
    bit G u y + row G (S.erase y) u = row G S u :=
  Finset.add_sum_erase S (fun i => bit G u i) h

theorem deg_ones {S : Finset V} {i : V} (h : ∀ u ∈ S, bit G u i = 1) : deg G S i = num S := by
  unfold deg num
  rw [Finset.sum_congr rfl h]
  simp

theorem row_ones {S : Finset V} {u : V} (h : ∀ i ∈ S, bit G u i = 1) : row G S u = num S := by
  unfold row num
  rw [Finset.sum_congr rfl h]
  simp

theorem bit_nonneg (G : SplitGraph V) (u i : V) : 0 ≤ bit G u i := by
  rcases bit01 G u i with h | h <;> omega

theorem edge_of_bit {u i : V} (h : bit G u i = 1) : G.edge i u = true := by
  by_contra n
  simp [bit, n] at h

theorem bit_of_edge {u i : V} (h : G.edge i u = true) : bit G u i = 1 := by
  simp [bit, h]

theorem num_erase {S : Finset V} {a : V} (h : a ∈ S) : num (S.erase a) = num S - 1 := by
  have := Finset.card_pos.mpr (show S.Nonempty from ⟨a, h⟩)
  unfold num
  rw [Finset.card_erase_of_mem h]
  omega

theorem toList_erase_perm {S : Finset V} {a : V} (h : a ∈ S) :
    Perm (a :: (S.erase a).toList) S.toList := by
  rw [perm_ext_iff_of_nodup (nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩)
    (Finset.nodup_toList _)]
  intro z
  by_cases e : z = a <;> simp [e, h]

/-! ## The explicit path of the closure -/

/-- An alternating block through given points and clique vertices, when every listed point
sees every listed clique vertex. -/
theorem comb_block {H : SplitGraph V} (ys : List V) : ∀ (us : List V) (u0 : V),
    us.length = ys.length → (∀ y ∈ ys, ∀ u ∈ u0 :: us, Sees H y u) →
    ∃ D : Block V, Alt H D ∧ D.a = u0 ∧ Perm D.vs ((u0 :: us).map cl ++ ys.map pt) := by
  induction ys with
  | nil =>
    intro us u0 len _
    have e : us = [] := by simpa using len
    subst e
    exact ⟨tip u0, .one u0, rfl, by simp [tip]⟩
  | cons y ys ih =>
    intro us u0 len sees
    cases us with
    | nil => simp at len
    | cons u1 us =>
      obtain ⟨D, alt, ha, perm⟩ := ih us u1 (by simpa using len)
        (fun z hz u hu => sees z (mem_cons_of_mem _ hz) u (mem_cons_of_mem _ hu))
      refine ⟨cat (tip u0) y D, .join (.one u0) alt ?_ ?_, rfl, ?_⟩
      · exact sees y mem_cons_self u0 mem_cons_self
      · rw [ha]
        exact sees y mem_cons_self u1 (by simp)
      · change Perm (cl u0 :: pt y :: D.vs)
          (cl u0 :: ((u1 :: us).map cl ++ pt y :: ys.map pt))
        exact Perm.cons _ ((Perm.cons _ perm).trans perm_middle.symm)

/-- If every row except `b` is universal, `b` sees `x` and `k = m + 1`, there is a
clique-ended Hamiltonian path `b, x, u₁, y₁, …, u_m`. -/
theorem universal_ktrace {H : SplitGraph V} {b x : V} (bK : b ∈ H.K) (xI : x ∈ H.I)
    (xb : Sees H x b) (uni : ∀ i ∈ H.I, ∀ u ∈ H.K, u ≠ b → Sees H i u)
    (card : H.K.card = H.I.card + 1) : KTrace H := by
  have pos := Finset.card_pos.mpr (show H.I.Nonempty from ⟨x, xI⟩)
  cases hl : (H.K.erase b).toList with
  | nil =>
    have l := congrArg List.length hl
    rw [Finset.length_toList, Finset.card_erase_of_mem bK] at l
    simp at l
    omega
  | cons u0 us =>
    have len : us.length = (H.I.erase x).toList.length := by
      have l := congrArg List.length hl
      rw [Finset.length_toList, Finset.card_erase_of_mem bK] at l
      rw [Finset.length_toList, Finset.card_erase_of_mem xI]
      simp at l
      omega
    have memK : ∀ u ∈ u0 :: us, u ∈ H.K ∧ u ≠ b := by
      intro u hu
      rw [← hl, Finset.mem_toList, Finset.mem_erase] at hu
      exact ⟨hu.2, hu.1⟩
    obtain ⟨D, alt, ha, perm⟩ := comb_block (H := H) (H.I.erase x).toList us u0 len (by
      intro y hy u hu
      rw [Finset.mem_toList, Finset.mem_erase] at hy
      exact uni y hy.2 u (memK u hu).1 (memK u hu).2)
    have u0m := memK u0 mem_cons_self
    have good : Alt H (cat (tip b) x D) :=
      .join (.one b) alt xb (by rw [ha]; exact uni x xI u0 u0m.1 u0m.2)
    refine ktrace_of_blocks (F := [cat (tip b) x D]) (by simp) ?_ ?_
    · intro B hB
      rw [mem_singleton] at hB
      subst hB
      exact good
    · have e : flat [cat (tip b) x D] = cl b :: pt x :: D.vs := by simp [flat, cat, tip]
      rw [e, ← hl] at *
      refine (Perm.cons _ (Perm.cons _ perm)).trans ?_
      refine (Perm.cons _ perm_middle.symm).trans ?_
      exact Perm.append ((toList_erase_perm bK).map cl) ((toList_erase_perm xI).map pt)

/-! ## The end count -/

theorem cap_count {A B Q C E : Finset V} {v : V} (s : ClassF G c) (cut : Cut G A B Q)
    (ci : C ⊆ G.I) (dis : ∀ i ∈ Q, i ∉ C)
    (ea : E ⊆ A) (caps : ∀ i ∈ C, deg G E i ≤ 1)
    (bc : num B = c) (vB : v ∈ B) (miss : ∀ i ∈ C, bit G v i = 0)
    {n r : ℤ} (nq : n = c - num Q) (cn : num C = 2 * n) (ae : num A - num E = n - r) :
    n * (num Q + r - 2) ≤ num Q - 1 := by
  have sees : ∀ i ∈ Q, ∀ u ∈ B, bit G u i = 1 := by
    intro i hi u hu
    have h := degree_lower s (cut.qi hi)
    rw [← (cut.onQ hi).2, deg_card, ← bc] at h
    have a := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun w => G.edge i w = true) B) (Int.ofNat_le.mp h)
    have e := (Finset.mem_filter.mp
      ((show u ∈ B.filter (fun w => G.edge i w) by rw [a]; exact hu))).2
    simp [bit, e]
  have onB : ∀ u ∈ B, row G C u ≤ n + 1 := by
    intro u hu
    have b := Finset.sum_le_sum (s := G.I)
      (f := fun i => (if i ∈ C then bit G u i else 0) + if i ∈ Q then (1 : ℤ) else 0)
      (g := bit G u) (by
        intro i _
        by_cases h : i ∈ Q
        · simp [h, dis i h, sees i h u hu]
        · rw [if_neg h]
          rcases bit01 G u i with a | a <;> rw [a] <;> split <;> omega)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ci, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr cut.qi] at b
    have a := row_upper s (cut.bsub hu)
    unfold num row at *
    omega
  have onA : ∀ u ∈ A, row G C u ≤ n := by
    intro u hu
    have b := Finset.sum_le_sum (s := G.I)
      (f := fun i => (if i ∈ C then bit G u i else 0) + if i ∈ Q then (1 : ℤ) else 0)
      (g := diff G u v) (by
        intro i _
        unfold diff
        by_cases h : i ∈ Q
        · simp [h, dis i h, sees i h v vB, cut.zero i h u hu]
        by_cases a : i ∈ C
        · simp [h, a, miss i a]
        rw [if_neg a, if_neg h]
        rcases bit01 G u i with z | z <;> rcases bit01 G v i with w | w <;>
          rw [z, w] <;> decide)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ci, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr cut.qi] at b
    have a := diff_upper s (cut.ak hu) (cut.bsub vB)
    unfold num row at *
    omega
  have bk := bound (S := B.erase v) (f := row G C) (c := n + 1)
    (fun u h => onB u (Finset.mem_erase.mp h).2)
  rw [num_erase vB, bc] at bk
  have ak := bound (S := A \ E) (f := row G C) (c := n)
    (fun u h => onA u (Finset.mem_sdiff.mp h).1)
  rw [num_sub ea, ae] at ak
  have ek := bound caps
  rw [sum_rows, cn] at ek
  have tot := incidence_bound s ci
  rw [cn, ← Finset.sum_sdiff (f := row G C) cut.ak, ← cut.bk, ← Finset.add_sum_erase _ _ vB,
    show row G C v = 0 from Finset.sum_eq_zero miss] at tot
  linarith only [bk, ak, ek, tot, Finset.sum_sdiff (f := row G C) ea,
    congrArg (fun z : ℤ => n * z) nq, nq]

/-! ## From the forest to the Hadamard configuration -/

theorem except_struct (hc : 3 ≤ c) (d : Data c G x F P) (hm : c + 3 ≤ num G.I)
    (hp : num (G.K \ outer G F) = c)
    (hu : (num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) -
      (num (G.K \ outer G F) - num (layer G F 0)) = 0) :
    ∃ b ∈ G.K \ outer G F, num G.K = 2 * c ∧ num G.I = 2 * c - 1 ∧
      (∀ u ∈ G.K \ outer G F, bit G u x = 1) ∧
      (∀ u ∈ G.K \ (G.K \ outer G F), bit G u x = 0) ∧
      (∀ i ∈ G.I, i ≠ x → bit G b i = 0) := by
  have s := d.mi.1
  have nt := d.mi.2.1
  have old := d.old
  have pr := d.pr
  have ct : Cut G (outer G F) (G.K \ outer G F) (layer G F 0) := cut_data old pr nt
  have all := full d.mi old pr d.opt
  have ee : num (endRows G F) = 2 * F.length := end_card old pr nt all
  have fl : (P.length : ℤ) = 0 ∨ (P.length : ℤ) = 1 := by
    rcases pr with ⟨a, _⟩ | ⟨D, a, _⟩ <;> simp [a]
  have pk : num (G.K \ outer G F) = num G.K - num (outer G F) := num_sub ct.ak
  have cts := counts old pr nt
  dsimp only at cts
  rw [← layer_num, ← layer_num, ← layer_num, ← outer_num] at cts
  obtain ⟨_, fr, cn, mc, ec⟩ := cts
  have hk' : num G.K = (G.K.card : ℤ) := rfl
  have hi' : num G.I = (G.I.card : ℤ) := rfl
  have tn : 0 ≤ num (layer G F 2) := by unfold num; omega
  have eA : num (endRows G F) ≤ num (outer G F) :=
    Int.ofNat_le.mpr (Finset.card_le_card end_sub)
  have xq : x ∈ layer G F 0 := x_layer old pr nt
  have q1 : 1 ≤ num (layer G F 0) := by
    have a := Finset.card_pos.mpr (show (layer G F 0).Nonempty from ⟨_, xq⟩)
    unfold num
    omega
  have r1 : 1 ≤ num G.K - num G.I := by
    have h := s.hall G.I (Finset.Subset.refl _) ⟨x, d.xi⟩
    have le := Finset.card_le_card
      (Finset.filter_subset (fun u => ∃ y ∈ G.I, G.edge y u = true) G.K)
    unfold num
    omega
  have h1 : (P.length : ℤ) = 1 := by omega
  have t0 : num (layer G F 2) = 0 := by omega
  have n3 : 3 ≤ c - num (layer G F 0) := by omega
  have cnn : num (layer G F 1) = 2 * (c - num (layer G F 0)) := by omega
  have ae : num (outer G F) - num (endRows G F) =
      (c - num (layer G F 0)) - (num G.K - num G.I) := by omega
  have ne : (layer G F 1).Nonempty := by
    apply Finset.card_pos.mp
    have z : num (layer G F 1) = ((layer G F 1).card : ℤ) := rfl
    omega
  obtain ⟨b, bB, miss⟩ := protected_end old pr nt s (by omega) hp ne
  have ci : layer G F 1 ⊆ G.I := Finset.filter_subset _ _
  have dis : ∀ i ∈ layer G F 0, i ∉ layer G F 1 := by
    intro i a b
    have a0 : mass i (mark G F) F = 0 := (Finset.mem_filter.mp a).2
    have a1 : mass i (mark G F) F = 1 := (Finset.mem_filter.mp b).2
    omega
  have caps : ∀ i ∈ layer G F 1, deg G (endRows G F) i ≤ 1 :=
    fun i a => cap_row old (Finset.mem_filter.mp a).2
  have key := cap_count s ct ci dis end_sub caps hp bB miss
    (n := c - num (layer G F 0)) (r := num G.K - num G.I) rfl cnn ae
  have h3 := mul_nonneg (show 0 ≤ c - num (layer G F 0) - 3 by omega)
    (show 0 ≤ num (layer G F 0) + (num G.K - num G.I) - 2 by omega)
  have lin : 2 * num (layer G F 0) + 3 * (num G.K - num G.I) ≤ 5 := by
    linarith only [h3, key]
  have qe : num (layer G F 0) = 1 := by omega
  have re : num G.K - num G.I = 1 := by omega
  have me : num G.I = 2 * c - 1 := by omega
  have ke : num G.K = 2 * c := by omega
  have c1 : (layer G F 0).card = 1 := by
    have z : num (layer G F 0) = ((layer G F 0).card : ℤ) := rfl
    omega
  have Qx : ∀ i ∈ layer G F 0, i = x := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp c1
    intro i hi
    have xa := xq
    rw [ha, Finset.mem_singleton] at hi xa
    rw [hi, xa]
  have iqc : ∀ i ∈ G.I, i ∈ layer G F 0 ∨ i ∈ layer G F 1 := by
    intro i hi
    by_cases m : pt i ∈ flat F
    · rcases slot_cases old m with h0 | h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨hi, h0⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hi, h1⟩)
      · have mem : i ∈ layer G F 2 := Finset.mem_filter.mpr ⟨hi, h2⟩
        have pos := Finset.card_pos.mpr (show (layer G F 2).Nonempty from ⟨i, mem⟩)
        have z : num (layer G F 2) = ((layer G F 2).card : ℤ) := rfl
        omega
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨hi, mass_absent (fun B b => old.1 _ (mem_append_left _ b)) m⟩)
  have sees : ∀ u ∈ G.K \ outer G F, bit G u x = 1 := by
    intro u hu
    have h := degree_lower s d.xi
    rw [← (ct.onQ xq).2, deg_card, ← hp] at h
    have a := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun w => G.edge x w = true) (G.K \ outer G F)) (Int.ofNat_le.mp h)
    have e := (Finset.mem_filter.mp
      ((show u ∈ (G.K \ outer G F).filter (fun w => G.edge x w) by rw [a]; exact hu))).2
    simp [bit, e]
  refine ⟨b, bB, ke, me, sees, ?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_sdiff] at hu
    have uo : u ∈ outer G F := by
      by_contra h
      exact hu.2 ⟨hu.1, h⟩
    exact ct.zero x xq u uo
  · intro i hi ix
    rcases iqc i hi with h | h
    · exact (ix (Qx i h)).elim
    · exact miss i h

/-! ## The Hadamard configuration is impossible -/

theorem hadamard_false (hc : 3 ≤ c) (s : ClassF G c) (nt : ¬KTrace G) (xi : x ∈ G.I)
    (xmax : ∀ y ∈ G.I, deg G G.K y ≤ deg G G.K x)
    {B : Finset V} {b : V} (bB : b ∈ B) (BK : B ⊆ G.K)
    (hk : num G.K = 2 * c) (hm : num G.I = 2 * c - 1) (pB : num B = c)
    (xB : ∀ u ∈ B, bit G u x = 1) (xA : ∀ u ∈ G.K \ B, bit G u x = 0)
    (bb : ∀ i ∈ G.I, i ≠ x → bit G b i = 0) : False := by
  have nC : num (G.I.erase x) = 2 * c - 2 := by rw [num_erase xi, hm]; ring
  -- all degrees equal `c`
  have degx : deg G G.K x = c := by
    have a := deg_split (G := G) BK x
    have z : deg G (G.K \ B) x = 0 := Finset.sum_eq_zero xA
    have o := deg_ones xB
    omega
  have degs : ∀ i ∈ G.I, deg G G.K i = c := by
    intro i hi
    have a := xmax i hi
    have b := degree_lower s hi
    omega
  -- all distinct rows are at distance exactly `c`
  have total : ∑ u ∈ G.K, ∑ v ∈ G.K, ∑ i ∈ G.I, diff G u v i =
      num G.K * ((num G.K - 1) * c) := by
    have e : ∀ i ∈ G.I, (num G.K * deg G G.K i + num G.K * deg G G.K i -
        2 * deg G G.K i * deg G G.K i) = 2 * c * c := by
      intro i hi
      rw [degs i hi, hk]
      ring
    have mm : ((G.I.card : ℤ)) = 2 * c - 1 := hm
    rw [pair_count, Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, hk, mm]
    ring
  have rowle : ∀ u ∈ G.K, (∑ v ∈ G.K, ∑ i ∈ G.I, diff G u v i) ≤ (num G.K - 1) * c := by
    intro u hu
    rw [← Finset.add_sum_erase _ _ hu]
    have b := bound (S := G.K.erase u) (f := fun v => ∑ i ∈ G.I, diff G u v i)
      (fun v hv => diff_upper s hu (Finset.mem_erase.mp hv).2)
    rw [num_erase hu] at b
    simpa [diff_self] using b
  have roweq := (Finset.sum_eq_sum_iff_of_le rowle).mp (by
    rw [total, Finset.sum_const, nsmul_eq_mul]
    rfl)
  have dist : ∀ u ∈ G.K, ∀ v ∈ G.K, u ≠ v → ∑ i ∈ G.I, diff G u v i = c := by
    intro u hu v hv ne
    have e := roweq u hu
    rw [← Finset.add_sum_erase _ _ hu] at e
    simp only [diff_self, Finset.sum_const_zero, zero_add] at e
    have le : ∀ w ∈ G.K.erase u, (∑ i ∈ G.I, diff G u w i) ≤ c :=
      fun w hw => diff_upper s hu (Finset.mem_erase.mp hw).2
    have eq := (Finset.sum_eq_sum_iff_of_le le).mp (by
      rw [e, Finset.sum_const, nsmul_eq_mul]
      exact congrArg (· * c) (num_erase hu).symm)
    exact eq v (Finset.mem_erase.mpr ⟨ne.symm, hv⟩)
  -- row sizes away from `x`
  have rowC : ∀ u ∈ G.K, u ≠ b → row G (G.I.erase x) u = c - 1 + bit G u x := by
    intro u hu ne
    have e := dist u hu b (BK bB) ne
    rw [← Finset.add_sum_erase _ _ xi] at e
    have e2 : ∑ i ∈ G.I.erase x, diff G u b i = row G (G.I.erase x) u := by
      apply Finset.sum_congr rfl
      intro i hi
      have z := bb i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
      unfold diff
      rw [z]
      ring
    rw [e2] at e
    have bx := xB b bB
    unfold diff at e
    rw [bx] at e
    linarith
  -- second moment: every point other than `x` has exactly `c/2` neighbours in `B`
  have lhs : ∀ u ∈ B, ∑ v ∈ B, ∑ i ∈ G.I.erase x, diff G u v i = (c - 1) * c := by
    intro u hu
    rw [← Finset.add_sum_erase _ _ hu]
    simp only [diff_self, Finset.sum_const_zero, zero_add]
    have each : ∀ v ∈ B.erase u, ∑ i ∈ G.I.erase x, diff G u v i = c := by
      intro v hv
      obtain ⟨ne, vB⟩ := Finset.mem_erase.mp hv
      have e := dist u (BK hu) v (BK vB) ne.symm
      rw [← Finset.add_sum_erase _ _ xi] at e
      have z : diff G u v x = 0 := by
        unfold diff
        rw [xB u hu, xB v vB]
        ring
      rw [z, zero_add] at e
      exact e
    rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul]
    have nb : num (B.erase u) = c - 1 := by rw [num_erase hu, pB]
    exact congrArg (· * c) nb
  have pc := pair_count G B B (G.I.erase x)
  rw [Finset.sum_congr rfl lhs, Finset.sum_const, nsmul_eq_mul] at pc
  have sq : ∑ i ∈ G.I.erase x, (2 * deg G B i - c) ^ 2 = 0 := by
    have e : ∀ i ∈ G.I.erase x, (2 * deg G B i - c) ^ 2 =
        c ^ 2 - 2 * (num B * deg G B i + num B * deg G B i - 2 * deg G B i * deg G B i) := by
      intro i _
      rw [pB]
      ring
    have n1 : ((G.I.erase x).card : ℤ) = 2 * c - 2 := nC
    have n2 : (B.card : ℤ) = c := pB
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← pc,
      Finset.sum_const, nsmul_eq_mul, n1, n2]
    ring
  have half : ∀ i ∈ G.I.erase x, 2 * deg G B i = c := by
    intro i hi
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (2 * deg G B i - c))).mp sq i hi
    have w := (pow_eq_zero_iff (two_ne_zero)).mp z
    linarith
  -- the closure
  obtain ⟨H, e, ntH, closed⟩ := close_exists nt
  have hK : H.K = G.K := e.1
  have hI : H.I = G.I := e.2.1
  have cl' : ∀ i ∈ G.I, ∀ u ∈ G.K, H.edge i u ≠ true →
      deg H G.K i + row H G.I u ≤ 2 * c - 1 := by
    intro i hi u hu ne
    have a := closed i (by rw [hI]; exact hi) u (by rw [hK]; exact hu) ne
    rw [hK, hI, hm] at a
    exact a
  -- the rows of `B` other than `b`
  have h1 : ∀ i ∈ G.I, ∀ u ∈ B, u ≠ b → H.edge i u = true := by
    intro i hi u hu ne
    by_contra no
    have a := cl' i hi u (BK hu) no
    have d1 := e.deg_le G.K i
    have r1 := e.row_le G.I u
    have d2 := degs i hi
    have r2 := row_erase (G := G) xi u
    have r3 := rowC u (BK hu) ne
    have r4 := xB u hu
    omega
  -- the other rows at the points other than `x`
  have h2 : ∀ i ∈ G.I, i ≠ x → ∀ u ∈ G.K \ B, H.edge i u = true := by
    intro i hi ix u hu
    by_contra no
    have uK := (Finset.mem_sdiff.mp hu).1
    have ub : u ≠ b := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ bB)
    have a := cl' i hi u uK no
    have hf := half i (Finset.mem_erase.mpr ⟨ix, hi⟩)
    have sG := deg_split (G := G) BK i
    have sH := deg_split (G := H) BK i
    have dA := e.deg_le (G.K \ B) i
    have er := deg_erase (G := H) bB i
    have ones : deg H (B.erase b) i = num (B.erase b) :=
      deg_ones (fun w hw => bit_of_edge
        (h1 i hi w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1))
    have nb : num (B.erase b) = c - 1 := by rw [num_erase bB, pB]
    have b0 := bit_nonneg H b i
    have r1 := e.row_le G.I u
    have r2 := row_erase (G := G) xi u
    have r3 := rowC u uK ub
    have b1 := bit_nonneg G u x
    have d2 := degs i hi
    omega
  -- the other rows at `x`
  have h3 : ∀ u ∈ G.K \ B, H.edge x u = true := by
    intro u hu
    by_contra no
    have uK := (Finset.mem_sdiff.mp hu).1
    have a := cl' x xi u uK no
    have d1 := e.deg_le G.K x
    have r2 := row_erase (G := H) xi u
    have ones : row H (G.I.erase x) u = num (G.I.erase x) :=
      row_ones (fun i hi => bit_of_edge
        (h2 i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1 u hu))
    have b0 := bit_nonneg H u x
    omega
  apply ntH
  apply universal_ktrace (b := b) (x := x) (by rw [hK]; exact BK bB) (by rw [hI]; exact xi)
  · exact e.2.2 x b (edge_of_bit (xB b bB))
  · intro i hi u hu ne
    rw [hI] at hi
    rw [hK] at hu
    by_cases uB : u ∈ B
    · exact h1 i hi u uB ne
    · have uA := Finset.mem_sdiff.mpr ⟨hu, uB⟩
      by_cases ix : i = x
      · rw [ix]
        exact h3 u uA
      · exact h2 i hi ix u uA
  · rw [hK, hI]
    unfold num at hk hm
    omega

/-- Lemma 6.2: the equality configuration `j = u = 0` is impossible. -/
theorem exceptional_false' (hc : 3 ≤ c) (d : Data c G x F P) (hm : c + 3 ≤ num G.I)
    (hp : num (G.K \ outer G F) = c)
    (hu : (num G.K - num (G.K \ outer G F) - (num G.K - num G.I)) -
      (num (G.K \ outer G F) - num (layer G F 0)) = 0) : False := by
  obtain ⟨b, bB, hk, hmm, xB, xA, bb⟩ := except_struct hc d hm hp hu
  exact hadamard_false hc d.mi.1 d.mi.2.1 d.xi d.xmax bB Finset.sdiff_subset hk hmm hp xB xA bb

end W199.Split

open W199.Split in
#print axioms exceptional_false'
