import W199.Basic
import W199.Trace.EqCycle

/-!
# Lemma 7.1: proper neighbourhoods and the equality case
-/

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

/-- Double counting between `S` and `A = N(S)` when `|A| ≤ |S|` and some row misses `S`. -/
theorem eq_counts {c : ℕ} (hc : 1 ≤ c) (h : ClassD G I c) {S A : Finset V} (hS : S ⊆ I)
    (hA : ∀ v, v ∈ A ↔ ∃ y ∈ S, G.Adj y v) {z : V} (hz : z ∉ I) (hzS : ∀ y ∈ S, ¬G.Adj y z)
    (hle : A.card ≤ S.card) :
    A.card = S.card ∧ (∀ y ∈ S, (A.filter (G.Adj y)).card = c) ∧
      ∀ v ∈ A, (S.filter (fun y => G.Adj y v)).card = c := by
  have hAK : ∀ v ∈ A, v ∉ I := by
    intro v hv hvI
    obtain ⟨y, hy, e⟩ := (hA v).mp hv
    exact h.indep y (hS hy) v hvI e
  have up : ∀ v ∈ A, (S.filter (fun y => G.Adj y v)).card ≤ c := by
    intro v hv
    refine (Finset.card_le_card ?_).trans (h.num.dist v z (hAK v hv) hz)
    intro y hy
    simp only [Finset.mem_filter] at hy
    rw [Finset.mem_symmDiff]
    left
    simp only [row, Finset.mem_filter, not_and]
    exact ⟨⟨hS hy.1, hy.2.symm⟩, fun _ e => hzS y hy.1 e.symm⟩
  have lo : ∀ y ∈ S, c ≤ (A.filter (G.Adj y)).card := by
    intro y hy
    have : G.neighborFinset y = A.filter (G.Adj y) := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_filter, hA]
      exact ⟨fun e => ⟨⟨y, hy, e⟩, e⟩, fun e => e.2⟩
    rw [← this, card_neighborFinset_eq_degree]
    exact h.num.deg y (hS hy)
  have dc : ∑ y ∈ S, (A.filter (G.Adj y)).card =
      ∑ v ∈ A, (S.filter (fun y => G.Adj y v)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
  have s1 : S.card * c ≤ ∑ y ∈ S, (A.filter (G.Adj y)).card := by
    rw [← smul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ lo
  have s2 : ∑ v ∈ A, (S.filter (fun y => G.Adj y v)).card ≤ A.card * c := by
    rw [← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ up
  have hcard : A.card = S.card := by
    have : S.card * c ≤ A.card * c := by omega
    exact le_antisymm hle (Nat.le_of_mul_le_mul_right this hc)
  refine ⟨hcard, ?_, ?_⟩
  · intro y hy
    by_contra ne
    have lt : c < (A.filter (G.Adj y)).card := lt_of_le_of_ne (lo y hy) (Ne.symm ne)
    have : ∑ y ∈ S, c < ∑ y ∈ S, (A.filter (G.Adj y)).card :=
      Finset.sum_lt_sum lo ⟨y, hy, lt⟩
    rw [Finset.sum_const, smul_eq_mul] at this
    rw [hcard] at s2
    omega
  · intro v hv
    by_contra ne
    have lt : (S.filter (fun y => G.Adj y v)).card < c := lt_of_le_of_ne (up v hv) ne
    have : ∑ v ∈ A, (S.filter (fun y => G.Adj y v)).card < ∑ v ∈ A, c :=
      Finset.sum_lt_sum up ⟨v, hv, lt⟩
    rw [Finset.sum_const, smul_eq_mul] at this
    rw [hcard] at this
    omega

/-- The structure forced by equality: a single extra point `y₀` seen by all of `K`, and the
rows outside `A` form a clique. -/
theorem eq_struct {c : ℕ} (hc : 1 ≤ c) (h : ClassD G I c) {S A : Finset V} (hS : S ⊆ I)
    (hne : S.Nonempty) (hA : ∀ v, v ∈ A ↔ ∃ y ∈ S, G.Adj y v) {z : V} (hz : z ∉ I)
    (hzS : ∀ y ∈ S, ¬G.Adj y z) (hle : A.card ≤ S.card) :
    ∃ y₀, y₀ ∈ I ∧ y₀ ∉ S ∧ (∀ v, v ∉ I → G.Adj v y₀) ∧ (∀ y ∈ I, y ∈ S ∨ y = y₀) ∧
      (∀ z₁ z₂, z₁ ∉ I → z₁ ∉ A → z₂ ∉ I → z₂ ∉ A → z₁ ≠ z₂ → G.Adj z₁ z₂) := by
  obtain ⟨hcard, hy, hv⟩ := eq_counts hc h hS hA hz hzS hle
  have hAK : ∀ v ∈ A, v ∉ I := by
    intro v hv hvI
    obtain ⟨y, hy, e⟩ := (hA v).mp hv
    exact h.indep y (hS hy) v hvI e
  have key : ∀ v ∈ A, ∀ z', z' ∉ I → z' ∉ A → row G I z' ⊆ row G I v ∧
      (∀ y ∈ row G I v, y ∉ S → y ∈ row G I z') ∧ (row G I z').card = 1 := by
    intro v hvA z' hz' hz'A
    have nz : ∀ y ∈ S, ¬ G.Adj y z' := fun y hy e => hz'A ((hA z').mpr ⟨y, hy, e⟩)
    obtain ⟨X, hXdef⟩ : ∃ X : Finset V, X = S.filter (fun y => G.Adj y v) := ⟨_, rfl⟩
    have hXm : ∀ y, y ∈ X ↔ y ∈ S ∧ G.Adj y v := by
      intro y; rw [hXdef, Finset.mem_filter]
    have hXc : X.card = c := by rw [hXdef]; exact hv v hvA
    have sub : X ⊆ symmDiff (row G I v) (row G I z') := by
      intro y hy
      rw [hXm] at hy
      rw [Finset.mem_symmDiff]
      left
      simp only [row, Finset.mem_filter, not_and]
      exact ⟨⟨hS hy.1, hy.2.symm⟩, fun _ e => nz y hy.1 e.symm⟩
    have eq : X = symmDiff (row G I v) (row G I z') :=
      Finset.eq_of_subset_of_card_le sub (by rw [hXc]; exact h.num.dist v z' (hAK v hvA) hz')
    have r1 : row G I z' ⊆ row G I v := by
      intro y hy
      by_contra hn
      have : y ∈ X := by rw [eq, Finset.mem_symmDiff]; exact Or.inr ⟨hy, hn⟩
      exact nz y ((hXm y).mp this).1 (Finset.mem_filter.mp hy).2.symm
    have r2 : ∀ y ∈ row G I v, y ∉ S → y ∈ row G I z' := by
      intro y hy hyS
      by_contra hn
      have : y ∈ X := by rw [eq, Finset.mem_symmDiff]; exact Or.inl ⟨hy, hn⟩
      exact hyS ((hXm y).mp this).1
    have dj : Disjoint X (row G I z') := by
      rw [Finset.disjoint_left]
      intro y hyX hyz
      exact nz y ((hXm y).mp hyX).1 (Finset.mem_filter.mp hyz).2.symm
    have Xsub : X ⊆ row G I v := fun y hy => by
      have := (hXm y).mp hy
      exact Finset.mem_filter.mpr ⟨hS this.1, this.2.symm⟩
    have c1 : (X ∪ row G I z').card ≤ (row G I v).card :=
      Finset.card_le_card (Finset.union_subset Xsub r1)
    rw [Finset.card_union_of_disjoint dj, hXc] at c1
    have c2 := h.num.rowle v (hAK v hvA)
    have c3 := h.hall {z'} (by simpa using hz') (by simp)
    rw [Finset.singleton_biUnion, Finset.card_singleton] at c3
    exact ⟨r1, r2, by omega⟩
  obtain ⟨y1, hy1⟩ := hne
  obtain ⟨v0, hv0⟩ : A.Nonempty := by
    rw [← Finset.card_pos]
    have := hy y1 hy1
    have := Finset.card_filter_le A (G.Adj y1)
    omega
  have zA : z ∉ A := fun m => by
    obtain ⟨y, hy, e⟩ := (hA z).mp m
    exact hzS y hy e
  obtain ⟨_, _, k3⟩ := key v0 hv0 z hz zA
  obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp k3
  have y0row : y₀ ∈ row G I z := by rw [hy₀]; simp
  have y0I : y₀ ∈ I := (Finset.mem_filter.mp y0row).1
  have y0S : y₀ ∉ S := fun m => hzS y₀ m (Finset.mem_filter.mp y0row).2.symm
  have rows : ∀ z', z' ∉ I → z' ∉ A → row G I z' = {y₀} := by
    intro z' hz' hz'A
    obtain ⟨r1, _, k⟩ := key v0 hv0 z' hz' hz'A
    obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp k
    have m : y' ∈ row G I z' := by rw [hy']; simp
    have m1 := r1 m
    have nS : y' ∉ S := fun mS =>
      hz'A ((hA z').mpr ⟨y', mS, (Finset.mem_filter.mp m).2.symm⟩)
    have m2 := (key v0 hv0 z hz zA).2.1 y' m1 nS
    rw [hy₀, Finset.mem_singleton] at m2
    rw [hy', m2]
  have adjK : ∀ v, v ∉ I → G.Adj v y₀ := by
    intro v hvI
    by_cases m : v ∈ A
    · exact (Finset.mem_filter.mp ((key v m z hz zA).1 y0row)).2
    · have : y₀ ∈ row G I v := by rw [rows v hvI m]; simp
      exact (Finset.mem_filter.mp this).2
  refine ⟨y₀, y0I, y0S, adjK, ?_, ?_⟩
  · intro y hyI
    by_contra hcon
    push Not at hcon
    have dpos := h.num.deg y hyI
    have : 0 < G.degree y := by omega
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj y).mp this
    have wI : w ∉ I := fun m => h.indep y hyI w m hw
    have yrow : y ∈ row G I w := Finset.mem_filter.mpr ⟨hyI, hw.symm⟩
    by_cases m : w ∈ A
    · have := (key w m z hz zA).2.1 y yrow hcon.1
      rw [hy₀, Finset.mem_singleton] at this
      exact hcon.2 this
    · rw [rows w wI m, Finset.mem_singleton] at yrow
      exact hcon.2 yrow
  · intro z₁ z₂ h1 a1 h2 a2 ne
    by_contra nadj
    have := h.hall {z₁, z₂}
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      (by
        intro x hx w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hw
        rcases hx with rfl | rfl <;> rcases hw with rfl | rfl <;>
          first
            | exact nadj
            | exact fun e => nadj e.symm
            | exact fun e => G.ne_of_adj e rfl)
    rw [Finset.biUnion_insert, Finset.singleton_biUnion, rows z₁ h1 a1, rows z₂ h2 a2,
      Finset.union_self, Finset.card_pair ne, Finset.card_singleton] at this
    omega

/-- In the equality case `|A| ≤ 2c - 1`. -/
theorem eq_small {c : ℕ} (hc : 1 ≤ c) (h : ClassD G I c) {S A : Finset V} (hS : S ⊆ I)
    (hAK : ∀ v ∈ A, v ∉ I) (hy : ∀ y ∈ S, (A.filter (G.Adj y)).card = c)
    (hv : ∀ v ∈ A, (S.filter (fun y => G.Adj y v)).card = c) (v : V) (hvA : v ∈ A) :
    A.card + 1 ≤ 2 * c := by
  obtain ⟨X, hXdef⟩ : ∃ X : Finset V, X = S.filter (fun y => G.Adj y v) := ⟨_, rfl⟩
  have hXm : ∀ y, y ∈ X ↔ y ∈ S ∧ G.Adj y v := by
    intro y; rw [hXdef, Finset.mem_filter]
  have hXc : X.card = c := by rw [hXdef]; exact hv v hvA
  have dc : ∑ y ∈ X, (A.filter (G.Adj y)).card =
      ∑ v' ∈ A, (X.filter (fun y => G.Adj y v')).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
  have lhs : ∑ y ∈ X, (A.filter (G.Adj y)).card = c * c := by
    rw [Finset.sum_congr rfl (fun y hy' => hy y ((hXm y).mp hy').1), Finset.sum_const,
      smul_eq_mul, hXc]
  have each : ∀ v' ∈ A, c ≤ 2 * (X.filter (fun y => G.Adj y v')).card := by
    intro v' hv'
    obtain ⟨Y, hYdef⟩ : ∃ Y : Finset V, Y = S.filter (fun y => G.Adj y v') := ⟨_, rfl⟩
    have hYm : ∀ y, y ∈ Y ↔ y ∈ S ∧ G.Adj y v' := by
      intro y; rw [hYdef, Finset.mem_filter]
    have hYc : Y.card = c := by rw [hYdef]; exact hv v' hv'
    have e : X.filter (fun y => G.Adj y v') = X ∩ Y := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_inter, hXm, hYm]
      tauto
    have d := h.num.dist v v' (hAK v hvA) (hAK v' hv')
    have sub : (X \ Y) ∪ (Y \ X) ⊆ symmDiff (row G I v) (row G I v') := by
      intro y hy'
      rw [Finset.mem_symmDiff]
      simp only [Finset.mem_union, Finset.mem_sdiff, hXm, hYm, Finset.mem_filter, row] at hy' ⊢
      rcases hy' with ⟨⟨ys, e1⟩, n⟩ | ⟨⟨ys, e1⟩, n⟩
      · left; exact ⟨⟨hS ys, e1.symm⟩, fun k => n ⟨ys, k.2.symm⟩⟩
      · right; exact ⟨⟨hS ys, e1.symm⟩, fun k => n ⟨ys, k.2.symm⟩⟩
    have dj : Disjoint (X \ Y) (Y \ X) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have c1 := (Finset.card_le_card sub).trans d
    rw [Finset.card_union_of_disjoint dj] at c1
    have i1 := Finset.card_sdiff_add_card_inter X Y
    have i2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at i2
    rw [e]
    omega
  have selfc : (X.filter (fun y => G.Adj y v)).card = c := by
    rw [Finset.filter_true_of_mem (fun y hy' => ((hXm y).mp hy').2)]
    exact hXc
  have sum2 : ∑ v' ∈ A, 2 * (X.filter (fun y => G.Adj y v')).card = 2 * (c * c) := by
    rw [← Finset.mul_sum, ← dc, lhs]
  have split := Finset.add_sum_erase A (fun v' => 2 * (X.filter (fun y => G.Adj y v')).card) hvA
  have rest : (A.erase v).card * c ≤
      ∑ v' ∈ A.erase v, 2 * (X.filter (fun y => G.Adj y v')).card := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun v' hv' => each v' (Finset.mem_of_mem_erase hv'))
  rw [Finset.card_erase_of_mem hvA] at rest
  simp only [selfc] at split
  have pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨v, hvA⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le pos
  rw [hk, Nat.add_sub_cancel_left] at rest
  have fin : c * (A.card + 1) ≤ c * (2 * c) := by
    rw [hk]
    nlinarith
  exact Nat.le_of_mul_le_mul_left fin hc

/-- The equality case gives a Hamiltonian path. -/
theorem eq_trace {c : ℕ} (hc : 3 ≤ c) (h : ClassD G I c) {S A : Finset V} (hS : S ⊆ I)
    (hne : S.Nonempty) (hA : ∀ v, v ∈ A ↔ ∃ y ∈ S, G.Adj y v) {z : V} (hz : z ∉ I)
    (hzS : ∀ y ∈ S, ¬G.Adj y z) (hle : A.card ≤ S.card) : Traceable G := by
  classical
  obtain ⟨hcard, hy, hv⟩ := eq_counts (by omega) h hS hA hz hzS hle
  obtain ⟨y₀, y0I, y0S, adjK, hI, clique⟩ := eq_struct (by omega) h hS hne hA hz hzS hle
  have hAK : ∀ v ∈ A, v ∉ I := by
    intro v hv hvI
    obtain ⟨y, hy, e⟩ := (hA v).mp hv
    exact h.indep y (hS hy) v hvI e
  obtain ⟨y1, hy1⟩ := hne
  obtain ⟨v0, hv0⟩ : A.Nonempty := by
    rw [← Finset.card_pos]
    have := hy y1 hy1
    have := Finset.card_filter_le A (G.Adj y1)
    omega
  have small := eq_small (by omega) h hS hAK hy hv v0 hv0
  have cS : c ≤ S.card := by
    rw [← hv v0 hv0]; exact Finset.card_filter_le _ _
  let E : V → V → Prop := fun x y => x ∈ A ∧ y ∈ S ∧ G.Adj x y
  have disj : Disjoint A S := Finset.disjoint_left.mpr (fun v hvA hvS => hAK v hvA (hS hvS))
  have cyc : EqCyc.HamCyc E (A ∪ S) := by
    apply EqCyc.hamCyc_of_ore disj (fun x y e => ⟨e.1, e.2.1⟩) hcard (by omega)
    intro a ha s hs
    refine le_trans ?_ (Nat.add_le_add
      (Finset.card_le_card (s := S.filter (fun y => G.Adj y a)) ?_)
      (Finset.card_le_card (s := A.filter (G.Adj s)) ?_))
    · rw [hv a ha, hy s hs]
      omega
    · intro y hy'
      simp only [Finset.mem_filter, E] at hy' ⊢
      exact ⟨hy'.1, ha, hy'.1, hy'.2.symm⟩
    · intro r hr
      simp only [Finset.mem_filter, E] at hr ⊢
      exact ⟨hr.1, hr.1, hs, hr.2.symm⟩
  obtain ⟨l, x, y, p, w⟩ := cyc
  obtain ⟨l, x, a, p, haA⟩ : ∃ l x a, EqCyc.Pth E (A ∪ S) l x a ∧ a ∈ A := by
    rcases w with e | e
    · exact ⟨l, x, y, p, e.1⟩
    · exact ⟨l.reverse, y, x, p.rev, e.1⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset V, ∀ v, v ∈ R ↔ v ∉ I ∧ v ∉ A :=
    ⟨Finset.univ.filter (fun v => v ∉ I ∧ v ∉ A), by simp⟩
  refine traceable_of_list (l := l ++ y₀ :: R.toList) ?_ ?_ ?_ (by simp)
  · refine List.isChain_append.mpr ⟨p.chain.imp ?_, ?_, ?_⟩
    · rintro u v (e | e)
      · exact e.2.2
      · exact e.2.2.symm
    · refine List.IsChain.cons ?_ ?_
      · apply List.Pairwise.isChain
        refine List.Pairwise.imp_of_mem ?_ R.nodup_toList
        intro u v hu hv ne
        rw [Finset.mem_toList, hR] at hu hv
        exact clique u v hu.1 hu.2 hv.1 hv.2 ne
      · intro v hv
        have : v ∈ R.toList := List.mem_of_mem_head? hv
        rw [Finset.mem_toList, hR] at this
        exact (adjK v this.1).symm
    · intro u hu v hv
      obtain rfl : a = u := Option.some.inj (p.last.symm.trans (Option.mem_def.mp hu))
      obtain rfl : y₀ = v := Option.some.inj (Option.mem_def.mp hv)
      exact adjK _ (hAK _ haA)
  · rw [List.nodup_append]
    refine ⟨p.nodup, List.nodup_cons.mpr ⟨?_, R.nodup_toList⟩, ?_⟩
    · rw [Finset.mem_toList, hR]; exact fun k => k.1 y0I
    · intro u hu v hv e
      subst e
      rw [p.mem, Finset.mem_union] at hu
      rw [List.mem_cons, Finset.mem_toList, hR] at hv
      rcases hv with rfl | ⟨k1, k2⟩
      · rcases hu with m | m
        · exact hAK _ m y0I
        · exact y0S m
      · rcases hu with m | m
        · exact k2 m
        · exact k1 (hS m)
  · intro v
    rw [List.mem_append, p.mem, List.mem_cons, Finset.mem_toList, hR, Finset.mem_union]
    by_cases vI : v ∈ I
    · rcases hI v vI with m | m <;> tauto
    · by_cases vA : v ∈ A <;> tauto

/-- **Lemma 7.1.** Either `G` is traceable, or strict Hall holds for every nonempty point
set whose neighbourhood misses some vertex of `K`. -/
theorem equality_case [Nonempty V] {c : ℕ} (hc : 3 ≤ c) (h : ClassD G I c) :
    Traceable G ∨ ∀ S : Finset V, S ⊆ I → S.Nonempty → (∃ z, z ∉ I ∧ ∀ y ∈ S, ¬G.Adj y z) →
      S.card + 1 ≤ (Finset.univ.filter fun z => ∃ y ∈ S, G.Adj y z).card := by
  by_cases hR : ∀ S : Finset V, S ⊆ I → S.Nonempty → (∃ z, z ∉ I ∧ ∀ y ∈ S, ¬G.Adj y z) →
      S.card + 1 ≤ (Finset.univ.filter fun z => ∃ y ∈ S, G.Adj y z).card
  · exact Or.inr hR
  · left
    push Not at hR
    obtain ⟨S, hS, hne, ⟨z, hz, hzS⟩, hlt⟩ := hR
    exact eq_trace hc h hS hne (A := Finset.univ.filter fun z => ∃ y ∈ S, G.Adj y z)
      (by simp) hz hzS (by omega)

end W199

#print axioms W199.equality_case
