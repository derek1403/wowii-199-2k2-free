import W199.Join.Clean

/-!
# The pivot path and the enlarged reserve (Lemma 3.5, first paragraph)

Among the ends of clean paths choose one, `vA`, with the smallest row; `P` is its
path and `vB` the other end of `P`. Put `U = R_vA` if `R_vA ⊆ R_vB`, and
`U = R_vA ∪ R_vB` otherwise. Under failure every end of every other clean path
contains `U`.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X : Finset V}

theorem row_subset (a : V) : row G I a ⊆ I := Finset.filter_subset _ _

theorem Clean.full {C : List (List V)} (hC : RegCover G K I X C) {p : List V} (hp : p ∈ C)
    (hc : Clean G I X p) {a : V} (ha : IsEnd a p) : Full G I X a :=
  (hC.reg p hp a ha).resolve_left (hc a ha)

theorem pivot (hH : HallOn G K I) (hN : NestedOn G K I) (hno : ¬KHamOn G K I)
    {C : List (List V)} (hC : RegCover G K I X C) (hlen : C.length = X.card + 2) :
    ∃ (P Q : List V) (rest : List (List V)) (vA vB : V) (U : Finset V),
      C.Perm (P :: Q :: rest) ∧ Clean G I X P ∧ Clean G I X Q ∧
      (endsOf P).Perm [vA, vB] ∧
      (U = row G I vA ∨ (U = row G I vA ∪ row G I vB ∧ ¬row G I vA ⊆ row G I vB ∧
        ¬row G I vB ⊆ row G I vA)) ∧
      row G I vA ⊆ U ∧ X ⊂ U ∧ U ⊆ I ∧
      (∀ r ∈ Q :: rest, Clean G I X r → ∀ c, IsEnd c r → U ⊆ row G I c) ∧
      ∀ y ∈ U, G.Adj vA y ∨ G.Adj vB y := by
  classical
  obtain ⟨p0, q0, rest0, hperm0, hcp0, hcq0⟩ := two_clean hH hN hC hlen
  have hp0 : p0 ∈ C := hperm0.mem_iff.2 (by simp)
  have hq0 : q0 ∈ C := hperm0.mem_iff.2 (by simp)
  have hne0 : p0 ≠ q0 := by
    have := hC.pathSys.perm hperm0.symm
    intro h
    subst h
    obtain ⟨v, t, hvt⟩ := List.exists_cons_of_ne_nil (this.ne p0 (by simp))
    have hv : v ∈ p0 := by rw [hvt]; simp
    have hnd := this.nodup
    simp only [List.flatten_cons] at hnd
    exact (List.nodup_append.1 hnd).2.2 v hv v (List.mem_append_left _ hv) rfl
  -- ends of clean paths
  let E : Finset V := ((C.filter (fun p => decide (Clean G I X p))).flatMap endsOf).toFinset
  have hEmem : ∀ a, a ∈ E ↔ ∃ p ∈ C, Clean G I X p ∧ IsEnd a p := by
    intro a
    simp only [E, List.mem_toFinset, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
      mem_endsOf]
    constructor
    · rintro ⟨p, ⟨hp, hc⟩, ha⟩; exact ⟨p, hp, hc, ha⟩
    · rintro ⟨p, hp, hc, ha⟩; exact ⟨p, ⟨hp, hc⟩, ha⟩
  have hEne : E.Nonempty := by
    obtain ⟨h, hh⟩ : ∃ h, p0.head? = some h :=
      ⟨_, List.head?_eq_some_head (hC.pathSys.ne p0 hp0)⟩
    exact ⟨h, (hEmem h).2 ⟨p0, hp0, hcp0, Or.inl hh⟩⟩
  obtain ⟨vA, hvA, hmin⟩ := E.exists_min_image (fun a => (row G I a).card) hEne
  obtain ⟨P, hP, hcP, hAP⟩ := (hEmem vA).1 hvA
  have hperm1 : C.Perm (P :: C.erase P) := List.perm_cons_erase hP
  obtain ⟨Q, hQ, hcQ⟩ : ∃ Q ∈ C.erase P, Clean G I X Q := by
    by_cases h : p0 = P
    · exact ⟨q0, (List.mem_erase_of_ne (h ▸ hne0.symm)).2 hq0, hcq0⟩
    · exact ⟨p0, (List.mem_erase_of_ne h).2 hp0, hcp0⟩
  have hperm2 : (C.erase P).Perm (Q :: (C.erase P).erase Q) := List.perm_cons_erase hQ
  set rest := (C.erase P).erase Q
  have hperm : C.Perm (P :: Q :: rest) := hperm1.trans (hperm2.cons P)
  have hPne := hC.pathSys.ne P hP
  obtain ⟨h, hh⟩ : ∃ h, P.head? = some h := ⟨_, List.head?_eq_some_head hPne⟩
  obtain ⟨l, hl⟩ : ∃ l, P.getLast? = some l := ⟨_, List.getLast?_eq_some_getLast hPne⟩
  obtain ⟨vB, hBP, hends⟩ : ∃ vB, IsEnd vB P ∧ (endsOf P).Perm [vA, vB] := by
    rw [endsOf_eq hh hl]
    rcases hAP with h1 | h1
    · rw [Option.mem_unique h1 hh]
      exact ⟨l, Or.inr hl, .refl _⟩
    · rw [Option.mem_unique h1 hl]
      exact ⟨h, Or.inl hh, List.Perm.swap _ _ _⟩
  have hAK := (hC.cover.kend P hP).mem_K hAP
  have hBK := (hC.cover.kend P hP).mem_K hBP
  -- ends of other clean paths are comparable with both rows
  have other : ∀ r ∈ Q :: rest, Clean G I X r → ∀ c, IsEnd c r →
      row G I vA ⊆ row G I c ∧ (row G I vB ⊆ row G I c ∨ row G I c ⊆ row G I vB) := by
    intro r hr hcr c hc
    have hrC : r ∈ C := hperm.mem_iff.2 (List.mem_cons_of_mem _ hr)
    obtain ⟨rest', hp'⟩ : ∃ rest', (Q :: rest).Perm (r :: rest') :=
      ⟨_, List.perm_cons_erase hr⟩
    have hperm' : C.Perm (P :: r :: rest') := hperm.trans (hp'.cons P)
    have hcK := (hC.cover.kend r hrC).mem_K hc
    have hdisj : ∀ u ∈ P, ∀ w ∈ r, u ≠ w := by
      have hnd := (hC.pathSys.perm hperm'.symm).nodup
      simp only [List.flatten_cons] at hnd
      exact fun u hu w hw => (List.nodup_append.1 hnd).2.2 u hu w (List.mem_append_left _ hw)
    have nA := no_cross hH hN hno hC hlen hperm' hAP hc
    have nB := no_cross hH hN hno hC hlen hperm' hBP hc
    refine ⟨?_, hN vB c hBK hcK (hdisj vB hBP.mem c hc.mem) nB⟩
    rcases hN vA c hAK hcK (hdisj vA hAP.mem c hc.mem) nA with h1 | h1
    · exact h1
    · have := hmin c ((hEmem c).2 ⟨r, hrC, hcr, hc⟩)
      rw [Finset.eq_of_subset_of_card_le h1 this]
  have hAfull : Full G I X vA := hcP.full hC hP hAP
  have hXA : X ⊂ row G I vA := ⟨hAfull, hcP vA hAP⟩
  have adjA : ∀ y ∈ row G I vA, G.Adj vA y := fun y hy => (Finset.mem_filter.1 hy).2
  have adjB : ∀ y ∈ row G I vB, G.Adj vB y := fun y hy => (Finset.mem_filter.1 hy).2
  by_cases hsub : row G I vA ⊆ row G I vB
  · exact ⟨P, Q, rest, vA, vB, row G I vA, hperm, hcP, hcQ, hends, Or.inl rfl, subset_rfl,
      hXA, row_subset vA, fun r hr hcr c hc => (other r hr hcr c hc).1,
      fun y hy => Or.inl (adjA y hy)⟩
  · have hsub' : ¬row G I vB ⊆ row G I vA := by
      intro h1
      have h2 := hmin vB ((hEmem vB).2 ⟨P, hP, hcP, hBP⟩)
      exact hsub (Finset.eq_of_subset_of_card_le h1 h2 ▸ subset_rfl)
    refine ⟨P, Q, rest, vA, vB, row G I vA ∪ row G I vB, hperm, hcP, hcQ, hends,
      Or.inr ⟨rfl, hsub, hsub'⟩, Finset.subset_union_left,
      Finset.ssubset_of_ssubset_of_subset hXA Finset.subset_union_left,
      Finset.union_subset (row_subset vA) (row_subset vB), ?_, ?_⟩
    · intro r hr hcr c hc
      obtain ⟨h1, h2 | h2⟩ := other r hr hcr c hc
      · exact Finset.union_subset h1 h2
      · exact absurd (h1.trans h2) hsub
    · intro y hy
      rcases Finset.mem_union.1 hy with h1 | h1
      · exact Or.inl (adjA y h1)
      · exact Or.inr (adjB y h1)

end W199
