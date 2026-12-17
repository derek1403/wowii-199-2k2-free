import W199.Join.Grow2

/-!
# The growth step (Lemmas 3.5 and 3.6)

If no `K`-ended Hamiltonian path exists, a regular cover with `|X| + 2` paths can be
replaced by a regular cover with `|X'| + 2` paths off a strictly larger reserve `X'`.
The first enlargement (Sections 3 and 4) cuts `U \ X` out of the cover; `grow2`
(Section 5) is the second enlargement, needed when one piece is exceptional.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X : Finset V}

theorem perm_two {α : Type*} [DecidableEq α] {C : List α} {p q : α} (hp : p ∈ C) (hq : q ∈ C)
    (hne : p ≠ q) : ∃ rest, C.Perm (p :: q :: rest) :=
  ⟨_, (List.perm_cons_erase hp).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).2 hq)).cons p)⟩

theorem perm_three {α : Type*} [DecidableEq α] {C rest : List α} {p P Q : α}
    (h : C.Perm (P :: Q :: rest)) (hp : p ∈ C) (h1 : p ≠ P) (h2 : p ≠ Q) :
    ∃ rest', C.Perm (p :: P :: Q :: rest') := by
  have hpr : p ∈ rest := by
    have := h.mem_iff.1 hp
    simp only [List.mem_cons] at this
    tauto
  refine ⟨rest.erase p, h.trans ?_⟩
  have h3 : (P :: Q :: rest).Perm (P :: Q :: p :: rest.erase p) :=
    ((List.perm_cons_erase hpr).cons Q).cons P
  exact h3.trans (by
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
    abel)

theorem isEnd_reverse {a : V} {W : List V} : IsEnd a W.reverse ↔ IsEnd a W := by
  simp only [IsEnd, List.head?_reverse, List.getLast?_reverse]
  exact or_comm

theorem orient_pair {W : List V} {v z : V} (hv : IsEnd v W) (hz : IsEnd z W) (hne : v ≠ z) :
    ∃ W' : List V, (W' = W ∨ W' = W.reverse) ∧ W'.head? = some v ∧ W'.getLast? = some z := by
  rcases hv with hv | hv <;> rcases hz with hz | hz
  · exact absurd (Option.mem_unique hv hz) hne
  · exact ⟨W, Or.inl rfl, hv, hz⟩
  · exact ⟨W.reverse, Or.inr rfl, by rw [List.head?_reverse]; exact hv,
      by rw [List.getLast?_reverse]; exact hz⟩
  · exact absurd (Option.mem_unique hv hz) hne

theorem grow (hI : Indep G I) (hd : Disjoint K I) (hH : HallOn G K I) (hN : NestedOn G K I)
    (hno : ¬KHamOn G K I) {C : List (List V)} (hC : RegCover G K I X C)
    (hlen : C.length = X.card + 2) :
    ∃ (X' : Finset V) (C' : List (List V)),
      X ⊂ X' ∧ RegCover G K I X' C' ∧ C'.length = X'.card + 2 := by
  obtain ⟨P, Q, rest, vA, vB, U, hperm, hcP, hcQ, hends, hUcase, hAU, hXU, hUI, hother, hUadj⟩ :=
    pivot hH hN hno hC hlen
  have hYI : U \ X ⊆ I := fun y hy => hUI (Finset.mem_sdiff.1 hy).1
  have hYK : ∀ y ∈ U \ X, y ∉ K := fun y hy hK => Finset.disjoint_left.1 hd hK (hYI hy)
  have hPC : P ∈ C := hperm.mem_iff.2 (by simp)
  have hQC : Q ∈ C := hperm.mem_iff.2 (by simp)
  have hvA : IsEnd vA P := mem_endsOf.1 (hends.mem_iff.2 (by simp))
  have hvB : IsEnd vB P := mem_endsOf.1 (hends.mem_iff.2 (by simp))
  have hvAK := (hC.cover.kend P hPC).mem_K hvA
  have hvBK := (hC.cover.kend P hPC).mem_K hvB
  have hQadj : ∀ c, IsEnd c Q → ∀ y ∈ U \ X, G.Adj c y := fun c hc y hy =>
    (Finset.mem_filter.1 (hother Q (by simp) hcQ c hc (Finset.mem_sdiff.1 hy).1)).2
  have hPadj : ∀ y ∈ U \ X, ∃ c, IsEnd c P ∧ G.Adj c y := by
    intro y hy
    rcases hUadj y (Finset.mem_sdiff.1 hy).1 with h | h
    · exact ⟨vA, hvA, h⟩
    · exact ⟨vB, hvB, h⟩
  have hPf : ∀ c, IsEnd c P → Full G I X c := fun c hc => hcP.full hC hPC hc
  have hQf : ∀ c, IsEnd c Q → Full G I X c := fun c hc => hcQ.full hC hQC hc
  have hnas : ∀ p ∈ C, (∃ y ∈ p, y ∈ U \ X) → NoAdjSmall G I X p := by
    rintro p hp ⟨y, hyp, hyY⟩
    by_cases hpQ : p = Q
    · subst hpQ
      intro a b ha _ sa _ _
      exact hcQ a ha sa
    · obtain ⟨rest', hperm'⟩ := perm_two hp hQC hpQ
      exact prelim hI hH hN hno hC hlen hperm' hcQ hyp (hYI hyY) (hYK y hyY)
        (fun c hc => hQadj c hc y hyY)
  have h3 : ∀ y ∈ U \ X, 3 ≤ (slots C).countP (fun σ => decide (σ ∈ K ∧ G.Adj y σ)) := by
    intro y hy
    have h1 := (slots_perm hperm).countP_eq (fun σ => decide (σ ∈ K ∧ G.Adj y σ))
    rw [slots_cons, slots_cons, List.countP_append, List.countP_append] at h1
    obtain ⟨c, hc, hcy⟩ := hPadj y hy
    have h2 := countP_endsOf_pos (P := fun σ => decide (σ ∈ K ∧ G.Adj y σ)) hc
      (by simpa using ⟨(hC.cover.kend P hPC).mem_K hc, hcy.symm⟩)
    have h4 := countP_endsOf_all (P := fun σ => decide (σ ∈ K ∧ G.Adj y σ))
      (hC.pathSys.ne Q hQC)
      (fun c hc => by simpa using ⟨(hC.cover.kend Q hQC).mem_K hc, (hQadj c hc y hy).symm⟩)
    omega
  have hcyc : ∀ p ∈ C, ∀ L Zc R y0, CycleAt G (U \ X) p L Zc R y0 → KHamOn G K I := by
    intro p hp L Zc R y0 hc
    by_cases hpP : p = P
    · subst hpP
      exact cycle_P hI hd hH hN hC.sub hC.cover hC.apart hlen hperm hYI hc hPf hPadj hQf hQadj
        (fun r hr => hC.reg r (hperm.mem_iff.2 (by simp [hr])))
    by_cases hpQ : p = Q
    · subst hpQ
      exact cycle_Q hI hd hH hN hC.sub hC.cover hC.apart hlen
        (hperm.trans (List.Perm.swap _ _ rest)) hYI hc hQadj hPf hPadj
        (fun r hr => hC.reg r (hperm.mem_iff.2 (by simp [hr])))
    · obtain ⟨rest', hperm'⟩ := perm_three hperm hp hpP hpQ
      obtain ⟨c, hcP', hcy⟩ := hPadj y0 hc.y0Y
      obtain ⟨E', hE'c, hE'p, hE'e, hE'l⟩ := orient_last (hC.cover.chain P hPC) (mem_endsOf.2 hcP')
      have hE'ne : E' ≠ [] := by
        rintro rfl
        exact hC.pathSys.ne P hPC (List.perm_nil.1 hE'p.symm)
      obtain ⟨e1, he1⟩ : ∃ e1, E'.head? = some e1 := ⟨_, List.head?_eq_some_head hE'ne⟩
      have he1P : IsEnd e1 P := mem_endsOf.1 (hE'e.mem_iff.1 (mem_endsOf.2 (Or.inl he1)))
      have hy0p : y0 ∈ p := by
        rw [hc.eq]
        simp [hc.mem]
      exact cycle_gen hI hd hH hN hC.sub hC.cover hC.apart hlen hperm' hYI hc hE'c hE'p he1
        ((hC.cover.kend P hPC).mem_K he1P) (hPf e1 he1P) hE'l hcy hQadj
        (fun r hr => hC.reg r (hperm'.mem_iff.2 (by
          simp only [List.mem_cons] at hr ⊢
          tauto)))
        (hnas p hp ⟨y0, hy0p, hc.y0Y⟩)
  have hS0 := sep_engine hI hH hN hC.sub (C₀ := C) (W₀ := []) (by simpa using hC.cover)
    (by simpa using hC.apart) (by simpa using hlen) (Or.inl rfl) hC.reg hYI hYK h3 hnas hcyc
  have hS : (C.flatMap (cutAt (U \ X))).Pairwise (NoEdge G) :=
    hS0.imp (fun h a b ha hb hab => hno (h a b ha hb hab))
  obtain ⟨hC', hlen'⟩ := cut_cover hI hd hC.cover hXU.subset hUI
  have hlenU : (C.flatMap (cutAt (U \ X))).length = U.card + 2 := by
    have := Finset.card_sdiff_add_card_eq_card hXU.subset
    omega
  have hPS : PathSys G (C.flatMap (cutAt (U \ X))) :=
    ⟨hC'.chain, fun p hp => (hC'.kend p hp).ne_nil, hC'.nodup⟩
  have : Std.Symm (NoEdge G) := ⟨fun _ _ h => h.symm⟩
  have hPnd : P.Nodup := (List.nodup_flatten.1 hC.cover.nodup).1 P hPC
  obtain ⟨πA, hπA0, hendA⟩ := old_end_piece (Y := U \ X) hPnd hvA (fun h => hYK vA h hvAK)
  have hπA : πA ∈ C.flatMap (cutAt (U \ X)) := List.mem_flatMap.2 ⟨P, hPC, hπA0⟩
  rcases hUcase with hU | ⟨hU, hAB, hBA⟩
  · -- `U` is the row of `vA`
    have hregoff : ∀ π ∈ C.flatMap (cutAt (U \ X)), π ≠ πA → RegEnds G I U π := by
      intro π hπ hne c hc
      have hcK := (hC'.kend π hπ).mem_K hc
      have hcv : vA ≠ c := by
        rintro rfl
        exact hne (hPS.eq_of_mem hπ hπA hc.mem hendA.mem)
      rcases hN vA c hvAK hcK hcv (hS.forall hπA hπ (Ne.symm hne) vA c hendA hc) with h | h
      · right; rw [hU]; exact h
      · left; rw [hU]; exact h
    by_cases hWreg : RegEnds G I U πA
    · refine ⟨U, _, hXU, ⟨hC', hUI, ?_, hS.imp NoEdge.apart⟩, hlenU⟩
      intro π hπ
      by_cases h : π = πA
      · rw [h]; exact hWreg
      · exact hregoff π hπ h
    · obtain ⟨z, hzW, hzbad⟩ : ∃ z, IsEnd z πA ∧ ¬(Small G I U z ∨ Full G I U z) := by
        by_contra hcon
        exact hWreg (fun c hc => by
          by_contra h
          exact hcon ⟨c, hc, h⟩)
      have hz1 : ¬row G I z ⊆ U := fun h => hzbad (Or.inl h)
      have hz2 : ¬U ⊆ row G I z := fun h => hzbad (Or.inr h)
      have hvz : vA ≠ z := by
        rintro rfl
        exact hz1 (hU ▸ subset_rfl)
      obtain ⟨W, hWW, hWv, hWz⟩ := orient_pair hendA hzW hvz
      have hWperm : W.Perm πA := by
        rcases hWW with rfl | rfl
        · exact .refl _
        · exact List.reverse_perm _
      have hWend : ∀ a, IsEnd a W → IsEnd a πA := by
        intro a ha
        rcases hWW with rfl | rfl
        · exact ha
        · exact isEnd_reverse.1 ha
      have hp1 := List.perm_cons_erase hπA
      set C1 := (C.flatMap (cutAt (U \ X))).erase πA with hC1
      have hC1mem : ∀ r ∈ C1, r ∈ C.flatMap (cutAt (U \ X)) := fun r hr =>
        hp1.mem_iff.2 (List.mem_cons_of_mem _ hr)
      have hpw := (hp1.pairwise_iff (fun {_ _} h => NoEdge.symm h)).1 hS
      rw [List.pairwise_cons] at hpw
      have hdisj := (hPS.perm hp1.symm).pairwise_disjoint
      rw [List.pairwise_cons] at hdisj
      have hC1ne : ∀ r ∈ C1, r ≠ πA := by
        rintro r hr rfl
        exact hdisj.1 r hr hendA.mem hendA.mem
      have hCov : CoverOn G K I U (W :: C1) := by
        refine hC'.of_perm ?_ ?_ ?_
        · intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · rcases hWW with rfl | rfl
            · exact hC'.chain _ hπA
            · exact isChain_reverse_adj (hC'.chain _ hπA)
          · exact hC'.chain r (hC1mem r hr)
        · intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · rcases hWW with rfl | rfl
            · exact hC'.kend _ hπA
            · exact (hC'.kend _ hπA).reverse
          · exact hC'.kend r (hC1mem r hr)
        · refine List.Perm.trans ?_ hp1.flatten.symm
          simp only [List.flatten_cons]
          exact hWperm.append_right _
      have hlenW : (W :: C1).length = U.card + 2 := by
        have := hp1.length_eq
        simp only [List.length_cons] at this ⊢
        omega
      have hSW : (W :: C1).Pairwise (NoEdge G) :=
        List.pairwise_cons.2 ⟨fun r hr a b ha hb => hpw.1 r hr a b (hWend a ha) hb, hpw.2⟩
      obtain ⟨X', C'', hUX', hreg', hlen''⟩ := grow2 hI hd hH hN hno hCov hUI hlenW hSW hWv hWz
        hU.symm hz1 hz2 (fun r hr => hregoff r (hC1mem r hr) (hC1ne r hr))
      exact ⟨X', C'', hXU.trans hUX', hreg', hlen''⟩
  · -- the two end rows of `P` are incomparable
    have hvAB : vA ≠ vB := by
      rintro rfl
      exact hAB subset_rfl
    have hadj : G.Adj vA vB := by
      by_contra h
      rcases hN vA vB hvAK hvBK hvAB h with h1 | h1
      · exact hAB h1
      · exact hBA h1
    obtain ⟨πB, hπB0, hendB⟩ := old_end_piece (Y := U \ X) hPnd hvB (fun h => hYK vB h hvBK)
    have hπB : πB ∈ C.flatMap (cutAt (U \ X)) := List.mem_flatMap.2 ⟨P, hPC, hπB0⟩
    have hsame : πA = πB := by
      by_contra hne
      exact hS.forall hπA hπB hne vA vB hendA hendB hadj
    subst hsame
    have hreg := reg_of_two hN hS hC'.kend hπA hendA hendB (ends_cover hendA hendB hvAB)
    rw [← hU] at hreg
    exact ⟨U, _, hXU, ⟨hC', hUI, hreg, hS.imp NoEdge.apart⟩, hlenU⟩

end W199
