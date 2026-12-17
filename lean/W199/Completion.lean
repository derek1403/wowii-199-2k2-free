import W199.Basic

/-!
# Lemma 2.4, the direction needed for Corollary 3.7

Cutting a `K`-ended Hamiltonian path of the completion at its edges inside `K`
leaves an alternating cover of `G`.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

theorem split_alt (hI : Indep G I) (l : List V) (hc : l.IsChain (completion G I).Adj)
    (hk : KEnded I l) :
    ∃ C : List (List V), C ≠ [] ∧ (∀ p ∈ C, AltPath G I p) ∧ C.flatten = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  match l, hc, hk, hn with
  | [], _, hk, _ =>
    obtain ⟨⟨a, ha, -⟩, -⟩ := hk
    simp at ha
  | [a], _, hk, _ =>
    exact ⟨[[a]], by simp, by
      intro p hp
      simp at hp
      subst hp
      exact ⟨List.isChain_singleton a, hk⟩, by simp⟩
  | a :: b :: t, hc, hk, hn =>
    obtain ⟨⟨a1, ha1, haI⟩, e, he, heI⟩ := hk
    simp at ha1
    subst ha1
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at he
    by_cases hb : b ∈ I
    · match t, hc, he, hn with
      | [], _, he, _ =>
        simp at he
        subst he
        exact absurd hb heI
      | c :: t, hc, he, hn =>
        have hc2 := hc.2
        rw [List.isChain_cons_cons] at hc2
        have hab : G.Adj a b := (completion_adj_of_mem hb).1 hc.1
        have hbc : G.Adj b c := (completion_adj_of_mem' hb).1 hc2.1
        have hcI : c ∉ I := fun h => hI b hb c h hbc
        rw [List.getLast?_cons_cons] at he
        obtain ⟨C, hCne, hC, hflat⟩ := ih (c :: t).length (by simp at hn ⊢; omega) (c :: t)
          hc2.2 ⟨⟨c, by simp, hcI⟩, e, he, heI⟩ rfl
        obtain ⟨p, C', rfl⟩ := List.exists_cons_of_ne_nil hCne
        obtain ⟨hpc, hpk⟩ := hC p (by simp)
        obtain ⟨⟨c', hc', -⟩, e', he', he'I⟩ := hpk
        obtain ⟨c'', p', rfl⟩ : ∃ c'' p', p = c'' :: p' := by
          cases p with
          | nil => simp at hc'
          | cons x y => exact ⟨x, y, rfl⟩
        have hcc : c'' = c := by
          simp at hflat
          exact hflat.1
        subst hcc
        refine ⟨(a :: b :: c'' :: p') :: C', by simp, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · refine ⟨?_, ⟨a, by simp, haI⟩, e', ?_, he'I⟩
            · rw [List.isChain_cons_cons, List.isChain_cons_cons]
              exact ⟨⟨hab, by simp [haI, hb]⟩, ⟨hbc, by simp [hb, hcI]⟩, hpc⟩
            · rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
              exact he'
          · exact hC q (List.mem_cons_of_mem _ hq)
        · simp at hflat ⊢
          exact hflat
    · obtain ⟨C, hCne, hC, hflat⟩ := ih (b :: t).length (by simp at hn ⊢; omega) (b :: t)
        hc.2 ⟨⟨b, by simp, hb⟩, e, he, heI⟩ rfl
      refine ⟨[a] :: C, by simp, ?_, by simp [hflat]⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨List.isChain_singleton a, ⟨a, by simp, haI⟩, a, by simp, haI⟩
      · exact hC q hq

/-- **Lemma 2.4**, the direction used here. -/
theorem altCover_of_completion (hI : Indep G I) (h : KHam (completion G I) I) :
    ∃ C : List (List V), AltCover G I C := by
  obtain ⟨l, hc, hn, hall, hk⟩ := h
  obtain ⟨C, hCne, hC, hflat⟩ := split_alt hI l hc hk
  exact ⟨C, hCne, hC, hflat ▸ hn, hflat ▸ hall⟩

end W199
