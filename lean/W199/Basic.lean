import W199.Defs

/-!
# Lists as paths, and elementary facts about the completion
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

section Walks

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A chain of adjacent vertices is the support of a walk. -/
theorem exists_walk_of_chain : ∀ (l : List V) (a : V), (a :: l).IsChain G.Adj →
    ∃ b, ∃ p : G.Walk a b, p.support = a :: l
  | [], a, _ => ⟨a, Walk.nil, rfl⟩
  | b :: l, a, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨c, p, hp⟩ := exists_walk_of_chain l b h.2
    exact ⟨c, Walk.cons h.1 p, by simp [hp]⟩

/-- A spanning list path gives a Hamiltonian walk. -/
theorem traceable_of_list {l : List V} (hc : l.IsChain G.Adj) (hn : l.Nodup)
    (hall : ∀ v, v ∈ l) (hne : l ≠ []) : Traceable G := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨b, p, hp⟩ := exists_walk_of_chain t a hc
  refine ⟨a, b, p, ?_⟩
  intro v
  rw [hp]
  exact List.count_eq_one_of_mem hn (hall v)

end Walks

section Partition

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V)

theorem KHam.traceable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (h : KHam G I) : Traceable G := by
  obtain ⟨l, hc, hn, hall, ⟨a, ha, -⟩, -⟩ := h
  refine traceable_of_list hc hn hall ?_
  rintro rfl
  simp at ha

variable {G I}

theorem le_completion : G ≤ completion G I := fun _ _ h => Or.inl h

/-- An edge of the completion with an end in `I` is an edge of `G`. -/
theorem completion_adj_of_mem {a b : V} (hb : b ∈ I) :
    (completion G I).Adj a b ↔ G.Adj a b := by
  constructor
  · rintro (h | ⟨-, -, h⟩)
    · exact h
    · exact absurd hb h
  · exact fun h => Or.inl h

theorem completion_adj_of_mem' {a b : V} (ha : a ∈ I) :
    (completion G I).Adj a b ↔ G.Adj a b := by
  rw [adj_comm, completion_adj_of_mem ha, adj_comm]

theorem row_completion (z : V) : row (completion G I) I z = row G I z := by
  ext y
  simp only [row, Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, (completion_adj_of_mem hy).1 h⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, (completion_adj_of_mem hy).2 h⟩

theorem Indep.completion (h : Indep G I) : Indep (completion G I) I :=
  fun x hx y hy hxy => h x hx y hy ((completion_adj_of_mem hy).1 hxy)

theorem kClique_completion : KClique (completion G I) I :=
  fun _ _ hz hw hne => Or.inr ⟨hne, hz, hw⟩

theorem StrictHall.completion [Fintype V] (h : StrictHall G I) :
    StrictHall (completion G I) I := by
  intro S hS hne
  refine (h S hS hne).trans (Finset.card_le_card ?_)
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨y, hy, hyz⟩
  exact ⟨y, hy, Or.inl hyz⟩

theorem Numerical.completion [Fintype V] {c : ℕ} (h : Numerical G I c) :
    Numerical (completion G I) I c where
  deg y hy := by
    refine (h.deg y hy).trans ?_
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card ?_
    intro z
    simp only [mem_neighborFinset]
    exact fun hz => Or.inl hz
  rowle z hz := by rw [row_completion]; exact h.rowle z hz
  dist z w hz hw := by rw [row_completion, row_completion]; exact h.dist z w hz hw

/-- A `K`-ended Hamiltonian path survives the addition of edges. -/
theorem KHam.mono [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {I : Finset V} (hle : G ≤ H) (h : KHam G I) : KHam H I := by
  obtain ⟨l, hc, hn, hall, hk⟩ := h
  exact ⟨l, hc.imp (fun _ _ hab => hle hab), hn, hall, hk⟩

end Partition

end W199
