import W199.Statements

/-!
# Deductions between the main results
-/

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

/-- **Corollary 3.7**, first part: `G` and its completion have a `K`-ended
Hamiltonian path simultaneously. -/
theorem endpoint_closure (hI : Indep G I) (hH : HallK G I) (hN : Nested G I) :
    KHam (completion G I) I ↔ KHam G I := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := altCover_of_completion hI h
    exact join hI hH hN hC
  · exact KHam.mono le_completion

/-- **Corollary 3.7**, second part: adding edges inside `K` (in particular a
single missing edge) cannot create a `K`-ended Hamiltonian path. -/
theorem endpoint_closure_edges (hI : Indep G I) (hH : HallK G I) (hN : Nested G I)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hle : ∀ a b, H.Adj a b → G.Adj a b ∨ (a ∉ I ∧ b ∉ I)) (h : KHam H I) : KHam G I := by
  refine (endpoint_closure hI hH hN).1 (KHam.mono ?_ h)
  intro a b hab
  rcases hle a b hab with h | ⟨ha, hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨H.ne_of_adj hab, ha, hb⟩

/-- **Proposition 7.2** (positive surplus and the endpoint conclusion). -/
theorem positive_surplus {c : ℕ} (hc : 3 ≤ c) (h : ClassD G I c) (hne : ∃ z, z ∉ I)
    (hSH : StrictHall G I) : KHam G I :=
  (endpoint_closure h.indep h.hall h.nested).1
    (split_endpoint hc h.indep.completion kClique_completion hne h.num.completion
      hSH.completion)

end W199
