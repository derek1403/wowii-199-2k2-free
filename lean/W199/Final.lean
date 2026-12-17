import W199.Trace

/-!
# Theorem 1.1
-/

namespace W199

open SimpleGraph

/-- **Theorem 1.1** (the induced-tree theorem): the `2K₂`-free case of
Written on the Wall II, Conjecture 199. The formal statement of the conjecture is
the same without `hfree`, and with `Nontrivial V` in place of `Nonempty V`. -/
theorem induced_tree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (h : G.Connected) (hfree : TwoKTwoFree G)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨v, v, Walk.nil, fun a => ?_⟩
    rw [Subsingleton.elim a v]
    simp
  · obtain ⟨hc, I, hD⟩ := reduction h hfree hκ
    exact classD_traceable hc hD

end W199
