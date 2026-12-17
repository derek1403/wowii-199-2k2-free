import W199.Trace.SmallTwoC

/-!
# Proposition A.2: the classes `D_1` and `D_2`

The proof is in `SmallBase` (tools), `SmallHub` (few points, and `D_1`) and
`SmallTwoA`, `SmallTwoB`, `SmallTwoC` (`D_2`).
-/

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

/-- **Proposition A.2.** -/
theorem small_case [Nonempty V] {c : ℕ} (hc : 1 ≤ c) (hc2 : c ≤ 2) (h : ClassD G I c) :
    Traceable G := by
  obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
  · exact case_one h
  · exact case_two h

end W199
