import W199.Completion
import W199.Reduction
import W199.Join.Main
import W199.Split.Bridge

/-!
# Statements of the main intermediate results

Numbering follows the paper. The proofs are in the modules imported above; this file
restates the results in the form in which the rest of the project uses them.
-/

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

/-- **Lemma 2.2** (reduction). A connected `2K₂`-free graph on at least two vertices
whose induced trees have at most `κ + 2` vertices lies in `D_κ`, with `κ ≥ 1`. -/
theorem reduction [Nontrivial V] (hconn : G.Connected) (hfree : TwoKTwoFree G)
    (htree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    1 ≤ vertexConnectivity G ∧ ∃ I : Finset V, ClassD G I (vertexConnectivity G) := by
  exact reduction' hconn hfree htree

/-- **Theorem 4.1** (split endpoint theorem). Empty rows and all values of `m`
are allowed; `I` need not be maximum. -/
theorem split_endpoint {c : ℕ} (hc : 3 ≤ c) (hI : Indep G I) (hK : KClique G I)
    (hne : ∃ z, z ∉ I) (hnum : Numerical G I c) (hSH : StrictHall G I) : KHam G I :=
  split_endpoint' hc hI hK hne hnum hSH

end W199
