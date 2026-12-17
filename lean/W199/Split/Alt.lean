import W199.Split.Dist

/-!
# Spanning alternating paths (Section 7)

`Num` keeps the numerical conditions only; `ATrace` is a Hamiltonian path of the
incidence graph (no edges inside the clique side are used).
-/

namespace W199.Split

open List

variable {V : Type*} [DecidableEq V] {c : ℤ} {G : SplitGraph V}

/-- The numerical conditions (2.1) alone. -/
structure Num (G : SplitGraph V) (c : ℤ) : Prop where
  deg : ∀ y ∈ G.I, c ≤ ((G.N y).card : ℤ)
  row : ∀ u ∈ G.K, ((G.R u).card : ℤ) ≤ c + 1
  dist : ∀ u ∈ G.K, ∀ v ∈ G.K, (((G.R u \ G.R v) ∪ (G.R v \ G.R u)).card : ℤ) ≤ c

theorem ClassF.num (s : ClassF G c) : Num G c := ⟨s.deg, s.row, s.dist⟩

/-- Incidence only. -/
def Inc (G : SplitGraph V) : Vertex V → Vertex V → Prop
  | .inl u, .inr y | .inr y, .inl u => G.edge y u = true
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- A spanning alternating path. -/
def ATrace (G : SplitGraph V) : Prop :=
  ∃ l, Perm l (ground G) ∧ IsChain (Inc G) l

end W199.Split
