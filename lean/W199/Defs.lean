import Mathlib

/-!
# Basic definitions

`largestInducedTreeSize` and `vertexConnectivity` are copied verbatim from
`FormalConjecturesForMathlib` (commit 9097e2f), which is where the formal statement of
Written on the Wall II, Conjecture 199 takes them from. Everything else follows
Definition 2.1 of the paper.
-/

namespace W199

open SimpleGraph

/-- Number of vertices in a largest induced subtree. Verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/LargestInducedTree.lean`. -/
noncomputable def largestInducedTreeSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

open scoped Classical in
/-- Vertex connectivity with the complete-graph convention. Verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean`. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

/-- The conclusion of Conjecture 199, in the form used by its formal statement. -/
def Traceable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- No induced `2K₂`: two disjoint edges always have an edge between them. -/
def TwoKTwoFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

section Partition

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V)

/-- The row `R_z = N(z) ∩ I`. Vertices outside `I` form `K`. -/
def row (z : V) : Finset V := I.filter (G.Adj z)

/-- `I` is independent. -/
def Indep : Prop := ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y

/-- Condition (H): an independent set of rows sees at least as many points. -/
def HallK : Prop :=
  ∀ J : Finset V, (∀ z ∈ J, z ∉ I) → (∀ z ∈ J, ∀ w ∈ J, ¬G.Adj z w) →
    J.card ≤ (J.biUnion (row G I)).card

/-- Condition (N): nonadjacent vertices of `K` have comparable rows. -/
def Nested : Prop :=
  ∀ z w : V, z ∉ I → w ∉ I → z ≠ w → ¬G.Adj z w →
    row G I z ⊆ row G I w ∨ row G I w ⊆ row G I z

/-- The numerical conditions (2.1). -/
structure Numerical [Fintype V] (c : ℕ) : Prop where
  deg : ∀ y ∈ I, c ≤ G.degree y
  rowle : ∀ z, z ∉ I → (row G I z).card ≤ c + 1
  dist : ∀ z w, z ∉ I → w ∉ I → (symmDiff (row G I z) (row G I w)).card ≤ c

/-- The class `D_c` with a fixed admissible partition. -/
structure ClassD [Fintype V] (c : ℕ) : Prop where
  indep : Indep G I
  hall : HallK G I
  nested : Nested G I
  num : Numerical G I c

/-- Condition (SH): every nonempty point set has at least one more neighbour. -/
def StrictHall [Fintype V] : Prop :=
  ∀ S : Finset V, S ⊆ I → S.Nonempty →
    S.card + 1 ≤ (Finset.univ.filter fun z => ∃ y ∈ S, G.Adj y z).card

/-- `K` is a clique. -/
def KClique : Prop := ∀ z w : V, z ∉ I → w ∉ I → z ≠ w → G.Adj z w

/-- Both ends of a list lie in `K`. -/
def KEnded (l : List V) : Prop :=
  (∃ a ∈ l.head?, a ∉ I) ∧ ∃ b ∈ l.getLast?, b ∉ I

/-- A `K`-ended Hamiltonian path, as a list of vertices. -/
def KHam [Fintype V] : Prop :=
  ∃ l : List V, l.IsChain G.Adj ∧ l.Nodup ∧ (∀ v, v ∈ l) ∧ KEnded I l

/-- An alternating `K`-ended path: consecutive vertices are adjacent and lie on
different sides. A single vertex of `K` is allowed. -/
def AltPath (l : List V) : Prop :=
  l.IsChain (fun a b => G.Adj a b ∧ (a ∈ I ↔ b ∉ I)) ∧ KEnded I l

/-- A spanning cover by one or more disjoint alternating `K`-ended paths. -/
def AltCover [Fintype V] (C : List (List V)) : Prop :=
  C ≠ [] ∧ (∀ p ∈ C, AltPath G I p) ∧ C.flatten.Nodup ∧ ∀ v, v ∈ C.flatten

/-- The completion `G⁺`: all pairs in `K` become adjacent. -/
def completion : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ a ∉ I ∧ b ∉ I)
  symm := ⟨by
    rintro a b (h | ⟨h, ha, hb⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, hb, ha⟩⟩
  loopless := ⟨by
    rintro a (h | ⟨h, -, -⟩)
    · exact G.loopless.irrefl a h
    · exact h rfl⟩

instance : DecidableRel (completion G I).Adj := fun a b => by
  unfold completion; infer_instance

end Partition

end W199
