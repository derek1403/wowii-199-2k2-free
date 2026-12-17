import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Split graphs for the split endpoint theorem (Theorem 4.1)

The setting of the first paper's formalization (`split_submission/Lean/B.lean`),
without the virtual universal clique vertex and over an arbitrary vertex type.
A split graph is given by its clique `K`, its independent set `I` and the incidence
relation `edge y u` between a point `y` and a clique vertex `u`. Clique vertices and
points are tagged by `Sum.inl` and `Sum.inr`.
-/

namespace W199.Split

open List

structure SplitGraph (V : Type*) where
  K : Finset V
  I : Finset V
  /-- `edge y u`: the point `y` is adjacent to the clique vertex `u`. -/
  edge : V → V → Bool

variable {V : Type*} [DecidableEq V]

abbrev Vertex (V : Type*) := V ⊕ V
def cl (u : V) : Vertex V := .inl u
def pt (y : V) : Vertex V := .inr y

/-- Neighbours of a point. -/
def SplitGraph.N (G : SplitGraph V) (y : V) : Finset V := G.K.filter (fun u => G.edge y u)
/-- The row of a clique vertex. -/
def SplitGraph.R (G : SplitGraph V) (u : V) : Finset V := G.I.filter (fun y => G.edge y u)

/-- The hypotheses of Theorem 4.1: the numerical conditions and (SH). Empty rows are
allowed. -/
structure ClassF (G : SplitGraph V) (c : ℤ) : Prop where
  ne : G.K.Nonempty
  deg : ∀ y ∈ G.I, c ≤ ((G.N y).card : ℤ)
  row : ∀ u ∈ G.K, ((G.R u).card : ℤ) ≤ c + 1
  dist : ∀ u ∈ G.K, ∀ v ∈ G.K, (((G.R u \ G.R v) ∪ (G.R v \ G.R u)).card : ℤ) ≤ c
  hall : ∀ S ⊆ G.I, S.Nonempty →
    S.card + 1 ≤ (G.K.filter fun u => ∃ y ∈ S, G.edge y u = true).card

/-- Adjacency in the split graph. Only queried on distinct consecutive entries. -/
def Link (G : SplitGraph V) : Vertex V → Vertex V → Prop
  | .inl _, .inl _ => True
  | .inl u, .inr y | .inr y, .inl u => G.edge y u = true
  | .inr _, .inr _ => False

noncomputable def ground (G : SplitGraph V) : List (Vertex V) :=
  G.K.toList.map cl ++ G.I.toList.map pt

def CliqueEnded (l : List (Vertex V)) : Prop :=
  (∃ u, l.head? = some (cl u)) ∧ ∃ v, l.getLast? = some (cl v)

/-- A Hamiltonian path with both ends in the clique. -/
def KTrace (G : SplitGraph V) : Prop :=
  ∃ l, Perm l (ground G) ∧ IsChain (Link G) l ∧ CliqueEnded l

/-- A smallest counterexample for fixed `c`. -/
def Minimal (c : ℤ) (G : SplitGraph V) : Prop :=
  ClassF G c ∧ ¬KTrace G ∧
    ∀ J : SplitGraph V, ClassF J c → J.K.card + J.I.card < G.K.card + G.I.card → KTrace J

end W199.Split
