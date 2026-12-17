import W199.Join.Finish

/-!
# Covers and regular covers (Definition 3.2)
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X : Finset V}

/-- A cover of `K ∪ (I \ X)` by disjoint paths of `G` with both ends in `K`. -/
structure CoverOn (G : SimpleGraph V) (K I X : Finset V) (C : List (List V)) : Prop where
  chain : ∀ p ∈ C, p.IsChain G.Adj
  kend : ∀ p ∈ C, KEndedOn K p
  nodup : C.flatten.Nodup
  span : ∀ v, v ∈ C.flatten ↔ (v ∈ K ∨ v ∈ I) ∧ v ∉ X

/-- A regular cover off the reserve `X`. -/
structure RegCover (G : SimpleGraph V) [DecidableRel G.Adj] (K I X : Finset V)
    (C : List (List V)) : Prop where
  cover : CoverOn G K I X C
  sub : X ⊆ I
  reg : ∀ p ∈ C, RegEnds G I X p
  apart : C.Pairwise (Apart G I X)

/-- The vertices of a cover may be regrouped into other paths. -/
theorem CoverOn.of_perm {C₁ C₂ : List (List V)} (h : CoverOn G K I X C₁)
    (hc : ∀ p ∈ C₂, p.IsChain G.Adj) (hk : ∀ p ∈ C₂, KEndedOn K p)
    (hp : C₂.flatten.Perm C₁.flatten) : CoverOn G K I X C₂ :=
  ⟨hc, hk, hp.nodup_iff.2 h.nodup, fun v => hp.mem_iff.trans (h.span v)⟩

theorem isChain_reverse_adj {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

theorem KEndedOn.reverse {p : List V} (h : KEndedOn K p) : KEndedOn K p.reverse := by
  obtain ⟨⟨a, ha, haK⟩, b, hb, hbK⟩ := h
  exact ⟨⟨b, by rw [List.head?_reverse]; exact hb, hbK⟩,
    a, by rw [List.getLast?_reverse]; exact ha, haK⟩

/-- A single path covering everything is the required Hamiltonian path. -/
theorem CoverOn.kHamOn_of_singleton {p : List V} (h : CoverOn G K I ∅ [p]) : KHamOn G K I :=
  ⟨p, h.chain p (by simp), by simpa using h.nodup, fun v => by simpa using h.span v,
    h.kend p (by simp)⟩

/-- By (H), no row indexed by `K` is empty. -/
theorem HallOn.not_small_empty (hH : HallOn G K I) {a : V} (ha : a ∈ K) :
    ¬Small G I ∅ a := by
  intro hs
  have h1 := hH {a} (by simpa using ha) (by simp)
  rw [Finset.singleton_biUnion, Finset.subset_empty.1 hs] at h1
  simp at h1

end W199
