import W199.Split.Theorem
import W199.Basic

/-!
# From the split-graph setting to simple graphs

`split_endpoint'` is Theorem 4.1 as stated in `W199/Statements.lean`, deduced from
`Split.split_class`.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph Split

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

variable (G I) in
/-- The split graph on `K = Iᶜ` and `I`. -/
def toSplit : SplitGraph V :=
  ⟨Finset.univ.filter (fun v => v ∉ I), I, fun y u => decide (G.Adj y u)⟩

theorem chain_strengthen {α : Type*} {R : α → α → Prop} {P : α → Prop} :
    ∀ l : List α, l.Nodup → (∀ a ∈ l, P a) → l.IsChain R →
      l.IsChain (fun a b => R a b ∧ P a ∧ P b ∧ a ≠ b)
  | [], _, _, _ => List.isChain_nil
  | [_], _, _, _ => List.isChain_singleton _
  | a :: b :: t, hnd, hP, hc => by
    rw [List.isChain_cons_cons] at hc ⊢
    refine ⟨⟨hc.1, hP a (by simp), hP b (by simp), ?_⟩,
      chain_strengthen (b :: t) (List.nodup_cons.1 hnd).2
        (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hc.2⟩
    rintro rfl
    exact (List.nodup_cons.1 hnd).1 (by simp)

theorem classF_toSplit {c : ℕ} (hI : Indep G I) (hne : ∃ z, z ∉ I) (hnum : Numerical G I c)
    (hSH : StrictHall G I) : ClassF (toSplit G I) (c : ℤ) := by
  have hrow : ∀ u, (toSplit G I).R u = row G I u := by
    intro u
    ext y
    simp [SplitGraph.R, toSplit, row, G.adj_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hne
    exact ⟨z, by simp [toSplit, hz]⟩
  · intro y hy
    have h1 := hnum.deg y hy
    have h2 : (toSplit G I).N y = G.neighborFinset y := by
      ext u
      simp only [SplitGraph.N, toSplit, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨fun hu => hI y hy u hu h, h⟩⟩
    rw [h2, card_neighborFinset_eq_degree]
    exact_mod_cast h1
  · intro u hu
    rw [hrow]
    exact_mod_cast hnum.rowle u (by simpa [toSplit] using hu)
  · intro u hu v hv
    rw [hrow, hrow]
    have := hnum.dist u v (by simpa [toSplit] using hu) (by simpa [toSplit] using hv)
    rw [show symmDiff (row G I u) (row G I v) =
      (row G I u \ row G I v) ∪ (row G I v \ row G I u) from rfl] at this
    exact_mod_cast this
  · intro S hS hSne
    have h1 := hSH S hS hSne
    have h2 : ((toSplit G I).K.filter fun u => ∃ y ∈ S, (toSplit G I).edge y u = true) =
        Finset.univ.filter fun z => ∃ y ∈ S, G.Adj y z := by
      ext u
      simp only [toSplit, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨y, hy, hyu⟩ := h
      exact fun hu => hI y (hS hy) u hu hyu
    rw [h2]
    exact h1

theorem kHam_of_kTrace (hK : KClique G I) (h : KTrace (toSplit G I)) : KHam G I := by
  obtain ⟨l, hperm, hchain, ⟨u, hu⟩, v, hv⟩ := h
  let f : Vertex V → V := Sum.elim id id
  have hground : ∀ a ∈ l, (∀ u, a = cl u → u ∉ I) ∧ ∀ y, a = pt y → y ∈ I := by
    intro a ha
    have := hperm.mem_iff.1 ha
    simp only [ground, toSplit, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and] at this
    constructor
    · rintro u rfl
      rcases this with ⟨w, hw, e⟩ | ⟨w, _, e⟩
      · rw [← show w = u from Sum.inl.inj e]; exact hw
      · exact absurd e (by simp [cl, pt])
    · rintro y rfl
      rcases this with ⟨w, _, e⟩ | ⟨w, hw, e⟩
      · exact absurd e (by simp [cl, pt])
      · rw [← show w = y from Sum.inr.inj e]; exact hw
  have hgnd : (ground (toSplit G I)).Nodup := by
    simp only [ground]
    refine List.nodup_append.2 ⟨(Finset.nodup_toList _).map (fun a b h => Sum.inl.inj h),
      (Finset.nodup_toList _).map (fun a b h => Sum.inr.inj h), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨w, _, rfl⟩ := ha
    obtain ⟨w', _, rfl⟩ := hb
    simp [cl, pt]
  have hnd : l.Nodup := hperm.nodup_iff.2 hgnd
  refine ⟨l.map f, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_map]
    refine (chain_strengthen l hnd hground hchain).imp ?_
    rintro (a | a) (b | b) ⟨hl, ha, hb, hne⟩
    · exact hK a b (ha.1 a rfl) (hb.1 b rfl) (fun h => hne (by rw [h]))
    · simpa [Link, toSplit, f, G.adj_comm] using hl
    · simpa [Link, toSplit, f] using hl
    · exact absurd hl (by simp [Link])
  · have hp : (l.map f).Perm ((ground (toSplit G I)).map f) := hperm.map f
    refine hp.nodup_iff.2 ?_
    simp only [ground, toSplit, List.map_append, List.map_map]
    have e1 : (f ∘ cl : V → V) = id := rfl
    have e2 : (f ∘ pt : V → V) = id := rfl
    rw [e1, e2, List.map_id, List.map_id]
    refine List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rintro rfl
    exact ha hb
  · intro w
    have hp : (l.map f).Perm ((ground (toSplit G I)).map f) := hperm.map f
    rw [hp.mem_iff]
    simp only [ground, toSplit, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : w ∈ I
    · exact Or.inr ⟨w, hw, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
  · refine ⟨⟨u, by rw [List.head?_map, hu]; rfl, ?_⟩, v, by rw [List.getLast?_map, hv]; rfl, ?_⟩
    · exact (hground _ (List.mem_of_mem_head? hu)).1 u rfl
    · exact (hground _ (List.mem_of_mem_getLast? hv)).1 v rfl

/-- **Theorem 4.1**, in the form of `W199/Statements.lean`. -/
theorem split_endpoint' {c : ℕ} (hc : 3 ≤ c) (hI : Indep G I) (hK : KClique G I)
    (hne : ∃ z, z ∉ I) (hnum : Numerical G I c) (hSH : StrictHall G I) : KHam G I :=
  kHam_of_kTrace hK (split_class (c := (c : ℤ)) (by exact_mod_cast hc)
    (classF_toSplit hI hne hnum hSH))

end W199
