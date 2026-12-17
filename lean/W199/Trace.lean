import W199.Main
import W199.Split.Neg
import W199.Split.Bal
import W199.Trace.Equality
import W199.Trace.Small

/-!
# Theorem 1.2: every graph of `D_c` is traceable (Sections 7 and 8)
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph Split

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

theorem num_toSplit {c : ℕ} (hI : Indep G I) (hnum : Numerical G I c) :
    Num (toSplit G I) (c : ℤ) := by
  have hrow : ∀ u, (toSplit G I).R u = row G I u := by
    intro u
    ext y
    simp [SplitGraph.R, toSplit, row, G.adj_comm]
  refine ⟨?_, ?_, ?_⟩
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

theorem nbrs_toSplit (hI : Indep G I) {S : Finset V} (hS : S ⊆ I) :
    ((toSplit G I).K.filter fun u => ∃ y ∈ S, (toSplit G I).edge y u = true) =
      Finset.univ.filter fun z => ∃ y ∈ S, G.Adj y z := by
  ext u
  simp only [toSplit, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨y, hy, hyu⟩ := h
  exact fun hu => hI y (hS hy) u hu hyu

theorem traceable_of_atrace [Nonempty V] (h : ATrace (toSplit G I)) : Traceable G := by
  obtain ⟨l, hperm, hchain⟩ := h
  let f : Vertex V → V := Sum.elim id id
  have hgnd : (ground (toSplit G I)).Nodup := by
    simp only [ground]
    refine List.nodup_append.2 ⟨(Finset.nodup_toList _).map (fun a b h => Sum.inl.inj h),
      (Finset.nodup_toList _).map (fun a b h => Sum.inr.inj h), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨w, _, rfl⟩ := ha
    obtain ⟨w', _, rfl⟩ := hb
    simp [cl, pt]
  have hp : (l.map f).Perm ((ground (toSplit G I)).map f) := hperm.map f
  have hmem : ∀ w, w ∈ l.map f := by
    intro w
    rw [hp.mem_iff]
    simp only [ground, toSplit, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : w ∈ I
    · exact Or.inr ⟨w, hw, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
  refine traceable_of_list (l := l.map f) ?_ ?_ hmem ?_
  · rw [List.isChain_map]
    refine hchain.imp ?_
    rintro (a | a) (b | b) hl
    · exact absurd hl (by simp [Inc])
    · simpa [Inc, toSplit, f, G.adj_comm] using hl
    · simpa [Inc, toSplit, f] using hl
    · exact absurd hl (by simp [Inc])
  · refine hp.nodup_iff.2 ?_
    simp only [ground, toSplit, List.map_append, List.map_map]
    have e1 : (f ∘ cl : V → V) = id := rfl
    have e2 : (f ∘ pt : V → V) = id := rfl
    rw [e1, e2, List.map_id, List.map_id]
    refine List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rintro rfl
    exact ha hb
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact List.ne_nil_of_mem (hmem v)

/-- **Theorem 1.2** (traceability of `D_c`). -/
theorem classD_traceable [Nonempty V] {c : ℕ} (hc : 1 ≤ c) (h : ClassD G I c) :
    Traceable G := by
  by_cases h3 : 3 ≤ c
  swap
  · exact small_case hc (by omega) h
  rcases equality_case h3 h with ht | hPH
  · exact ht
  have hK : (toSplit G I).K = Finset.univ.filter (fun v => v ∉ I) := rfl
  have hII : (toSplit G I).I = I := rfl
  have big : ∀ S : Finset V, S ⊆ I → S.Nonempty → S.card + 1 ≤ (toSplit G I).K.card →
      S.card + 1 ≤ (Finset.univ.filter fun z => ∃ y ∈ S, G.Adj y z).card := by
    intro S hS hne hcard
    by_cases hz : ∃ z, z ∉ I ∧ ∀ y ∈ S, ¬G.Adj y z
    · exact hPH S hS hne hz
    · push Not at hz
      refine hcard.trans (Finset.card_le_card ?_)
      intro z hz'
      rw [hK, Finset.mem_filter] at hz'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz z hz'.2⟩
  rcases lt_trichotomy (toSplit G I).K.card I.card with hlt | heq | hgt
  · refine traceable_of_atrace (I := I) (neg_atrace (c := (c : ℤ)) (by exact_mod_cast h3)
      (num_toSplit h.indep h.num) ?_)
    unfold num
    rw [hII]
    exact_mod_cast hlt
  · refine traceable_of_atrace (I := I) (bal_atrace (c := (c : ℤ)) (by exact_mod_cast h3)
      (num_toSplit h.indep h.num) (by unfold num; rw [hII]; exact_mod_cast heq) ?_)
    intro S hS hne
    rw [hII] at hS
    rw [nbrs_toSplit h.indep hS.subset]
    refine big S hS.subset hne ?_
    have := Finset.card_lt_card hS
    omega
  · have hne : ∃ z, z ∉ I := by
      have : 0 < (toSplit G I).K.card := by omega
      obtain ⟨z, hz⟩ := Finset.card_pos.1 this
      rw [hK, Finset.mem_filter] at hz
      exact ⟨z, hz.2⟩
    refine (positive_surplus h3 h hne ?_).traceable
    intro S hS hSne
    refine big S hS hSne ?_
    have := Finset.card_le_card hS
    omega

end W199
