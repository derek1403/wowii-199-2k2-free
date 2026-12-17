import W199.Join.Main
import W199.Reduction

/-!
# Tools for Proposition A.2

Families of disjoint `K`-ended paths, the ways of turning them into a Hamiltonian path
(through Theorem 3.1), and elementary consequences of the conditions of `D_c`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace W199

open SimpleGraph

/-- Close an adjacency goal from a hypothesis, up to symmetry. -/
macro "sm_adj" : tactic =>
  `(tactic| first | assumption | exact SimpleGraph.Adj.symm (by assumption))

/-- Close a disequality goal from the context. -/
macro "sm_neq" : tactic =>
  `(tactic| first
    | assumption
    | exact Ne.symm (by assumption)
    | (intro hneq; subst hneq; contradiction)
    | (intro hneq; subst hneq; simp_all; done))

/-- A literal list is a chain. -/
macro "chain_tac" : tactic =>
  `(tactic| (simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
             and_intros <;> sm_adj))

/-- A literal list has no repetition. -/
macro "nodup_tac" : tactic =>
  `(tactic| (simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
               List.append_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
               not_or, List.nodup_nil, and_true, not_false_eq_true]
             and_intros <;> sm_neq))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

/-! ## Families of paths -/

/-- A family of disjoint paths with both ends outside `I`. -/
structure PathFam (G : SimpleGraph V) (I : Finset V) (C : List (List V)) : Prop where
  chain : ∀ p ∈ C, p.IsChain G.Adj
  kend : ∀ p ∈ C, KEnded I p
  nodup : C.flatten.Nodup

theorem fam_nil : PathFam G I [] := ⟨by simp, by simp, by simp⟩

theorem fam_one {p : List V} (hc : p.IsChain G.Adj) (hk : KEnded I p) (hn : p.Nodup) :
    PathFam G I [p] :=
  ⟨by simpa using hc, by simpa using hk, by simpa using hn⟩

theorem fam_two {p q : List V} (hc : p.IsChain G.Adj) (hc' : q.IsChain G.Adj)
    (hk : KEnded I p) (hk' : KEnded I q) (hn : (p ++ q).Nodup) : PathFam G I [p, q] :=
  ⟨by simp [hc, hc'], by simp [hk, hk'], by simpa using hn⟩

theorem kHam_of_cover (hI : Indep G I) (hH : HallK G I) (hN : Nested G I) {C : List (List V)}
    (hne : C ≠ []) (hC : PathFam G I C) (hall : ∀ v, v ∈ C.flatten) : KHam G I := by
  have hK : ∀ v, v ∈ Finset.univ \ I ↔ v ∉ I := fun v => by simp
  have key : KHamOn G (Finset.univ \ I) I := by
    refine joinOn hI Finset.sdiff_disjoint
      (fun J hJ => hH J (fun z hz => (hK z).1 (hJ hz)))
      (fun z w hz hw => hN z w ((hK z).1 hz) ((hK w).1 hw)) hne ⟨hC.chain, ?_, hC.nodup, ?_⟩
    · intro p hp
      obtain ⟨⟨a, ha, haI⟩, b, hb, hbI⟩ := hC.kend p hp
      exact ⟨⟨a, ha, (hK a).2 haI⟩, b, hb, (hK b).2 hbI⟩
    · intro v
      refine ⟨fun _ => ⟨?_, by simp⟩, fun _ => hall v⟩
      by_cases h : v ∈ I
      · exact Or.inr h
      · exact Or.inl ((hK v).2 h)
  obtain ⟨l, hc, hn, hmem, ⟨a, ha, haK⟩, b, hb, hbK⟩ := key
  refine ⟨l, hc, hn, fun v => (hmem v).2 ?_, ⟨a, ha, (hK a).1 haK⟩, b, hb, (hK b).1 hbK⟩
  by_cases h : v ∈ I
  · exact Or.inr h
  · exact Or.inl ((hK v).2 h)

theorem PathFam.cons_single {C : List (List V)} (hC : PathFam G I C) {u : V} (hu : u ∉ I)
    (huC : u ∉ C.flatten) : PathFam G I ([u] :: C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact List.isChain_singleton u
    · exact hC.chain p hp
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨⟨u, by simp, hu⟩, u, by simp, hu⟩
    · exact hC.kend p hp
  · simp only [List.flatten_cons, List.cons_append, List.nil_append, List.nodup_cons]
    exact ⟨huC, hC.nodup⟩

/-- Add the unused vertices outside `I` as one-vertex paths. -/
theorem PathFam.fill {C : List (List V)} (hC : PathFam G I C) :
    ∃ C', PathFam G I C' ∧ ∀ v, v ∈ C'.flatten ↔ v ∈ C.flatten ∨ v ∉ I := by
  have key : ∀ S : Finset V, (∀ v ∈ S, v ∉ I) →
      ∃ C', PathFam G I C' ∧ ∀ v, v ∈ C'.flatten ↔ v ∈ C.flatten ∨ v ∈ S := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨C, hC, by simp⟩
    | @insert u S hu ih =>
      intro hS
      obtain ⟨C', hC', hmem⟩ := ih (fun v hv => hS v (Finset.mem_insert_of_mem hv))
      by_cases huC : u ∈ C'.flatten
      · refine ⟨C', hC', fun v => ?_⟩
        rw [hmem v, Finset.mem_insert]
        constructor
        · rintro (h | h)
          exacts [Or.inl h, Or.inr (Or.inr h)]
        · rintro (h | h | h)
          · exact Or.inl h
          · rw [h]; exact (hmem u).1 huC
          · exact Or.inr h
      · refine ⟨[u] :: C', hC'.cons_single (hS u (Finset.mem_insert_self u S)) huC, fun v => ?_⟩
        simp only [List.flatten_cons, List.cons_append, List.nil_append, List.mem_cons, hmem v,
          Finset.mem_insert]
        tauto
  obtain ⟨C', hC', hmem⟩ := key (Finset.univ.filter fun v => v ∉ I) (by simp)
  exact ⟨C', hC', fun v => by rw [hmem v]; simp⟩

/-- Points with two private neighbours can be added as paths `u, d, u'`. -/
theorem PathFam.petals {C : List (List V)} (hC : PathFam G I C) (D : Finset V)
    (hD : ∀ d ∈ D, d ∈ I ∧ d ∉ C.flatten ∧ ∃ u u', u ≠ u' ∧ u ∉ I ∧ u' ∉ I ∧ G.Adj d u ∧
      G.Adj d u' ∧ u ∉ C.flatten ∧ u' ∉ C.flatten ∧ (∀ d' ∈ D, G.Adj d' u → d' = d) ∧
      (∀ d' ∈ D, G.Adj d' u' → d' = d)) :
    ∃ C', PathFam G I C' ∧ (∀ v ∈ C.flatten, v ∈ C'.flatten) ∧ (∀ d ∈ D, d ∈ C'.flatten) ∧
      ∀ v ∈ C'.flatten, v ∈ C.flatten ∨ v ∈ D ∨ v ∉ I := by
  have key : ∀ B : Finset V, B ⊆ D → ∃ C', PathFam G I C' ∧ (∀ v ∈ C.flatten, v ∈ C'.flatten) ∧
      (∀ d ∈ B, d ∈ C'.flatten) ∧
      ∀ v ∈ C'.flatten, v ∈ C.flatten ∨ v ∈ B ∨ (v ∉ I ∧ ∃ d ∈ B, G.Adj d v) := by
    intro B
    induction B using Finset.induction_on with
    | empty => intro _; exact ⟨C, hC, fun v hv => hv, by simp, fun v hv => Or.inl hv⟩
    | @insert d B hd ih =>
      intro hB
      obtain ⟨C', hC', h1, h2, h3⟩ := ih ((Finset.subset_insert _ _).trans hB)
      have hdD := hB (Finset.mem_insert_self d B)
      obtain ⟨hdI, hdC, u, u', huu', hu, hu', hdu, hdu', huC, hu'C, hpu, hpu'⟩ := hD d hdD
      have fresh : ∀ w, w ∉ I → w ∉ C.flatten → (∀ d' ∈ D, G.Adj d' w → d' = d) →
          w ∉ C'.flatten := by
        intro w hw hwC hp hwC'
        rcases h3 w hwC' with h | h | ⟨-, d', hd', hadj⟩
        · exact hwC h
        · exact hw ((hD w (hB (Finset.mem_insert_of_mem h))).1)
        · have := hp d' (hB (Finset.mem_insert_of_mem hd')) hadj
          rw [this] at hd'
          exact hd hd'
      have hdC' : d ∉ C'.flatten := by
        intro h
        rcases h3 d h with h | h | ⟨h, -⟩
        · exact hdC h
        · exact hd h
        · exact h hdI
      have hfu := fresh u hu huC hpu
      have hfu' := fresh u' hu' hu'C hpu'
      refine ⟨[u, d, u'] :: C', ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · chain_tac
        · exact hC'.chain p hp
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨⟨u, by simp, hu⟩, u', by simp, hu'⟩
        · exact hC'.kend p hp
      · simp only [List.flatten_cons, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, not_or]
        exact ⟨⟨fun h => hu (by rw [h]; exact hdI), huu', hfu⟩,
          ⟨fun h => hu' (by rw [← h]; exact hdI), hdC'⟩, hfu', hC'.nodup⟩
      · intro v hv
        simp only [List.flatten_cons, List.mem_append]
        exact Or.inr (h1 v hv)
      · intro e he
        simp only [List.flatten_cons, List.mem_append]
        rcases Finset.mem_insert.1 he with h | he
        · exact Or.inl (by simp [h])
        · exact Or.inr (h2 e he)
      · intro v hv
        simp only [List.flatten_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with (h | h | h) | hv
        · rw [h]
          exact Or.inr (Or.inr ⟨hu, d, Finset.mem_insert_self _ _, hdu⟩)
        · rw [h]
          exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
        · rw [h]
          exact Or.inr (Or.inr ⟨hu', d, Finset.mem_insert_self _ _, hdu'⟩)
        · rcases h3 v hv with h | h | ⟨h, d', hd', hadj⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h))
          · exact Or.inr (Or.inr ⟨h, d', Finset.mem_insert_of_mem hd', hadj⟩)
  obtain ⟨C', hC', h1, h2, h3⟩ := key D (Finset.Subset.refl D)
  refine ⟨C', hC', h1, h2, fun v hv => ?_⟩
  rcases h3 v hv with h | h | ⟨h, -⟩
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

/-- A family of `K`-ended paths through all points gives a `K`-ended Hamiltonian path. -/
theorem kHam_of_fam [Nonempty V] (hI : Indep G I) (hH : HallK G I) (hN : Nested G I)
    {C : List (List V)} (hC : PathFam G I C) (hall : ∀ y ∈ I, y ∈ C.flatten) : KHam G I := by
  obtain ⟨C', hC', hmem⟩ := hC.fill
  have hall' : ∀ v, v ∈ C'.flatten := fun v => (hmem v).2 (by
    by_cases h : v ∈ I
    exacts [Or.inl (hall v h), Or.inr h])
  refine kHam_of_cover hI hH hN ?_ hC' hall'
  rintro rfl
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using hall' v

/-- A point adjacent to all of `K` can be saved: paths through all other points suffice. -/
theorem traceable_of_univ (hI : Indep G I) (hH : HallK G I) (hN : Nested G I) {x : V}
    (hx : x ∈ I) (hux : ∀ z, z ∉ I → G.Adj x z) {C : List (List V)} (hC : PathFam G I C)
    (hxC : x ∉ C.flatten) (hall : ∀ y ∈ I, y ≠ x → y ∈ C.flatten) : Traceable G := by
  obtain ⟨C', hC', hmem⟩ := hC.fill
  have hxC' : x ∉ C'.flatten := fun h => by
    rcases (hmem x).1 h with h | h
    exacts [hxC h, h hx]
  have hall' : ∀ v, v ≠ x → v ∈ C'.flatten := fun v hv => (hmem v).2 (by
    by_cases h : v ∈ I
    exacts [Or.inl (hall v h hv), Or.inr h])
  match C', hC', hxC', hall' with
  | [], _, _, hall' =>
    refine traceable_of_list (l := [x]) (List.isChain_singleton x) (List.nodup_singleton x) ?_
      (by simp)
    intro v
    by_contra hv
    exact absurd (hall' v (by simpa using hv)) (by simp)
  | [p], hC', hxC', hall' =>
    have hp : p.IsChain G.Adj := hC'.chain p (by simp)
    obtain ⟨-, b, hb, hbI⟩ := hC'.kend p (by simp)
    have hn : p.Nodup := by simpa using hC'.nodup
    have hxp : x ∉ p := by simpa using hxC'
    refine traceable_of_list (l := p ++ [x]) ?_ ?_ ?_ (by simp)
    · refine List.isChain_append.2 ⟨hp, List.isChain_singleton x, ?_⟩
      intro a ha c hc
      rw [Option.mem_unique ha hb]
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
      rw [← hc]
      exact (hux b hbI).symm
    · refine List.nodup_append.2 ⟨hn, List.nodup_singleton x, ?_⟩
      intro a ha c hc
      simp only [List.mem_singleton] at hc
      rintro rfl
      exact hxp (hc ▸ ha)
    · intro v
      by_cases hv : v = x
      · simp [hv]
      · have := hall' v hv
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at this
        simp [this]
  | p :: q :: rest, hC', hxC', hall' =>
    have hkp := hC'.kend p (by simp)
    have hkq := hC'.kend q (by simp)
    have hpne : p ≠ [] := by
      rintro rfl
      obtain ⟨⟨a, ha, -⟩, -⟩ := hkp
      simp at ha
    have hqne : q ≠ [] := by
      rintro rfl
      obtain ⟨⟨a, ha, -⟩, -⟩ := hkq
      simp at ha
    have hperm : ((p ++ x :: q) :: rest).flatten.Perm (x :: (p :: q :: rest).flatten) := by
      simp only [List.flatten_cons, List.append_assoc, List.cons_append]
      exact List.perm_middle
    have hfam : PathFam G I ((p ++ x :: q) :: rest) := by
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · obtain ⟨-, b, hb, hbI⟩ := hkp
          obtain ⟨⟨a, ha, haI⟩, -⟩ := hkq
          have hxq : (x :: q).IsChain G.Adj := by
            rw [List.isChain_cons]
            refine ⟨fun y hy => ?_, hC'.chain q (by simp)⟩
            rw [Option.mem_unique hy ha]
            exact hux a haI
          refine List.isChain_append.2 ⟨hC'.chain p (by simp), hxq, ?_⟩
          intro e he c hc
          rw [Option.mem_unique he hb]
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
          rw [← hc]
          exact (hux b hbI).symm
        · exact hC'.chain r (by simp [hr])
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · obtain ⟨⟨a, ha, haI⟩, -⟩ := hkp
          obtain ⟨-, b, hb, hbI⟩ := hkq
          refine ⟨⟨a, ?_, haI⟩, b, ?_, hbI⟩
          · rw [List.head?_append_of_ne_nil _ hpne]; exact ha
          · rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hqne]
            exact hb
        · exact hC'.kend r (by simp [hr])
      · exact hperm.nodup_iff.2 (List.nodup_cons.2 ⟨hxC', hC'.nodup⟩)
    refine (kHam_of_cover hI hH hN (by simp) hfam ?_).traceable
    intro v
    rw [hperm.mem_iff, List.mem_cons]
    by_cases hv : v = x
    · exact Or.inl hv
    · exact Or.inr (hall' v hv)

/-- A path, then a vertex `x`, then a clique of neighbours of `x`. -/
theorem traceable_tail {Q : List V} {x : V} (hQ : Q.IsChain G.Adj) (hn : Q.Nodup)
    (hxQ : x ∉ Q) (hlink : ∀ e ∈ Q.getLast?, G.Adj e x)
    (hT : ∀ v, v ∉ Q → v ≠ x → G.Adj x v ∧
      ∀ v', v' ∉ Q → v' ≠ x → v' ≠ v → G.Adj v v') : Traceable G := by
  obtain ⟨T, hTdef⟩ : ∃ T, T = (Finset.univ.filter fun v => v ∉ Q ∧ v ≠ x).toList := ⟨_, rfl⟩
  have hTmem : ∀ v, v ∈ T ↔ v ∉ Q ∧ v ≠ x := by
    intro v
    rw [hTdef]
    simp
  have hTn : T.Nodup := by
    rw [hTdef]
    exact Finset.nodup_toList _
  have hTc : T.IsChain G.Adj := by
    refine List.Pairwise.isChain (List.Pairwise.imp_of_mem ?_ hTn)
    intro a b ha hb hab
    exact ((hT a ((hTmem a).1 ha).1 ((hTmem a).1 ha).2).2 b ((hTmem b).1 hb).1
      ((hTmem b).1 hb).2 (Ne.symm hab))
  have hxT : (x :: T).IsChain G.Adj := by
    rw [List.isChain_cons]
    refine ⟨fun y hy => ?_, hTc⟩
    have hyT := List.mem_of_mem_head? hy
    exact (hT y ((hTmem y).1 hyT).1 ((hTmem y).1 hyT).2).1
  refine traceable_of_list (l := Q ++ x :: T) ?_ ?_ ?_ (by simp)
  · refine List.isChain_append.2 ⟨hQ, hxT, ?_⟩
    intro e he c hc
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    rw [← hc]
    exact hlink e he
  · refine List.nodup_append.2 ⟨hn, List.nodup_cons.2 ⟨fun h => ((hTmem x).1 h).2 rfl, hTn⟩, ?_⟩
    intro a ha c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · rintro rfl
      exact hxQ ha
    · rintro rfl
      exact ((hTmem a).1 hc).1 ha
  · intro v
    by_cases h1 : v ∈ Q
    · simp [h1]
    · by_cases h2 : v = x
      · simp [h2]
      · simp [(hTmem v).2 ⟨h1, h2⟩]

/-! ## Elementary consequences of the hypotheses -/

theorem exists_adj_point (hH : HallK G I) {z : V} (hz : z ∉ I) : ∃ s ∈ I, G.Adj z s := by
  have h := row_pos hH hz
  obtain ⟨s, hs⟩ := Finset.card_pos.1 h
  exact ⟨s, (mem_row.1 hs).1, (mem_row.1 hs).2⟩

theorem notMem_of_adj (hI : Indep G I) {y z : V} (hy : y ∈ I) (h : G.Adj y z) : z ∉ I :=
  fun hz => hI y hy z hz h

/-- (N): vertices of `K` with incomparable rows are adjacent. -/
theorem adj_of_incomp (hN : Nested G I) {z z' s s' : V} (hz : z ∉ I) (hz' : z' ∉ I)
    (hs : s ∈ I) (hs' : s' ∈ I) (h1 : G.Adj z s) (h2 : ¬G.Adj z' s) (h3 : G.Adj z' s')
    (h4 : ¬G.Adj z s') : G.Adj z z' := by
  by_contra hadj
  have hne : z ≠ z' := by
    rintro rfl
    exact h2 h1
  rcases hN z z' hz hz' hne hadj with h | h
  · exact h2 (mem_row.1 (h (mem_row.2 ⟨hs, h1⟩))).2
  · exact h4 (mem_row.1 (h (mem_row.2 ⟨hs', h3⟩))).2

/-- (H): two vertices of `K` whose rows lie in the same singleton are adjacent. -/
theorem adj_of_single (hH : HallK G I) {z z' s : V} (hz : z ∉ I) (hz' : z' ∉ I) (hne : z ≠ z')
    (h1 : ∀ y ∈ I, G.Adj z y → y = s) (h2 : ∀ y ∈ I, G.Adj z' y → y = s) : G.Adj z z' := by
  by_contra hadj
  have h := hH {z, z'} (by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hz
    · rw [Finset.mem_singleton.1 ha]; exact hz') (by
    intro a ha b hb
    have ha' : a = z ∨ a = z' := by simpa using ha
    have hb' : b = z ∨ b = z' := by simpa using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact G.loopless.irrefl _
    · exact hadj
    · exact fun h => hadj h.symm
    · exact G.loopless.irrefl _)
  have hsub : ({z, z'} : Finset V).biUnion (row G I) ⊆ {s} := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy
    rw [mem_row] at hya
    rw [Finset.mem_singleton]
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact h1 y hya.1 hya.2
    · rw [Finset.mem_singleton.1 ha] at hya
      exact h2 y hya.1 hya.2
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h
  rw [Finset.card_singleton] at h3
  omega

theorem mem_sd {z w s : V} (hs : s ∈ I) (d : G.Adj z s ↔ ¬G.Adj w s) :
    s ∈ symmDiff (row G I z) (row G I w) := by
  rw [Finset.mem_symmDiff, mem_row, mem_row]
  by_cases h : G.Adj z s
  · exact Or.inl ⟨⟨hs, h⟩, fun h' => d.1 h h'.2⟩
  · refine Or.inr ⟨⟨hs, ?_⟩, fun h' => h h'.2⟩
    by_contra h'
    exact h (d.2 h')

/-- For `c = 2`, two rows cannot differ in three points. -/
theorem sd3 (h : Numerical G I 2) {z w s1 s2 s3 : V} (hz : z ∉ I) (hw : w ∉ I)
    (h1 : s1 ∈ I) (h2 : s2 ∈ I) (h3 : s3 ∈ I) (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (d1 : G.Adj z s1 ↔ ¬G.Adj w s1) (d2 : G.Adj z s2 ↔ ¬G.Adj w s2)
    (d3 : G.Adj z s3 ↔ ¬G.Adj w s3) : False := by
  have hc := h.dist z w hz hw
  have := Finset.two_lt_card.2 ⟨s1, mem_sd h1 d1, s2, mem_sd h2 d2, s3, mem_sd h3 d3,
    h12, h13, h23⟩
  omega

/-- For `c = 1`, two rows cannot differ in two points. -/
theorem sd2 (h : Numerical G I 1) {z w s1 s2 : V} (hz : z ∉ I) (hw : w ∉ I)
    (h1 : s1 ∈ I) (h2 : s2 ∈ I) (h12 : s1 ≠ s2)
    (d1 : G.Adj z s1 ↔ ¬G.Adj w s1) (d2 : G.Adj z s2 ↔ ¬G.Adj w s2) : False := by
  have hc := h.dist z w hz hw
  have := Finset.one_lt_card.2 ⟨s1, mem_sd h1 d1, s2, mem_sd h2 d2, h12⟩
  omega

/-- A row with at most two points does not contain three. -/
theorem not_three {z s1 s2 s3 : V} (hle : (row G I z).card ≤ 2)
    (h1 : s1 ∈ I) (h2 : s2 ∈ I) (h3 : s3 ∈ I) (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (a1 : G.Adj z s1) (a2 : G.Adj z s2) (a3 : G.Adj z s3) : False := by
  have := Finset.two_lt_card.2 ⟨s1, mem_row.2 ⟨h1, a1⟩, s2, mem_row.2 ⟨h2, a2⟩, s3,
    mem_row.2 ⟨h3, a3⟩, h12, h13, h23⟩
  omega

/-- A row with at most three points does not contain four. -/
theorem not_four {z s1 s2 s3 s4 : V} (hle : (row G I z).card ≤ 3)
    (h1 : s1 ∈ I) (h2 : s2 ∈ I) (h3 : s3 ∈ I) (h4 : s4 ∈ I) (h12 : s1 ≠ s2) (h13 : s1 ≠ s3)
    (h14 : s1 ≠ s4) (h23 : s2 ≠ s3) (h24 : s2 ≠ s4) (h34 : s3 ≠ s4)
    (a1 : G.Adj z s1) (a2 : G.Adj z s2) (a3 : G.Adj z s3) (a4 : G.Adj z s4) : False := by
  have hsub : ({s1, s2, s3, s4} : Finset V) ⊆ row G I z := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    exacts [mem_row.2 ⟨h1, a1⟩, mem_row.2 ⟨h2, a2⟩, mem_row.2 ⟨h3, a3⟩, mem_row.2 ⟨h4, a4⟩]
  have hc : ({s1, s2, s3, s4} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  have := Finset.card_le_card hsub
  omega

/-- A point of degree at least one has a neighbour. -/
theorem one_nbr (hI : Indep G I) {y : V} (hy : y ∈ I) (hd : 1 ≤ G.degree y) :
    ∃ u, u ∉ I ∧ G.Adj y u := by
  rw [← card_neighborFinset_eq_degree] at hd
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hd
  rw [mem_neighborFinset] at hu
  exact ⟨u, notMem_of_adj hI hy hu, hu⟩

/-- A point of degree at least two has two neighbours. -/
theorem two_nbrs (hI : Indep G I) {y : V} (hy : y ∈ I) (hd : 2 ≤ G.degree y) :
    ∃ u u', u ≠ u' ∧ u ∉ I ∧ u' ∉ I ∧ G.Adj y u ∧ G.Adj y u' := by
  rw [← card_neighborFinset_eq_degree] at hd
  obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.1 hd
  rw [mem_neighborFinset] at hu hu'
  exact ⟨u, u', hne, notMem_of_adj hI hy hu, notMem_of_adj hI hy hu', hu, hu'⟩

/-- A point of degree at least two has a neighbour other than a given vertex. -/
theorem other_nbr (hI : Indep G I) {y : V} (hy : y ∈ I) (hd : 2 ≤ G.degree y) (w : V) :
    ∃ u, u ≠ w ∧ u ∉ I ∧ G.Adj y u := by
  obtain ⟨u, u', hne, hu, hu', h1, h2⟩ := two_nbrs hI hy hd
  by_cases h : u = w
  · exact ⟨u', fun h' => hne (h.trans h'.symm), hu', h2⟩
  · exact ⟨u, h, hu, h1⟩

end W199
