import W199.Join.Attach

/-!
# Finishing from rearranged covers

`finish_from` packages Lemma 3.3 for a path system obtained by cutting and rejoining
an old cover: it suffices that the exposed ends are old regular ends, and that every
old path either stays inside one new path or has no two adjacent small ends.

`sepA` is the no-cycle case of the separation argument (Section 3a, and its
repetition in Section 5): after the cuts, join the two adjacent ends `a`, `b`, then
reattach the free point ends greedily.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X : Finset V}

variable (G I X) in
/-- The path has no two adjacent small ends. -/
def NoAdjSmall (p : List V) : Prop :=
  ∀ a b, IsEnd a p → IsEnd b p → Small G I X a → Small G I X b → ¬G.Adj a b

theorem PathSys.pairwise_disjoint {S : List (List V)} (h : PathSys G S) :
    S.Pairwise List.Disjoint := (List.nodup_flatten.1 h.nodup).2

theorem PathSys.eq_of_mem {S : List (List V)} (h : PathSys G S) {r s : List V} (hr : r ∈ S)
    (hs : s ∈ S) {v : V} (hvr : v ∈ r) (hvs : v ∈ s) : r = s := by
  by_contra hne
  have : Std.Symm (List.Disjoint (α := V)) := ⟨fun _ _ h => h.symm⟩
  exact (h.pairwise_disjoint.forall hr hs hne) hvr hvs

theorem PathSys.sublist {S S' : List (List V)} (h : PathSys G S) (hs : S'.Sublist S) :
    PathSys G S' :=
  ⟨fun r hr => h.chain r (hs.subset hr), fun r hr => h.ne r (hs.subset hr),
    h.nodup.sublist hs.flatten⟩

theorem slots_after_attach {S rest : List (List V)} {r r' r'' : List V} {y σ : V}
    (hp3 : S.Perm (r :: r' :: rest)) (hyr : y ∈ endsOf r) (hσr' : σ ∈ endsOf r') (hyσ : y ≠ σ)
    (hE : (endsOf r'').Perm (((endsOf r ++ endsOf r').erase y).erase σ)) :
    (slots S).Perm (y :: σ :: slots (r'' :: rest)) := by
  have h1 : (slots S).Perm ((endsOf r ++ endsOf r') ++ slots rest) := by
    refine (slots_perm hp3).trans ?_
    rw [slots_cons, slots_cons, List.append_assoc]
  have hy0 : y ∈ endsOf r ++ endsOf r' := List.mem_append_left _ hyr
  have hσ0 : σ ∈ (endsOf r ++ endsOf r').erase y :=
    (List.mem_erase_of_ne hyσ.symm).2 (List.mem_append_right _ hσr')
  have h2 : (endsOf r ++ endsOf r').Perm (y :: σ :: endsOf r'') :=
    (List.perm_cons_erase hy0).trans
      (((List.perm_cons_erase hσ0).trans (hE.symm.cons σ)).cons y)
  rw [slots_cons]
  exact h1.trans (h2.append_right _)

/-- Lemma 3.3 for a rearrangement of an old cover with `|X| + 2` paths. -/
theorem finish_from (hH : HallOn G K I) (hN : NestedOn G K I) (hX : X ⊆ I)
    {C : List (List V)} (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X))
    {S W : List (List V)} (hS : PathSys G (S ++ W)) (hfl : (S ++ W).flatten.Perm C.flatten)
    (hSlen : (S ++ W).length = X.card + 1)
    (hold : ∀ x ∈ slots S, (∃ p ∈ C, IsEnd x p) ∧ (Small G I X x ∨ Full G I X x))
    (hW : W = [] ∨ ∃ w a b, W = [w] ∧ a ∈ w.head? ∧ Full G I X a ∧ a ∈ K ∧
      b ∈ w.getLast? ∧ b ∈ K)
    (hint : ∀ p ∈ C, (∃ r ∈ S ++ W, ∀ v ∈ p, v ∈ r) ∨ NoAdjSmall G I X p) :
    KHamOn G K I := by
  have hslot : ∀ p ∈ S, ∀ a, IsEnd a p → a ∈ slots S := fun p hp a ha =>
    List.mem_flatMap.2 ⟨p, hp, mem_endsOf.2 ha⟩
  refine finish hH hN hX hS.chain ?_ hS.nodup
    (fun v => hfl.mem_iff.trans (hC.span v)) (fun p hp a ha => (hold a (hslot p hp a ha)).2)
    ?_ ?_ hSlen
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · have hne := hS.ne p (List.mem_append_left _ hp)
      have hK : ∀ a, IsEnd a p → a ∈ K := by
        intro a ha
        obtain ⟨⟨q, hq, hqa⟩, -⟩ := hold a (hslot p hp a ha)
        exact (hC.kend q hq).mem_K hqa
      exact ⟨⟨_, List.head?_eq_some_head hne, hK _ (Or.inl (List.head?_eq_some_head hne))⟩,
        _, List.getLast?_eq_some_getLast hne,
        hK _ (Or.inr (List.getLast?_eq_some_getLast hne))⟩
    · rcases hW with rfl | ⟨w, a, b, rfl, ha, -, haK, hb, hbK⟩
      · simp at hp
      · simp at hp
        subst hp
        exact ⟨⟨a, ha, haK⟩, b, hb, hbK⟩
  · have hSS : PathSys G S := hS.sublist (List.sublist_append_left S W)
    refine hSS.pairwise_disjoint.imp_of_mem ?_
    intro r s hr hs hdis a b ha hb sa sb hab
    obtain ⟨⟨p, hp, hpa⟩, -⟩ := hold a (hslot r hr a ha)
    obtain ⟨⟨q, hq, hqb⟩, -⟩ := hold b (hslot s hs b hb)
    by_cases hpq : p = q
    · subst hpq
      rcases hint p hp with ⟨r', hr', hsub⟩ | hno
      · have e1 : r' = r := hS.eq_of_mem hr' (List.mem_append_left _ hr) (hsub a hpa.mem) ha.mem
        exact hdis (e1 ▸ hsub b hqb.mem) hb.mem
      · exact hno a b hpa hqb sa sb hab
    · have : Std.Symm (Apart G I X) := ⟨fun _ _ h => h.symm⟩
      exact hap.forall hp hq hpq a b hpa hqb sa sb hab
  · rcases hW with rfl | ⟨w, a, b, rfl, ha, hfull, -, -, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨w, a, rfl, ha, hfull⟩

/-- **Section 3a.** `C₀` is the part of the old cover that takes part, `W₀` an optional
exceptional path left untouched. `Sc` is `C₀` after the cuts, in which the adjacent
vertices `a`, `b` are ends of different paths. `D` lists the free point ends created
by the cuts and `O` the old end slots among `a`, `b`. -/
theorem sepA (hH : HallOn G K I) (hN : NestedOn G K I) (hX : X ⊆ I)
    {C₀ W₀ : List (List V)} (hC : CoverOn G K I X (C₀ ++ W₀))
    (hap : (C₀ ++ W₀).Pairwise (Apart G I X)) (hlen : (C₀ ++ W₀).length = X.card + 2)
    (hW : W₀ = [] ∨ ∃ w a b, W₀ = [w] ∧ a ∈ w.head? ∧ Full G I X a ∧ a ∈ K ∧
      b ∈ w.getLast? ∧ b ∈ K)
    {O D : List V}
    (hreg : ∀ x ∈ slots C₀, (Small G I X x ∨ Full G I X x) ∨ (slots C₀).count x ≤ O.count x)
    {Yset : Finset V} (hYK : ∀ y ∈ Yset, y ∉ K)
    (h3 : ∀ y ∈ Yset, 3 ≤ (slots C₀).countP (fun σ => decide (σ ∈ K ∧ G.Adj y σ)))
    {Sc rest : List (List V)} {ra rb : List V} {a b : V}
    (hSc : PathSys G Sc) (hperm : Sc.Perm (ra :: rb :: rest))
    (hfl : Sc.flatten.Perm C₀.flatten)
    (ha : a ∈ endsOf ra) (hb : b ∈ endsOf rb) (hab : G.Adj a b)
    (hslots : (slots Sc ++ O).Perm (a :: b :: (slots C₀ ++ D)))
    (hO : ∀ x ∈ O, x ∈ K) (hD : ∀ y ∈ D, y ∈ Yset) (hOD : O.length + D.length = 2)
    (hSclen : Sc.length = C₀.length + D.length)
    (hint : ∀ p ∈ C₀, p ∈ Sc ∨ NoAdjSmall G I X p) : KHamOn G K I := by
  obtain ⟨r'', hS₀, hpr, hE⟩ := attach (hSc.perm hperm.symm) ha hb hab
  have hdec := slots_after_attach hperm ha hb (G.ne_of_adj hab) hE
  have hT : (slots (r'' :: rest) ++ O).Perm (slots C₀ ++ D) := by
    have h1 : (a :: b :: (slots (r'' :: rest) ++ O)).Perm (a :: b :: (slots C₀ ++ D)) :=
      (hdec.append_right O).symm.trans hslots
    exact h1.cons_inv.cons_inv
  have hCK : ∀ x ∈ slots C₀, x ∈ K := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
    exact (hC.kend p (List.mem_append_left _ hp)).mem_K (mem_endsOf.1 hxp)
  have hDK : ∀ y ∈ D, y ∉ K := fun y hy => hYK y (hD y hy)
  have hf : (slots (r'' :: rest)).countP (fun v => decide (v ∉ K)) = D.length := by
    have h1 := hT.countP_eq (fun v => decide (v ∉ K))
    rw [List.countP_append, List.countP_append] at h1
    have h2 : O.countP (fun v => decide (v ∉ K)) = 0 :=
      List.countP_eq_zero.2 (fun x hx => by simpa using hO x hx)
    have h3' : (slots C₀).countP (fun v => decide (v ∉ K)) = 0 :=
      List.countP_eq_zero.2 (fun x hx => by simpa using hCK x hx)
    have h4 : D.countP (fun v => decide (v ∉ K)) = D.length :=
      List.countP_eq_length.2 (fun x hx => by simpa using hDK x hx)
    omega
  have hA : ∀ y ∈ slots (r'' :: rest), y ∉ K → D.length + 1 ≤
      (slots (r'' :: rest)).countP (fun σ => decide (σ ∈ K ∧ G.Adj y σ)) := by
    intro y hy hyK
    have hy' : y ∈ slots C₀ ++ D := hT.mem_iff.1 (List.mem_append_left _ hy)
    have hyD : y ∈ D := by
      rcases List.mem_append.1 hy' with h | h
      · exact absurd (hCK y h) hyK
      · exact h
    have h1 := hT.countP_eq (fun σ => decide (σ ∈ K ∧ G.Adj y σ))
    rw [List.countP_append, List.countP_append] at h1
    have h2 := h3 y (hD y hyD)
    have h4 := List.countP_le_length (p := fun σ => decide (σ ∈ K ∧ G.Adj y σ)) (l := O)
    omega
  obtain ⟨S', hS', hfl', hlen', hsub, hco⟩ := reattach (K := K) D.length (r'' :: rest) hS₀ hf hA
  have hflat : S'.flatten.Perm C₀.flatten := by
    refine hfl'.trans (List.Perm.trans ?_ hfl)
    have : (r'' :: rest).flatten.Perm (ra :: rb :: rest).flatten := by
      simp only [List.flatten_cons, ← List.append_assoc]
      exact hpr.append_right _
    exact this.trans hperm.flatten.symm
  have hmem'' : ∀ v, v ∈ r'' ↔ v ∈ ra ∨ v ∈ rb := fun v => by
    rw [hpr.mem_iff, List.mem_append]
  have hSW : PathSys G (S' ++ W₀) := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact hS'.chain r h
      · exact hC.chain r (List.mem_append_right _ h)
    · intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact hS'.ne r h
      · exact (hC.kend r (List.mem_append_right _ h)).ne_nil
    · have : (S' ++ W₀).flatten.Perm (C₀ ++ W₀).flatten := by
        rw [List.flatten_append, List.flatten_append]
        exact hflat.append_right _
      exact this.nodup_iff.2 hC.nodup
  refine finish_from hH hN hX hC hap hSW ?_ ?_ ?_ hW ?_
  · rw [List.flatten_append, List.flatten_append]
    exact hflat.append_right _
  · have h1 := hperm.length_eq
    simp at h1 hlen' hlen ⊢
    omega
  · intro x hx
    have hx' := List.mem_filter.1 (hsub.subset hx)
    have hxK : x ∈ K := by simpa using hx'.2
    have hx0 : x ∈ slots C₀ := by
      rcases List.mem_append.1 (hT.mem_iff.1 (List.mem_append_left _ hx'.1)) with h | h
      · exact h
      · exact absurd hxK (hDK x h)
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx0
    refine ⟨⟨p, List.mem_append_left _ hp, mem_endsOf.1 hxp⟩, ?_⟩
    rcases hreg x hx0 with h | h
    · exact h
    · exfalso
      have h1 := hT.count_eq x
      rw [List.count_append, List.count_append] at h1
      have h2 : D.count x = 0 := List.count_eq_zero.2 (fun hxD => hDK x hxD hxK)
      have h3' : 0 < (slots (r'' :: rest)).count x := List.count_pos_iff.2 hx'.1
      omega
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases hint p hp with h | h
      · left
        rcases List.mem_cons.1 (hperm.mem_iff.1 h) with rfl | h0
        · obtain ⟨s, hs, hsub'⟩ := hco r'' (by simp)
          exact ⟨s, List.mem_append_left _ hs, fun v hv => hsub' v ((hmem'' v).2 (Or.inl hv))⟩
        · rcases List.mem_cons.1 h0 with rfl | h0
          · obtain ⟨s, hs, hsub'⟩ := hco r'' (by simp)
            exact ⟨s, List.mem_append_left _ hs,
              fun v hv => hsub' v ((hmem'' v).2 (Or.inr hv))⟩
          · obtain ⟨s, hs, hsub'⟩ := hco p (by simp [h0])
            exact ⟨s, List.mem_append_left _ hs, hsub'⟩
      · exact Or.inr h
    · exact Or.inl ⟨p, List.mem_append_right _ hp, fun v hv => hv⟩

end W199
