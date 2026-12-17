import W199.Join.Cover

/-!
# Path systems, end slots and greedy reattachment

This file contains the tools for Section 3a. A path system is a list of disjoint
nonempty paths, whose ends need not lie in `K`. Every path contributes two end
slots, also when it is a single vertex. `reattach` is the greedy argument: if there
are `f` free point slots and each of them sees at least `f + 1` exposed slots at
vertices of `K`, all of them can be joined to such slots without closing a cycle.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V}

/-- A list of disjoint nonempty paths of `G`. -/
structure PathSys (G : SimpleGraph V) (S : List (List V)) : Prop where
  chain : ∀ r ∈ S, r.IsChain G.Adj
  ne : ∀ r ∈ S, r ≠ []
  nodup : S.flatten.Nodup

theorem PathSys.perm {S S' : List (List V)} (h : PathSys G S) (hp : S'.Perm S) :
    PathSys G S' :=
  ⟨fun r hr => h.chain r (hp.mem_iff.1 hr), fun r hr => h.ne r (hp.mem_iff.1 hr),
    hp.flatten.nodup_iff.2 h.nodup⟩

/-- The two end slots of a path. A single vertex is listed twice. -/
def endsOf (r : List V) : List V := r.head?.toList ++ r.getLast?.toList

/-- All end slots of a path system. -/
def slots (S : List (List V)) : List V := S.flatMap endsOf

theorem mem_endsOf {a : V} {r : List V} : a ∈ endsOf r ↔ IsEnd a r := by
  simp [endsOf, IsEnd]

theorem endsOf_reverse (r : List V) : (endsOf r.reverse).Perm (endsOf r) := by
  simp only [endsOf, List.head?_reverse, List.getLast?_reverse]
  exact List.perm_append_comm

theorem endsOf_eq {r : List V} {h l : V} (hh : r.head? = some h) (hl : r.getLast? = some l) :
    endsOf r = [h, l] := by
  simp [endsOf, hh, hl]

theorem endsOf_length_le (r : List V) : (endsOf r).length ≤ 2 := by
  unfold endsOf
  cases r.head? <;> cases r.getLast? <;> simp

theorem slots_cons (r : List V) (S : List (List V)) : slots (r :: S) = endsOf r ++ slots S := by
  simp [slots]

theorem slots_perm {S S' : List (List V)} (h : S.Perm S') : (slots S).Perm (slots S') :=
  h.flatMap_right endsOf

/-- Turn a path so that a given end comes last. -/
theorem orient_last {r : List V} {y : V} (hc : r.IsChain G.Adj) (hy : y ∈ endsOf r) :
    ∃ r1 : List V, r1.IsChain G.Adj ∧ r1.Perm r ∧ (endsOf r1).Perm (endsOf r) ∧
      r1.getLast? = some y := by
  rcases mem_endsOf.1 hy with h | h
  · exact ⟨r.reverse, isChain_reverse_adj hc, List.reverse_perm r, endsOf_reverse r,
      by rw [List.getLast?_reverse]; exact h⟩
  · exact ⟨r, hc, .refl _, .refl _, h⟩

/-- Turn a path so that a given end comes first. -/
theorem orient_head {r : List V} {y : V} (hc : r.IsChain G.Adj) (hy : y ∈ endsOf r) :
    ∃ r1 : List V, r1.IsChain G.Adj ∧ r1.Perm r ∧ (endsOf r1).Perm (endsOf r) ∧
      r1.head? = some y := by
  rcases mem_endsOf.1 hy with h | h
  · exact ⟨r, hc, .refl _, .refl _, h⟩
  · exact ⟨r.reverse, isChain_reverse_adj hc, List.reverse_perm r, endsOf_reverse r,
      by rw [List.head?_reverse]; exact h⟩

/-- Join two different paths of a system along an edge between an end of each. -/
theorem attach {r r' : List V} {rest : List (List V)} {y σ : V}
    (hS : PathSys G (r :: r' :: rest)) (hy : y ∈ endsOf r) (hσ : σ ∈ endsOf r')
    (hadj : G.Adj y σ) :
    ∃ r'' : List V, PathSys G (r'' :: rest) ∧ r''.Perm (r ++ r') ∧
      (endsOf r'').Perm (((endsOf r ++ endsOf r').erase y).erase σ) := by
  obtain ⟨r1, hc1, hp1, he1, hl1⟩ := orient_last (hS.chain r (by simp)) hy
  obtain ⟨r2, hc2, hp2, he2, hh2⟩ := orient_head (hS.chain r' (by simp)) hσ
  have hne1 : r1 ≠ [] := by rintro rfl; simp at hl1
  have hne2 : r2 ≠ [] := by rintro rfl; simp at hh2
  obtain ⟨h1, hh1⟩ : ∃ h1, r1.head? = some h1 := ⟨_, List.head?_eq_some_head hne1⟩
  obtain ⟨l2, hl2⟩ : ∃ l2, r2.getLast? = some l2 := ⟨_, List.getLast?_eq_some_getLast hne2⟩
  have hnd := hS.nodup
  simp only [List.flatten_cons] at hnd
  have hdisj : ∀ u ∈ r, ∀ w ∈ r', u ≠ w := fun u hu w hw =>
    (List.nodup_append.1 hnd).2.2 u hu w (List.mem_append_left _ hw)
  have hE1 : endsOf r1 = [h1, y] := endsOf_eq hh1 hl1
  have hE2 : endsOf r2 = [σ, l2] := endsOf_eq hh2 hl2
  have h1σ : h1 ≠ σ := hdisj h1 (hp1.mem_iff.1 (List.mem_of_mem_head? hh1)) σ
    (mem_endsOf.1 hσ).mem
  have hyσ : y ≠ σ := G.ne_of_adj hadj
  refine ⟨r1 ++ r2, ⟨?_, ?_, ?_⟩, hp1.append hp2, ?_⟩
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · refine List.isChain_append.2 ⟨hc1, hc2, fun a ha b hb => ?_⟩
      rw [Option.mem_unique ha hl1, Option.mem_unique hb hh2]
      exact hadj
    · exact hS.chain s (by simp [hs])
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · simp [hne1]
    · exact hS.ne s (by simp [hs])
  · have : ((r1 ++ r2) :: rest).flatten.Perm (r ++ (r' ++ rest.flatten)) := by
      rw [List.flatten_cons, List.append_assoc]
      exact hp1.append (hp2.append_right _)
    exact this.nodup_iff.2 hnd
  · have hE : endsOf (r1 ++ r2) = [h1, l2] :=
      endsOf_eq (by rw [List.head?_append_of_ne_nil _ hne1]; exact hh1)
        (by rw [List.getLast?_append_of_ne_nil _ hne2]; exact hl2)
    have hp : (endsOf r ++ endsOf r').Perm [h1, y, σ, l2] := by
      have := (he1.symm.append he2.symm)
      rw [hE1, hE2] at this
      exact this
    have hcalc : ([h1, y, σ, l2].erase y).erase σ = [h1, l2] := by
      by_cases e : h1 = y
      · subst e
        simp [hyσ]
      · simp [e, h1σ]
    rw [hE]
    exact (List.Perm.of_eq hcalc.symm).trans ((hp.erase y).erase σ).symm

theorem countP_le_one_of_mem {p : V → Bool} {l : List V} {y : V} (hl : l.length ≤ 2)
    (hy : y ∈ l) (hp : p y = false) : l.countP p ≤ 1 := by
  have h1 := (List.perm_cons_erase hy).countP_eq p
  have h2 := (List.perm_cons_erase hy).length_eq
  rw [List.countP_cons] at h1
  have h3 := List.countP_le_length (p := p) (l := l.erase y)
  simp [hp] at h1
  simp at h2
  omega

/-- **Greedy reattachment** (Section 3a). -/
theorem reattach : ∀ (f : ℕ) (S : List (List V)), PathSys G S →
    (slots S).countP (fun v => decide (v ∉ K)) = f →
    (∀ y ∈ slots S, y ∉ K →
      f + 1 ≤ (slots S).countP (fun σ => decide (σ ∈ K ∧ G.Adj y σ))) →
    ∃ S' : List (List V), PathSys G S' ∧ S'.flatten.Perm S.flatten ∧
      S'.length + f = S.length ∧
      (slots S').Subperm ((slots S).filter (fun v => decide (v ∈ K))) ∧
      ∀ r ∈ S, ∃ r' ∈ S', ∀ v ∈ r, v ∈ r' := by
  intro f
  induction f with
  | zero =>
    intro S hS hf _
    refine ⟨S, hS, .refl _, rfl, ?_, fun r hr => ⟨r, hr, fun v hv => hv⟩⟩
    rw [List.countP_eq_zero] at hf
    rw [List.filter_eq_self.2 (fun a ha => by simpa using hf a ha)]
  | succ f ih =>
    intro S hS hf hA
    obtain ⟨y, hy, hyK⟩ : ∃ y ∈ slots S, y ∉ K := by
      have : 0 < (slots S).countP (fun v => decide (v ∉ K)) := by omega
      obtain ⟨y, hy, hyK⟩ := List.countP_pos_iff.1 this
      exact ⟨y, hy, by simpa using hyK⟩
    obtain ⟨r, hr, hyr⟩ := List.mem_flatMap.1 hy
    have hp1 : S.Perm (r :: S.erase r) := List.perm_cons_erase hr
    have hsl : (slots S).Perm (endsOf r ++ slots (S.erase r)) := by
      rw [← slots_cons]; exact slots_perm hp1
    have hAy := hA y hy hyK
    rw [hsl.countP_eq, List.countP_append] at hAy
    have hle := countP_le_one_of_mem (p := fun σ => decide (σ ∈ K ∧ G.Adj y σ))
      (endsOf_length_le r) hyr (by simp [hyK])
    obtain ⟨σ, hσ, hσq⟩ := List.countP_pos_iff.1
      (by omega : 0 < (slots (S.erase r)).countP (fun σ => decide (σ ∈ K ∧ G.Adj y σ)))
    simp only [decide_eq_true_eq] at hσq
    obtain ⟨r', hr', hσr'⟩ := List.mem_flatMap.1 hσ
    have hp2 : (S.erase r).Perm (r' :: (S.erase r).erase r') := List.perm_cons_erase hr'
    set rest := (S.erase r).erase r' with hrest
    have hp3 : S.Perm (r :: r' :: rest) := hp1.trans (hp2.cons r)
    obtain ⟨r'', hS₁, hpr, hE⟩ := attach (hS.perm hp3.symm) hyr hσr' hσq.2
    have hyσ : y ≠ σ := G.ne_of_adj hσq.2
    -- the slots of the new system are the old ones without `y` and `σ`
    have hdec : (slots S).Perm (y :: σ :: slots (r'' :: rest)) := by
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
    have hσK : σ ∈ K := hσq.1
    have hf₁ : (slots (r'' :: rest)).countP (fun v => decide (v ∉ K)) = f := by
      have := hdec.countP_eq (fun v => decide (v ∉ K))
      rw [hf, List.countP_cons, List.countP_cons, if_neg (by simpa using hσK),
        if_pos (by simpa using hyK)] at this
      omega
    have hA₁ : ∀ y' ∈ slots (r'' :: rest), y' ∉ K →
        f + 1 ≤ (slots (r'' :: rest)).countP (fun τ => decide (τ ∈ K ∧ G.Adj y' τ)) := by
      intro y' hy' hy'K
      have h1 := hA y' (hdec.mem_iff.2 (by simp [hy'])) hy'K
      rw [hdec.countP_eq, List.countP_cons, List.countP_cons] at h1
      have h2 : (if decide (y ∈ K ∧ G.Adj y' y) = true then 1 else 0) = 0 := by simp [hyK]
      have h3 : (if decide (σ ∈ K ∧ G.Adj y' σ) = true then 1 else 0) ≤ 1 := by
        split <;> omega
      omega
    obtain ⟨S', hS', hfl, hlen, hsub, hco⟩ := ih (r'' :: rest) hS₁ hf₁ hA₁
    have hmem'' : ∀ v, v ∈ r'' ↔ v ∈ r ∨ v ∈ r' := fun v => by
      rw [hpr.mem_iff, List.mem_append]
    refine ⟨S', hS', ?_, ?_, ?_, ?_⟩
    · refine hfl.trans ?_
      have : (r'' :: rest).flatten.Perm (r :: r' :: rest).flatten := by
        simp only [List.flatten_cons, ← List.append_assoc]
        exact hpr.append_right _
      exact this.trans hp3.flatten.symm
    · have := hp3.length_eq
      simp at this hlen
      omega
    · refine hsub.trans ?_
      have h1 : (slots (r'' :: rest)).Subperm (slots S) :=
        ((List.sublist_cons_self σ _).trans (List.sublist_cons_self y _)).subperm.trans
          hdec.symm.subperm
      exact h1.filter _
    · intro r0 hr0
      rcases List.mem_cons.1 (hp3.mem_iff.1 hr0) with rfl | h0
      · obtain ⟨s, hs, hsub'⟩ := hco r'' (by simp)
        exact ⟨s, hs, fun v hv => hsub' v ((hmem'' v).2 (Or.inl hv))⟩
      · rcases List.mem_cons.1 h0 with rfl | h0
        · obtain ⟨s, hs, hsub'⟩ := hco r'' (by simp)
          exact ⟨s, hs, fun v hv => hsub' v ((hmem'' v).2 (Or.inr hv))⟩
        · exact hco r0 (by simp [h0])

end W199
