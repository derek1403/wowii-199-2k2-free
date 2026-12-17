import W199.Join.Pivot

/-!
# The preliminary step of Section 3

A path through a point `y` seen by both ends of a clean path `Q` cannot have two
adjacent small ends: close it, open it at `y`, and attach `y` to `Q`.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

/-- Decide a permutation between lists built from `++`, `::` and `reverse`. -/
macro "perm_ms" : tactic =>
  `(tactic| (rw [← Multiset.coe_eq_coe]
             simp only [List.flatten_cons, List.flatten_nil, List.flatten_append,
               ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
               Multiset.coe_reverse, Multiset.coe_nil]
             abel))

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X : Finset V}

theorem prelim (hI : Indep G I) (hH : HallOn G K I) (hN : NestedOn G K I)
    (hno : ¬KHamOn G K I) {C : List (List V)} (hC : RegCover G K I X C)
    (hlen : C.length = X.card + 2) {p Q : List V} {rest : List (List V)}
    (hperm : C.Perm (p :: Q :: rest)) (hcQ : Clean G I X Q) {y : V} (hyp : y ∈ p)
    (hyI : y ∈ I) (hyK : y ∉ K) (hQy : ∀ c, IsEnd c Q → G.Adj c y) :
    NoAdjSmall G I X p := by
  intro a b ha hb _ _ hab
  apply hno
  have hpC : p ∈ C := hperm.mem_iff.2 (by simp)
  have hQC : Q ∈ C := hperm.mem_iff.2 (by simp)
  have hrC : ∀ r ∈ rest, r ∈ C := fun r hr => hperm.mem_iff.2 (by simp [hr])
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hyp
  have hkp := hC.cover.kend _ hpC
  have hp1 : p1 ≠ [] := by
    rintro rfl
    exact hyK (hkp.mem_K (Or.inl (by simp)))
  have hp2 : p2 ≠ [] := by
    rintro rfl
    exact hyK (hkp.mem_K (Or.inr (by simp)))
  obtain ⟨h, hh⟩ : ∃ h, p1.head? = some h := ⟨_, List.head?_eq_some_head hp1⟩
  obtain ⟨z0, hz0⟩ : ∃ z0, p1.getLast? = some z0 := ⟨_, List.getLast?_eq_some_getLast hp1⟩
  obtain ⟨l, hl⟩ : ∃ l, p2.getLast? = some l := ⟨_, List.getLast?_eq_some_getLast hp2⟩
  have hhead : (p1 ++ y :: p2).head? = some h := by
    rw [List.head?_append_of_ne_nil _ hp1]; exact hh
  have hlast : (p1 ++ y :: p2).getLast? = some l := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hp2
    rw [List.getLast?_cons_cons]; exact hl
  have hlh : G.Adj l h := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [Option.mem_unique ha hhead, Option.mem_unique hb hhead] at hab
      exact absurd hab (G.loopless.irrefl _)
    · rw [Option.mem_unique ha hhead, Option.mem_unique hb hlast] at hab
      exact hab.symm
    · rw [Option.mem_unique ha hlast, Option.mem_unique hb hhead] at hab
      exact hab
    · rw [Option.mem_unique ha hlast, Option.mem_unique hb hlast] at hab
      exact absurd hab (G.loopless.irrefl _)
  have hcp := hC.cover.chain _ hpC
  rw [List.isChain_append, List.isChain_cons] at hcp
  obtain ⟨hc1, ⟨hy2, hc2⟩, hz0y⟩ := hcp
  have hz0y' : G.Adj z0 y := hz0y z0 hz0 y (by simp)
  have hz0K : z0 ∈ K := by
    have hmem : z0 ∈ C.flatten := List.mem_flatten.2
      ⟨_, hpC, List.mem_append_left _ (List.mem_of_mem_getLast? hz0)⟩
    rcases ((hC.cover.span z0).1 hmem).1 with h1 | h1
    · exact h1
    · exact absurd hz0y'.symm (hI y hyI z0 h1)
  have hQne := hC.pathSys.ne Q hQC
  obtain ⟨q1, hq1⟩ : ∃ q1, Q.head? = some q1 := ⟨_, List.head?_eq_some_head hQne⟩
  have hZc : (y :: (p2 ++ p1)).IsChain G.Adj := by
    rw [List.isChain_cons]
    refine ⟨fun z hz => hy2 z ?_, List.isChain_append.2 ⟨hc2, hc1, fun u hu w hw => ?_⟩⟩
    · rwa [List.head?_append_of_ne_nil _ hp2] at hz
    · rw [Option.mem_unique hu hl, Option.mem_unique hw hh]
      exact hlh
  set w := Q ++ y :: (p2 ++ p1) with hw
  have hwc : w.IsChain G.Adj := by
    refine List.isChain_append.2 ⟨hC.cover.chain Q hQC, hZc, fun c hc z hz => ?_⟩
    simp at hz
    subst hz
    exact hQy c (Or.inr hc)
  have hfl : (rest ++ [w]).flatten.Perm C.flatten := by
    refine List.Perm.trans ?_ hperm.flatten.symm
    rw [hw]
    perm_ms
  refine finish_from hH hN hC.sub hC.cover hC.apart (S := rest) (W := [w]) ?_ hfl ?_ ?_ ?_ ?_
  · refine ⟨?_, ?_, hfl.nodup_iff.2 hC.cover.nodup⟩
    · intro r hr
      rcases List.mem_append.1 hr with h1 | h1
      · exact hC.cover.chain r (hrC r h1)
      · simp at h1; subst h1; exact hwc
    · intro r hr
      rcases List.mem_append.1 hr with h1 | h1
      · exact hC.pathSys.ne r (hrC r h1)
      · simp at h1; subst h1; simp [hw]
  · have := hperm.length_eq
    simp at this ⊢
    omega
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hx
    exact ⟨⟨r, hrC r hr, mem_endsOf.1 hxr⟩, hC.reg r (hrC r hr) x (mem_endsOf.1 hxr)⟩
  · refine Or.inr ⟨w, q1, z0, rfl, ?_, hcQ.full hC hQC (Or.inl hq1),
      (hC.cover.kend Q hQC).mem_K (Or.inl hq1), ?_, hz0K⟩
    · rw [hw, List.head?_append_of_ne_nil _ hQne]; exact hq1
    · rw [hw, List.getLast?_append_of_ne_nil _ (by simp)]
      have : (y :: (p2 ++ p1)).getLast? = (p2 ++ p1).getLast? := by
        obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil (show p2 ++ p1 ≠ [] by simp [hp1])
        rw [hct, List.getLast?_cons_cons]
      rw [this, List.getLast?_append_of_ne_nil _ hp1]
      exact hz0
  · intro r hr
    left
    rcases List.mem_cons.1 (hperm.mem_iff.1 hr) with rfl | h1
    · exact ⟨w, by simp, fun v hv => by
        rw [hw]
        simp only [List.mem_append, List.mem_cons] at hv ⊢
        tauto⟩
    · rcases List.mem_cons.1 h1 with rfl | h1
      · exact ⟨w, by simp, fun v hv => by rw [hw]; exact List.mem_append_left _ hv⟩
      · exact ⟨r, by simp [h1], fun v hv => hv⟩

end W199
