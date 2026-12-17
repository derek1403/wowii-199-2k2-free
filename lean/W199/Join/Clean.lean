import W199.Join.Sep

/-!
# First consequences of failure for a regular cover with `|X| + 2` paths

* `no_cross`: ends of different paths are nonadjacent (the remark closing Lemma 3.4).
* `two_clean`: at least two paths are clean (Lemma 3.3, last assertion).
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X : Finset V}

theorem RegCover.pathSys {C : List (List V)} (hC : RegCover G K I X C) : PathSys G C :=
  ⟨hC.cover.chain, fun p hp => (hC.cover.kend p hp).ne_nil, hC.cover.nodup⟩

/-- Under failure, ends of different paths of a regular `|X| + 2` cover are nonadjacent. -/
theorem no_cross (hH : HallOn G K I) (hN : NestedOn G K I) (hno : ¬KHamOn G K I)
    {C : List (List V)} (hC : RegCover G K I X C) (hlen : C.length = X.card + 2)
    {p q : List V} {rest : List (List V)} (hperm : C.Perm (p :: q :: rest)) {a b : V}
    (ha : IsEnd a p) (hb : IsEnd b q) : ¬G.Adj a b := by
  intro hab
  refine hno (sepA hH hN hC.sub (C₀ := C) (W₀ := []) (O := [a, b]) (D := [])
    (Yset := ∅) (Sc := C) (by simpa using hC.cover) (by simpa using hC.apart)
    (by simpa using hlen) (Or.inl rfl) ?_ (by simp) (by simp) hC.pathSys hperm (.refl _)
    (mem_endsOf.2 ha) (mem_endsOf.2 hb) hab ?_ ?_ (by simp) (by simp) (by simp)
    (fun p hp => Or.inl hp))
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hx
    exact Or.inl (hC.reg r hr x (mem_endsOf.1 hxr))
  · exact List.perm_append_comm.trans (List.Perm.of_eq (by simp))
  · intro x hx
    have hp' : p ∈ C := hperm.mem_iff.2 (by simp)
    have hq' : q ∈ C := hperm.mem_iff.2 (by simp)
    simp at hx
    rcases hx with rfl | rfl
    · exact (hC.cover.kend p hp').mem_K ha
    · exact (hC.cover.kend q hq').mem_K hb

variable (G I X) in
/-- A path with no small end. -/
def Clean (p : List V) : Prop := ∀ a, IsEnd a p → ¬Small G I X a

/-- Paths that each have a small end number at most `|X|`. -/
theorem nonclean_count (hH : HallOn G K I) (hN : NestedOn G K I)
    (L : List (List V)) (kend : ∀ p ∈ L, KEndedOn K p) (apart : L.Pairwise (Apart G I X))
    (nodup : L.flatten.Nodup) (hsm : ∀ p ∈ L, ¬Clean G I X p) : L.length ≤ X.card := by
  have key : ∃ J : Finset V, J.card = L.length ∧
      (∀ z ∈ J, z ∈ K ∧ Small G I X z ∧ ∃ p ∈ L, IsEnd z p) ∧
      ∀ z ∈ J, ∀ w ∈ J, ¬G.Adj z w := by
    induction L with
    | nil => exact ⟨∅, by simp, by simp, by simp⟩
    | cons p L ih =>
      rw [List.pairwise_cons] at apart
      rw [List.flatten_cons, List.nodup_append] at nodup
      obtain ⟨J, hcard, hJ, hadj⟩ := ih (fun q hq => kend q (List.mem_cons_of_mem _ hq))
        apart.2 nodup.2.1 (fun q hq => hsm q (List.mem_cons_of_mem _ hq))
      have hpk := kend p List.mem_cons_self
      obtain ⟨a, ha, hsmall⟩ : ∃ a, IsEnd a p ∧ Small G I X a := by
        by_contra hcon
        exact hsm p List.mem_cons_self (fun a ha hs => hcon ⟨a, ha, hs⟩)
      have haJ : a ∉ J := by
        intro h
        obtain ⟨-, -, q, hq, hqa⟩ := hJ a h
        exact nodup.2.2 a ha.mem a (List.mem_flatten.2 ⟨q, hq, hqa.mem⟩) rfl
      have one : ∀ w ∈ J, ¬G.Adj a w := by
        intro w hw'
        obtain ⟨-, h3, q, hq, hqw⟩ := hJ w hw'
        exact apart.1 q hq _ _ ha hqw hsmall h3
      refine ⟨insert a J, by rw [Finset.card_insert_of_notMem haJ, hcard]; simp, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨hpk.mem_K ha, hsmall, p, List.mem_cons_self, ha⟩
        · obtain ⟨h1, h3, q, hq, hqz⟩ := hJ z hz
          exact ⟨h1, h3, q, List.mem_cons_of_mem _ hq, hqz⟩
      · intro z hz w hw
        rcases Finset.mem_insert.1 hz with hza | hz'
        · rcases Finset.mem_insert.1 hw with hwa | hw'
          · rw [hza, hwa]; exact G.loopless.irrefl _
          · rw [hza]; exact one w hw'
        · rcases Finset.mem_insert.1 hw with hwa | hw'
          · rw [hwa]; exact fun h => one z hz' h.symm
          · exact hadj z hz' w hw'
  obtain ⟨J, hcard, hJ, hadj⟩ := key
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp at hcard; omega
  · have h1 := hH J (fun z hz => (hJ z hz).1) hadj
    obtain ⟨z, hz, hu⟩ := biUnion_chain (row G I) hne (fun z hz w hw => by
      by_cases hzw : z = w
      · subst hzw; exact Or.inl subset_rfl
      · exact hN z w (hJ z hz).1 (hJ w hw).1 hzw (hadj z hz w hw))
    rw [hu] at h1
    have := Finset.card_le_card (hJ z hz).2.1
    omega

/-- A cover with `|X| + 2` paths and separated small ends has two clean paths. -/
theorem two_clean' (hH : HallOn G K I) (hN : NestedOn G K I) {C : List (List V)}
    (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X)) (hlen : C.length = X.card + 2) :
    ∃ (p q : List V) (rest : List (List V)), C.Perm (p :: q :: rest) ∧
      Clean G I X p ∧ Clean G I X q := by
  classical
  have hperm : (C.filter (fun p => decide (Clean G I X p)) ++
      C.filter (fun p => !decide (Clean G I X p))).Perm C := List.filter_append_perm _ C
  have hbad := nonclean_count hH hN (C.filter (fun p => !decide (Clean G I X p)))
    (fun p hp => hC.kend p (List.mem_of_mem_filter hp))
    (hap.sublist List.filter_sublist)
    (hC.nodup.sublist (List.filter_sublist).flatten)
    (fun p hp => by simpa using (List.mem_filter.1 hp).2)
  have hl := hperm.length_eq
  rw [List.length_append] at hl
  rcases hgood : C.filter (fun p => decide (Clean G I X p)) with _ | ⟨p, _ | ⟨q, t⟩⟩
  · rw [hgood] at hl
    simp only [List.length_nil, zero_add] at hl
    omega
  · rw [hgood] at hl
    simp only [List.length_nil, List.length_cons, zero_add] at hl
    omega
  · have hp : p ∈ C.filter (fun p => decide (Clean G I X p)) := by rw [hgood]; simp
    have hq : q ∈ C.filter (fun p => decide (Clean G I X p)) := by rw [hgood]; simp
    refine ⟨p, q, t ++ C.filter (fun p => !decide (Clean G I X p)), ?_,
      by simpa using (List.mem_filter.1 hp).2, by simpa using (List.mem_filter.1 hq).2⟩
    rw [hgood] at hperm
    exact hperm.symm

/-- A regular cover with `|X| + 2` paths has two clean paths. -/
theorem two_clean (hH : HallOn G K I) (hN : NestedOn G K I) {C : List (List V)}
    (hC : RegCover G K I X C) (hlen : C.length = X.card + 2) :
    ∃ (p q : List V) (rest : List (List V)), C.Perm (p :: q :: rest) ∧
      Clean G I X p ∧ Clean G I X q := by
  exact two_clean' hH hN hC.cover hC.apart hlen

end W199
