import W199.Join.Engine

/-!
# The cover by pieces

Cutting the points of `U \ X` out of a cover off `X` gives a cover off `U` with
`|U \ X|` more paths. `reg_of_two` is the regularity argument closing Sections 4
and 5.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X Y : Finset V}

variable (G) in
/-- No end of the first path is adjacent to an end of the second. -/
def NoEdge (π π' : List V) : Prop := ∀ a b, IsEnd a π → IsEnd b π' → ¬G.Adj a b

theorem NoEdge.symm {π π' : List V} (h : NoEdge G π π') : NoEdge G π' π :=
  fun a b ha hb hab => h b a hb ha hab.symm

theorem NoEdge.apart {π π' : List V} (h : NoEdge G π π') : Apart G I X π π' :=
  fun a b ha hb _ _ => h a b ha hb

theorem flatMap_cutAt_flatten (Y : Finset V) (C : List (List V)) :
    (C.flatMap (cutAt Y)).flatten = C.flatten.filter (fun v => decide (v ∉ Y)) := by
  induction C with
  | nil => simp
  | cons p C ih => simp [List.flatMap_cons, List.flatten_append, cutAt_flatten, ih]

theorem flatMap_cutAt_length (Y : Finset V) (C : List (List V)) :
    (C.flatMap (cutAt Y)).length = C.length + C.flatten.countP (fun v => decide (v ∈ Y)) := by
  induction C with
  | nil => simp
  | cons p C ih =>
    simp only [List.flatMap_cons, List.length_append, cutAt_length, ih, List.flatten_cons,
      List.countP_append, List.length_cons]
    omega

theorem countP_mem_of_nodup {l : List V} (hl : l.Nodup) (h : ∀ y ∈ Y, y ∈ l) :
    l.countP (fun v => decide (v ∈ Y)) = Y.card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hv => hv.2, fun hv => ⟨h v hv, hv⟩⟩

/-- Cutting `U \ X` out of a cover off `X` gives a cover off `U`. -/
theorem cut_cover (hI : Indep G I) (hd : Disjoint K I) {C : List (List V)}
    (hC : CoverOn G K I X C) {U : Finset V} (hXU : X ⊆ U) (hUI : U ⊆ I) :
    CoverOn G K I U (C.flatMap (cutAt (U \ X))) ∧
      (C.flatMap (cutAt (U \ X))).length = C.length + (U \ X).card := by
  have hYI : U \ X ⊆ I := fun y hy => hUI (Finset.mem_sdiff.1 hy).1
  have hYK : ∀ y ∈ U \ X, y ∉ K := fun y hy hK => Finset.disjoint_left.1 hd hK (hYI hy)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro π hπ
    obtain ⟨p, hp, hπp⟩ := List.mem_flatMap.1 hπ
    exact piece_chain (hC.chain p hp) hπp
  · intro π hπ
    obtain ⟨p, hp, hπp⟩ := List.mem_flatMap.1 hπ
    exact piece_kend hI hYI hYK (hC.chain p hp) (hC.kend p hp)
      (fun v hv => ((hC.span v).1 (List.mem_flatten.2 ⟨p, hp, hv⟩)).1) hπp
  · rw [flatMap_cutAt_flatten]
    exact hC.nodup.filter _
  · intro v
    rw [flatMap_cutAt_flatten, List.mem_filter, hC.span]
    simp only [decide_eq_true_eq, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun hU => h3 ⟨hU, h2⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun hx => h2 (hXU hx)⟩, fun h => h2 h.1⟩
  · rw [flatMap_cutAt_length, countP_mem_of_nodup hC.nodup]
    intro y hy
    exact (hC.span y).2 ⟨Or.inr (hYI hy), (Finset.mem_sdiff.1 hy).2⟩

/-- An end of an old path that is not cut out is an end of a piece. -/
theorem old_end_piece {p : List V} (hnd : p.Nodup) {x : V} (hx : IsEnd x p) (hxY : x ∉ Y) :
    ∃ π ∈ cutAt Y p, IsEnd x π := by
  have : x ∈ (cutAt Y p).flatten := by
    rw [cutAt_flatten]
    simp [List.mem_filter, hx.mem, hxY]
  obtain ⟨π, hπ, hxπ⟩ := List.mem_flatten.1 this
  obtain ⟨L, R, hp, -, -, -⟩ := cutAt_mem hπ
  exact ⟨π, hπ, end_of_infix hnd hp hxπ hx⟩

theorem ends_cover {W : List V} {v z : V} (hv : IsEnd v W) (hz : IsEnd z W) (hne : v ≠ z) :
    ∀ c, IsEnd c W → c = v ∨ c = z := by
  intro c hc
  rcases hv with hv | hv <;> rcases hz with hz | hz <;> rcases hc with hc | hc <;>
    first
    | exact absurd (Option.mem_unique hv hz) hne
    | exact Or.inl (Option.mem_unique hc hv)
    | exact Or.inr (Option.mem_unique hc hz)

theorem adj_ends {p : List V} {a b h l : V} (ha : IsEnd a p) (hb : IsEnd b p)
    (hab : G.Adj a b) (hh : p.head? = some h) (hl : p.getLast? = some l) : G.Adj h l := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [Option.mem_unique ha hh, Option.mem_unique hb hh] at hab
    exact absurd hab (G.loopless.irrefl _)
  · rw [Option.mem_unique ha hh, Option.mem_unique hb hl] at hab
    exact hab
  · rw [Option.mem_unique ha hl, Option.mem_unique hb hh] at hab
    exact hab.symm
  · rw [Option.mem_unique ha hl, Option.mem_unique hb hl] at hab
    exact absurd hab (G.loopless.irrefl _)

/-- If the two ends `v`, `z` of one path are nonadjacent to all other ends, every end
is regular for the union of their rows. -/
theorem reg_of_two (hN : NestedOn G K I) {C : List (List V)} (hS : C.Pairwise (NoEdge G))
    (hk : ∀ p ∈ C, KEndedOn K p) {W : List V} (hW : W ∈ C) {v z : V} (hv : IsEnd v W)
    (hz : IsEnd z W) (hc : ∀ c, IsEnd c W → c = v ∨ c = z) :
    ∀ π ∈ C, RegEnds G I (row G I v ∪ row G I z) π := by
  intro π hπ c hcπ
  by_cases h1 : c = v
  · left; rw [h1]; exact Finset.subset_union_left
  by_cases h2 : c = z
  · left; rw [h2]; exact Finset.subset_union_right
  have hπW : W ≠ π := by
    rintro rfl
    rcases hc c hcπ with h | h
    · exact h1 h
    · exact h2 h
  have : Std.Symm (NoEdge G) := ⟨fun _ _ h => h.symm⟩
  have hne := hS.forall hW hπ hπW
  have cK := (hk π hπ).mem_K hcπ
  have vK := (hk W hW).mem_K hv
  have zK := (hk W hW).mem_K hz
  have a1 := hN v c vK cK (Ne.symm h1) (hne v c hv hcπ)
  have a2 := hN z c zK cK (Ne.symm h2) (hne z c hz hcπ)
  rcases a1 with a1 | a1
  · rcases a2 with a2 | a2
    · right; exact Finset.union_subset a1 a2
    · left; exact a2.trans Finset.subset_union_right
  · left; exact a1.trans Finset.subset_union_left

theorem countP_endsOf_all {r : List V} (hr : r ≠ []) {P : V → Bool}
    (h : ∀ c, IsEnd c r → P c = true) : (endsOf r).countP P = 2 := by
  obtain ⟨a, ha⟩ : ∃ a, r.head? = some a := ⟨_, List.head?_eq_some_head hr⟩
  obtain ⟨b, hb⟩ : ∃ b, r.getLast? = some b := ⟨_, List.getLast?_eq_some_getLast hr⟩
  rw [endsOf_eq ha hb]
  simp [h a (Or.inl ha), h b (Or.inr hb)]

theorem countP_endsOf_pos {r : List V} {P : V → Bool} {c : V} (hc : IsEnd c r)
    (h : P c = true) : 1 ≤ (endsOf r).countP P :=
  List.countP_pos_iff.2 ⟨c, mem_endsOf.2 hc, h⟩

end W199
