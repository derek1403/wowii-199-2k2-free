import W199.Split.BaseGreedy

/-!
# Base range, part 3: families without one-ended segments

If a segment family has two-ended but no one-ended segments, then either strict Hall
gives one more hub than there are two-ended segments, or the family can be changed into
one with a one-ended segment and one two-ended segment fewer.
-/

namespace W199.Split

open List

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V : Type*} [DecidableEq V] {H : SplitGraph V}

/-- The set of hubs. -/
noncomputable def hubS (H : SplitGraph V) : Finset V := by
  classical exact H.K.filter (fun u => ∀ y ∈ H.I, H.edge y u = true)

theorem mem_hubS {u : V} : u ∈ hubS H ↔ Hub H u := by
  classical simp [hubS, Hub]

def np (l : List (Vertex V)) : ℕ := (l.filterMap Sum.getRight?).length
def nc (l : List (Vertex V)) : ℕ := (l.filterMap Sum.getLeft?).length

theorem np_append (l l' : List (Vertex V)) : np (l ++ l') = np l + np l' := by simp [np]
theorem nc_append (l l' : List (Vertex V)) : nc (l ++ l') = nc l + nc l' := by simp [nc]

/-- An alternating chain with point ends has one more point than rows. -/
theorem alt_count : ∀ (σ : List (Vertex V)), IsChain (OLink H) σ → hP σ → lP σ →
    np σ = nc σ + 1
  | [], _, ⟨y, h⟩, _ => by simp at h
  | .inl u :: t, _, ⟨y, h⟩, _ => by simp [pt] at h
  | [.inr y], _, _, _ => by simp [np, nc]
  | .inr y :: .inr z :: t, ch, _, _ => ((isChain_cons_cons.mp ch).1).elim
  | [.inr y, .inl u], _, _, ⟨z, h⟩ => by simp [pt] at h
  | .inr y :: .inl u :: .inl w :: t, ch, _, _ =>
    ((isChain_cons_cons.mp (isChain_cons_cons.mp ch).2).1).elim
  | .inr y :: .inl u :: .inr w :: t, ch, _, ⟨z, hl⟩ => by
    have ch2 := (isChain_cons_cons.mp (isChain_cons_cons.mp ch).2).2
    have := alt_count (.inr w :: t) ch2 ⟨w, rfl⟩
      ⟨z, by rw [getLast?_cons_cons, getLast?_cons_cons] at hl; exact hl⟩
    simp only [np, nc, filterMap_cons, Sum.getRight?_inr, Sum.getLeft?_inr, Sum.getRight?_inl,
      Sum.getLeft?_inl, length_cons] at this ⊢
    omega

theorem np_flatten : ∀ (T : List (List (Vertex V))),
    (∀ τ ∈ T, IsChain (OLink H) τ ∧ hP τ ∧ lP τ) → np T.flatten = nc T.flatten + T.length
  | [], _ => by simp [np, nc]
  | τ :: T, h => by
    have a := alt_count τ (h τ (by simp)).1 (h τ (by simp)).2.1 (h τ (by simp)).2.2
    have b := np_flatten T (fun σ m => h σ (by simp [m]))
    rw [flatten_cons, np_append, nc_append, length_cons]
    omega

theorem pts_card {l : List (Vertex V)} (nd : l.Nodup) (S : Finset V)
    (h : ∀ y, pt y ∈ l → y ∈ S) : np l ≤ S.card := by
  have nd' : (l.filterMap Sum.getRight?).Nodup := by
    apply Nodup.filterMap _ nd
    intro a a' b hb hb'
    rw [Option.mem_def, Sum.getRight?_eq_some_iff] at hb hb'
    rw [hb, hb']
  rw [np, ← List.toFinset_card_of_nodup nd']
  apply Finset.card_le_card
  intro y hy
  rw [List.mem_toFinset, mem_filterMap] at hy
  obtain ⟨v, hv, e⟩ := hy
  rw [Sum.getRight?_eq_some_iff] at e
  subst e
  exact h y hv

theorem rows_card {l : List (Vertex V)} (R : Finset V) (h : ∀ u ∈ R, cl u ∈ l) :
    R.card ≤ nc l := by
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro u hu
  rw [List.mem_toFinset, mem_filterMap]
  exact ⟨cl u, h u hu, rfl⟩

/-- Cutting a two-ended segment at a point. -/
theorem split_T {τ A B : List (Vertex V)} {y : V} (s : Seg H τ) (hp : hP τ) (lp : lP τ)
    (eτ : τ = A ++ pt y :: B) :
    (Seg H (pt y :: B) ∧ lP (pt y :: B)) ∧
      (A = [] ∨ (Seg H A.reverse ∧ hC A.reverse ∧ lP A.reverse)) := by
  subst eτ
  constructor
  · refine ⟨⟨(isChain_append.mp s.1).2.1, fun v hv => s.2 v (mem_append_right _ hv)⟩, ?_⟩
    obtain ⟨z, hz⟩ := lp
    exact ⟨z, by rwa [getLast?_append_of_ne_nil _ (by simp)] at hz⟩
  · rcases A.eq_nil_or_concat with rfl | ⟨A', x, rfl⟩
    · exact Or.inl rfl
    · right
      rw [concat_eq_append] at s hp ⊢
      have ch := isChain_append.mp s.1
      have sA : Seg H (A' ++ [x]) := ⟨ch.1, fun v hv => s.2 v (mem_append_left _ hv)⟩
      refine ⟨sA.rev, ?_, ?_⟩
      · have h := ch.2.2 x (by simp) (pt y) (by simp)
        cases x with
        | inl w => exact ⟨w, by simp [cl]⟩
        | inr a => exact h.elim
      · obtain ⟨z, hz⟩ := hp
        exact ⟨z, by rw [getLast?_reverse]; rwa [head?_append_of_ne_nil _ (by simp)] at hz⟩

theorem beta_build {F : Fam V} (ok : F.Ok H) (cov : ∀ y ∈ H.I, pt y ∈ F.flat)
    (hE : F.E = []) {T1 T2 Z' : List (List (Vertex V))} {τ A B X : List (Vertex V)} {y u : V}
    (eT : F.T = T1 ++ τ :: T2) (eτ : τ = A ++ pt y :: B) (e : H.edge y u = true)
    (xs : Seg H X) (xh : hC X) (xl : X.getLast? = some (cl u))
    (hz : ∀ σ ∈ Z', σ ∈ F.Z) (xnd : (Z'.flatten ++ X).Nodup)
    (xc : ∀ v ∈ F.Z.flatten, v ∈ Z'.flatten ++ X)
    (xd : ∀ v ∈ Z'.flatten ++ X, v ∉ F.T.flatten) :
    ∃ F' : Fam V, F'.Ok H ∧ (∀ y ∈ H.I, pt y ∈ F'.flat) ∧ F'.E ≠ [] ∧ F'.E.length ≤ 2 ∧
      F'.T.length + 1 = F.T.length := by
  have τm : τ ∈ F.T := by rw [eT]; simp
  obtain ⟨sτ, hpτ, lpτ⟩ := ok.t τ τm
  obtain ⟨⟨sB, lB⟩, hA⟩ := split_T sτ hpτ lpτ eτ
  have xne : X ≠ [] := by rintro rfl; simp at xl
  have sE1 : Seg H (X ++ pt y :: B) := by
    refine ⟨chain_cat' xs.1 sB.1 xl rfl e, ?_⟩
    intro v hv
    rcases mem_append.mp hv with h | h
    · exact xs.2 v h
    · exact sB.2 v h
  have hE1 : hC (X ++ pt y :: B) := by
    obtain ⟨w, hw⟩ := xh
    exact ⟨w, by rw [head?_append_of_ne_nil _ xne]; exact hw⟩
  have lE1 : lP (X ++ pt y :: B) := by
    obtain ⟨z, hz⟩ := lB
    exact ⟨z, by rw [getLast?_append_of_ne_nil _ (by simp)]; exact hz⟩
  have tnd : F.T.flatten.Nodup := by
    have := ok.nd
    simp only [Fam.flat, hE, flatten_nil, nil_append] at this
    exact (nodup_append.mp this).2.1
  have wnd : ((Z'.flatten ++ X) ++ F.T.flatten).Nodup :=
    nodup_append.mpr ⟨xnd, tnd, fun a ha b hb ab => xd a ha (ab ▸ hb)⟩
  have fin : ∀ Enew : List (List (Vertex V)), Enew ≠ [] → Enew.length ≤ 2 →
      (∀ σ ∈ Enew, Seg H σ ∧ hC σ ∧ lP σ) → Perm Enew.flatten (X ++ τ) →
      ∃ F' : Fam V, F'.Ok H ∧ (∀ y ∈ H.I, pt y ∈ F'.flat) ∧ F'.E ≠ [] ∧ F'.E.length ≤ 2 ∧
        F'.T.length + 1 = F.T.length := by
    intro Enew ne le he pe
    have pf : Perm (Fam.flat ⟨Z', Enew, T1 ++ T2⟩) ((Z'.flatten ++ X) ++ F.T.flatten) := by
      rw [perm_cnt]
      intro a
      have := perm_cnt.mp pe a
      simp only [Fam.flat, eT, flatten_append, flatten_cons, count_append] at this ⊢
      omega
    refine ⟨⟨Z', Enew, T1 ++ T2⟩, ⟨fun σ m => ok.z σ (hz σ m), he, ?_, pf.nodup_iff.mpr wnd⟩,
      ?_, ne, le, by simp [eT]; omega⟩
    · intro σ m
      apply ok.t σ
      rw [eT]
      rcases mem_append.mp m with h | h
      · exact mem_append_left _ h
      · exact mem_append_right _ (mem_cons_of_mem _ h)
    · intro z zi
      have := cov z zi
      simp only [Fam.flat, hE, flatten_nil, nil_append, mem_append] at this
      rw [pf.mem_iff]
      rcases this with h | h
      · exact mem_append_left _ (xc _ h)
      · exact mem_append_right _ h
  rcases hA with rfl | ⟨sA, hcA, lpA⟩
  · exact fin [X ++ pt y :: B] (by simp) (by simp)
      (by
        intro σ m
        rw [mem_singleton] at m
        subst m
        exact ⟨sE1, hE1, lE1⟩)
      (by rw [eτ]; simp)
  · refine fin [X ++ pt y :: B, A.reverse] (by simp) (by simp) ?_ ?_
    · intro σ m
      simp only [mem_cons, not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ⟨sE1, hE1, lE1⟩
      · exact ⟨sA, hcA, lpA⟩
    · rw [perm_cnt]
      intro a
      simp only [eτ, flatten_cons, flatten_nil, count_append, count_reverse, count_nil]
      omega

/-- The exchange for families without one-ended segments. -/
theorem beta (thin : Thin H) {F : Fam V} (ok : F.Ok H) (cov : ∀ y ∈ H.I, pt y ∈ F.flat)
    (hE : F.E = []) (hT : F.T ≠ [])
    (hall : ∀ S ⊆ H.I, S.Nonempty →
      S.card + 1 ≤ (H.K.filter fun u => ∃ y ∈ S, H.edge y u = true).card) :
    F.T.length + 1 ≤ (hubS H).card ∨
      ∃ F' : Fam V, F'.Ok H ∧ (∀ y ∈ H.I, pt y ∈ F'.flat) ∧ F'.E ≠ [] ∧ F'.E.length ≤ 2 ∧
        F'.T.length + 1 = F.T.length := by
  classical
  have fl : F.flat = F.Z.flatten ++ F.T.flatten := by simp [Fam.flat, hE]
  have nd := ok.nd
  rw [fl] at nd
  have ndp := nodup_append.mp nd
  by_cases ex : ∃ u y, u ∈ H.K ∧ ¬Hub H u ∧ y ∈ H.I ∧ pt y ∈ F.T.flatten ∧
      H.edge y u = true ∧ cl u ∉ F.T.flatten
  · right
    obtain ⟨u, y, uk, nh, yi, yT, e, nu⟩ := ex
    obtain ⟨τ, τm, yτ⟩ := mem_flatten.mp yT
    obtain ⟨T1, T2, eT⟩ := append_of_mem τm
    obtain ⟨A, B, eτ⟩ := append_of_mem yτ
    by_cases uz : cl u ∈ F.Z.flatten
    · obtain ⟨ζ, ζm, uζ⟩ := mem_flatten.mp uz
      obtain ⟨Z1, Z2, eZ⟩ := append_of_mem ζm
      obtain ⟨A', B', eζ⟩ := append_of_mem uζ
      obtain ⟨sζ, hcζ, lcζ⟩ := ok.z ζ ζm
      obtain ⟨ha, hb⟩ := row_nbrs sζ.1 eζ
      have ζnd : ζ.Nodup := (nodup_flatten.mp ndp.1).1 ζ ζm
      have yz : pt y ∉ ζ := fun m => ndp.2.2 _ (mem_flatten.mpr ⟨ζ, ζm, m⟩) _ yT rfl
      have key : ∀ X : List (Vertex V), Perm X ζ → Seg H X → hC X →
          X.getLast? = some (cl u) →
          ∃ F' : Fam V, F'.Ok H ∧ (∀ y ∈ H.I, pt y ∈ F'.flat) ∧ F'.E ≠ [] ∧
            F'.E.length ≤ 2 ∧ F'.T.length + 1 = F.T.length := by
        intro X pX sX hX lX
        have pz : Perm ((Z1 ++ Z2).flatten ++ X) F.Z.flatten := by
          rw [perm_cnt]
          intro a
          have := perm_cnt.mp pX a
          simp only [eZ, flatten_append, flatten_cons, count_append] at this ⊢
          omega
        refine beta_build ok cov hE eT eτ e sX hX lX ?_ (pz.nodup_iff.mpr ndp.1)
          (fun v hv => pz.mem_iff.mpr hv)
          (fun v hv m => ndp.2.2 v (pz.mem_iff.mp hv) v m rfl)
        intro σ m
        rw [eZ]
        rcases mem_append.mp m with h | h
        · exact mem_append_left _ h
        · exact mem_append_right _ (mem_cons_of_mem _ h)
      rcases hb with rfl | ⟨b, B', rfl, eb⟩
      · exact key ζ (Perm.refl _) sζ hcζ (by rw [eζ]; exact getLast?_concat)
      rcases ha with rfl | ⟨A'', a, rfl, ea⟩
      · obtain ⟨w, hw⟩ := lcζ
        exact key ζ.reverse (reverse_perm _) sζ.rev ⟨w, by rw [head?_reverse]; exact hw⟩
          (by rw [getLast?_reverse, eζ]; rfl)
      · exfalso
        have am : pt a ∈ ζ := by rw [eζ]; simp
        have bm : pt b ∈ ζ := by rw [eζ]; simp
        have ai : a ∈ H.I := sζ.2 _ am
        have bi : b ∈ H.I := sζ.2 _ bm
        rw [eζ] at ζnd
        rcases thin u uk nh a ai b bi y yi ea eb e with h | h | h
        · subst h
          exact (nodup_append.mp ζnd).2.2 (pt a) (by simp) (pt a) (by simp) rfl
        · subst h; exact yz am
        · subst h; exact yz bm
    · refine beta_build (X := [cl u]) (Z' := F.Z) ok cov hE eT eτ e
        ⟨by simp, ?_⟩ ⟨u, rfl⟩ rfl (fun σ m => m) ?_ (fun v hv => mem_append_left _ hv) ?_
      · intro v hv
        rw [mem_singleton] at hv
        subst hv
        exact ⟨uk, nh⟩
      · refine nodup_append.mpr ⟨ndp.1, by simp, ?_⟩
        intro a ha b hb ab
        rw [mem_singleton] at hb
        subst hb
        subst ab
        exact uz ha
      · intro v hv m
        rcases mem_append.mp hv with h | h
        · exact ndp.2.2 v h v m rfl
        · rw [mem_singleton] at h
          subst h
          exact nu m
  · left
    push Not at ex
    let S := H.I.filter (fun y => pt y ∈ F.T.flatten)
    let R := H.K.filter (fun u => cl u ∈ F.T.flatten)
    have good : ∀ v ∈ F.T.flatten, Good H v := fun v hv =>
      ok.good v (by rw [fl]; exact mem_append_right _ hv)
    have hS : np F.T.flatten ≤ S.card :=
      pts_card ndp.2.1 S (fun y m => Finset.mem_filter.mpr ⟨good _ m, m⟩)
    have hR : R.card ≤ nc F.T.flatten :=
      rows_card R (fun u hu => (Finset.mem_filter.mp hu).2)
    have cnt := np_flatten F.T (fun τ m => ⟨(ok.t τ m).1.1, (ok.t τ m).2.1, (ok.t τ m).2.2⟩)
    have Sne : S.Nonempty := by
      obtain ⟨τ, T', eT⟩ := exists_cons_of_ne_nil hT
      obtain ⟨y, hy⟩ := (ok.t τ (by simp [eT])).2.1
      have m : pt y ∈ F.T.flatten := mem_flatten.mpr ⟨τ, by simp [eT], mem_of_head? hy⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨good _ m, m⟩⟩
    have h := hall S (Finset.filter_subset _ _) Sne
    have le := h.trans ((Finset.card_le_card (t := hubS H ∪ R) (by
      intro u hu
      obtain ⟨uk, y, yS, e⟩ := Finset.mem_filter.mp hu
      obtain ⟨yi, yT⟩ := Finset.mem_filter.mp yS
      by_cases hb : Hub H u
      · exact Finset.mem_union_left _ (mem_hubS.mpr hb)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨uk, ex u y uk hb yi yT e⟩))).trans (Finset.card_union_le _ _))
    omega

end W199.Split
