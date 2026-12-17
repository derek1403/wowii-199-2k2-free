import W199.Join.Pieces

/-!
# The second enlargement (Section 5)
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X : Finset V}

theorem isEnd_append {l1 l2 : List V} {x : V} (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    IsEnd x (l1 ++ l2) ↔ x ∈ l1.head? ∨ x ∈ l2.getLast? := by
  unfold IsEnd
  rw [List.head?_append_of_ne_nil _ h1, List.getLast?_append_of_ne_nil _ h2]

/-- The hypotheses of `grow2`. -/
structure G2 (G : SimpleGraph V) [DecidableRel G.Adj] (K I X : Finset V) (W : List V)
    (C1 : List (List V)) (v z : V) : Prop where
  hI : Indep G I
  hd : Disjoint K I
  hH : HallOn G K I
  hN : NestedOn G K I
  hno : ¬KHamOn G K I
  hC : CoverOn G K I X (W :: C1)
  hXI : X ⊆ I
  hlen : (W :: C1).length = X.card + 2
  hS : (W :: C1).Pairwise (NoEdge G)
  hv : W.head? = some v
  hz : W.getLast? = some z
  hrv : row G I v = X
  hz1 : ¬row G I z ⊆ X
  hz2 : ¬X ⊆ row G I z
  hreg : ∀ r ∈ C1, RegEnds G I X r

namespace G2

variable {W : List V} {C1 : List (List V)} {v z : V}

theorem vK (h : G2 G K I X W C1 v z) : v ∈ K :=
  (h.hC.kend W (by simp)).mem_K (Or.inl h.hv)

theorem zK (h : G2 G K I X W C1 v z) : z ∈ K :=
  (h.hC.kend W (by simp)).mem_K (Or.inr h.hz)

theorem full (h : G2 G K I X W C1 v z) : Full G I X v := by
  show X ⊆ row G I v
  rw [h.hrv]

theorem small (h : G2 G K I X W C1 v z) : Small G I X v := by
  show row G I v ⊆ X
  rw [h.hrv]

theorem vz (h : G2 G K I X W C1 v z) : v ≠ z := by
  intro e
  have h1 := h.hz1
  rw [← e, h.hrv] at h1
  exact h1 subset_rfl

theorem adj (h : G2 G K I X W C1 v z) : G.Adj v z := by
  by_contra hna
  rcases h.hN v z h.vK h.zK h.vz hna with h1 | h1
  · rw [h.hrv] at h1; exact h.hz2 h1
  · rw [h.hrv] at h1; exact h.hz1 h1

theorem hap (h : G2 G K I X W C1 v z) : (W :: C1).Pairwise (Apart G I X) :=
  h.hS.imp (fun hh => NoEdge.apart hh)

theorem memY (h : G2 G K I X W C1 v z) {y : V} (hy : y ∈ row G I z \ X) :
    y ∈ I ∧ y ∉ K ∧ G.Adj z y ∧ y ∉ X := by
  simp only [Finset.mem_sdiff, row, Finset.mem_filter] at hy
  exact ⟨hy.1.1, fun hK => Finset.disjoint_left.1 h.hd hK hy.1.1, hy.1.2, hy.2⟩

theorem mem_C (_h : G2 G K I X W C1 v z) {r : List V} (hr : r ∈ C1) : r ∈ W :: C1 :=
  List.mem_cons_of_mem _ hr

theorem disj (h : G2 G K I X W C1 v z) {r : List V} (hr : r ∈ C1) {a b : V} (ha : a ∈ W)
    (hb : b ∈ r) : a ≠ b := by
  have hnd := h.hC.nodup
  rw [List.flatten_cons, List.nodup_append] at hnd
  exact hnd.2.2 a ha b (List.mem_flatten.2 ⟨r, hr, hb⟩)

theorem clean_full (h : G2 G K I X W C1 v z) {r : List V} (hr : r ∈ C1)
    (hc : Clean G I X r) {c : V} (hcr : IsEnd c r) : Full G I X c :=
  (h.hreg r hr c hcr).resolve_left (hc c hcr)

/-- Step 2: the row of an end of a clean path contains the row of `z`. -/
theorem clean_row (h : G2 G K I X W C1 v z) {r : List V} (hr : r ∈ C1)
    (hc : Clean G I X r) {c : V} (hcr : IsEnd c r) : row G I z ⊆ row G I c := by
  have hne : z ≠ c := h.disj hr (List.mem_of_mem_getLast? h.hz) hcr.mem
  have hna : ¬G.Adj z c := (List.pairwise_cons.1 h.hS).1 r hr z c (Or.inr h.hz) hcr
  rcases h.hN z c h.zK ((h.hC.kend r (h.mem_C hr)).mem_K hcr) hne hna with h1 | h1
  · exact h1
  · exact absurd (Finset.Subset.trans (h.clean_full hr hc hcr) h1) h.hz2

theorem clean_adj (h : G2 G K I X W C1 v z) {r : List V} (hr : r ∈ C1)
    (hc : Clean G I X r) {c : V} (hcr : IsEnd c r) : ∀ y ∈ row G I z \ X, G.Adj c y := by
  intro y hy
  have h1 := h.clean_row hr hc hcr (Finset.mem_sdiff.1 hy).1
  simp only [row, Finset.mem_filter] at h1
  exact h1.2

/-- Step 1: two clean paths different from `W`. -/
theorem two_clean (h : G2 G K I X W C1 v z) :
    ∃ (Q D : List V) (rest : List (List V)), C1.Perm (Q :: D :: rest) ∧
      Clean G I X Q ∧ Clean G I X D := by
  obtain ⟨p, q, rest, hperm, hp, hq⟩ := two_clean' h.hH h.hN h.hC h.hap h.hlen
  have hWn : ¬Clean G I X W := fun hc => hc v (Or.inl h.hv) h.small
  have hpW : W ≠ p := fun e => hWn (e ▸ hp)
  have hqW : W ≠ q := fun e => hWn (e ▸ hq)
  have hW : W ∈ rest := by
    have : W ∈ p :: q :: rest := hperm.mem_iff.1 (by simp)
    simpa [hpW, hqW] using this
  have h1 : (W :: C1).Perm (W :: p :: q :: rest.erase W) := by
    refine hperm.trans ?_
    exact (((List.perm_cons_erase hW).cons q).cons p).trans (by perm_ms)
  exact ⟨p, q, rest.erase W, h1.cons_inv, hp, hq⟩

/-- For every path of `C1` there is a clean path of `C1` different from it. -/
theorem other (h : G2 G K I X W C1 v z) {p : List V} (hp : p ∈ C1) :
    ∃ (Q' : List V) (rest : List (List V)), C1.Perm (p :: Q' :: rest) ∧ Clean G I X Q' := by
  obtain ⟨Q, D, rest, hperm, hQ, hD⟩ := h.two_clean
  by_cases h1 : p = Q
  · rw [h1]; exact ⟨D, rest, hperm, hD⟩
  by_cases h2 : p = D
  · rw [h2]; exact ⟨Q, rest, hperm.trans (List.Perm.swap _ _ _), hQ⟩
  have hpr : p ∈ rest := by
    have : p ∈ Q :: D :: rest := hperm.mem_iff.1 hp
    simpa [h1, h2] using this
  refine ⟨Q, D :: rest.erase p, hperm.trans ?_, hQ⟩
  exact (((List.perm_cons_erase hpr).cons D).cons Q).trans (by perm_ms)

/-- Step 3: `W` contains no point of `Y`. -/
theorem W_notY (h : G2 G K I X W C1 v z) : ∀ y0 ∈ W, y0 ∉ row G I z \ X := by
  intro y0 hy0 hyY
  obtain ⟨Q, D, rest, hperm, hQ, hD⟩ := h.two_clean
  have hQC : Q ∈ C1 := hperm.mem_iff.2 (by simp)
  have hQk := h.hC.kend Q (h.mem_C hQC)
  have hQne := hQk.ne_nil
  obtain ⟨e1, he1⟩ : ∃ e1, Q.head? = some e1 := ⟨_, List.head?_eq_some_head hQne⟩
  obtain ⟨e2, he2⟩ : ∃ e2, Q.getLast? = some e2 := ⟨_, List.getLast?_eq_some_getLast hQne⟩
  exact h.hno (closed_false h.hI h.hd h.hH h.hN h.hXI h.hC h.hap h.hlen (p := W) (E := Q)
    (rest := D :: rest) (hperm.cons W) h.hv h.hz h.adj hy0 (h.memY hyY).1
    (h.hC.chain Q (h.mem_C hQC)) (.refl _) he1 (hQk.mem_K (Or.inl he1))
    (h.clean_full hQC hQ (Or.inl he1)) he2 (h.clean_adj hQC hQ (Or.inr he2) y0 hyY)
    (fun r hr => h.hreg r (hperm.mem_iff.2 (List.mem_cons_of_mem _ hr))))

/-- Step 4: a path of `C1` through a point of `Y` has no two adjacent small ends. -/
theorem nas (h : G2 G K I X W C1 v z) {p : List V} (hp : p ∈ C1) {y : V} (hyp : y ∈ p)
    (hy : y ∈ row G I z \ X) : NoAdjSmall G I X p := by
  intro a b ha hb _ _ hab
  have hpne := (h.hC.kend p (h.mem_C hp)).ne_nil
  obtain ⟨e1, he1⟩ : ∃ e1, p.head? = some e1 := ⟨_, List.head?_eq_some_head hpne⟩
  obtain ⟨e2, he2⟩ : ∃ e2, p.getLast? = some e2 := ⟨_, List.getLast?_eq_some_getLast hpne⟩
  have hadj := adj_ends ha hb hab he1 he2
  exact h.hno (closed_false h.hI h.hd h.hH h.hN h.hXI h.hC h.hap h.hlen (p := p) (E := W)
    (rest := C1.erase p) (((List.perm_cons_erase hp).cons W).trans (List.Perm.swap _ _ _))
    he1 he2 hadj hyp (h.memY hy).1 (h.hC.chain W (by simp)) (.refl _) h.hv h.vK h.full h.hz
    (h.memY hy).2.2.1 (fun r hr => h.hreg r (List.mem_of_mem_erase hr)))

theorem h3 (h : G2 G K I X W C1 v z) : ∀ y ∈ row G I z \ X,
    3 ≤ (slots C1).countP (fun σ => decide (σ ∈ K ∧ G.Adj y σ)) := by
  intro y hy
  obtain ⟨Q, D, rest, hperm, hQ, hD⟩ := h.two_clean
  have hQC : Q ∈ C1 := hperm.mem_iff.2 (by simp)
  have hDC : D ∈ C1 := hperm.mem_iff.2 (by simp)
  have key : ∀ r ∈ C1, Clean G I X r →
      (endsOf r).countP (fun σ => decide (σ ∈ K ∧ G.Adj y σ)) = 2 := by
    intro r hr hc
    refine countP_endsOf_all (h.hC.kend r (h.mem_C hr)).ne_nil (fun c hcr => ?_)
    simp only [decide_eq_true_eq]
    exact ⟨(h.hC.kend r (h.mem_C hr)).mem_K hcr, (h.clean_adj hr hc hcr y hy).symm⟩
  rw [(slots_perm hperm).countP_eq, slots_cons, slots_cons, List.countP_append,
    List.countP_append, key Q hQC hQ, key D hDC hD]
  omega

/-- Step 5a: no edges between ends of different pieces of `C1`. -/
theorem pieces (h : G2 G K I X W C1 v z) :
    (C1.flatMap (cutAt (row G I z \ X))).Pairwise (NoEdge G) := by
  have hp0 : (C1 ++ [W]).Perm (W :: C1) := List.perm_append_singleton W C1
  have hmem : ∀ p ∈ C1 ++ [W], p ∈ W :: C1 := fun p hp => hp0.mem_iff.1 hp
  have hC' : CoverOn G K I X (C1 ++ [W]) :=
    h.hC.of_perm (fun p hp => h.hC.chain p (hmem p hp)) (fun p hp => h.hC.kend p (hmem p hp))
      hp0.flatten
  have hap' : (C1 ++ [W]).Pairwise (Apart G I X) :=
    (hp0.pairwise_iff (fun hh => Apart.symm hh)).2 h.hap
  have hcyc : ∀ p ∈ C1, ∀ L Zc R y0, CycleAt G (row G I z \ X) p L Zc R y0 →
      KHamOn G K I := by
    intro p hp L Zc R y0 hcyc
    obtain ⟨Q', rest, hperm, hQ'⟩ := h.other hp
    have hQC : Q' ∈ C1 := hperm.mem_iff.2 (by simp)
    have hy0p : y0 ∈ p := by
      rw [hcyc.eq]
      exact List.mem_append_left _ (List.mem_append_right _ hcyc.mem)
    exact cycle_gen h.hI h.hd h.hH h.hN h.hXI h.hC h.hap h.hlen (p := p) (E := W) (Q' := Q')
      (rest := rest) ((hperm.cons W).trans (List.Perm.swap _ _ _))
      (fun y hy => (h.memY hy).1) hcyc (h.hC.chain W (by simp)) (.refl _) h.hv h.vK h.full
      h.hz (h.memY hcyc.y0Y).2.2.1 (fun c hc => h.clean_adj hQC hQ' hc)
      (fun r hr => h.hreg r (hperm.mem_iff.2 hr)) (h.nas hp hy0p hcyc.y0Y)
  have key := sep_engine (Y := row G I z \ X) h.hI h.hH h.hN h.hXI hC' hap'
    (hp0.length_eq.trans h.hlen) (Or.inr ⟨W, v, z, rfl, h.hv, h.full, h.vK, h.hz, h.zK⟩)
    h.hreg (fun y hy => (h.memY hy).1) (fun y hy => (h.memY hy).2.1) h.h3
    (fun p hp ⟨y, hyp, hy⟩ => h.nas hp hyp hy) hcyc
  exact key.imp (fun hh a b ha hb hab => h.hno (hh a b ha hb hab))

/-- Step 5b, case (A): the edge goes from an end of `W` to the last vertex of the
first part, and the second part begins with a point of `Y`. -/
theorem splitA (h : G2 G K I X W C1 v z) {p1 p2 : List V} (hp : p1 ++ p2 ∈ C1)
    (hp1 : p1 ≠ []) (hp2 : p2 ≠ []) {a y b : V} (ha : p1.getLast? = some a)
    (hy : p2.head? = some y) (hyY : y ∈ row G I z \ X) (hb : IsEnd b W)
    (hab : G.Adj b a) : False := by
  have hpc := h.hC.chain _ (h.mem_C hp)
  have h1c := (List.isChain_append.1 hpc).1
  have h2c := (List.isChain_append.1 hpc).2.1
  have hWc := h.hC.chain W (by simp)
  have hzy := (h.memY hyY).2.2.1
  rcases hb with hb | hb
  · have hbv : b = v := Option.mem_unique hb h.hv
    rw [hbv] at hab
    exact h.hno (splice h.hH h.hN h.hXI h.hC h.hap h.hlen (p := p1 ++ p2) (W := W)
      (rest := C1.erase (p1 ++ p2))
      (((List.perm_cons_erase hp).cons W).trans (List.Perm.swap _ _ _)) (W' := W) rfl hp1 hp2
      hWc (.refl _)
      (fun x hx w hw => by
        rw [Option.mem_unique hx ha, Option.mem_unique hw h.hv]; exact hab.symm)
      (fun w hw x hx => by
        rw [Option.mem_unique hw h.hz, Option.mem_unique hx hy]; exact hzy)
      (fun r hr => by
        rcases List.mem_cons.1 hr with e | hr
        · rw [e]; exact h.hreg _ hp
        · exact h.hreg r (List.mem_of_mem_erase hr)))
  · have hbz : b = z := Option.mem_unique hb h.hz
    rw [hbz] at hab
    obtain ⟨Q', rest, hperm, hQ'⟩ := h.other hp
    have hQC : Q' ∈ C1 := hperm.mem_iff.2 (by simp)
    have hQne := (h.hC.kend Q' (h.mem_C hQC)).ne_nil
    have hWne : W.reverse ≠ [] := by simpa using (h.hC.kend W (by simp)).ne_nil
    have hpE : ∀ x, x ∈ p1.head? ∨ x ∈ p2.getLast? →
        (∃ r ∈ W :: C1, IsEnd x r) ∧ (Small G I X x ∨ Full G I X x) := fun x hx =>
      ⟨⟨_, h.mem_C hp, (isEnd_append hp1 hp2).2 hx⟩,
        h.hreg _ hp x ((isEnd_append hp1 hp2).2 hx)⟩
    have hQE : ∀ x, IsEnd x Q' →
        (∃ r ∈ W :: C1, IsEnd x r) ∧ (Small G I X x ∨ Full G I X x) := fun x hx =>
      ⟨⟨Q', h.mem_C hQC, hx⟩, h.hreg Q' hQC x hx⟩
    have hvE : (∃ r ∈ W :: C1, IsEnd v r) ∧ (Small G I X v ∨ Full G I X v) :=
      ⟨⟨W, by simp, Or.inl h.hv⟩, Or.inl h.small⟩
    refine h.hno (splice2 h.hH h.hN h.hXI h.hC h.hap h.hlen (p := p1 ++ p2) (W := W)
      (Q' := Q') (rest := rest) ((hperm.cons W).trans (List.Perm.swap _ _ _))
      (N1 := p1 ++ W.reverse) (N2 := Q' ++ p2)
      (chain_app h1c (isChain_reverse_adj hWc) (fun x hx w hw => ?_))
      (chain_app (h.hC.chain Q' (h.mem_C hQC)) h2c (fun x hx w hw => ?_))
      (by perm_ms) (fun u hu => by simp [hu]) (fun u hu => by simp [hu]) ?_
      (fun r hr => h.hreg r (hperm.mem_iff.2 (by simp [hr])))
      (h.nas hp (List.mem_append_right _ (List.mem_of_mem_head? hy)) hyY))
    · rw [List.head?_reverse] at hw
      rw [Option.mem_unique hx ha, Option.mem_unique hw h.hz]; exact hab.symm
    · rw [Option.mem_unique hw hy]; exact h.clean_adj hQC hQ' (Or.inr hx) y hyY
    · intro x hx
      rw [isEnd_append hp1 hWne, isEnd_append hQne hp2, List.getLast?_reverse] at hx
      rcases hx with (hx | hx) | (hx | hx)
      · exact hpE x (Or.inl hx)
      · rw [Option.mem_unique hx h.hv]; exact hvE
      · exact hQE x (Or.inl hx)
      · exact hpE x (Or.inr hx)

/-- Step 5b, case (B): the edge goes from an end of `W` to the first vertex of the
second part, and the first part ends with a point of `Y`. -/
theorem splitB (h : G2 G K I X W C1 v z) {p1 p2 : List V} (hp : p1 ++ p2 ∈ C1)
    (hp1 : p1 ≠ []) (hp2 : p2 ≠ []) {a y b : V} (hy : p1.getLast? = some y)
    (ha : p2.head? = some a) (hyY : y ∈ row G I z \ X) (hb : IsEnd b W)
    (hab : G.Adj b a) : False := by
  have hpc := h.hC.chain _ (h.mem_C hp)
  have h1c := (List.isChain_append.1 hpc).1
  have h2c := (List.isChain_append.1 hpc).2.1
  have hWc := h.hC.chain W (by simp)
  have hzy := (h.memY hyY).2.2.1
  rcases hb with hb | hb
  · have hbv : b = v := Option.mem_unique hb h.hv
    rw [hbv] at hab
    exact h.hno (splice h.hH h.hN h.hXI h.hC h.hap h.hlen (p := p1 ++ p2) (W := W)
      (rest := C1.erase (p1 ++ p2))
      (((List.perm_cons_erase hp).cons W).trans (List.Perm.swap _ _ _)) (W' := W.reverse)
      rfl hp1 hp2 (isChain_reverse_adj hWc) (List.reverse_perm W)
      (fun x hx w hw => by
        rw [List.head?_reverse] at hw
        rw [Option.mem_unique hx hy, Option.mem_unique hw h.hz]; exact hzy.symm)
      (fun w hw x hx => by
        rw [List.getLast?_reverse] at hw
        rw [Option.mem_unique hw h.hv, Option.mem_unique hx ha]; exact hab)
      (fun r hr => by
        rcases List.mem_cons.1 hr with e | hr
        · rw [e]; exact h.hreg _ hp
        · exact h.hreg r (List.mem_of_mem_erase hr)))
  · have hbz : b = z := Option.mem_unique hb h.hz
    rw [hbz] at hab
    obtain ⟨Q', rest, hperm, hQ'⟩ := h.other hp
    have hQC : Q' ∈ C1 := hperm.mem_iff.2 (by simp)
    have hQne := (h.hC.kend Q' (h.mem_C hQC)).ne_nil
    have hWne : W ≠ [] := (h.hC.kend W (by simp)).ne_nil
    have hpE : ∀ x, x ∈ p1.head? ∨ x ∈ p2.getLast? →
        (∃ r ∈ W :: C1, IsEnd x r) ∧ (Small G I X x ∨ Full G I X x) := fun x hx =>
      ⟨⟨_, h.mem_C hp, (isEnd_append hp1 hp2).2 hx⟩,
        h.hreg _ hp x ((isEnd_append hp1 hp2).2 hx)⟩
    have hQE : ∀ x, IsEnd x Q' →
        (∃ r ∈ W :: C1, IsEnd x r) ∧ (Small G I X x ∨ Full G I X x) := fun x hx =>
      ⟨⟨Q', h.mem_C hQC, hx⟩, h.hreg Q' hQC x hx⟩
    have hvE : (∃ r ∈ W :: C1, IsEnd v r) ∧ (Small G I X v ∨ Full G I X v) :=
      ⟨⟨W, by simp, Or.inl h.hv⟩, Or.inl h.small⟩
    refine h.hno (splice2 h.hH h.hN h.hXI h.hC h.hap h.hlen (p := p1 ++ p2) (W := W)
      (Q' := Q') (rest := rest) ((hperm.cons W).trans (List.Perm.swap _ _ _))
      (N1 := W ++ p2) (N2 := p1 ++ Q')
      (chain_app hWc h2c (fun x hx w hw => ?_))
      (chain_app h1c (h.hC.chain Q' (h.mem_C hQC)) (fun x hx w hw => ?_))
      (by perm_ms) (fun u hu => by simp [hu]) (fun u hu => by simp [hu]) ?_
      (fun r hr => h.hreg r (hperm.mem_iff.2 (by simp [hr])))
      (h.nas hp (List.mem_append_left _ (List.mem_of_mem_getLast? hy)) hyY))
    · rw [Option.mem_unique hx h.hz, Option.mem_unique hw ha]; exact hab
    · rw [Option.mem_unique hx hy]
      exact (h.clean_adj hQC hQ' (Or.inl hw) y hyY).symm
    · intro x hx
      rw [isEnd_append hWne hp2, isEnd_append hp1 hQne] at hx
      rcases hx with (hx | hx) | (hx | hx)
      · rw [Option.mem_unique hx h.hv]; exact hvE
      · exact hpE x (Or.inr hx)
      · exact hpE x (Or.inl hx)
      · exact hQE x (Or.inr hx)

/-- Step 5b: no edge between an end of `W` and an end of a piece of `C1`. -/
theorem Wpiece (h : G2 G K I X W C1 v z) {p : List V} (hp : p ∈ C1) {π : List V}
    (hπ : π ∈ cutAt (row G I z \ X) p) : NoEdge G W π := by
  intro b a hb ha hab
  obtain ⟨L, R, hpe, hL, hR, -⟩ := cutAt_mem hπ
  subst hpe
  have hπne : π ≠ [] := List.ne_nil_of_mem ha.mem
  have hWp : NoEdge G W (L ++ π ++ R) := (List.pairwise_cons.1 h.hS).1 _ hp
  rcases ha with ha | ha
  · by_cases hLn : L = []
    · subst hLn
      refine hWp b a hb (Or.inl ?_) hab
      rw [List.nil_append, List.head?_append_of_ne_nil _ hπne]; exact ha
    · obtain ⟨y, hy⟩ : ∃ y, L.getLast? = some y := ⟨_, List.getLast?_eq_some_getLast hLn⟩
      rw [List.append_assoc] at hp
      exact h.splitB hp hLn (by simp [hπne]) hy
        (by rw [List.head?_append_of_ne_nil _ hπne]; exact ha) (hL y hy) hb hab
  · by_cases hRn : R = []
    · subst hRn
      refine hWp b a hb (Or.inr ?_) hab
      rw [List.append_nil, List.getLast?_append_of_ne_nil _ hπne]; exact ha
    · obtain ⟨y, hy⟩ : ∃ y, R.head? = some y := ⟨_, List.head?_eq_some_head hRn⟩
      exact h.splitA hp (by simp [hπne]) hRn
        (by rw [List.getLast?_append_of_ne_nil _ hπne]; exact ha) hy (hR y hy) hb hab

end G2

/-- **Section 5.** A cover off `X` with `|X| + 2` paths, no edges between ends of
different paths, all paths regular except `W`, whose first end `v` has row `X` and
whose last end `z` has a row incomparable with `X`. Then there is a regular cover
off the larger reserve `X ∪ R_z`. -/
theorem grow2 (hI : Indep G I) (hd : Disjoint K I) (hH : HallOn G K I) (hN : NestedOn G K I)
    (hno : ¬KHamOn G K I) {W : List V} {C1 : List (List V)}
    (hC : CoverOn G K I X (W :: C1)) (hXI : X ⊆ I) (hlen : (W :: C1).length = X.card + 2)
    (hS : (W :: C1).Pairwise (NoEdge G)) {v z : V} (hv : W.head? = some v)
    (hz : W.getLast? = some z) (hrv : row G I v = X) (hz1 : ¬row G I z ⊆ X)
    (hz2 : ¬X ⊆ row G I z) (hreg : ∀ r ∈ C1, RegEnds G I X r) :
    ∃ (X' : Finset V) (C' : List (List V)), X ⊂ X' ∧ RegCover G K I X' C' ∧
      C'.length = X'.card + 2 := by
  have h : G2 G K I X W C1 v z :=
    ⟨hI, hd, hH, hN, hno, hC, hXI, hlen, hS, hv, hz, hrv, hz1, hz2, hreg⟩
  have hXU : X ⊆ X ∪ row G I z := Finset.subset_union_left
  have hUI : X ∪ row G I z ⊆ I := Finset.union_subset hXI (Finset.filter_subset _ _)
  have hYe : (X ∪ row G I z) \ X = row G I z \ X := Finset.union_sdiff_left _ _
  obtain ⟨hcov, hl⟩ := cut_cover hI hd hC hXU hUI
  have hcard := Finset.card_sdiff_add_card_eq_card hXU
  rw [hYe] at hcov hl hcard
  have hWcut : cutAt (row G I z \ X) W = [W] := cutAt_eq_self h.W_notY
  have hSS : ((W :: C1).flatMap (cutAt (row G I z \ X))).Pairwise (NoEdge G) := by
    rw [List.flatMap_cons, hWcut, List.singleton_append, List.pairwise_cons]
    refine ⟨fun π hπ => ?_, h.pieces⟩
    obtain ⟨p, hp, hπp⟩ := List.mem_flatMap.1 hπ
    exact h.Wpiece hp hπp
  have hWm : W ∈ (W :: C1).flatMap (cutAt (row G I z \ X)) := by
    rw [List.flatMap_cons, hWcut]; simp
  have hreg' := reg_of_two hN hSS hcov.kend hWm (Or.inl hv) (Or.inr hz)
    (ends_cover (Or.inl hv) (Or.inr hz) h.vz)
  rw [hrv] at hreg'
  refine ⟨X ∪ row G I z, _, ?_, ⟨hcov, hUI, hreg', hSS.imp (fun hh => NoEdge.apart hh)⟩, ?_⟩
  · exact Finset.ssubset_iff_subset_ne.2
      ⟨hXU, fun he => hz1 (Finset.union_eq_left.1 he.symm)⟩
  · rw [hl, hlen]; omega

end W199
