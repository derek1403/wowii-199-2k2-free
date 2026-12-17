import W199.Join.Cut

/-!
# Explicit rejoinings with an exceptional path (Section 3b and Section 5)

`finish_used` is the common wrapper: some old paths `used` are replaced by new
ordinary paths `news` and at most one exceptional path, one path fewer in all.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X Y : Finset V}

/-- Replace the old paths `used` by `news ++ Wl`, one path fewer, and finish. -/
theorem finish_used (hH : HallOn G K I) (hN : NestedOn G K I) (hX : X ⊆ I)
    {C : List (List V)} (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X))
    (hlen : C.length = X.card + 2) {used rest news Wl : List (List V)}
    (hperm : C.Perm (used ++ rest))
    (hchain : ∀ r ∈ news ++ Wl, r.IsChain G.Adj) (hne : ∀ r ∈ news ++ Wl, r ≠ [])
    (hfl : (news ++ Wl).flatten.Perm used.flatten)
    (hcount : (news ++ Wl).length + 1 = used.length)
    (hold : ∀ x ∈ slots news, (∃ p ∈ C, IsEnd x p) ∧ (Small G I X x ∨ Full G I X x))
    (hrest : ∀ r ∈ rest, RegEnds G I X r)
    (hW : Wl = [] ∨ ∃ w a b, Wl = [w] ∧ a ∈ w.head? ∧ Full G I X a ∧ a ∈ K ∧
      b ∈ w.getLast? ∧ b ∈ K)
    (hint : ∀ p ∈ used, (∃ r ∈ news ++ Wl, ∀ v ∈ p, v ∈ r) ∨ NoAdjSmall G I X p) :
    KHamOn G K I := by
  have hrC : ∀ r ∈ rest, r ∈ C := fun r hr => hperm.mem_iff.2 (List.mem_append_right _ hr)
  have hfl' : ((news ++ rest) ++ Wl).flatten.Perm C.flatten := by
    refine List.Perm.trans ?_ hperm.flatten.symm
    have h1 : ((news ++ rest) ++ Wl).flatten.Perm ((news ++ Wl).flatten ++ rest.flatten) := by
      simp only [List.flatten_append, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    rw [List.flatten_append (L₁ := used)]
    exact h1.trans (hfl.append_right _)
  refine finish_from hH hN hX hC hap (S := news ++ rest) (W := Wl) ?_ hfl' ?_ ?_ hW ?_
  · refine ⟨?_, ?_, hfl'.nodup_iff.2 hC.nodup⟩
    · intro r hr
      simp only [List.mem_append] at hr
      rcases hr with (h | h) | h
      · exact hchain r (List.mem_append_left _ h)
      · exact hC.chain r (hrC r h)
      · exact hchain r (List.mem_append_right _ h)
    · intro r hr
      simp only [List.mem_append] at hr
      rcases hr with (h | h) | h
      · exact hne r (List.mem_append_left _ h)
      · exact (hC.kend r (hrC r h)).ne_nil
      · exact hne r (List.mem_append_right _ h)
  · have h1 := hperm.length_eq
    simp only [List.length_append] at h1 hcount ⊢
    omega
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hx
    rcases List.mem_append.1 hr with h | h
    · exact hold x (List.mem_flatMap.2 ⟨r, h, hxr⟩)
    · exact ⟨⟨r, hrC r h, mem_endsOf.1 hxr⟩, hrest r h x (mem_endsOf.1 hxr)⟩
  · intro p hp
    rcases List.mem_append.1 (hperm.mem_iff.1 hp) with h | h
    · rcases hint p h with ⟨r, hr, hsub⟩ | h'
      · refine Or.inl ⟨r, ?_, hsub⟩
        simp only [List.mem_append] at hr ⊢
        tauto
      · exact Or.inr h'
    · exact Or.inl ⟨p, by simp [h], fun v hv => hv⟩

/-- A segment `Zc` of the path `p = L ++ Zc ++ R` whose two ends are adjacent and
which contains the point `y0` of `Y`; the tails `L`, `R`, if present, end at points
of `Y` next to `Zc`. -/
structure CycleAt (G : SimpleGraph V) (Y : Finset V) (p L Zc R : List V) (y0 : V) : Prop where
  eq : p = L ++ Zc ++ R
  adj : ∃ a b, Zc.head? = some a ∧ Zc.getLast? = some b ∧ G.Adj a b
  mem : y0 ∈ Zc
  y0Y : y0 ∈ Y
  left : OptIn Y L.getLast?
  right : OptIn Y R.head?

theorem head?_append_some {l1 l2 : List V} {a : V} (h : l1.head? = some a) :
    (l1 ++ l2).head? = some a := by
  have hne : l1 ≠ [] := by rintro rfl; simp at h
  rw [List.head?_append_of_ne_nil _ hne]; exact h

theorem getLast?_append_some {l1 l2 : List V} {a : V} (h : l2.getLast? = some a) :
    (l1 ++ l2).getLast? = some a := by
  have hne : l2 ≠ [] := by rintro rfl; simp at h
  rw [List.getLast?_append_of_ne_nil _ hne]; exact h

theorem chain_app {l1 l2 : List V} (h1 : l1.IsChain G.Adj) (h2 : l2.IsChain G.Adj)
    (h : ∀ x ∈ l1.getLast?, ∀ y ∈ l2.head?, G.Adj x y) : (l1 ++ l2).IsChain G.Adj :=
  List.isChain_append.2 ⟨h1, h2, h⟩

/-- Replacing the middle part of a path: the ends are ends of the old path or of the
new middle part. -/
theorem isEnd_swap {L Q Z R : List V} {x : V} (hQ : Q ≠ []) (hx : IsEnd x (L ++ Q ++ R)) :
    IsEnd x (L ++ Z ++ R) ∨ IsEnd x Q := by
  rcases hx with hx | hx
  · by_cases hL : L = []
    · subst hL
      rw [List.nil_append, List.head?_append_of_ne_nil _ hQ] at hx
      exact Or.inr (Or.inl hx)
    · rw [List.append_assoc, List.head?_append_of_ne_nil _ hL] at hx
      refine Or.inl (Or.inl ?_)
      rw [List.append_assoc, List.head?_append_of_ne_nil _ hL]
      exact hx
  · by_cases hR : R = []
    · subst hR
      rw [List.append_nil, List.getLast?_append_of_ne_nil _ hQ] at hx
      exact Or.inr (Or.inr hx)
    · rw [List.getLast?_append_of_ne_nil _ hR] at hx
      refine Or.inl (Or.inr ?_)
      rw [List.getLast?_append_of_ne_nil _ hR]
      exact hx

/-- `finish_used` with two old paths merged into one exceptional path. -/
theorem finish_one (hH : HallOn G K I) (hN : NestedOn G K I) (hX : X ⊆ I)
    {C : List (List V)} (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X))
    (hlen : C.length = X.card + 2) {used rest : List (List V)}
    (hperm : C.Perm (used ++ rest)) (hused : used.length = 2) {W : List V}
    (hWc : W.IsChain G.Adj) (hWp : W.Perm used.flatten) {a b : V}
    (ha : W.head? = some a) (hfull : Full G I X a) (haK : a ∈ K)
    (hb : W.getLast? = some b) (hbK : b ∈ K)
    (hrest : ∀ r ∈ rest, RegEnds G I X r) : KHamOn G K I := by
  refine finish_used hH hN hX hC hap hlen (used := used) (rest := rest) (news := [])
    (Wl := [W]) hperm ?_ ?_ ?_ ?_ (by simp [slots]) hrest
    (Or.inr ⟨W, a, b, rfl, ha, hfull, haK, hb, hbK⟩) ?_
  · intro r hr
    have hr' : r = W := by simpa using hr
    rw [hr']; exact hWc
  · intro r hr
    have hr' : r = W := by simpa using hr
    rw [hr']
    intro h
    rw [h] at ha
    simp at ha
  · simpa using hWp
  · simp [hused]
  · intro q hq
    exact Or.inl ⟨W, by simp, fun v hv => hWp.mem_iff.2 (List.mem_flatten.2 ⟨q, hq, hv⟩)⟩

/-- Open a closed segment at a point: a path from the point to a vertex of `K`. -/
theorem open_cycle (hI : Indep G I) {Zc : List V} {a b y0 : V} (hc : Zc.IsChain G.Adj)
    (ha : Zc.head? = some a) (hb : Zc.getLast? = some b) (hab : G.Adj a b) (hy : y0 ∈ Zc)
    (hyI : y0 ∈ I) (haK : a ∈ K) (hbK : b ∈ K) (hKI : ∀ v ∈ K, v ∉ I)
    (hsub : ∀ v ∈ Zc, v ∈ K ∨ v ∈ I) :
    ∃ (Zo : List V) (z0 : V), Zo.IsChain G.Adj ∧ Zo.Perm Zc ∧ Zo.head? = some y0 ∧ Zo.getLast? = some z0 ∧
      z0 ∈ K := by
  have hya : y0 ≠ a := fun h => hKI a haK (h ▸ hyI)
  have hyb : y0 ≠ b := fun h => hKI b hbK (h ▸ hyI)
  obtain ⟨Z1, Z2, rfl⟩ := List.append_of_mem hy
  have h1 : Z1 ≠ [] := by
    rintro rfl
    simp at ha
    exact hya ha
  have h2 : Z2 ≠ [] := by
    rintro rfl
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hb
    simp at hb
    exact hyb hb
  obtain ⟨z0, hz0⟩ : ∃ z0, Z1.getLast? = some z0 := ⟨_, List.getLast?_eq_some_getLast h1⟩
  have ha1 : Z1.head? = some a := by rwa [List.head?_append_of_ne_nil _ h1] at ha
  have hb2 : Z2.getLast? = some b := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hb
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil h2
    rwa [List.getLast?_cons_cons] at hb
  rw [List.isChain_append, List.isChain_cons] at hc
  obtain ⟨hc1, ⟨hy2, hc2⟩, hzy⟩ := hc
  have hz0y : G.Adj z0 y0 := hzy z0 hz0 y0 (by simp)
  have hz0K : z0 ∈ K := by
    rcases hsub z0 (List.mem_append_left _ (List.mem_of_mem_getLast? hz0)) with h | h
    · exact h
    · exact absurd hz0y.symm (hI y0 hyI z0 h)
  refine ⟨y0 :: (Z2 ++ Z1), z0, ?_, ?_, by simp, ?_, hz0K⟩
  · rw [List.isChain_cons]
    refine ⟨fun z hz => hy2 z ?_, List.isChain_append.2 ⟨hc2, hc1, fun u hu w hw => ?_⟩⟩
    · rwa [List.head?_append_of_ne_nil _ h2] at hz
    · rw [Option.mem_unique hu hb2, Option.mem_unique hw ha1]
      exact hab.symm
  · perm_ms
  · have : (y0 :: (Z2 ++ Z1)).getLast? = (Z2 ++ Z1).getLast? := by
      obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil (show Z2 ++ Z1 ≠ [] by simp [h1])
      rw [hct, List.getLast?_cons_cons]
    rw [this, List.getLast?_append_of_ne_nil _ h1]
    exact hz0

/-- Open the closed segment of a `CycleAt` on a path of the cover. -/
theorem cycle_open (hI : Indep G I) (hd : Disjoint K I) {C : List (List V)}
    (hC : CoverOn G K I X C) {p : List V} (hpC : p ∈ C) (hYI : Y ⊆ I)
    {L Zc R : List V} {y0 : V} (hcyc : CycleAt G Y p L Zc R y0) :
    ∃ (Zo : List V) (z0 : V), Zo.IsChain G.Adj ∧ Zo.Perm Zc ∧ Zo.head? = some y0 ∧
      Zo.getLast? = some z0 ∧ z0 ∈ K := by
  obtain ⟨a, b, ha, hb, hab⟩ := hcyc.adj
  have hKI : ∀ v ∈ K, v ∉ I := fun v h1 h2 => Finset.disjoint_left.1 hd h1 h2
  have hpe := hcyc.eq
  subst hpe
  have hpc := hC.chain _ hpC
  have hkp := hC.kend _ hpC
  have hsubp : ∀ v ∈ L ++ Zc ++ R, v ∈ K ∨ v ∈ I := fun v hv =>
    ((hC.span v).1 (List.mem_flatten.2 ⟨_, hpC, hv⟩)).1
  have hsub : ∀ v ∈ Zc, v ∈ K ∨ v ∈ I := fun v hv =>
    hsubp v (List.mem_append_left _ (List.mem_append_right _ hv))
  have hLZ : (L ++ Zc).IsChain G.Adj := (List.isChain_append.1 hpc).1
  have haK : a ∈ K := by
    rcases hsub a (List.mem_of_mem_head? ha) with h | h
    · exact h
    · exfalso
      by_cases hL : L = []
      · have : (L ++ Zc ++ R).head? = some a := by
          rw [hL, List.nil_append]; exact head?_append_some ha
        exact hKI a (hkp.mem_K (Or.inl this)) h
      · obtain ⟨l, hl⟩ : ∃ l, L.getLast? = some l := ⟨_, List.getLast?_eq_some_getLast hL⟩
        have hadj : G.Adj l a := (List.isChain_append.1 hLZ).2.2 l hl a ha
        exact hI l (hYI (hcyc.left l hl)) a h hadj
  have hbK : b ∈ K := by
    rcases hsub b (List.mem_of_mem_getLast? hb) with h | h
    · exact h
    · exfalso
      by_cases hR : R = []
      · have : (L ++ Zc ++ R).getLast? = some b := by
          rw [hR, List.append_nil]; exact getLast?_append_some hb
        exact hKI b (hkp.mem_K (Or.inr this)) h
      · obtain ⟨r, hr⟩ : ∃ r, R.head? = some r := ⟨_, List.head?_eq_some_head hR⟩
        have hadj : G.Adj b r :=
          (List.isChain_append.1 hpc).2.2 b (getLast?_append_some hb) r hr
        exact hI b h r (hYI (hcyc.right r hr)) hadj
  exact open_cycle hI (List.isChain_append.1 hLZ).2.1 ha hb hab hcyc.mem (hYI hcyc.y0Y)
    haK hbK hKI hsub

/-- A whole path `p` with adjacent ends through a point `y0`, and another path `E`
that can be turned (`E'`) to start at a full end and stop at a neighbour of `y0`. -/
theorem closed_false (hI : Indep G I) (hd : Disjoint K I) (hH : HallOn G K I)
    (hN : NestedOn G K I) (hX : X ⊆ I)
    {C : List (List V)} (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X))
    (hlen : C.length = X.card + 2) {p E : List V} {rest : List (List V)}
    (hperm : C.Perm (p :: E :: rest)) {a b y0 : V} (ha : p.head? = some a)
    (hb : p.getLast? = some b) (hab : G.Adj a b) (hy : y0 ∈ p) (hyI : y0 ∈ I)
    {E' : List V} (hE'c : E'.IsChain G.Adj) (hE'p : E'.Perm E) {e1 e2 : V}
    (he1 : E'.head? = some e1) (he1K : e1 ∈ K) (hfull : Full G I X e1)
    (he2 : E'.getLast? = some e2) (he2y : G.Adj e2 y0)
    (hreg : ∀ r ∈ rest, RegEnds G I X r) : KHamOn G K I := by
  have hpC : p ∈ C := hperm.mem_iff.2 (by simp)
  have hKI : ∀ v ∈ K, v ∉ I := fun v h1 h2 => Finset.disjoint_left.1 hd h1 h2
  have hsubp : ∀ v ∈ p, v ∈ K ∨ v ∈ I := fun v hv =>
    ((hC.span v).1 (List.mem_flatten.2 ⟨p, hpC, hv⟩)).1
  have hkp := hC.kend p hpC
  obtain ⟨Zo, z0, hZc, hZp, hZh, hZl, hz0K⟩ := open_cycle hI (hC.chain p hpC) ha hb hab hy hyI
    (hkp.mem_K (Or.inl ha)) (hkp.mem_K (Or.inr hb)) hKI hsubp
  refine finish_one hH hN hX hC hap hlen (used := [p, E]) (rest := rest)
    (by simpa using hperm) rfl (W := E' ++ Zo)
    (chain_app hE'c hZc (fun u hu w hw => by
      rw [Option.mem_unique hu he2, Option.mem_unique hw hZh]; exact he2y)) ?_
    (head?_append_some he1) hfull he1K (getLast?_append_some hZl) hz0K hreg
  have h : (E' ++ Zo).Perm (p ++ E) := (hE'p.append hZp).trans List.perm_append_comm
  simpa using h

/-- Section 3b, third case, and Section 5, cycle case: `Zc` is opened and attached
behind `E'`; the tails of `p` are attached to the two ends of `Q'`. -/
theorem cycle_gen (hI : Indep G I) (hd : Disjoint K I) (hH : HallOn G K I)
    (hN : NestedOn G K I) (hX : X ⊆ I)
    {C : List (List V)} (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X))
    (hlen : C.length = X.card + 2) {p E Q' : List V} {rest : List (List V)}
    (hperm : C.Perm (p :: E :: Q' :: rest)) (hYI : Y ⊆ I)
    {L Zc R : List V} {y0 : V} (hcyc : CycleAt G Y p L Zc R y0)
    {E' : List V} (hE'c : E'.IsChain G.Adj) (hE'p : E'.Perm E) {e1 e2 : V}
    (he1 : E'.head? = some e1) (he1K : e1 ∈ K) (hfull : Full G I X e1)
    (he2 : E'.getLast? = some e2) (he2y : G.Adj e2 y0)
    (hQ : ∀ c, IsEnd c Q' → ∀ y ∈ Y, G.Adj c y)
    (hreg : ∀ r ∈ p :: Q' :: rest, RegEnds G I X r)
    (hnas : NoAdjSmall G I X p) : KHamOn G K I := by
  have hpC : p ∈ C := hperm.mem_iff.2 (by simp)
  have hQC : Q' ∈ C := hperm.mem_iff.2 (by simp)
  obtain ⟨Zo, z0, hZc, hZp, hZh, hZl, hz0K⟩ := cycle_open hI hd hC hpC hYI hcyc
  have hpe := hcyc.eq
  subst hpe
  have hpc := hC.chain _ hpC
  have hLc := (List.isChain_append.1 (List.isChain_append.1 hpc).1).1
  have hRc := (List.isChain_append.1 hpc).2.1
  have hQne := (hC.kend Q' hQC).ne_nil
  have hE'ne : E' ≠ [] := by rintro rfl; simp at he1
  have hNc : (L ++ Q' ++ R).IsChain G.Adj := by
    refine chain_app (chain_app hLc (hC.chain Q' hQC) (fun u hu w hw => ?_)) hRc
      (fun u hu w hw => ?_)
    · exact (hQ w (Or.inl hw) u (hcyc.left u hu)).symm
    · rw [List.getLast?_append_of_ne_nil _ hQne] at hu
      exact hQ u (Or.inr hu) w (hcyc.right w hw)
  refine finish_used hH hN hX hC hap hlen (used := [L ++ Zc ++ R, E, Q']) (rest := rest)
    (news := [L ++ Q' ++ R]) (Wl := [E' ++ Zo]) (by simpa using hperm) ?_ ?_ ?_ (by simp) ?_
    (fun r hr => hreg r (by simp [hr]))
    (Or.inr ⟨E' ++ Zo, e1, z0, rfl, head?_append_some he1, hfull, he1K,
      getLast?_append_some hZl, hz0K⟩) ?_
  · intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with h | h
    · rw [h]; exact hNc
    · rw [h]
      exact chain_app hE'c hZc (fun u hu w hw => by
        rw [Option.mem_unique hu he2, Option.mem_unique hw hZh]; exact he2y)
  · intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with h | h
    · rw [h]; simp [hQne]
    · rw [h]; simp [hE'ne]
  · have h : (L ++ Q' ++ R ++ (E' ++ Zo)).Perm (L ++ Zc ++ R ++ E ++ Q') := by
      have h1 : (L ++ Q' ++ R ++ (E' ++ Zo)).Perm (L ++ Q' ++ R ++ (E ++ Zc)) :=
        List.Perm.append_left _ (hE'p.append hZp)
      refine h1.trans ?_
      perm_ms
    simpa using h
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hx
    have hr' := List.mem_singleton.1 hr
    subst hr'
    rcases isEnd_swap (Z := Zc) hQne (mem_endsOf.1 hxr) with h | h
    · exact ⟨⟨_, hpC, h⟩, hreg (L ++ Zc ++ R) (by simp) x h⟩
    · exact ⟨⟨_, hQC, h⟩, hreg Q' (by simp) x h⟩
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with h | h | h | h
    · rw [h]; exact Or.inr hnas
    · rw [h]
      exact Or.inl ⟨E' ++ Zo, by simp, fun v hv =>
        List.mem_append_left _ (hE'p.mem_iff.2 hv)⟩
    · rw [h]
      exact Or.inl ⟨L ++ Q' ++ R, by simp, fun v hv => by simp [hv]⟩
    · simp at h

/-- Section 3b, first case: the cycle lies on the pivot path `P`, whose ends are
full; every point of `Y` sees both ends of `Q` and an end of `P`. -/
theorem cycle_P (hI : Indep G I) (hd : Disjoint K I) (hH : HallOn G K I)
    (hN : NestedOn G K I) (hX : X ⊆ I)
    {C : List (List V)} (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X))
    (hlen : C.length = X.card + 2) {P Q : List V} {rest : List (List V)}
    (hperm : C.Perm (P :: Q :: rest)) (hYI : Y ⊆ I)
    {L Zc R : List V} {y0 : V} (hcyc : CycleAt G Y P L Zc R y0)
    (hPf : ∀ c, IsEnd c P → Full G I X c)
    (hPy : ∀ y ∈ Y, ∃ c, IsEnd c P ∧ G.Adj c y)
    (hQf : ∀ c, IsEnd c Q → Full G I X c)
    (hQ : ∀ c, IsEnd c Q → ∀ y ∈ Y, G.Adj c y)
    (hreg : ∀ r ∈ rest, RegEnds G I X r) : KHamOn G K I := by
  have hPC : P ∈ C := hperm.mem_iff.2 (by simp)
  have hQC : Q ∈ C := hperm.mem_iff.2 (by simp)
  obtain ⟨Zo, z0, hZc, hZp, hZh, hZl, hz0K⟩ := cycle_open hI hd hC hPC hYI hcyc
  have hpe := hcyc.eq
  subst hpe
  have hpc := hC.chain _ hPC
  have hLc := (List.isChain_append.1 (List.isChain_append.1 hpc).1).1
  have hRc := (List.isChain_append.1 hpc).2.1
  have hQc := hC.chain Q hQC
  have hQne := (hC.kend Q hQC).ne_nil
  have hend : ∀ x, IsEnd x (L ++ Zc ++ R) ∨ IsEnd x Q → Full G I X x ∧ x ∈ K := by
    intro x hx
    rcases hx with h | h
    · exact ⟨hPf x h, (hC.kend _ hPC).mem_K h⟩
    · exact ⟨hQf x h, (hC.kend _ hQC).mem_K h⟩
  have hQy0 : ∀ u ∈ Q.getLast?, G.Adj u y0 := fun u hu => hQ u (Or.inr hu) y0 hcyc.y0Y
  suffices hsuf : ∃ W0 : List V, W0.IsChain G.Adj ∧ W0.Perm (L ++ R ++ Q) ∧
      (∃ h0, W0.head? = some h0 ∧ Full G I X h0 ∧ h0 ∈ K) ∧
      (∀ u ∈ W0.getLast?, G.Adj u y0) by
    obtain ⟨W0, hW0c, hW0p, ⟨h0, hh0, hf0, hK0⟩, hl0⟩ := hsuf
    refine finish_one hH hN hX hC hap hlen (used := [L ++ Zc ++ R, Q]) (rest := rest)
      (by simpa using hperm) rfl (W := W0 ++ Zo)
      (chain_app hW0c hZc (fun u hu w hw => by
        rw [Option.mem_unique hw hZh]; exact hl0 u hu)) ?_
      (head?_append_some hh0) hf0 hK0 (getLast?_append_some hZl) hz0K hreg
    have h : (W0 ++ Zo).Perm (L ++ Zc ++ R ++ Q) := by
      refine (hW0p.append hZp).trans ?_
      perm_ms
    simpa using h
  by_cases hcase : R = [] ∨ ∃ r, R.getLast? = some r ∧ G.Adj r y0
  · refine ⟨L ++ Q ++ R, ?_, by perm_ms, ?_, ?_⟩
    · refine chain_app (chain_app hLc hQc (fun u hu w hw => ?_)) hRc (fun u hu w hw => ?_)
      · exact (hQ w (Or.inl hw) u (hcyc.left u hu)).symm
      · rw [List.getLast?_append_of_ne_nil _ hQne] at hu
        exact hQ u (Or.inr hu) w (hcyc.right w hw)
    · obtain ⟨h0, hh0⟩ : ∃ h0, (L ++ Q ++ R).head? = some h0 :=
        ⟨_, List.head?_eq_some_head (by simp [hQne])⟩
      have := hend h0 (isEnd_swap (Z := Zc) hQne (Or.inl hh0))
      exact ⟨h0, hh0, this.1, this.2⟩
    · intro u hu
      rcases hcase with hR | ⟨r, hr, hry⟩
      · subst hR
        rw [List.append_nil, List.getLast?_append_of_ne_nil _ hQne] at hu
        exact hQy0 u hu
      · have := Option.mem_unique hu
          (getLast?_append_some hr : (L ++ Q ++ R).getLast? = some r)
        rw [this]; exact hry
  · have hRne : R ≠ [] := fun h => hcase (Or.inl h)
    obtain ⟨r, hr⟩ : ∃ r, R.getLast? = some r := ⟨_, List.getLast?_eq_some_getLast hRne⟩
    have hry : ¬G.Adj r y0 := fun h => hcase (Or.inr ⟨r, hr, h⟩)
    have hPl : (L ++ Zc ++ R).getLast? = some r := getLast?_append_some hr
    obtain ⟨c, hc, hcy⟩ := hPy y0 hcyc.y0Y
    have hch : c ∈ (L ++ Zc ++ R).head? := by
      rcases hc with hc | hc
      · exact hc
      · rw [Option.mem_unique hc hPl] at hcy
        exact absurd hcy hry
    refine ⟨R.reverse ++ Q ++ L.reverse, ?_, by perm_ms, ?_, ?_⟩
    · refine chain_app (chain_app (isChain_reverse_adj hRc) hQc (fun u hu w hw => ?_))
        (isChain_reverse_adj hLc) (fun u hu w hw => ?_)
      · rw [List.getLast?_reverse] at hu
        exact (hQ w (Or.inl hw) u (hcyc.right u hu)).symm
      · rw [List.getLast?_append_of_ne_nil _ hQne] at hu
        rw [List.head?_reverse] at hw
        exact hQ u (Or.inr hu) w (hcyc.left w hw)
    · have hh0 : (R.reverse ++ Q ++ L.reverse).head? = some r :=
        head?_append_some (head?_append_some (by rw [List.head?_reverse]; exact hr))
      have := hend r (Or.inl (Or.inr hPl))
      exact ⟨r, hh0, this.1, this.2⟩
    · intro u hu
      by_cases hL : L = []
      · subst hL
        rw [List.reverse_nil, List.append_nil, List.getLast?_append_of_ne_nil _ hQne] at hu
        exact hQy0 u hu
      · have hLr : L.reverse ≠ [] := by simpa using hL
        rw [List.getLast?_append_of_ne_nil _ hLr, List.getLast?_reverse] at hu
        have : (L ++ Zc ++ R).head? = L.head? := by
          rw [List.append_assoc, List.head?_append_of_ne_nil _ hL]
        rw [this] at hch
        rw [Option.mem_unique hu hch]; exact hcy

/-- Section 3b, second case: the cycle lies on a path `p` both of whose ends see all
of `Y` (in the application `p = Q`), and `E` is the pivot path. -/
theorem cycle_Q (hI : Indep G I) (hd : Disjoint K I) (hH : HallOn G K I)
    (hN : NestedOn G K I) (hX : X ⊆ I)
    {C : List (List V)} (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X))
    (hlen : C.length = X.card + 2) {p E : List V} {rest : List (List V)}
    (hperm : C.Perm (p :: E :: rest)) (hYI : Y ⊆ I)
    {L Zc R : List V} {y0 : V} (hcyc : CycleAt G Y p L Zc R y0)
    (hp : ∀ c, IsEnd c p → ∀ y ∈ Y, G.Adj c y)
    (hEf : ∀ c, IsEnd c E → Full G I X c)
    (hEy : ∀ y ∈ Y, ∃ c, IsEnd c E ∧ G.Adj c y)
    (hreg : ∀ r ∈ rest, RegEnds G I X r) : KHamOn G K I := by
  have hpC : p ∈ C := hperm.mem_iff.2 (by simp)
  have hEC : E ∈ C := hperm.mem_iff.2 (by simp)
  obtain ⟨Zo, z0, hZc, hZp, hZh, hZl, hz0K⟩ := cycle_open hI hd hC hpC hYI hcyc
  have hpe := hcyc.eq
  subst hpe
  have hpc := hC.chain _ hpC
  have hLc := (List.isChain_append.1 (List.isChain_append.1 hpc).1).1
  have hRc := (List.isChain_append.1 hpc).2.1
  have hZne : Zo ≠ [] := by rintro rfl; simp at hZh
  have hT : (R ++ L.reverse ++ Zo).IsChain G.Adj := by
    refine chain_app (chain_app hRc (isChain_reverse_adj hLc) (fun u hu w hw => ?_)) hZc
      (fun u hu w hw => ?_)
    · rw [List.head?_reverse] at hw
      exact hp u (Or.inr (getLast?_append_some hu)) w (hcyc.left w hw)
    · rw [Option.mem_unique hw hZh]
      by_cases hL : L = []
      · subst hL
        rw [List.reverse_nil, List.append_nil] at hu
        exact hp u (Or.inr (getLast?_append_some hu)) y0 hcyc.y0Y
      · have hLr : L.reverse ≠ [] := by simpa using hL
        rw [List.getLast?_append_of_ne_nil _ hLr, List.getLast?_reverse] at hu
        refine hp u (Or.inl ?_) y0 hcyc.y0Y
        rw [List.append_assoc, List.head?_append_of_ne_nil _ hL]
        exact hu
  obtain ⟨ys, hys⟩ : ∃ ys, (R ++ L.reverse ++ Zo).head? = some ys :=
    ⟨_, List.head?_eq_some_head (by simp [hZne])⟩
  have hysY : ys ∈ Y := by
    by_cases hR : R = []
    · by_cases hL : L = []
      · have h3 := hys
        rw [hR, hL] at h3
        simp only [List.reverse_nil, List.nil_append] at h3
        rw [hZh] at h3
        rw [← Option.some.inj h3]
        exact hcyc.y0Y
      · have hLr : L.reverse ≠ [] := by simpa using hL
        have h3 := hys
        rw [hR, List.nil_append, List.head?_append_of_ne_nil _ hLr, List.head?_reverse] at h3
        exact hcyc.left ys h3
    · have h3 := hys
      rw [List.append_assoc, List.head?_append_of_ne_nil _ hR] at h3
      exact hcyc.right ys h3
  obtain ⟨c, hc, hcy⟩ := hEy ys hysY
  obtain ⟨E', hE'c, hE'p, hE'e, hE'l⟩ := orient_last (hC.chain E hEC) (mem_endsOf.2 hc)
  have hE'ne : E' ≠ [] := by rintro rfl; simp at hE'l
  obtain ⟨e1, he1⟩ : ∃ e1, E'.head? = some e1 := ⟨_, List.head?_eq_some_head hE'ne⟩
  have he1E : IsEnd e1 E := mem_endsOf.1 (hE'e.mem_iff.1 (mem_endsOf.2 (Or.inl he1)))
  refine finish_one hH hN hX hC hap hlen (used := [L ++ Zc ++ R, E]) (rest := rest)
    (by simpa using hperm) rfl (W := E' ++ (R ++ L.reverse ++ Zo))
    (chain_app hE'c hT (fun u hu w hw => by
      rw [Option.mem_unique hu hE'l, Option.mem_unique hw hys]; exact hcy)) ?_
    (head?_append_some he1) (hEf e1 he1E) ((hC.kend E hEC).mem_K he1E)
    (getLast?_append_some (getLast?_append_some hZl)) hz0K hreg
  have h : (E' ++ (R ++ L.reverse ++ Zo)).Perm (L ++ Zc ++ R ++ E) := by
    refine (hE'p.append (List.Perm.append_left _ hZp)).trans ?_
    perm_ms
  simpa using h

/-- Section 5, an edge at the exceptional path, first kind: cut `p = p1 ++ p2` and
insert the whole path `W` (turned as `W'`) between the two parts. -/
theorem splice (hH : HallOn G K I) (hN : NestedOn G K I) (hX : X ⊆ I)
    {C : List (List V)} (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X))
    (hlen : C.length = X.card + 2) {p W : List V} {rest : List (List V)}
    (hperm : C.Perm (p :: W :: rest)) {p1 p2 W' : List V} (hp : p = p1 ++ p2)
    (hp1 : p1 ≠ []) (hp2 : p2 ≠ []) (hW'c : W'.IsChain G.Adj) (hW'p : W'.Perm W)
    (h1 : ∀ x ∈ p1.getLast?, ∀ w ∈ W'.head?, G.Adj x w)
    (h2 : ∀ w ∈ W'.getLast?, ∀ x ∈ p2.head?, G.Adj w x)
    (hreg : ∀ r ∈ p :: rest, RegEnds G I X r) : KHamOn G K I := by
  subst hp
  have hpC : p1 ++ p2 ∈ C := hperm.mem_iff.2 (by simp)
  have hWC : W ∈ C := hperm.mem_iff.2 (by simp)
  have hpc := hC.chain _ hpC
  have h1c := (List.isChain_append.1 hpc).1
  have h2c := (List.isChain_append.1 hpc).2.1
  have hW'ne : W' ≠ [] := by
    intro h
    subst h
    exact (hC.kend W hWC).ne_nil hW'p.symm.eq_nil
  refine finish_used hH hN hX hC hap hlen (used := [p1 ++ p2, W]) (rest := rest)
    (news := [p1 ++ W' ++ p2]) (Wl := []) (by simpa using hperm) ?_ ?_ ?_ (by simp) ?_
    (fun r hr => hreg r (by simp [hr])) (Or.inl rfl) ?_
  · intro r hr
    simp only [List.append_nil, List.mem_singleton] at hr
    rw [hr]
    exact chain_app (chain_app h1c hW'c h1) h2c (fun u hu w hw =>
      h2 u (by rwa [List.getLast?_append_of_ne_nil _ hW'ne] at hu) w hw)
  · intro r hr
    simp only [List.append_nil, List.mem_singleton] at hr
    rw [hr]; simp [hp1]
  · have h : (p1 ++ W' ++ p2).Perm (p1 ++ p2 ++ W) := by
      have h1' : (p1 ++ W' ++ p2).Perm (p1 ++ W ++ p2) :=
        (hW'p.append_left p1).append_right p2
      refine h1'.trans ?_
      perm_ms
    simpa using h
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hx
    have hr' := List.mem_singleton.1 hr
    subst hr'
    have hxe : IsEnd x (p1 ++ p2) := by
      rcases mem_endsOf.1 hxr with h | h
      · rw [List.append_assoc, List.head?_append_of_ne_nil _ hp1] at h
        refine Or.inl ?_
        rw [List.head?_append_of_ne_nil _ hp1]
        exact h
      · rw [List.getLast?_append_of_ne_nil _ hp2] at h
        refine Or.inr ?_
        rw [List.getLast?_append_of_ne_nil _ hp2]
        exact h
    exact ⟨⟨_, hpC, hxe⟩, hreg (p1 ++ p2) (by simp) x hxe⟩
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with h | h | h
    · rw [h]
      exact Or.inl ⟨p1 ++ W' ++ p2, by simp, fun v hv => by
        simp only [List.mem_append] at hv ⊢
        tauto⟩
    · rw [h]
      exact Or.inl ⟨p1 ++ W' ++ p2, by simp, fun v hv => by
        simp only [List.mem_append]
        exact Or.inl (Or.inr (hW'p.mem_iff.2 hv))⟩
    · simp at h

/-- Section 5, an edge at the exceptional path, second kind: `p = p1 ++ p2`, one
part is joined to `W` (giving `N1`, whose ends are an end of `p` and the regular end
`v` of `W`), the other to a clean path `Q'` (giving `N2`). -/
theorem splice2 (hH : HallOn G K I) (hN : NestedOn G K I) (hX : X ⊆ I)
    {C : List (List V)} (hC : CoverOn G K I X C) (hap : C.Pairwise (Apart G I X))
    (hlen : C.length = X.card + 2) {p W Q' : List V} {rest : List (List V)}
    (hperm : C.Perm (p :: W :: Q' :: rest)) {N1 N2 : List V}
    (hN1 : N1.IsChain G.Adj) (hN2 : N2.IsChain G.Adj)
    (hfl : (N1 ++ N2).Perm (p ++ W ++ Q'))
    (hW1 : ∀ v ∈ W, v ∈ N1) (hQ2 : ∀ v ∈ Q', v ∈ N2)
    (hends : ∀ x, IsEnd x N1 ∨ IsEnd x N2 →
      (∃ r ∈ C, IsEnd x r) ∧ (Small G I X x ∨ Full G I X x))
    (hreg : ∀ r ∈ rest, RegEnds G I X r)
    (hnas : NoAdjSmall G I X p) : KHamOn G K I := by
  have hWC : W ∈ C := hperm.mem_iff.2 (by simp)
  have hQC : Q' ∈ C := hperm.mem_iff.2 (by simp)
  have hN1ne : N1 ≠ [] := by
    obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil (hC.kend W hWC).ne_nil
    exact List.ne_nil_of_mem (hW1 c (by simp [hct]))
  have hN2ne : N2 ≠ [] := by
    obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil (hC.kend Q' hQC).ne_nil
    exact List.ne_nil_of_mem (hQ2 c (by simp [hct]))
  refine finish_used hH hN hX hC hap hlen (used := [p, W, Q']) (rest := rest)
    (news := [N1, N2]) (Wl := []) (by simpa using hperm) ?_ ?_ ?_ (by simp) ?_
    hreg (Or.inl rfl) ?_
  · intro r hr
    simp only [List.append_nil, List.mem_cons] at hr
    rcases hr with h | h | h
    · rw [h]; exact hN1
    · rw [h]; exact hN2
    · simp at h
  · intro r hr
    simp only [List.append_nil, List.mem_cons] at hr
    rcases hr with h | h | h
    · rw [h]; exact hN1ne
    · rw [h]; exact hN2ne
    · simp at h
  · simpa using hfl
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hx
    refine hends x ?_
    simp only [List.mem_cons] at hr
    rcases hr with h | h | h
    · rw [h] at hxr; exact Or.inl (mem_endsOf.1 hxr)
    · rw [h] at hxr; exact Or.inr (mem_endsOf.1 hxr)
    · simp at h
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with h | h | h | h
    · rw [h]; exact Or.inr hnas
    · rw [h]; exact Or.inl ⟨N1, by simp, hW1⟩
    · rw [h]; exact Or.inl ⟨N2, by simp, hQ2⟩
    · simp at h

end W199
