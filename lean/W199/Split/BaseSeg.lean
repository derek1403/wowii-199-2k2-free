import W199.Split.Closure

/-!
# Base range, part 1: segments in the ordinary incidence graph and their assembly

A *hub* of `H` is a clique vertex seeing every point.  A *segment* is an alternating chain
of points and non-hub clique vertices.  A family of pairwise disjoint segments covering all
points, sorted by the number of free point ends (`Z`: none, `E`: one, `T`: two), is turned
into a clique-ended Hamiltonian path using hubs: `T.length + ⌈E.length / 2⌉` hubs when
`E ≠ []`, and `T.length + 1` hubs when `E = []`, `T ≠ []`.
-/

namespace W199.Split

open List

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V : Type*} [DecidableEq V] {H : SplitGraph V}

/-- A clique vertex seeing every point. -/
def Hub (H : SplitGraph V) (u : V) : Prop := u ∈ H.K ∧ ∀ y ∈ H.I, H.edge y u = true

/-- Points, and clique vertices that are not hubs. -/
def Good (H : SplitGraph V) : Vertex V → Prop
  | .inl u => u ∈ H.K ∧ ¬Hub H u
  | .inr y => y ∈ H.I

/-- Incidence only (no clique edges). -/
def OLink (H : SplitGraph V) : Vertex V → Vertex V → Prop
  | .inl u, .inr y | .inr y, .inl u => H.edge y u = true
  | _, _ => False

theorem olink_symm {a b : Vertex V} (h : OLink H a b) : OLink H b a := by
  cases a <;> cases b <;> exact h

theorem olink_link {a b : Vertex V} (h : OLink H a b) : Link H a b := by
  cases a <;> cases b <;> first | exact h | exact trivial

theorem good_ground {v : Vertex V} (g : Good H v) : v ∈ ground H := by
  cases v with
  | inl u => simpa [ground, cl, pt] using g.1
  | inr y =>
    have h : y ∈ H.I := g
    simpa [ground, cl, pt] using h

theorem chain_cat' {α : Type*} {R : α → α → Prop} {p q : List α} {a b : α}
    (h : p.IsChain R) (g : q.IsChain R)
    (e : p.getLast? = some a) (f : q.head? = some b) (ab : R a b) :
    (p ++ q).IsChain R := by
  apply h.append g
  simpa [e, f] using ab

theorem perm_cnt {l₁ l₂ : List (Vertex V)} :
    l₁ ~ l₂ ↔ ∀ a, @count _ instBEqOfDecidableEq a l₁ = @count _ instBEqOfDecidableEq a l₂ :=
  @perm_iff_count _ instBEqOfDecidableEq _ _ _

theorem perm_step1 {E1 C Tf M Esf : List (Vertex V)} (h : C ~ Tf ++ M) :
    (E1 ++ C) ++ Esf ~ (E1 ++ Esf) ++ Tf ++ M := by
  rw [perm_cnt]
  intro a
  have := perm_cnt.mp h a
  simp only [count_append] at this ⊢
  omega

def hC (l : List (Vertex V)) : Prop := ∃ u, l.head? = some (cl u)
def hP (l : List (Vertex V)) : Prop := ∃ y, l.head? = some (pt y)
def lC (l : List (Vertex V)) : Prop := ∃ u, l.getLast? = some (cl u)
def lP (l : List (Vertex V)) : Prop := ∃ y, l.getLast? = some (pt y)

def Seg (H : SplitGraph V) (σ : List (Vertex V)) : Prop :=
  IsChain (OLink H) σ ∧ ∀ v ∈ σ, Good H v

theorem Seg.rev {σ : List (Vertex V)} (s : Seg H σ) : Seg H σ.reverse :=
  ⟨isChain_reverse.mpr (s.1.imp fun _ _ e => olink_symm e), by simpa using s.2⟩

theorem Seg.link {σ : List (Vertex V)} (s : Seg H σ) : IsChain (Link H) σ :=
  s.1.imp fun _ _ e => olink_link e

/-- A family of segments sorted by type. -/
structure Fam (V : Type*) where
  Z : List (List (Vertex V))
  E : List (List (Vertex V))
  T : List (List (Vertex V))

def Fam.flat (F : Fam V) : List (Vertex V) := F.Z.flatten ++ (F.E.flatten ++ F.T.flatten)

structure Fam.Ok (H : SplitGraph V) (F : Fam V) : Prop where
  z : ∀ σ ∈ F.Z, Seg H σ ∧ hC σ ∧ lC σ
  e : ∀ σ ∈ F.E, Seg H σ ∧ hC σ ∧ lP σ
  t : ∀ σ ∈ F.T, Seg H σ ∧ hP σ ∧ lP σ
  nd : F.flat.Nodup

theorem Fam.Ok.good {F : Fam V} (ok : F.Ok H) : ∀ v ∈ F.flat, Good H v := by
  intro v hv
  simp only [Fam.flat, mem_append, mem_flatten] at hv
  rcases hv with ⟨σ, m, h⟩ | ⟨σ, m, h⟩ | ⟨σ, m, h⟩
  · exact (ok.z σ m).1.2 v h
  · exact (ok.e σ m).1.2 v h
  · exact (ok.t σ m).1.2 v h

/-! ## Link-level pieces -/

def Cl (H : SplitGraph V) (L : List (Vertex V)) : Prop :=
  IsChain (Link H) L ∧ (L = [] ∨ CliqueEnded L)

def Op (H : SplitGraph V) (L : List (Vertex V)) : Prop :=
  IsChain (Link H) L ∧ hC L ∧ ∃ y ∈ H.I, L.getLast? = some (pt y)

def Tw (H : SplitGraph V) (L : List (Vertex V)) : Prop :=
  IsChain (Link H) L ∧ (∃ y ∈ H.I, L.head? = some (pt y)) ∧ ∃ y ∈ H.I, L.getLast? = some (pt y)

variable {L L' E E' T : List (Vertex V)} {u : V}

theorem cl_nil : Cl H ([] : List (Vertex V)) := ⟨by simp, Or.inl rfl⟩

theorem cl_append (a : Cl H L) (b : Cl H L') : Cl H (L ++ L') := by
  rcases a.2 with rfl | ⟨⟨w, hw⟩, ⟨v, hv⟩⟩
  · simpa using b
  rcases b.2 with rfl | ⟨⟨w', hw'⟩, ⟨v', hv'⟩⟩
  · simpa using a
  refine ⟨chain_cat a.1 b.1 hv hw' trivial, Or.inr ⟨⟨w, ?_⟩, ⟨v', ?_⟩⟩⟩
  · simp [head?_append, hw]
  · simp [getLast?_append, hv']

theorem cl_flatten {Z : List (List (Vertex V))} (h : ∀ σ ∈ Z, Cl H σ) : Cl H Z.flatten := by
  induction Z with
  | nil => simpa using cl_nil
  | cons σ Z ih =>
    rw [flatten_cons]
    exact cl_append (h σ (by simp)) (ih fun τ m => h τ (by simp [m]))

theorem op_hub (a : Op H E) (hu : Hub H u) : Cl H (E ++ [cl u]) := by
  obtain ⟨ch, ⟨w, hw⟩, y, hy, hl⟩ := a
  refine ⟨chain_cat ch (by simp) hl rfl (hu.2 y hy), Or.inr ⟨⟨w, ?_⟩, ⟨u, ?_⟩⟩⟩
  · simp [head?_append, hw]
  · simp

theorem hub_tw (hu : Hub H u) (t : Tw H T) : Op H (cl u :: T) := by
  obtain ⟨ch, ⟨y, hy, hh⟩, z, hz, hl⟩ := t
  have ne : T ≠ [] := by rintro rfl; simp at hh
  refine ⟨?_, ⟨u, rfl⟩, z, hz, ?_⟩
  · simpa using chain_cat (p := [cl u]) (by simp) ch rfl hh (hu.2 y hy)
  · rw [getLast?_cons_of_ne_nil ne]; exact hl

theorem op_hub_tw (a : Op H E) (hu : Hub H u) (t : Tw H T) : Op H (E ++ cl u :: T) := by
  obtain ⟨ch', _, z, hz, hl'⟩ := hub_tw hu t
  obtain ⟨ch, ⟨w, hw⟩, y, hy, hl⟩ := a
  refine ⟨chain_cat ch ch' hl rfl (hu.2 y hy), ⟨w, by simp [head?_append, hw]⟩, z, hz, ?_⟩
  rw [getLast?_append_of_ne_nil _ (by simp)]; exact hl'

theorem op_hub_op (a : Op H E) (hu : Hub H u) (b : Op H E') :
    Cl H (E ++ cl u :: E'.reverse) := by
  obtain ⟨ch, ⟨w, hw⟩, y, hy, hl⟩ := a
  obtain ⟨ch', ⟨w', hw'⟩, y', hy', hl'⟩ := b
  have ne : E' ≠ [] := by rintro rfl; simp at hw'
  have r : IsChain (Link H) (cl u :: E'.reverse) := by
    simpa using chain_cat (p := [cl u]) (a := cl u) (b := pt y') (by simp) (chain_rev ch') rfl
      (by rw [head?_reverse]; exact hl') (hu.2 y' hy')
  refine ⟨chain_cat ch r hl rfl (hu.2 y hy), Or.inr ⟨⟨w, ?_⟩, ⟨w', ?_⟩⟩⟩
  · simp [head?_append, hw]
  · rw [getLast?_append_of_ne_nil _ (by simp),
      getLast?_cons_of_ne_nil (by simpa using ne), getLast?_reverse, hw']

/-- Thread two-ended pieces with hubs. -/
def chainT : List (List (Vertex V)) → List V → List (Vertex V)
  | T :: Ts, u :: hs => cl u :: T ++ chainT Ts hs
  | _, _ => []

theorem chainT_op : ∀ (Ts : List (List (Vertex V))) (hs : List V) (E : List (Vertex V)),
    Op H E → (∀ T ∈ Ts, Tw H T) → (∀ u ∈ hs, Hub H u) → Ts.length ≤ hs.length →
    Op H (E ++ chainT Ts hs)
  | [], hs, E, a, _, _, _ => by simpa [chainT] using a
  | T :: Ts, [], E, a, _, _, h => by simp at h
  | T :: Ts, u :: hs, E, a, ht, hh, h => by
    have := chainT_op Ts hs (E ++ cl u :: T)
      (op_hub_tw a (hh u (by simp)) (ht T (by simp)))
      (fun T' m => ht T' (by simp [m])) (fun v m => hh v (by simp [m])) (by simpa using h)
    simpa [chainT, append_assoc] using this

theorem chainT_op0 {Ts : List (List (Vertex V))} {hs : List V} (ne : Ts ≠ [])
    (ht : ∀ T ∈ Ts, Tw H T) (hh : ∀ u ∈ hs, Hub H u) (h : Ts.length ≤ hs.length) :
    Op H (chainT Ts hs) := by
  cases Ts with
  | nil => exact (ne rfl).elim
  | cons T Ts =>
    cases hs with
    | nil => simp at h
    | cons u hs =>
      have := chainT_op Ts hs (cl u :: T) (hub_tw (hh u (by simp)) (ht T (by simp)))
        (fun T' m => ht T' (by simp [m])) (fun v m => hh v (by simp [m])) (by simpa using h)
      simpa [chainT] using this

theorem chainT_perm : ∀ (Ts : List (List (Vertex V))) (hs : List V), Ts.length ≤ hs.length →
    Perm (chainT Ts hs) (Ts.flatten ++ (hs.take Ts.length).map cl)
  | [], hs, _ => by simp [chainT]
  | T :: Ts, [], h => by simp at h
  | T :: Ts, u :: hs, h => by
    have ih := chainT_perm Ts hs (by simpa using h)
    rw [perm_cnt]
    intro a
    have := perm_cnt.mp (ih) a
    simp only [chainT, length_cons, take_succ_cons, flatten_cons, map_cons, count_append,
      count_cons] at this ⊢
    omega

/-- Pair up one-ended pieces through hubs. -/
def pairE : List (List (Vertex V)) → List V → List (Vertex V)
  | E :: E' :: Es, u :: hs => E ++ cl u :: E'.reverse ++ pairE Es hs
  | [E], u :: _ => E ++ [cl u]
  | _, _ => []

theorem pairE_spec : ∀ (Es : List (List (Vertex V))) (hs : List V),
    (∀ E ∈ Es, Op H E) → (∀ u ∈ hs, Hub H u) → (Es.length + 1) / 2 ≤ hs.length →
    Cl H (pairE Es hs) ∧
      Perm (pairE Es hs) (Es.flatten ++ (hs.take ((Es.length + 1) / 2)).map cl)
  | [], hs, _, _, _ => by cases hs <;> simp [pairE, cl_nil]
  | [E], [], _, _, h => by simp at h
  | [E], u :: hs, he, hh, _ => by
    refine ⟨by simpa [pairE] using op_hub (he E (by simp)) (hh u (by simp)), ?_⟩
    simp [pairE]
  | E :: E' :: Es, [], _, _, h => by
    simp only [length_cons, length_nil] at h
    omega
  | E :: E' :: Es, u :: hs, he, hh, h => by
    have ih := pairE_spec Es hs (fun X m => he X (by simp [m])) (fun v m => hh v (by simp [m]))
      (by simp only [length_cons] at h; omega)
    have e : (Es.length + 1 + 1 + 1) / 2 = (Es.length + 1) / 2 + 1 := by omega
    refine ⟨by simpa [pairE] using
      cl_append (op_hub_op (he E (by simp)) (hh u (by simp)) (he E' (by simp))) ih.1, ?_⟩
    rw [perm_cnt]
    intro a
    have := perm_cnt.mp (ih.2) a
    simp only [pairE, length_cons, e, take_succ_cons, flatten_cons, map_cons, count_append,
      count_cons, count_reverse] at this ⊢
    omega

/-! ## Finishing -/

theorem map_cl_chain (l : List V) : IsChain (Link H) (l.map cl) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => exact isChain_cons_cons.mpr ⟨trivial, ih⟩

theorem map_cl_ended {l : List V} (ne : l ≠ []) : CliqueEnded (l.map cl) := by
  constructor
  · obtain ⟨a, t, rfl⟩ := exists_cons_of_ne_nil ne
    exact ⟨a, rfl⟩
  · rcases l.eq_nil_or_concat with rfl | ⟨t, b, rfl⟩
    · exact (ne rfl).elim
    · exact ⟨b, by simp⟩

/-- A clique-ended chain through all points extends to a clique-ended Hamiltonian path. -/
theorem finish (ne : H.K.Nonempty) (c : Cl H L) (nd : L.Nodup)
    (sub : ∀ v ∈ L, v ∈ ground H) (cov : ∀ y ∈ H.I, pt y ∈ L) : KTrace H := by
  classical
  let rest := H.K.toList.filter (fun u => cl u ∉ L)
  have rnd : rest.Nodup := (Finset.nodup_toList _).filter _
  have rc : Cl H (rest.map cl) := by
    refine ⟨map_cl_chain _, ?_⟩
    by_cases h : rest = []
    · exact Or.inl (by simp [h])
    · exact Or.inr (map_cl_ended h)
  have fin := cl_append c rc
  have inj : Function.Injective (cl : V → Vertex V) := fun a b h => Sum.inl.inj h
  have fnd : (L ++ rest.map cl).Nodup := by
    refine nodup_append.mpr ⟨nd, rnd.map inj, ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hb
    have := (mem_filter.mp hw).2
    simp at this
    exact this ha
  have perm : Perm (L ++ rest.map cl) (ground H) := by
    rw [perm_ext_iff_of_nodup fnd (ground_nd H)]
    rintro (v | i)
    · constructor
      · intro h
        rcases mem_append.mp h with h | h
        · exact sub _ h
        · obtain ⟨w, hw, e⟩ := mem_map.mp h
          have wk : w ∈ H.K := Finset.mem_toList.mp (mem_filter.mp hw).1
          rw [← e]
          simp [ground, cl, pt, wk]
      · intro h
        have vk : v ∈ H.K := by simpa [ground, cl, pt] using h
        by_cases m : cl v ∈ L
        · exact mem_append_left _ m
        · refine mem_append_right _ (mem_map.mpr ⟨v, mem_filter.mpr ⟨Finset.mem_toList.mpr vk, ?_⟩, rfl⟩)
          simpa using m
    · constructor
      · intro h
        rcases mem_append.mp h with h | h
        · exact sub _ h
        · obtain ⟨w, hw, e⟩ := mem_map.mp h
          simp [cl] at e
      · intro h
        have ii : i ∈ H.I := by simpa [ground, cl, pt] using h
        exact mem_append_left _ (cov i ii)
  rcases fin.2 with e | e
  · obtain ⟨w, hw⟩ := ne
    have : cl w ∈ L ++ rest.map cl := perm.mem_iff.mpr (by simp [ground, cl, pt, hw])
    rw [e] at this
    simp at this
  · exact ⟨_, perm, fin.1, e⟩

/-- Assembly of a segment family into a clique-ended Hamiltonian path. -/
theorem assemble (ne : H.K.Nonempty) {F : Fam V} (ok : F.Ok H)
    (cov : ∀ y ∈ H.I, pt y ∈ F.flat)
    (hs : List V) (hnd : hs.Nodup) (hh : ∀ u ∈ hs, Hub H u)
    (c1 : F.E ≠ [] → F.T.length + (F.E.length + 1) / 2 ≤ hs.length)
    (c2 : F.E = [] → F.T ≠ [] → F.T.length + 1 ≤ hs.length) : KTrace H := by
  have last_in : ∀ {σ : List (Vertex V)} {y : V}, Seg H σ → σ.getLast? = some (pt y) → y ∈ H.I :=
    fun s h => s.2 _ (mem_of_getLast? h)
  have head_in : ∀ {σ : List (Vertex V)} {y : V}, Seg H σ → σ.head? = some (pt y) → y ∈ H.I :=
    fun s h => s.2 _ (mem_of_head? h)
  have tw : ∀ T ∈ F.T, Tw H T := by
    intro T m
    obtain ⟨s, ⟨y, hy⟩, ⟨z, hz⟩⟩ := ok.t T m
    exact ⟨s.link, ⟨y, head_in s hy, hy⟩, z, last_in s hz, hz⟩
  have op : ∀ E ∈ F.E, Op H E := by
    intro E m
    obtain ⟨s, hc, ⟨z, hz⟩⟩ := ok.e E m
    exact ⟨s.link, hc, z, last_in s hz, hz⟩
  have zc : Cl H F.Z.flatten := by
    apply cl_flatten
    intro σ m
    obtain ⟨s, hc, lc⟩ := ok.z σ m
    exact ⟨s.link, Or.inr ⟨hc, lc⟩⟩
  have step1 : ∃ Xs : List (List (Vertex V)), (∀ X ∈ Xs, Op H X) ∧
      Perm Xs.flatten (F.E.flatten ++ F.T.flatten ++ (hs.take F.T.length).map cl) ∧
      F.T.length + (Xs.length + 1) / 2 ≤ hs.length := by
    rcases hE : F.E with _ | ⟨E1, Es⟩
    · by_cases hT : F.T = []
      · exact ⟨[], by simp, by simp [hT], by simp [hT]⟩
      · have le := c2 hE hT
        refine ⟨[chainT F.T hs], ?_, ?_, by simpa using le⟩
        · intro X m
          rw [mem_singleton] at m
          subst m
          exact chainT_op0 hT tw hh (by omega)
        · simpa using chainT_perm F.T hs (by omega)
    · have le := c1 (by simp [hE])
      rw [hE] at le
      refine ⟨(E1 ++ chainT F.T hs) :: Es, ?_, ?_, by simpa using le⟩
      · intro X m
        rcases mem_cons.mp m with rfl | m
        · exact chainT_op F.T hs E1 (op E1 (by simp [hE])) tw hh (by omega)
        · exact op X (by simp [hE, m])
      · simpa using perm_step1 (E1 := E1) (Esf := Es.flatten) (chainT_perm F.T hs (by omega))
  obtain ⟨Xs, xo, xp, xl⟩ := step1
  obtain ⟨pc, pp⟩ := pairE_spec Xs (hs.drop F.T.length)
    (fun X m => xo X m) (fun v m => hh v (mem_of_mem_drop m)) (by simp; omega)
  have total : Perm (F.Z.flatten ++ pairE Xs (hs.drop F.T.length))
      (F.flat ++ (hs.take (F.T.length + (Xs.length + 1) / 2)).map cl) := by
    rw [perm_cnt]
    intro a
    have p1 := perm_cnt.mp (xp) a
    have p2 := perm_cnt.mp (pp) a
    simp only [Fam.flat, take_add, map_append, count_append] at p1 p2 ⊢
    omega
  have inj : Function.Injective (cl : V → Vertex V) := fun a b h => Sum.inl.inj h
  have tnd : (F.flat ++ (hs.take (F.T.length + (Xs.length + 1) / 2)).map cl).Nodup := by
    refine nodup_append.mpr ⟨ok.nd, (hnd.sublist (take_sublist _ _)).map inj, ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hb
    exact (ok.good _ ha).2 (hh w (mem_of_mem_take hw))
  apply finish ne (cl_append zc pc) (total.nodup_iff.mpr tnd)
  · intro v hv
    rcases mem_append.mp (total.mem_iff.mp hv) with h | h
    · exact good_ground (ok.good v h)
    · obtain ⟨w, hw, rfl⟩ := mem_map.mp h
      have := (hh w (mem_of_mem_take hw)).1
      simp [ground, cl, pt, this]
  · intro y hy
    exact total.mem_iff.mpr (mem_append_left _ (cov y hy))

end W199.Split
