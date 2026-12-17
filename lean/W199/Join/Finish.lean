import W199.Basic

/-!
# Regular covers and the finishing rule (Definition 3.2, Lemma 3.3)

Section 3 is developed relative to a pair of finite sets `K`, `I` of vertices, not
necessarily exhausting the vertex type. This lets the induction of Lemma 3.4 delete
a vertex of `K` without changing the type.

A cover off a reserve `X ⊆ I` is a list of vertex lists. Each list is a path of `G`
(edges inside `K` are allowed) with both ends in `K`, and together they contain
every vertex of `K ∪ (I \ X)` exactly once.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-! ### An injective greedy choice -/

theorem exists_mem_notMem_of_card_lt {s U : Finset V} (h : U.card < s.card) :
    ∃ x ∈ s, x ∉ U := by
  by_contra hcon
  exact absurd (Finset.card_le_card (fun x hx => by_contra fun hxU => hcon ⟨x, hx, hxU⟩))
    (by omega)

/-- A nonempty family of pairwise comparable sets has a largest member. -/
theorem biUnion_chain {J : Finset V} (f : V → Finset V) (hJ : J.Nonempty)
    (h : ∀ z ∈ J, ∀ w ∈ J, f z ⊆ f w ∨ f w ⊆ f z) : ∃ z ∈ J, J.biUnion f = f z := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨z, hz, hu⟩ := ih (fun z hz w hw =>
      h z (Finset.mem_cons_of_mem hz) w (Finset.mem_cons_of_mem hw))
    rcases h a (Finset.mem_cons_self a s) z (Finset.mem_cons_of_mem hz) with h1 | h1
    · exact ⟨z, Finset.mem_cons_of_mem hz, by
        rw [Finset.cons_eq_insert, Finset.biUnion_insert, hu, Finset.union_eq_right.2 h1]⟩
    · exact ⟨a, Finset.mem_cons_self a s, by
        rw [Finset.cons_eq_insert, Finset.biUnion_insert, hu, Finset.union_eq_left.2 h1]⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj] {K I X : Finset V}

/-! ### Ends of paths -/

/-- `a` is an end of the list `p`. -/
def IsEnd (a : V) (p : List V) : Prop := a ∈ p.head? ∨ a ∈ p.getLast?

theorem IsEnd.mem {a : V} {p : List V} (h : IsEnd a p) : a ∈ p := by
  rcases h with h | h
  · exact List.mem_of_mem_head? h
  · exact List.mem_of_mem_getLast? h

/-- Both ends of the list lie in `K`. -/
def KEndedOn (K : Finset V) (l : List V) : Prop :=
  (∃ a ∈ l.head?, a ∈ K) ∧ ∃ b ∈ l.getLast?, b ∈ K

theorem KEndedOn.ne_nil {p : List V} (h : KEndedOn K p) : p ≠ [] := by
  rintro rfl
  obtain ⟨⟨a, ha, -⟩, -⟩ := h
  simp at ha

theorem KEndedOn.mem_K {p : List V} (h : KEndedOn K p) {a : V} (ha : IsEnd a p) : a ∈ K := by
  obtain ⟨⟨b, hb, hbI⟩, c, hc, hcI⟩ := h
  rcases ha with ha | ha
  · rwa [Option.mem_unique ha hb]
  · rwa [Option.mem_unique ha hc]

variable (G K I) in
/-- Condition (H) for the rows indexed by `K`. -/
def HallOn : Prop :=
  ∀ J : Finset V, J ⊆ K → (∀ z ∈ J, ∀ w ∈ J, ¬G.Adj z w) →
    J.card ≤ (J.biUnion (row G I)).card

variable (G K I) in
/-- Condition (N) for the rows indexed by `K`. -/
def NestedOn : Prop :=
  ∀ z w : V, z ∈ K → w ∈ K → z ≠ w → ¬G.Adj z w →
    row G I z ⊆ row G I w ∨ row G I w ⊆ row G I z

variable (G K I) in
/-- A `K`-ended Hamiltonian path of the subgraph on `K ∪ I`. -/
def KHamOn : Prop :=
  ∃ l : List V, l.IsChain G.Adj ∧ l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ K ∨ v ∈ I) ∧ KEndedOn K l

variable (G I X)

/-- Number of neighbours of `a` in the reserve. -/
def degX (a : V) : ℕ := (row G I a ∩ X).card

/-- An end is small if its whole row lies in the reserve. Equality is allowed. -/
def Small (a : V) : Prop := row G I a ⊆ X

/-- An end is full if it sees the whole reserve. -/
def Full (a : V) : Prop := X ⊆ row G I a

/-- Every end of the path is small or full. -/
def RegEnds (p : List V) : Prop := ∀ a, IsEnd a p → Small G I X a ∨ Full G I X a

/-- Small ends of the two paths are nonadjacent. -/
def Apart (p q : List V) : Prop :=
  ∀ a b, IsEnd a p → IsEnd b q → Small G I X a → Small G I X b → ¬G.Adj a b

/-- The smaller of the two end degrees into the reserve. -/
def mu (p : List V) : ℕ :=
  min (p.head?.elim 0 (degX G I X)) (p.getLast?.elim 0 (degX G I X))

/-- Reserved points joining the last vertex of `p` to the first vertex of `q`. -/
def common (p q : List V) : Finset V :=
  X.filter fun x => (∃ a ∈ p.getLast?, G.Adj a x) ∧ ∃ b ∈ q.head?, G.Adj x b

variable {G I X}

theorem Apart.symm {p q : List V} (h : Apart G I X p q) : Apart G I X q p :=
  fun a b ha hb sa sb hab => h b a hb ha sb sa hab.symm

theorem mu_le {a : V} {p : List V} (h : IsEnd a p) : mu G I X p ≤ degX G I X a := by
  rcases h with h | h
  · rw [Option.mem_def] at h
    simp [mu, h]
  · rw [Option.mem_def] at h
    simp [mu, h]

theorem exists_end_mu {p : List V} (hp : p ≠ []) :
    ∃ a, IsEnd a p ∧ degX G I X a = mu G I X p := by
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨e, he⟩ : ∃ e, (c :: t).getLast? = some e :=
    ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  rcases le_total (degX G I X c) (degX G I X e) with h | h
  · exact ⟨c, Or.inl (by simp), by simp [mu, he, h]⟩
  · exact ⟨e, Or.inr (by simp [he]), by simp [mu, he, h]⟩

theorem Full.degX {a : V} (h : Full G I X a) : degX G I X a = X.card := by
  unfold W199.degX
  rw [Finset.inter_eq_right.2 h]

theorem Small.degX {a : V} (h : Small G I X a) : degX G I X a = (row G I a).card := by
  unfold W199.degX
  rw [Finset.inter_eq_left.2 h]

/-! ### The Hall count -/

/-- Paths whose smaller end degree is at most `m < |X|` number at most `m`. -/
theorem small_ends_count (hH : HallOn G K I) (hN : NestedOn G K I) {m : ℕ} (hm : m < X.card)
    (L : List (List V)) (kend : ∀ p ∈ L, KEndedOn K p) (reg : ∀ p ∈ L, RegEnds G I X p)
    (apart : L.Pairwise (Apart G I X)) (nodup : L.flatten.Nodup)
    (hmu : ∀ p ∈ L, mu G I X p ≤ m) : L.length ≤ m := by
  have key : ∃ J : Finset V, J.card = L.length ∧
      (∀ z ∈ J, z ∈ K ∧ (row G I z).card ≤ m ∧ Small G I X z ∧ ∃ p ∈ L, IsEnd z p) ∧
      ∀ z ∈ J, ∀ w ∈ J, ¬G.Adj z w := by
    induction L with
    | nil => exact ⟨∅, by simp, by simp, by simp⟩
    | cons p L ih =>
      rw [List.pairwise_cons] at apart
      rw [List.flatten_cons, List.nodup_append] at nodup
      obtain ⟨J, hcard, hJ, hadj⟩ := ih (fun q hq => kend q (List.mem_cons_of_mem _ hq))
        (fun q hq => reg q (List.mem_cons_of_mem _ hq)) apart.2 nodup.2.1
        (fun q hq => hmu q (List.mem_cons_of_mem _ hq))
      have hpk := kend p List.mem_cons_self
      obtain ⟨a, ha, hda⟩ := exists_end_mu (G := G) (I := I) (X := X) hpk.ne_nil
      have hle : degX G I X a ≤ m := hda ▸ hmu p List.mem_cons_self
      have hsmall : Small G I X a := by
        rcases reg p List.mem_cons_self a ha with h | h
        · exact h
        · rw [h.degX] at hle; omega
      have haJ : a ∉ J := by
        intro h
        obtain ⟨-, -, -, q, hq, hqa⟩ := hJ a h
        exact nodup.2.2 a ha.mem a (List.mem_flatten.2 ⟨q, hq, hqa.mem⟩) rfl
      refine ⟨insert a J, by rw [Finset.card_insert_of_notMem haJ, hcard]; simp, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨hpk.mem_K ha, by rw [← hsmall.degX]; exact hle, hsmall,
            p, List.mem_cons_self, ha⟩
        · obtain ⟨h1, h2, h3, q, hq, hqz⟩ := hJ z hz
          exact ⟨h1, h2, h3, q, List.mem_cons_of_mem _ hq, hqz⟩
      · intro z hz w hw
        have one : ∀ w ∈ J, ¬G.Adj a w := by
          intro w hw'
          obtain ⟨-, -, h3, q, hq, hqw⟩ := hJ w hw'
          exact apart.1 q hq _ _ ha hqw hsmall h3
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
    have := (hJ z hz).2.1
    omega

/-! ### Reserved points between consecutive paths -/

theorem subset_common_left {p q : List V} {e h : V} (he : e ∈ p.getLast?) (hh : h ∈ q.head?)
    (hsub : row G I e ∩ X ⊆ row G I h) : row G I e ∩ X ⊆ common G X p q := by
  intro x hx
  have hx' := hsub hx
  simp only [Finset.mem_inter, row, Finset.mem_filter] at hx hx'
  simp only [common, Finset.mem_filter]
  exact ⟨hx.2, ⟨e, he, hx.1.2⟩, h, hh, hx'.2.symm⟩

theorem subset_common_right {p q : List V} {e h : V} (he : e ∈ p.getLast?) (hh : h ∈ q.head?)
    (hsub : row G I h ∩ X ⊆ row G I e) : row G I h ∩ X ⊆ common G X p q := by
  intro x hx
  have hx' := hsub hx
  simp only [Finset.mem_inter, row, Finset.mem_filter] at hx hx'
  simp only [common, Finset.mem_filter]
  exact ⟨hx.2, ⟨e, he, hx'.2⟩, h, hh, hx.1.2.symm⟩

/-- A full first vertex of `q` accepts every reserved neighbour of the end of `p`. -/
theorem mu_le_common_of_full {p q : List V} (hp : KEndedOn K p) {h : V} (hh : h ∈ q.head?)
    (hfull : Full G I X h) : mu G I X p ≤ (common G X p q).card := by
  obtain ⟨-, e, he, -⟩ := hp
  exact (mu_le (Or.inr he)).trans (Finset.card_le_card
    (subset_common_left he hh (Finset.inter_subset_right.trans hfull)))

/-- Facing ends of two regular paths share at least `min μ` reserved points. -/
theorem mu_le_common (hN : NestedOn G K I) {p q : List V} (hp : KEndedOn K p)
    (hq : KEndedOn K q)
    (rp : RegEnds G I X p) (rq : RegEnds G I X q) (hap : Apart G I X p q)
    (hdisj : List.Disjoint p q) :
    min (mu G I X p) (mu G I X q) ≤ (common G X p q).card := by
  obtain ⟨-, e, he, heI⟩ := hp
  obtain ⟨⟨h, hh, hhI⟩, -⟩ := hq
  have hEe : IsEnd e p := Or.inr he
  have hEh : IsEnd h q := Or.inl hh
  have left : row G I e ∩ X ⊆ row G I h → min (mu G I X p) (mu G I X q) ≤
      (common G X p q).card := fun hsub =>
    (min_le_left _ _).trans ((mu_le hEe).trans
      (Finset.card_le_card (subset_common_left he hh hsub)))
  have right : row G I h ∩ X ⊆ row G I e → min (mu G I X p) (mu G I X q) ≤
      (common G X p q).card := fun hsub =>
    (min_le_right _ _).trans ((mu_le hEh).trans
      (Finset.card_le_card (subset_common_right he hh hsub)))
  rcases rq h hEh with sh | fh
  · rcases rp e hEe with se | fe
    · have hne : e ≠ h := fun heq => hdisj hEe.mem (heq ▸ hEh.mem)
      rcases hN e h heI hhI hne (hap e h hEe hEh se sh) with hsub | hsub
      · exact left (Finset.inter_subset_left.trans hsub)
      · exact right (Finset.inter_subset_left.trans hsub)
    · exact right (Finset.inter_subset_right.trans fe)
  · exact left (Finset.inter_subset_right.trans fh)

/-! ### Concatenating a list of paths through distinct reserved points -/

theorem build : ∀ (L : List (List V)) (U : Finset V), L ≠ [] →
    (∀ q ∈ L, q.IsChain G.Adj) → (∀ q ∈ L, q ≠ []) →
    (∀ i (h : i + 1 < L.length), U.card + i + 1 ≤ (common G X L[i] L[i + 1]).card) →
    ∃ (l xs : List V), l.IsChain G.Adj ∧ (∀ p ∈ L.head?, l.head? = p.head?) ∧
      (∀ p ∈ L.getLast?, l.getLast? = p.getLast?) ∧ xs.Nodup ∧ (∀ x ∈ xs, x ∈ X ∧ x ∉ U) ∧
      xs.length + 1 = L.length ∧ l.Perm (L.flatten ++ xs)
  | [], _, h, _, _, _ => absurd rfl h
  | [p], U, _, hc, _, _ => by
    refine ⟨p, [], hc p (by simp), ?_, ?_, List.nodup_nil, by simp, by simp, by simp⟩
    · intro q hq; simp at hq; rw [hq]
    · intro q hq; simp at hq; rw [hq]
  | p :: q :: ps, U, _, hc, hne, hgap => by
    have h0 := hgap 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
    obtain ⟨x, hx, hxU⟩ := exists_mem_notMem_of_card_lt (s := common G X p q) (U := U) (by omega)
    obtain ⟨l, xs, hl, hhead, hlast, hnd, hxs, hlen, hperm⟩ :=
      build (q :: ps) (insert x U) (by simp)
        (fun r hr => hc r (List.mem_cons_of_mem _ hr))
        (fun r hr => hne r (List.mem_cons_of_mem _ hr)) (by
          intro i hi
          have := hgap (i + 1) (by simpa using hi)
          simp only [List.getElem_cons_succ] at this ⊢
          rw [Finset.card_insert_of_notMem hxU]
          omega)
    simp only [common, Finset.mem_filter] at hx
    obtain ⟨hxX, ⟨a, ha, hax⟩, b, hb, hxb⟩ := hx
    have hlh : l.head? = q.head? := hhead q (by simp)
    have hpne : p ≠ [] := hne p (by simp)
    have hqne : q ≠ [] := hne q (by simp)
    have hlne : l ≠ [] := by
      rintro rfl
      obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hqne
      simp at hlh
    refine ⟨p ++ x :: l, x :: xs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hc p (by simp), ?_, ?_⟩
      · rw [List.isChain_cons]
        refine ⟨fun y hy => ?_, hl⟩
        rw [hlh] at hy
        rwa [Option.mem_unique hy hb]
      · intro a' ha' y hy
        simp at hy
        subst hy
        rwa [Option.mem_unique ha' ha]
    · intro r hr
      simp at hr
      subst hr
      obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hpne
      simp
    · intro r hr
      obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hlne
      rw [List.getLast?_cons_cons] at hr
      have := hlast r hr
      simp only [List.getLast?_append, List.getLast?_cons_cons]
      rw [this]
      obtain ⟨d, hd⟩ : ∃ d, r.getLast? = some d := by
        rw [← this]; exact ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      simp [hd]
    · exact List.nodup_cons.2 ⟨fun hx' => (hxs x hx').2 (Finset.mem_insert_self _ _), hnd⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hxX, hxU⟩
      · exact ⟨(hxs y hy).1, fun hyU => (hxs y hy).2 (Finset.mem_insert_of_mem hyU)⟩
    · simp at hlen ⊢; omega
    · rw [List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left p ((hperm.cons x).trans List.perm_middle.symm)

/-! ### The finishing rule -/

/-- **Lemma 3.3.** A regular cover with `|X| + 1` paths yields a `K`-ended Hamiltonian
path. One further path `w` may be exceptional: its first vertex must see all of `X`,
and nothing is required of its last vertex beyond lying in `K`. -/
theorem finish (hH : HallOn G K I) (hN : NestedOn G K I) (hX : X ⊆ I) {C W : List (List V)}
    (chain : ∀ p ∈ C ++ W, p.IsChain G.Adj) (kend : ∀ p ∈ C ++ W, KEndedOn K p)
    (nodup : (C ++ W).flatten.Nodup)
    (span : ∀ v, v ∈ (C ++ W).flatten ↔ (v ∈ K ∨ v ∈ I) ∧ v ∉ X)
    (reg : ∀ p ∈ C, RegEnds G I X p) (apart : C.Pairwise (Apart G I X))
    (hW : W = [] ∨ ∃ w a, W = [w] ∧ a ∈ w.head? ∧ Full G I X a)
    (count : (C ++ W).length = X.card + 1) : KHamOn G K I := by
  classical
  set S := C.mergeSort (fun p q => decide (mu G I X p ≤ mu G I X q)) with hS
  have hperm : S.Perm C := List.mergeSort_perm _ _
  have hsorted : S.Pairwise (fun p q => mu G I X p ≤ mu G I X q) := by
    have := List.pairwise_mergeSort (le := fun p q => decide (mu G I X p ≤ mu G I X q))
      (by intro a b c; simpa using Nat.le_trans) (by intro a b; simpa using Nat.le_total _ _) C
    simpa using this
  have hpermL : (S ++ W).Perm (C ++ W) := hperm.append_right W
  have chain' : ∀ p ∈ S ++ W, p.IsChain G.Adj := fun p hp => chain p (hpermL.mem_iff.1 hp)
  have kend' : ∀ p ∈ S ++ W, KEndedOn K p := fun p hp => kend p (hpermL.mem_iff.1 hp)
  have nodup' : (S ++ W).flatten.Nodup := hpermL.flatten.nodup_iff.2 nodup
  have span' : ∀ v, v ∈ (S ++ W).flatten ↔ (v ∈ K ∨ v ∈ I) ∧ v ∉ X := fun v =>
    (hpermL.flatten.mem_iff).trans (span v)
  have reg' : ∀ p ∈ S, RegEnds G I X p := fun p hp => reg p (hperm.mem_iff.1 hp)
  have apart' : S.Pairwise (Apart G I X) := (hperm.pairwise_iff (fun h => h.symm)).2 apart
  have count' : (S ++ W).length = X.card + 1 := by rw [hpermL.length_eq, count]
  have nodupS : S.flatten.Nodup := by
    rw [List.flatten_append] at nodup'
    exact nodup'.of_append_left
  have disjS : S.Pairwise List.Disjoint := (List.nodup_flatten.1 nodupS).2
  have kendS : ∀ p ∈ S, KEndedOn K p := fun p hp => kend' p (List.mem_append_left _ hp)
  -- the `j`-th smallest value of `μ` is at least `j + 1`
  have hmu : ∀ j (hj : j < S.length), j < X.card → j + 1 ≤ mu G I X S[j] := by
    intro j hj hjX
    by_contra hcon
    have hm : mu G I X S[j] < X.card := by omega
    have := small_ends_count hH hN hm (S.take (j + 1))
      (fun p hp => kendS p (List.mem_of_mem_take hp))
      (fun p hp => reg' p (List.mem_of_mem_take hp))
      (apart'.sublist (List.take_sublist _ _))
      (nodupS.sublist (List.take_sublist _ _).flatten)
      (by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hp
        have hij : i ≤ j := by omega
        rcases hij.lt_or_eq with h | h
        · exact List.pairwise_iff_getElem.1 hsorted i j _ hj h
        · subst h; exact le_rfl)
    rw [List.length_take] at this
    omega
  have hgap : ∀ i (h : i + 1 < (S ++ W).length),
      (∅ : Finset V).card + i + 1 ≤ (common G X (S ++ W)[i] (S ++ W)[i + 1]).card := by
    intro i hi
    have hiX : i < X.card := by omega
    have hSlen : X.card ≤ S.length := by
      rcases hW with rfl | ⟨w, a, rfl, -, -⟩
      · simp at count'; omega
      · simp at count'; omega
    have hiS : i < S.length := by omega
    have e1 : (S ++ W)[i] = S[i] := List.getElem_append_left hiS
    have m1 := hmu i hiS hiX
    rw [Finset.card_empty, Nat.zero_add, e1]
    by_cases hi2 : i + 1 < S.length
    · have e2 : (S ++ W)[i + 1] = S[i + 1] := List.getElem_append_left hi2
      rw [e2]
      have m2 : mu G I X S[i] ≤ mu G I X S[i + 1] :=
        List.pairwise_iff_getElem.1 hsorted i (i + 1) hiS hi2 (by omega)
      have := mu_le_common hN (kendS _ (List.getElem_mem hiS)) (kendS _ (List.getElem_mem hi2))
        (reg' _ (List.getElem_mem hiS)) (reg' _ (List.getElem_mem hi2))
        (List.pairwise_iff_getElem.1 apart' i (i + 1) hiS hi2 (by omega))
        (List.pairwise_iff_getElem.1 disjS i (i + 1) hiS hi2 (by omega))
      rw [min_eq_left m2] at this
      omega
    · rcases hW with rfl | ⟨w, a, rfl, ha, hfull⟩
      · simp at hi; omega
      · have e2 : (S ++ [w])[i + 1] = w := by
          rw [List.getElem_append_right (by omega)]
          simp
        rw [e2]
        have := mu_le_common_of_full (G := G) (X := X) (kendS _ (List.getElem_mem hiS)) ha hfull
        omega
  have hne : S ++ W ≠ [] := by
    intro h
    rw [h] at count'
    simp at count'
  obtain ⟨l, xs, hl, hhead, hlast, hnd, hxs, hlen, hlperm⟩ := build (X := X) (S ++ W) ∅ hne
    chain' (fun p hp => (kend' p hp).ne_nil) hgap
  have hxsX : xs.toFinset = X := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact (hxs x (List.mem_toFinset.1 hx)).1
    · rw [List.toFinset_card_of_nodup hnd]
      omega
  refine ⟨l, hl, ?_, ?_, ?_, ?_⟩
  · rw [hlperm.nodup_iff, List.nodup_append]
    refine ⟨nodup', hnd, ?_⟩
    intro a ha b hb hab
    subst hab
    exact ((span' a).1 ha).2 (hxs a hb).1
  · intro v
    rw [hlperm.mem_iff, List.mem_append]
    constructor
    · rintro (hv | hv)
      · exact ((span' v).1 hv).1
      · exact Or.inr (hX (hxs v hv).1)
    · intro hv
      by_cases hvX : v ∈ X
      · right
        rw [← hxsX] at hvX
        exact List.mem_toFinset.1 hvX
      · exact Or.inl ((span' v).2 ⟨hv, hvX⟩)
  · obtain ⟨p, t, hpt⟩ := List.exists_cons_of_ne_nil hne
    have hp : p ∈ S ++ W := by rw [hpt]; simp
    obtain ⟨⟨a, ha, haI⟩, -⟩ := kend' p hp
    exact ⟨a, by rw [hhead p (by rw [hpt]; simp)]; exact ha, haI⟩
  · obtain ⟨p, hp⟩ : ∃ p, (S ++ W).getLast? = some p :=
      ⟨_, List.getLast?_eq_some_getLast hne⟩
    obtain ⟨-, b, hb, hbI⟩ := kend' p (List.mem_of_mem_getLast? hp)
    exact ⟨b, by rw [hlast p hp]; exact hb, hbI⟩

end W199
