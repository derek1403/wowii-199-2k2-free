import W199.Basic

/-!
# Lemma 2.2 (reduction)

A connected `2K₂`-free graph on at least two vertices whose induced trees have at most
`κ + 2` vertices lies in `D_κ`, with `κ ≥ 1`. The partition is given by a maximum
independent set.

The lemmas `card_le_largestInducedTreeSize` and `induce_insert_of_unique_adj` are adapted
from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/LargestInducedTree.lean`
(Copyright 2025 The Formal Conjectures Authors, Apache License 2.0).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace W199

open SimpleGraph

section Trees

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The order of any induced tree is bounded by `largestInducedTreeSize`. -/
theorem card_le_largestInducedTreeSize [Fintype V] {s : Finset V}
    (hs : (G.induce (s : Set V)).IsTree) : s.card ≤ largestInducedTreeSize G := by
  unfold largestInducedTreeSize
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    intro n hn
    obtain ⟨t, rfl, _⟩ := hn
    exact Finset.card_le_univ t
  · exact ⟨s, rfl, hs⟩

/-- A single vertex induces a tree. -/
theorem isTree_induce_singleton (v : V) :
    (G.induce ((({v} : Finset V)) : Set V)).IsTree := by
  rw [Finset.coe_singleton]
  have : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  have : Subsingleton ↥({v} : Set V) := ⟨fun a b => Subtype.ext
    ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
  exact IsTree.of_subsingleton

/-- Attaching a new vertex along its unique neighbour in an induced tree gives a larger
induced tree. -/
theorem induce_insert_of_unique_adj {s : Finset V} {z a : V}
    (hT : (G.induce (s : Set V)).IsTree)
    (_hz : z ∉ s) (ha : a ∈ s) (hza : G.Adj z a)
    (huniq : ∀ ⦃b : V⦄, b ∈ s → G.Adj z b → b = a) :
    (G.induce ((insert z s : Finset V) : Set V)).IsTree := by
  classical
  constructor
  · have hsconn : (G.induce (s : Set V)).Preconnected := hT.connected.preconnected
    have hzconn : (G.induce ({z} : Set V)).Preconnected := .of_subsingleton
    have hconn := connected_induce_union (v := z) (w := a) (s := ({z} : Set V))
      (t := (s : Set V)) hzconn hsconn (by simp) (by simpa using ha) hza
    rw [Finset.coe_insert]
    simpa only [Set.singleton_union] using hconn
  · intro v c hc
    let e : G.induce ((insert z s : Finset V) : Set V) ↪g G :=
      SimpleGraph.Embedding.induce _
    let q : G.Walk (e v) (e v) := c.map e.toHom
    have hq : q.IsCycle := by
      dsimp [q]
      exact (Walk.isCycle_map_iff_of_injective e.injective).2 hc
    have hq_mem (w : V) (hw : w ∈ q.support) : w ∈ insert z s := by
      dsimp [q] at hw
      rw [Walk.support_map] at hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      change (w' : V) ∈ insert z s
      exact w'.property
    by_cases hzq : z ∈ q.support
    · let r : G.Walk z z := q.rotate z hzq
      have hr : r.IsCycle := by
        dsimp [r]
        exact hq.rotate hzq
      have hrsnd : r.snd ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support 1
      have hrpenultimate : r.penultimate ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support (r.length - 1)
      have hadj_snd : G.Adj z r.snd := r.adj_snd hr.not_nil
      have hadj_penultimate : G.Adj z r.penultimate :=
        (r.adj_penultimate hr.not_nil).symm
      have hsnd : r.snd ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrsnd) with heq | hmem
        · exact (hadj_snd.ne heq.symm).elim
        · exact hmem
      have hpenultimate : r.penultimate ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrpenultimate) with heq | hmem
        · exact (hadj_penultimate.ne heq.symm).elim
        · exact hmem
      exact hr.snd_ne_penultimate <|
        (huniq hsnd hadj_snd).trans (huniq hpenultimate hadj_penultimate).symm
    · have hqs : ∀ w ∈ q.support, w ∈ (s : Set V) := by
        intro w hw
        rcases Finset.mem_insert.mp (hq_mem w hw) with heq | hmem
        · subst w
          exact (hzq hw).elim
        · simpa using hmem
      let qi := q.induce (s : Set V) hqs
      have hqi : qi.IsCycle := by
        apply (Walk.isCycle_map_iff_of_injective
          (f := (SimpleGraph.Embedding.induce (G := G) (s : Set V)).toHom)
          (SimpleGraph.Embedding.induce (G := G) (s : Set V)).injective).mp
        rw [show qi.map (SimpleGraph.Embedding.induce (G := G) (s : Set V)).toHom = q by
          dsimp [qi]
          exact Walk.map_induce q hqs]
        exact hq
      exact hT.isAcyclic qi hqi

/-- Attaching an independent set of leaves, each with a unique neighbour in an induced
tree, gives an induced tree. -/
theorem isTree_union_leaves {s : Finset V} (hT : (G.induce (s : Set V)).IsTree) :
    ∀ L : Finset V, (∀ x ∈ L, x ∉ s) → (∀ x ∈ L, ∀ y ∈ L, ¬G.Adj x y) →
      (∀ x ∈ L, ∃ a ∈ s, G.Adj x a ∧ ∀ b ∈ s, G.Adj x b → b = a) →
      (G.induce ((s ∪ L : Finset V) : Set V)).IsTree := by
  intro L
  induction L using Finset.induction_on with
  | empty =>
    intro _ _ _
    rw [Finset.union_empty]
    exact hT
  | @insert x L hx ih =>
    intro hdisj hind hex
    have hT' := ih (fun y hy => hdisj y (Finset.mem_insert_of_mem hy))
      (fun y hy y' hy' => hind y (Finset.mem_insert_of_mem hy) y' (Finset.mem_insert_of_mem hy'))
      (fun y hy => hex y (Finset.mem_insert_of_mem hy))
    obtain ⟨a, ha, hxa, hu⟩ := hex x (Finset.mem_insert_self x L)
    rw [Finset.union_insert]
    have hxs : x ∉ s ∪ L := by
      intro h
      rcases Finset.mem_union.1 h with h | h
      · exact hdisj x (Finset.mem_insert_self x L) h
      · exact hx h
    refine induce_insert_of_unique_adj hT' hxs (Finset.mem_union_left _ ha) hxa ?_
    intro b hb hxb
    rcases Finset.mem_union.1 hb with h | h
    · exact hu b h hxb
    · exact absurd hxb (hind x (Finset.mem_insert_self x L) b (Finset.mem_insert_of_mem h))

end Trees

section Kappa

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem vertexConnectivity_le [Nontrivial V] (S : Finset V)
    (h : ¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1) :
    vertexConnectivity G ≤ S.card := by
  have h1 : ¬ Fintype.card V ≤ 1 := not_le.2 Fintype.one_lt_card
  rw [vertexConnectivity, if_neg h1]
  exact Nat.sInf_le ⟨S, rfl, h⟩

theorem one_le_vertexConnectivity [Nontrivial V] (hconn : G.Connected) :
    1 ≤ vertexConnectivity G := by
  have h2 : 1 < Fintype.card V := Fintype.one_lt_card
  have h1 : ¬ Fintype.card V ≤ 1 := not_le.2 h2
  rw [vertexConnectivity, if_neg h1]
  have hne : {k | ∃ S : Finset V, S.card = k ∧
      (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact ⟨_, Finset.univ.erase v, rfl, Or.inr (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ])⟩
  obtain ⟨S, hS, h⟩ := Nat.sInf_mem hne
  rw [← hS]
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · exfalso
    rcases h with h | h
    · apply h
      have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
      subst hS0
      have hu : (((∅ : Finset V) : Set V)ᶜ) = Set.univ := by simp
      rw [hu]
      exact (induceUnivIso G).connected_iff.2 hconn
    · omega
  · exact h0

theorem walk_exists_adj {W : Type*} {H : SimpleGraph W} {a b : W} (p : H.Walk a b)
    (hab : a ≠ b) : ∃ u, H.Adj a u := by
  cases p with
  | nil => exact absurd rfl hab
  | cons h _ => exact ⟨_, h⟩

/-- The minimum degree is at least the connectivity. -/
theorem vertexConnectivity_le_degree [Nontrivial V] (y : V) :
    vertexConnectivity G ≤ G.degree y := by
  rw [← card_neighborFinset_eq_degree]
  apply vertexConnectivity_le
  by_cases h : (G.neighborFinset y).card = Fintype.card V - 1
  · exact Or.inr h
  · left
    intro hc
    have hy : y ∈ ((G.neighborFinset y : Finset V) : Set V)ᶜ := by simp
    have hex : ∃ v, v ≠ y ∧ v ∉ G.neighborFinset y := by
      by_contra hn
      apply h
      have hsub : Finset.univ.erase y ⊆ G.neighborFinset y := by
        intro v hv
        by_contra hv'
        exact hn ⟨v, Finset.ne_of_mem_erase hv, hv'⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ] at h1
      have h2 := G.degree_lt_card_verts y
      rw [← card_neighborFinset_eq_degree] at h2
      omega
    obtain ⟨v, hvy, hv⟩ := hex
    have hv' : v ∈ ((G.neighborFinset y : Finset V) : Set V)ᶜ := by
      intro hmem
      exact hv (Finset.mem_coe.1 hmem)
    obtain ⟨p⟩ := hc.preconnected ⟨y, hy⟩ ⟨v, hv'⟩
    obtain ⟨u, hu⟩ := walk_exists_adj p (fun e => hvy (congrArg Subtype.val e).symm)
    have hu1 : G.Adj y u := hu
    have hu2 : (u : V) ∉ ((G.neighborFinset y : Finset V) : Set V) := u.2
    exact hu2 (Finset.mem_coe.2 ((G.mem_neighborFinset y u).2 hu1))

end Kappa

section Partition

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

theorem mem_row {x z : V} : x ∈ row G I z ↔ x ∈ I ∧ G.Adj z x := by
  simp [row]

variable (G) in
/-- A maximum independent set. -/
theorem exists_max_indep :
    ∃ I : Finset V, Indep G I ∧ ∀ J : Finset V, Indep G J → J.card ≤ I.card := by
  classical
  have hne : (Finset.univ.filter fun J : Finset V => Indep G J).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨I, (Finset.mem_filter.1 hI).2,
    fun J hJ => hmax J (Finset.mem_filter.2 ⟨Finset.mem_univ J, hJ⟩)⟩

/-- Condition (H) for a maximum independent set. -/
theorem hallK_of_max (hI : Indep G I)
    (hmax : ∀ J : Finset V, Indep G J → J.card ≤ I.card) : HallK G I := by
  intro J hJK hJ
  have hUI : J.biUnion (row G I) ⊆ I := by
    intro x hx
    obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.1 hx
    exact (mem_row.1 hz).1
  have hT : Indep G ((I \ J.biUnion (row G I)) ∪ J) := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact hI x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1 hxy
    · exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_biUnion.2
        ⟨y, hy, mem_row.2 ⟨(Finset.mem_sdiff.1 hx).1, hxy.symm⟩⟩)
    · exact (Finset.mem_sdiff.1 hy).2 (Finset.mem_biUnion.2
        ⟨x, hx, mem_row.2 ⟨(Finset.mem_sdiff.1 hy).1, hxy⟩⟩)
    · exact hJ x hx y hy hxy
  have hd : Disjoint (I \ J.biUnion (row G I)) J := by
    rw [Finset.disjoint_left]
    intro x hx hxJ
    exact hJK x hxJ (Finset.mem_sdiff.1 hx).1
  have h1 := hmax _ hT
  rw [Finset.card_union_of_disjoint hd] at h1
  have h2 := Finset.card_sdiff_add_card_eq_card hUI
  omega

/-- Rows are nonempty under (H). -/
theorem row_pos (hhall : HallK G I) {z : V} (hz : z ∉ I) : 1 ≤ (row G I z).card := by
  have h := hhall {z} (fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hz)
    (fun a ha b hb => by
      rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
      exact G.loopless.irrefl z)
  rwa [Finset.singleton_biUnion, Finset.card_singleton] at h

/-- Condition (N) in a `2K₂`-free graph. -/
theorem nested_of_free (hfree : TwoKTwoFree G) (hI : Indep G I) : Nested G I := by
  intro z w hz hw hzw hadj
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨x, hxz, hxw⟩ := Finset.not_subset.1 hcon.1
  obtain ⟨y, hyw, hyz⟩ := Finset.not_subset.1 hcon.2
  rw [mem_row] at hxz hyw hxw hyz
  rcases hfree z x w y hxz.2 hyw.2 hzw (fun e => hz (by rw [e]; exact hyw.1))
    (fun e => hw (by rw [← e]; exact hxz.1))
    (fun e => hxw ⟨hxz.1, by rw [e]; exact hyw.2⟩) with h | h | h | h
  · exact hadj h
  · exact hyz ⟨hyw.1, h⟩
  · exact hxw ⟨hxz.1, h.symm⟩
  · exact hI x hxz.1 y hyw.1 h

/-- A vertex of `K` with its row induces a star. -/
theorem row_card_add_one_le (hI : Indep G I) {z : V} (hz : z ∉ I) :
    (row G I z).card + 1 ≤ largestInducedTreeSize G := by
  have hT : (G.induce ((({z} : Finset V) ∪ row G I z : Finset V) : Set V)).IsTree := by
    apply isTree_union_leaves (isTree_induce_singleton z)
    · intro x hx hxs
      rw [mem_row] at hx
      exact hz (by rw [← Finset.mem_singleton.1 hxs]; exact hx.1)
    · intro x hx y hy
      rw [mem_row] at hx hy
      exact hI x hx.1 y hy.1
    · intro x hx
      rw [mem_row] at hx
      exact ⟨z, Finset.mem_singleton_self z, hx.2.symm, fun b hb _ => Finset.mem_singleton.1 hb⟩
  have h := card_le_largestInducedTreeSize hT
  rw [Finset.card_union_of_disjoint
    (Finset.disjoint_singleton_left.2 (fun h => hz (mem_row.1 h).1)),
    Finset.card_singleton] at h
  omega

/-- Two adjacent vertices of `K` with the symmetric difference of their rows induce a
double star. -/
theorem symmDiff_card_add_two_le (hI : Indep G I) {z w : V} (hz : z ∉ I) (hw : w ∉ I)
    (hzw : G.Adj z w) :
    (symmDiff (row G I z) (row G I w)).card + 2 ≤ largestInducedTreeSize G := by
  have hwz : w ∉ ({z} : Finset V) := fun h => hzw.ne (Finset.mem_singleton.1 h).symm
  have hT0 : (G.induce ((insert w {z} : Finset V) : Set V)).IsTree :=
    induce_insert_of_unique_adj (isTree_induce_singleton z) hwz (Finset.mem_singleton_self z)
      hzw.symm (fun b hb _ => Finset.mem_singleton.1 hb)
  have hmem : ∀ x ∈ symmDiff (row G I z) (row G I w), x ∈ I := by
    intro x hx
    rcases Finset.mem_symmDiff.1 hx with h | h
    · exact (mem_row.1 h.1).1
    · exact (mem_row.1 h.1).1
  have hout : ∀ x ∈ symmDiff (row G I z) (row G I w), x ∉ (insert w {z} : Finset V) := by
    intro x hx hxs
    have hxI := hmem x hx
    rcases Finset.mem_insert.1 hxs with e | e
    · exact hw (by rw [← e]; exact hxI)
    · exact hz (by rw [← Finset.mem_singleton.1 e]; exact hxI)
  have hT := isTree_union_leaves hT0 _ hout
    (fun x hx y hy => hI x (hmem x hx) y (hmem y hy)) (by
      intro x hx
      have hxI := hmem x hx
      rcases Finset.mem_symmDiff.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨z, Finset.mem_insert_of_mem (Finset.mem_singleton_self z),
          (mem_row.1 h1).2.symm, ?_⟩
        intro b hb hxb
        rcases Finset.mem_insert.1 hb with e | e
        · exfalso
          exact h2 (mem_row.2 ⟨hxI, by rw [← e]; exact hxb.symm⟩)
        · exact Finset.mem_singleton.1 e
      · refine ⟨w, Finset.mem_insert_self _ _, (mem_row.1 h1).2.symm, ?_⟩
        intro b hb hxb
        rcases Finset.mem_insert.1 hb with e | e
        · exact e
        · exfalso
          have e' := Finset.mem_singleton.1 e
          exact h2 (mem_row.2 ⟨hxI, by rw [← e']; exact hxb.symm⟩))
  have h := card_le_largestInducedTreeSize hT
  rw [Finset.card_union_of_disjoint (Finset.disjoint_right.2 (fun x hx => hout x hx)),
    Finset.card_insert_of_notMem hwz, Finset.card_singleton] at h
  omega

theorem symmDiff_card_of_subset {a b : Finset V} (h : a ⊆ b) :
    (symmDiff a b).card + a.card = b.card := by
  have he : symmDiff a b = b \ a := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | h')
      · exact absurd (h h1) h2
      · exact h'
    · exact fun h' => Or.inr h'
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card h

/-- **Lemma 2.2** (reduction). A connected `2K₂`-free graph on at least two vertices
whose induced trees have at most `κ + 2` vertices lies in `D_κ`, with `κ ≥ 1`. -/
theorem reduction' [Nontrivial V] (hconn : G.Connected) (hfree : TwoKTwoFree G)
    (htree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    1 ≤ vertexConnectivity G ∧ ∃ I : Finset V, ClassD G I (vertexConnectivity G) := by
  refine ⟨one_le_vertexConnectivity hconn, ?_⟩
  obtain ⟨I, hI, hmax⟩ := exists_max_indep G
  have hhall : HallK G I := hallK_of_max hI hmax
  have hnested : Nested G I := nested_of_free hfree hI
  have hrow : ∀ z, z ∉ I → (row G I z).card ≤ vertexConnectivity G + 1 := by
    intro z hz
    have := row_card_add_one_le hI hz
    omega
  have hdist : ∀ z w, z ∉ I → w ∉ I →
      (symmDiff (row G I z) (row G I w)).card ≤ vertexConnectivity G := by
    intro z w hz hw
    by_cases hzw : z = w
    · subst hzw
      simp
    by_cases hadj : G.Adj z w
    · have := symmDiff_card_add_two_le hI hz hw hadj
      omega
    · have hz1 := row_pos hhall hz
      have hw1 := row_pos hhall hw
      have hz2 := hrow z hz
      have hw2 := hrow w hw
      rcases hnested z w hz hw hzw hadj with h | h
      · have := symmDiff_card_of_subset h
        omega
      · have := symmDiff_card_of_subset h
        rw [symmDiff_comm] at this
        omega
  exact ⟨I, hI, hhall, hnested, ⟨fun y _ => vertexConnectivity_le_degree y, hrow, hdist⟩⟩

end Partition

end W199

#print axioms W199.reduction'
