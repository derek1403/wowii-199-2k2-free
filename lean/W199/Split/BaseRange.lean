import W199.Split.Forest
import W199.Split.Closure
import W199.Split.BaseBeta

/-!
# Base range (Proposition 4.3): `m ≤ c + 2` gives a clique-ended Hamiltonian path

The closure `H` of a non-traceable `G` has hubs (full rows) and non-hub rows with at most
`m - c ≤ 2` points.  The greedy decomposition of `BaseGreedy` needs at most
`(∑ w2) / 4` hubs (after the exchange of `BaseBeta`), and the weight sum is bounded by
counting, by strict Hall, and in one exceptional configuration (`h = c`, `m = c + 2`, three
points with a private row each) by the distance condition.
-/

namespace W199.Split

open List

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V : Type*} [DecidableEq V] {c : ℤ} {G H : SplitGraph V}

/-- Enough hubs for the weight of the points give a clique-ended Hamiltonian path. -/
theorem trace_of_weight (ne : H.K.Nonempty) (thin : Thin H)
    (hall : ∀ S ⊆ H.I, S.Nonempty →
      S.card + 1 ≤ (H.K.filter fun u => ∃ y ∈ S, H.edge y u = true).card)
    (W : ∑ y ∈ H.I, w2 H y ≤ 4 * (hubS H).card + 1) : KTrace H := by
  obtain ⟨F, ok, cov, acct⟩ := greedy thin
  have hnd := (hubS H).nodup_toList
  have hh : ∀ u ∈ (hubS H).toList, Hub H u := fun u m => mem_hubS.mp (Finset.mem_toList.mp m)
  have len : (hubS H).toList.length = (hubS H).card := Finset.length_toList _
  by_cases hE : F.E = []
  · by_cases hT : F.T = []
    · exact assemble ne ok cov _ hnd hh (fun h => (h hE).elim) (fun _ h => (h hT).elim)
    · rcases beta thin ok cov hE hT hall with h | ⟨F', ok', cov', ne', le', tl⟩
      · exact assemble ne ok cov _ hnd hh (fun h => (h hE).elim)
          (fun _ _ => by rw [len]; exact h)
      · refine assemble ne ok' cov' _ hnd hh (fun _ => ?_) (fun h => (ne' h).elim)
        rw [len]
        simp only [hE, length_nil] at acct
        omega
  · have : 0 < F.E.length := length_pos_iff.mpr hE
    exact assemble ne ok cov _ hnd hh (fun _ => by rw [len]; omega) (fun h => (hE h).elim)

/-- The closure of a graph of the class with `m ≤ c + 2`. -/
structure Clo (G H : SplitGraph V) (c : ℤ) : Prop where
  s : ClassF G c
  ext : ExtendsG G H
  closed : ClosedG H
  hc : 3 ≤ c
  hm : (H.I.card : ℤ) ≤ c + 2

/-- The points without ordinary neighbours. -/
noncomputable def zeroS (H : SplitGraph V) : Finset V :=
  H.I.filter (fun y => (ords H y).card = 0)

namespace Clo

variable (d : Clo G H c)
include d

theorem row {u : V} (uk : u ∈ H.K) (nh : ¬Hub H u) :
    ((H.R u).card : ℤ) + c ≤ H.I.card := by
  have : ∃ y ∈ H.I, H.edge y u ≠ true := by
    by_contra no
    push Not at no
    exact nh ⟨uk, no⟩
  obtain ⟨y, yi, miss⟩ := this
  have h := d.closed y yi u uk miss
  rw [deg_card, row_card] at h
  have dg := d.ext.deg_bound d.s.deg y yi
  change ((H.N y).card : ℤ) + ((H.R u).card : ℤ) ≤ (H.I.card : ℤ) at h
  omega

theorem thin : Thin H := by
  intro u uk nh a ai b bi e ei ea eb ee
  by_contra no
  push Not at no
  have sub : ({a, b, e} : Finset V) ⊆ H.R u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [SplitGraph.R, Finset.mem_filter]
    rcases hz with rfl | rfl | rfl
    · exact ⟨ai, ea⟩
    · exact ⟨bi, eb⟩
    · exact ⟨ei, ee⟩
  have c3 : ({a, b, e} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, e, no.1, no.2.1, no.2.2, rfl⟩
  have := Finset.card_le_card sub
  have := d.row uk nh
  have := d.hm
  omega

theorem hall : ∀ S ⊆ H.I, S.Nonempty →
    S.card + 1 ≤ (H.K.filter fun u => ∃ y ∈ S, H.edge y u = true).card :=
  d.ext.hall d.s.hall

theorem ord_lower {y : V} (yi : y ∈ H.I) :
    c ≤ ((hubS H).card : ℤ) + (ords H y).card := by
  have dg := d.ext.deg_bound d.s.deg y yi
  have sub : H.N y ⊆ hubS H ∪ ords H y := by
    intro u hu
    simp only [SplitGraph.N, Finset.mem_filter] at hu
    by_cases hb : Hub H u
    · exact Finset.mem_union_left _ (mem_hubS.mpr hb)
    · exact Finset.mem_union_right _ (mem_ords.mpr ⟨hu.1, hu.2, hb⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

/-- A point with the least possible number of ordinary neighbours sees all hubs in `G`. -/
theorem g_hubs {y : V} (yi : y ∈ H.I)
    (le : ((ords H y).card : ℤ) + (hubS H).card ≤ c) : ∀ u ∈ hubS H, G.edge y u = true := by
  classical
  have yg : y ∈ G.I := by rw [← d.ext.2.1]; exact yi
  have dg := d.s.deg y yg
  have sub : G.N y ⊆ (hubS H ∩ G.N y) ∪ ords H y := by
    intro u hu
    have hu' := hu
    simp only [SplitGraph.N, Finset.mem_filter] at hu
    have uk : u ∈ H.K := by rw [d.ext.1]; exact hu.1
    by_cases hb : Hub H u
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mem_hubS.mpr hb, hu'⟩)
    · exact Finset.mem_union_right _ (mem_ords.mpr ⟨uk, d.ext.2.2 y u hu.2, hb⟩)
  have c1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have eq : hubS H ∩ G.N y = hubS H :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  intro u hu
  rw [← eq] at hu
  have := (Finset.mem_inter.mp hu).2
  simp only [SplitGraph.N, Finset.mem_filter] at this
  exact this.2

theorem few (P : Finset V)
    (hP : ∀ y ∈ P, y ∈ H.I ∧ ((ords H y).card : ℤ) + (hubS H).card ≤ c)
    (hne : (hubS H).Nonempty) : (P.card : ℤ) ≤ c + 1 := by
  obtain ⟨u, hu⟩ := hne
  have uk : u ∈ G.K := by rw [← d.ext.1]; exact (mem_hubS.mp hu).1
  refine le_trans ?_ (d.s.row u uk)
  have sub : P ⊆ G.R u := by
    intro y hy
    simp only [SplitGraph.R, Finset.mem_filter]
    exact ⟨by rw [← d.ext.2.1]; exact (hP y hy).1, d.g_hubs (hP y hy).1 (hP y hy).2 u hu⟩
  exact_mod_cast Finset.card_le_card sub

theorem zero (ne : (zeroS H).Nonempty) : (zeroS H).card + 1 ≤ (hubS H).card := by
  have h := d.hall (zeroS H) (Finset.filter_subset _ _) ne
  refine h.trans (Finset.card_le_card ?_)
  intro u hu
  obtain ⟨uk, y, yS, e⟩ := Finset.mem_filter.mp hu
  apply mem_hubS.mpr
  by_contra nb
  have m : u ∈ ords H y := mem_ords.mpr ⟨uk, e, nb⟩
  have z := (Finset.mem_filter.mp yS).2
  rw [Finset.card_eq_zero] at z
  rw [z] at m
  simp at m

/-- The exceptional configuration: `c` hubs, `c - 1` points seeing only hubs and three points
with one ordinary neighbour each. -/
theorem not_bad (mI : (H.I.card : ℤ) = c + 2) (hh : ((hubS H).card : ℤ) = c)
    (o1 : ∀ y ∈ H.I, (ords H y).card ≤ 1) (z : ((zeroS H).card : ℤ) = c - 1) : False := by
  classical
  have hc := d.hc
  have eI : H.I = G.I := d.ext.2.1
  have eK : H.K = G.K := d.ext.1
  have zsub : zeroS H ⊆ H.I := Finset.filter_subset _ _
  have zmem : ∀ y, y ∈ zeroS H ↔ y ∈ H.I ∧ (ords H y).card = 0 := fun y => Finset.mem_filter
  have nz : ∀ {y r : V}, r ∈ ords H y → y ∉ zeroS H := by
    intro y r hr m
    have := ((zmem y).mp m).2
    rw [Finset.card_eq_zero] at this
    rw [this] at hr
    simp at hr
  -- the ordinary rows of distinct points are distinct, by strict Hall for `I`
  have distinct : ∀ y ∈ H.I, ∀ w ∈ H.I, y ≠ w → ∀ r, r ∈ ords H y → r ∉ ords H w := by
    intro y yi w wi ne r ry rw'
    have Ine : H.I.Nonempty := ⟨y, yi⟩
    have hl := d.hall H.I (Finset.Subset.refl _) Ine
    let A := (H.I.erase w) \ zeroS H
    have cA : A.card + (zeroS H).card + 1 = H.I.card := by
      have s1 : zeroS H ⊆ H.I.erase w :=
        fun v hv => Finset.mem_erase.mpr ⟨fun e => nz rw' (e ▸ hv), zsub hv⟩
      have a1 := Finset.card_sdiff_of_subset s1
      have a2 := Finset.card_erase_of_mem wi
      have a3 := Finset.card_le_card s1
      have a4 := Finset.card_pos.mpr Ine
      show (H.I.erase w \ zeroS H).card + (zeroS H).card + 1 = H.I.card
      omega
    have cb : (A.biUnion (ords H)).card ≤ A.card * 1 :=
      Finset.card_biUnion_le_card_mul A (ords H) 1
        (fun a ha => o1 a (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ha).1))
    have key := hl.trans ((Finset.card_le_card (t := hubS H ∪ A.biUnion (ords H)) (by
      intro u hu
      obtain ⟨uk, v, vi, e⟩ := Finset.mem_filter.mp hu
      by_cases hb : Hub H u
      · exact Finset.mem_union_left _ (mem_hubS.mpr hb)
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        have uv : u ∈ ords H v := mem_ords.mpr ⟨uk, e, hb⟩
        by_cases vw : v = w
        · subst vw
          have : u = r := Finset.card_le_one.mp (o1 v vi) u uv r rw'
          subst this
          exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne, yi⟩, nz ry⟩, ry⟩
        · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨vw, vi⟩, nz uv⟩, uv⟩)).trans
      (Finset.card_union_le _ _))
    omega
  -- in `G` every hub row is exactly the set of points without ordinary neighbours
  have hubrow : ∀ u ∈ hubS H, G.R u = zeroS H := by
    intro u hu
    have hub := mem_hubS.mp hu
    have uk : u ∈ G.K := by rw [← eK]; exact hub.1
    have zs : zeroS H ⊆ G.R u := by
      intro y hy
      obtain ⟨yi, y0⟩ := (zmem y).mp hy
      simp only [SplitGraph.R, Finset.mem_filter]
      exact ⟨by rw [← eI]; exact yi, d.g_hubs yi (by omega) u hu⟩
    have small : ((G.R u).card : ℤ) + 1 ≤ c := by
      have rowb := d.s.row u uk
      have : ∃ y ∈ H.I, y ∉ G.R u := by
        by_contra no
        push Not at no
        have := Finset.card_le_card (show H.I ⊆ G.R u from no)
        omega
      obtain ⟨y, yi, yn⟩ := this
      have yz : y ∉ zeroS H := fun m => yn (zs m)
      have oy : (ords H y).card = 1 := by
        have := o1 y yi
        have : (ords H y).card ≠ 0 := fun e => yz ((zmem y).mpr ⟨yi, e⟩)
        omega
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp oy
      have rm : r ∈ ords H y := by rw [hr]; simp
      obtain ⟨rk, er, rnh⟩ := mem_ords.mp rm
      have yg : y ∈ G.I := by rw [← eI]; exact yi
      have nyu : G.edge y u ≠ true := fun e =>
        yn (by simp only [SplitGraph.R, Finset.mem_filter]; exact ⟨yg, e⟩)
      have gr : G.edge y r = true := by
        by_contra ngr
        have sub : G.N y ⊆ (hubS H).erase u := by
          intro v hv
          simp only [SplitGraph.N, Finset.mem_filter] at hv
          obtain ⟨vk, ev⟩ := hv
          have vk' : v ∈ H.K := by rw [eK]; exact vk
          have hv' := d.ext.2.2 y v ev
          by_cases hb : Hub H v
          · refine Finset.mem_erase.mpr ⟨?_, mem_hubS.mpr hb⟩
            rintro rfl
            exact nyu ev
          · have : v ∈ ords H y := mem_ords.mpr ⟨vk', hv', hb⟩
            rw [hr, Finset.mem_singleton] at this
            subst this
            exact (ngr ev).elim
        have a1 := Finset.card_le_card sub
        have a2 := Finset.card_erase_of_mem hu
        have a3 := d.s.deg y yg
        have a4 := Finset.card_pos.mpr ⟨u, hu⟩
        omega
      have rgk : r ∈ G.K := by rw [← eK]; exact rk
      have dist := d.s.dist u uk r rgk
      have sub : insert y (G.R u) ⊆ (G.R u \ G.R r) ∪ (G.R r \ G.R u) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨by simp only [SplitGraph.R, Finset.mem_filter]; exact ⟨yg, gr⟩, yn⟩)
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, ?_⟩)
          intro wr
          simp only [SplitGraph.R, Finset.mem_filter] at wr
          have wi : w ∈ H.I := by rw [eI]; exact wr.1
          have : r ∈ ords H w := mem_ords.mpr ⟨rk, d.ext.2.2 w r wr.2, rnh⟩
          by_cases e : y = w
          · subst e
            exact yn hw
          · exact distinct y yi w wi e r rm this
      have a1 := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem yn] at a1
      omega
    exact (Finset.eq_of_subset_of_card_le zs (by omega)).symm
  -- a point outside that set has no hub neighbour in `G`
  have : ∃ y ∈ H.I, y ∉ zeroS H := by
    by_contra no
    push Not at no
    have := Finset.card_le_card (show H.I ⊆ zeroS H from no)
    omega
  obtain ⟨y, yi, yz⟩ := this
  have yg : y ∈ G.I := by rw [← eI]; exact yi
  have sub : G.N y ⊆ ords H y := by
    intro v hv
    simp only [SplitGraph.N, Finset.mem_filter] at hv
    obtain ⟨vk, ev⟩ := hv
    have vk' : v ∈ H.K := by rw [eK]; exact vk
    refine mem_ords.mpr ⟨vk', d.ext.2.2 y v ev, ?_⟩
    intro hb
    apply yz
    rw [← hubrow v (mem_hubS.mpr hb)]
    simp only [SplitGraph.R, Finset.mem_filter]
    exact ⟨yg, ev⟩
  have a1 := Finset.card_le_card sub
  have a2 := d.s.deg y yg
  have a3 := o1 y yi
  omega

/-- The weight bound, or the exceptional configuration. -/
theorem weight : ∑ y ∈ H.I, w2 H y ≤ 4 * (hubS H).card + 1 ∨
    ((H.I.card : ℤ) = c + 2 ∧ ((hubS H).card : ℤ) = c ∧
      (∀ y ∈ H.I, (ords H y).card ≤ 1) ∧ ((zeroS H).card : ℤ) = c - 1) := by
  have hc := d.hc
  have hm := d.hm
  have ol := fun y (yi : y ∈ H.I) => d.ord_lower yi
  have w4 : ∀ y ∈ H.I, w2 H y ≤ 4 := by
    intro y _
    rcases w2_cases H y with h | h | h | h <;> omega
  by_cases mh : H.I.card ≤ (hubS H).card
  · left
    have := Finset.sum_le_card_nsmul H.I (fun y => w2 H y) 4 w4
    simp only [nsmul_eq_mul, Nat.cast_id] at this
    omega
  by_cases c3 : ((hubS H).card : ℤ) + 3 ≤ c
  · left
    have : ∑ y ∈ H.I, w2 H y = 0 := Finset.sum_eq_zero (fun y yi => by
      have := ol y yi
      rcases w2_cases H y with h | h | h | h <;> omega)
    omega
  by_cases c2 : ((hubS H).card : ℤ) + 2 = c
  · left
    have b : ∀ y ∈ H.I, w2 H y ≤ 1 := by
      intro y yi
      have := ol y yi
      rcases w2_cases H y with h | h | h | h <;> omega
    have := Finset.sum_le_card_nsmul H.I (fun y => w2 H y) 1 b
    simp only [nsmul_eq_mul, Nat.cast_id] at this
    omega
  by_cases c1 : ((hubS H).card : ℤ) + 1 = c
  · left
    have b : ∀ y ∈ H.I, w2 H y ≤ 1 + (if (ords H y).card = 1 then 1 else 0) := by
      intro y yi
      have := ol y yi
      rcases w2_cases H y with h | h | h | h <;> split_ifs <;> omega
    have s1 := Finset.sum_le_sum b
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,
      ← Finset.card_filter] at s1
    have p1 := d.few (H.I.filter fun y => (ords H y).card = 1)
      (fun y hy => ⟨(Finset.mem_filter.mp hy).1, by
        have := (Finset.mem_filter.mp hy).2
        omega⟩)
      (Finset.card_pos.mp (by omega))
    omega
  have ch : c ≤ (hubS H).card := by omega
  have b : ∀ y ∈ H.I, w2 H y ≤ 1 + (if (ords H y).card ≤ 1 then 1 else 0) +
      2 * (if (ords H y).card = 0 then 1 else 0) := by
    intro y _
    rcases w2_cases H y with h | h | h | h <;> split_ifs <;> omega
  have s1 := Finset.sum_le_sum b
  simp only [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.card_filter,
    nsmul_eq_mul, Nat.cast_id, mul_one] at s1
  change _ ≤ H.I.card + (H.I.filter fun y => (ords H y).card ≤ 1).card +
    2 * (zeroS H).card at s1
  have pm : (H.I.filter fun y => (ords H y).card ≤ 1).card ≤ H.I.card :=
    Finset.card_filter_le _ _
  have z : (zeroS H).card = 0 ∨ (zeroS H).card + 1 ≤ (hubS H).card := by
    rcases (zeroS H).eq_empty_or_nonempty with e | e
    · left; simp [e]
    · right; exact d.zero e
  by_cases bad : (H.I.filter fun y => (ords H y).card ≤ 1).card = H.I.card ∧
      (zeroS H).card + 3 = H.I.card ∧ (hubS H).card + 2 = H.I.card
  · right
    have pe : (H.I.filter fun y => (ords H y).card ≤ 1) = H.I :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    refine ⟨by omega, by omega, fun y yi => ?_, by omega⟩
    have : y ∈ H.I.filter fun y => (ords H y).card ≤ 1 := by rw [pe]; exact yi
    exact (Finset.mem_filter.mp this).2
  · left
    omega

end Clo

/-- Every graph of the class with at most `c + 2` points has a clique-ended Hamiltonian
path. -/
theorem base_trace (hc : 3 ≤ c) (s : ClassF G c) (hm : num G.I ≤ c + 2) : KTrace G := by
  by_contra nt
  obtain ⟨H, ext, ntH, closed⟩ := close_exists nt
  have d : Clo G H c := ⟨s, ext, closed, hc, by rw [ext.2.1]; exact hm⟩
  apply ntH
  have ne : H.K.Nonempty := by rw [ext.1]; exact s.ne
  rcases d.weight with w | ⟨a, b, c', e⟩
  · exact trace_of_weight ne d.thin d.hall w
  · exact (d.not_bad a b c' e).elim

/-- Proposition 4.3 (base range): a minimal counterexample has `m ≥ c + 3`. -/
theorem base_range' (hc : 3 ≤ c) (mi : Minimal c G) : c + 3 ≤ num G.I := by
  by_contra h
  push Not at h
  exact mi.2.1 (base_trace hc mi.1 (by omega))

end W199.Split

open W199.Split in
#print axioms base_range'
