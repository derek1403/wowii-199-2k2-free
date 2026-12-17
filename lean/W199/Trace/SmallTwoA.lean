import W199.Trace.SmallHub

/-!
# Proposition A.2 for `D_2`: rows with at most two points
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

theorem row3 (h : ClassD G I 2) {z : V} (hz : z ∉ I) : (row G I z).card ≤ 3 :=
  h.num.rowle z hz

/-- A vertex with a point outside a three-point row meets that row twice. -/
theorem two_of_three_out (h : ClassD G I 2) {w z a b c d : V} (hw : w ∉ I) (hz : z ∉ I)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwc : G.Adj w c) (hd : d ∈ I) (hda : d ≠ a)
    (hdb : d ≠ b) (hdc : d ≠ c) (hzd : G.Adj z d) :
    (G.Adj z a ∧ G.Adj z b) ∨ (G.Adj z a ∧ G.Adj z c) ∨ (G.Adj z b ∧ G.Adj z c) := by
  have hwd : ¬G.Adj w d := fun hwd => not_four (row3 h hw) ha hb hc hd hab hac (Ne.symm hda)
    hbc (Ne.symm hdb) (Ne.symm hdc) hwa hwb hwc hwd
  by_cases hza : G.Adj z a
  · by_cases hzb : G.Adj z b
    · exact Or.inl ⟨hza, hzb⟩
    · by_cases hzc : G.Adj z c
      · exact Or.inr (Or.inl ⟨hza, hzc⟩)
      · exact (sd3 h.num hz hw hb hc hd hbc (Ne.symm hdb) (Ne.symm hdc) (by simp [hzb, hwb])
          (by simp [hzc, hwc]) (by simp [hzd, hwd])).elim
  · by_cases hzb : G.Adj z b
    · by_cases hzc : G.Adj z c
      · exact Or.inr (Or.inr ⟨hzb, hzc⟩)
      · exact (sd3 h.num hz hw ha hc hd hac (Ne.symm hda) (Ne.symm hdc) (by simp [hza, hwa])
          (by simp [hzc, hwc]) (by simp [hzd, hwd])).elim
    · exact (sd3 h.num hz hw ha hb hd hab (Ne.symm hda) (Ne.symm hdb) (by simp [hza, hwa])
        (by simp [hzb, hwb]) (by simp [hzd, hwd])).elim

/-- A vertex with two points meets every three-point row twice. -/
theorem two_of_three (h : ClassD G I 2) {w z a b c s1 s2 : V} (hw : w ∉ I) (hz : z ∉ I)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwc : G.Adj w c) (hs1 : s1 ∈ I) (hs2 : s2 ∈ I)
    (h12 : s1 ≠ s2) (h1 : G.Adj z s1) (h2 : G.Adj z s2) :
    (G.Adj z a ∧ G.Adj z b) ∨ (G.Adj z a ∧ G.Adj z c) ∨ (G.Adj z b ∧ G.Adj z c) := by
  by_cases e1 : s1 = a ∨ s1 = b ∨ s1 = c
  · by_cases e2 : s2 = a ∨ s2 = b ∨ s2 = c
    · rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> rw [e1] at h1 h12 <;>
        rw [e2] at h2 h12 <;> first | exact absurd rfl h12 | tauto
    · push Not at e2
      exact two_of_three_out h hw hz ha hb hc hab hac hbc hwa hwb hwc hs2 e2.1 e2.2.1 e2.2.2 h2
  · push Not at e1
    exact two_of_three_out h hw hz ha hb hc hab hac hbc hwa hwb hwc hs1 e1.1 e1.2.1 e1.2.2 h1

/-- Every vertex of `K` meets every three-point row. -/
theorem one_of_three (h : ClassD G I 2) {w z a b c : V} (hw : w ∉ I) (hz : z ∉ I)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwc : G.Adj w c) :
    G.Adj z a ∨ G.Adj z b ∨ G.Adj z c := by
  by_contra hcon
  push Not at hcon
  exact sd3 h.num hz hw ha hb hc hab hac hbc (by simp [hcon.1, hwa]) (by simp [hcon.2.1, hwb])
    (by simp [hcon.2.2, hwc])

/-- Without three-point rows, every vertex of `K` meets every two-point row. -/
theorem one_of_two (h : ClassD G I 2) (hle2 : ∀ z, z ∉ I → (row G I z).card ≤ 2) {w z a b : V}
    (hw : w ∉ I) (hz : z ∉ I) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hwa : G.Adj w a)
    (hwb : G.Adj w b) : G.Adj z a ∨ G.Adj z b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hzs⟩ := exists_adj_point h.hall hz
  have hsa : s ≠ a := by
    rintro rfl
    exact hcon.1 hzs
  have hsb : s ≠ b := by
    rintro rfl
    exact hcon.2 hzs
  have hws : ¬G.Adj w s := fun hws =>
    not_three (hle2 w hw) ha hb hs hab (Ne.symm hsa) (Ne.symm hsb) hwa hwb hws
  exact sd3 h.num hz hw ha hb hs hab (Ne.symm hsa) (Ne.symm hsb) (by simp [hcon.1, hwa])
    (by simp [hcon.2, hwb]) (by simp [hzs, hws])

/-- All rows are singletons. -/
theorem case_singles [Nonempty V] (h : ClassD G I 2)
    (h1 : ∀ z, z ∉ I → (row G I z).card ≤ 1) : Traceable G := by
  have hD : ∀ d ∈ I, d ∈ I ∧ d ∉ ([] : List (List V)).flatten ∧ ∃ u u', u ≠ u' ∧ u ∉ I ∧
      u' ∉ I ∧ G.Adj d u ∧ G.Adj d u' ∧ u ∉ ([] : List (List V)).flatten ∧
      u' ∉ ([] : List (List V)).flatten ∧ (∀ d' ∈ I, G.Adj d' u → d' = d) ∧
      (∀ d' ∈ I, G.Adj d' u' → d' = d) := by
    intro d hd
    obtain ⟨u, u', hne, hu, hu', hdu, hdu'⟩ := two_nbrs h.indep hd (h.num.deg d hd)
    have priv : ∀ v, v ∉ I → G.Adj d v → ∀ d' ∈ I, G.Adj d' v → d' = d := by
      intro v hv hdv d' hd' hd'v
      exact Finset.card_le_one.1 (h1 v hv) d' (mem_row.2 ⟨hd', hd'v.symm⟩) d
        (mem_row.2 ⟨hd, hdv.symm⟩)
    exact ⟨hd, by simp, u, u', hne, hu, hu', hdu, hdu', by simp, by simp, priv u hu hdu,
      priv u' hu' hdu'⟩
  obtain ⟨C, hC, -, hall, -⟩ := (fam_nil (G := G) (I := I)).petals I hD
  exact (kHam_of_fam h.indep h.hall h.nested hC hall).traceable

/-- Three two-point rows forming a triangle. -/
theorem triangle [Nonempty V] (h : ClassD G I 2) (hle2 : ∀ z, z ∉ I → (row G I z).card ≤ 2)
    {a b c w z z' : V} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hw : w ∉ I) (hz : z ∉ I) (hz' : z' ∉ I) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hza : G.Adj z a) (hzc : G.Adj z c) (hz'b : G.Adj z' b) (hz'c : G.Adj z' c) :
    Traceable G := by
  have hwc : ¬G.Adj w c := fun hh => not_three (hle2 w hw) ha hb hc hab hac hbc hwa hwb hh
  have hzb : ¬G.Adj z b := fun hh => not_three (hle2 z hz) ha hb hc hab hac hbc hza hh hzc
  have hz'a : ¬G.Adj z' a := fun hh => not_three (hle2 z' hz') ha hb hc hab hac hbc hh hz'b hz'c
  have m1 : ∀ u, u ∉ I → G.Adj u a ∨ G.Adj u b := fun u hu =>
    one_of_two h hle2 hw hu ha hb hab hwa hwb
  have m2 : ∀ u, u ∉ I → G.Adj u a ∨ G.Adj u c := fun u hu =>
    one_of_two h hle2 hz hu ha hc hac hza hzc
  have m3 : ∀ u, u ∉ I → G.Adj u b ∨ G.Adj u c := fun u hu =>
    one_of_two h hle2 hz' hu hb hc hbc hz'b hz'c
  have hI3 : ∀ y ∈ I, y = a ∨ y = b ∨ y = c := by
    intro y hy
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hyu⟩ := one_nbr h.indep hy (by have := h.num.deg y hy; omega)
    have hyu' := hyu.symm
    have n1 : ¬(G.Adj u a ∧ G.Adj u b) := fun hh => not_three (hle2 u hu) ha hb hy hab
      (Ne.symm hcon.1) (Ne.symm hcon.2.1) hh.1 hh.2 hyu'
    have n2 : ¬(G.Adj u a ∧ G.Adj u c) := fun hh => not_three (hle2 u hu) ha hc hy hac
      (Ne.symm hcon.1) (Ne.symm hcon.2.2) hh.1 hh.2 hyu'
    have n3 : ¬(G.Adj u b ∧ G.Adj u c) := fun hh => not_three (hle2 u hu) hb hc hy hbc
      (Ne.symm hcon.2.1) (Ne.symm hcon.2.2) hh.1 hh.2 hyu'
    have := m1 u hu
    have := m2 u hu
    have := m3 u hu
    tauto
  have hcov : ∀ (l : List V), a ∈ l → b ∈ l → c ∈ l → ∀ y ∈ I, y ∈ [l].flatten := by
    intro l h1 h2 h3 y hy
    rcases hI3 y hy with e | e | e <;> rw [e] <;> simpa
  by_cases hE : ∃ E, E ∉ I ∧ E ≠ w ∧ E ≠ z ∧ E ≠ z'
  · obtain ⟨E, hE, hEw, hEz, hEz'⟩ := hE
    have e1 := m1 E hE
    have e2 := m2 E hE
    have e3 := m3 E hE
    have e4 : (G.Adj E a ∧ G.Adj E b) ∨ (G.Adj E a ∧ G.Adj E c) ∨ (G.Adj E b ∧ G.Adj E c) := by
      tauto
    rcases e4 with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact (kHam_of_fam h.indep h.hall h.nested (C := [[E, a, z, c, z', b, w]])
        (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, w, by simp, hw⟩ (by nodup_tac))
        (hcov _ (by simp) (by simp) (by simp))).traceable
    · exact (kHam_of_fam h.indep h.hall h.nested (C := [[E, a, w, b, z', c, z]])
        (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, z, by simp, hz⟩ (by nodup_tac))
        (hcov _ (by simp) (by simp) (by simp))).traceable
    · exact (kHam_of_fam h.indep h.hall h.nested (C := [[E, b, w, a, z, c, z']])
        (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, z', by simp, hz'⟩ (by nodup_tac))
        (hcov _ (by simp) (by simp) (by simp))).traceable
  · push Not at hE
    refine traceable_of_list (l := [a, w, b, z', c, z]) (by chain_tac) (by nodup_tac) ?_
      (by simp)
    intro v
    by_cases hv : v ∈ I
    · rcases hI3 v hv with e | e | e <;> rw [e] <;> simp
    · by_cases hvw : v = w
      · simp [hvw]
      · by_cases hvz : v = z
        · simp [hvz]
        · simp [hE v hv hvw hvz]

/-- All rows contain `a`: a star of two-point rows. -/
theorem star [Nonempty V] (h : ClassD G I 2) (hle2 : ∀ z, z ∉ I → (row G I z).card ≤ 2)
    {a b c : V} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hall : ∀ z, z ∉ I → G.Adj z a) : Traceable G := by
  have priv : ∀ v, v ∉ I → ∀ e ∈ I, ∀ e' ∈ I, e ≠ a → e' ≠ a → G.Adj v e → G.Adj v e' →
      e' = e := by
    intro v hv e he e' he' hea he'a hve hve'
    by_contra hne
    exact not_three (hle2 v hv) ha he he' (Ne.symm hea) (Ne.symm he'a) (Ne.symm hne) (hall v hv)
      hve hve'
  obtain ⟨u1, u1', hne1, hu1, hu1', hb1, hb1'⟩ := two_nbrs h.indep hb (h.num.deg b hb)
  obtain ⟨u2, u2', hne2, hu2, hu2', hc2, hc2'⟩ := two_nbrs h.indep hc (h.num.deg c hc)
  have a1 := hall u1 hu1
  have a1' := hall u1' hu1'
  have a2 := hall u2 hu2
  have a2' := hall u2' hu2'
  have hu1b := hb1.symm
  have hu1'b := hb1'.symm
  have hu2c := hc2.symm
  have hu2'c := hc2'.symm
  have n1 : ¬G.Adj u1 c := fun hh => hbc (priv u1 hu1 c hc b hb (Ne.symm hac) (Ne.symm hab) hh hu1b)
  have n1' : ¬G.Adj u1' c := fun hh =>
    hbc (priv u1' hu1' c hc b hb (Ne.symm hac) (Ne.symm hab) hh hu1'b)
  have hC0 : PathFam G I [[u1, b, u1', a, u2, c, u2']] :=
    fam_one (by chain_tac) ⟨⟨u1, by simp, hu1⟩, u2', by simp, hu2'⟩ (by nodup_tac)
  have hD : ∀ d ∈ I.filter (fun y => y ≠ a ∧ y ≠ b ∧ y ≠ c), d ∈ I ∧
      d ∉ [[u1, b, u1', a, u2, c, u2']].flatten ∧ ∃ u u', u ≠ u' ∧ u ∉ I ∧
      u' ∉ I ∧ G.Adj d u ∧ G.Adj d u' ∧ u ∉ [[u1, b, u1', a, u2, c, u2']].flatten ∧
      u' ∉ [[u1, b, u1', a, u2, c, u2']].flatten ∧
      (∀ d' ∈ I.filter (fun y => y ≠ a ∧ y ≠ b ∧ y ≠ c), G.Adj d' u → d' = d) ∧
      (∀ d' ∈ I.filter (fun y => y ≠ a ∧ y ≠ b ∧ y ≠ c), G.Adj d' u' → d' = d) := by
    intro d hd
    obtain ⟨hdI, hda, hdb, hdc⟩ := Finset.mem_filter.1 hd
    obtain ⟨v, v', hne, hv, hv', hdv, hdv'⟩ := two_nbrs h.indep hdI (h.num.deg d hdI)
    have hvd := hdv.symm
    have hv'd := hdv'.symm
    have k1 : ¬G.Adj u1 d := fun hh => hdb (priv u1 hu1 b hb d hdI (Ne.symm hab) hda hu1b hh)
    have k1' : ¬G.Adj u1' d := fun hh =>
      hdb (priv u1' hu1' b hb d hdI (Ne.symm hab) hda hu1'b hh)
    have k2 : ¬G.Adj u2 d := fun hh => hdc (priv u2 hu2 c hc d hdI (Ne.symm hac) hda hu2c hh)
    have k2' : ¬G.Adj u2' d := fun hh =>
      hdc (priv u2' hu2' c hc d hdI (Ne.symm hac) hda hu2'c hh)
    refine ⟨hdI, by nodup_tac, v, v', hne, hv, hv', hdv, hdv', by nodup_tac, by nodup_tac, ?_, ?_⟩
    · intro d' hd' hd'v
      obtain ⟨hd'I, hd'a, -, -⟩ := Finset.mem_filter.1 hd'
      exact priv v hv d hdI d' hd'I hda hd'a hvd hd'v.symm
    · intro d' hd' hd'v
      obtain ⟨hd'I, hd'a, -, -⟩ := Finset.mem_filter.1 hd'
      exact priv v' hv' d hdI d' hd'I hda hd'a hv'd hd'v.symm
  obtain ⟨C, hC, hsub, hall', -⟩ := hC0.petals _ hD
  refine (kHam_of_fam h.indep h.hall h.nested hC ?_).traceable
  intro y hy
  by_cases hyD : y ≠ a ∧ y ≠ b ∧ y ≠ c
  · exact hall' y (Finset.mem_filter.2 ⟨hy, hyD⟩)
  · refine hsub y ?_
    have : y = a ∨ y = b ∨ y = c := by tauto
    rcases this with e | e | e <;> rw [e] <;> simp

/-- Two different two-point rows through `a`. -/
theorem two_pairs [Nonempty V] (h : ClassD G I 2) (hle2 : ∀ z, z ∉ I → (row G I z).card ≤ 2)
    {a b c w z : V} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hw : w ∉ I) (hz : z ∉ I) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hza : G.Adj z a) (hzc : G.Adj z c) : Traceable G := by
  by_cases hav : ∃ z', z' ∉ I ∧ ¬G.Adj z' a
  · obtain ⟨z', hz', hz'a⟩ := hav
    have e1 := one_of_two h hle2 hw hz' ha hb hab hwa hwb
    have e2 := one_of_two h hle2 hz hz' ha hc hac hza hzc
    exact triangle h hle2 ha hb hc hab hac hbc hw hz hz' hwa hwb hza hzc (by tauto) (by tauto)
  · push Not at hav
    exact star h hle2 ha hb hc hab hac hbc hav

/-- No three-point row, and some two-point row. -/
theorem case_pair [Nonempty V] (h : ClassD G I 2) (hle2 : ∀ z, z ∉ I → (row G I z).card ≤ 2)
    {a b w : V} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hw : w ∉ I) (hwa : G.Adj w a)
    (hwb : G.Adj w b) : Traceable G := by
  by_cases hout : ∃ z c, z ∉ I ∧ c ∈ I ∧ c ≠ a ∧ c ≠ b ∧ G.Adj z c
  · obtain ⟨z, c, hz, hc, hca, hcb, hzc⟩ := hout
    rcases one_of_two h hle2 hw hz ha hb hab hwa hwb with hza | hzb
    · exact two_pairs h hle2 ha hb hc hab (Ne.symm hca) (Ne.symm hcb) hw hz hwa hwb hza hzc
    · exact two_pairs h hle2 hb ha hc hab.symm (Ne.symm hcb) (Ne.symm hca) hw hz hwb hwa hzb hzc
  · push Not at hout
    refine hub2 h.indep h.hall h.nested ha hb hab hw hwa hwb ?_
    intro y hy
    obtain ⟨u, hu, hyu⟩ := one_nbr h.indep hy (by have := h.num.deg y hy; omega)
    by_contra hcon
    push Not at hcon
    exact hout u y hu hy hcon.1 hcon.2 hyu.symm

end W199
