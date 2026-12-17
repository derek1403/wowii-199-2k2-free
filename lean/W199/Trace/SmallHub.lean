import W199.Trace.SmallBase

/-!
# Proposition A.2: few points and many hubs; the class `D_1`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

theorem link_of_last {Q : List V} {b x : V} (hb : Q.getLast? = some b) (h : G.Adj b x) :
    ∀ e ∈ Q.getLast?, G.Adj e x := by
  intro e he
  rw [hb] at he
  cases he
  exact h

theorem other_two {a b c p : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ I)
    (hb : b ∈ I) (hc : c ∈ I) (hI3 : ∀ y ∈ I, y = a ∨ y = b ∨ y = c) (hp : p ∈ I) :
    ∃ q r, q ∈ I ∧ r ∈ I ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∀ y ∈ I, y = p ∨ y = q ∨ y = r := by
  rcases hI3 p hp with h | h | h
  · rw [h]; exact ⟨b, c, hb, hc, hab, hac, hbc, hI3⟩
  · rw [h]; exact ⟨a, c, ha, hc, hab.symm, hbc, hac, fun y hy => by have := hI3 y hy; tauto⟩
  · rw [h]; exact ⟨a, b, ha, hb, hac.symm, hbc.symm, hab, fun y hy => by have := hI3 y hy; tauto⟩

theorem third_point {a b c p r : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ I)
    (hb : b ∈ I) (hc : c ∈ I) (hI3 : ∀ y ∈ I, y = a ∨ y = b ∨ y = c) (hp : p ∈ I) (hr : r ∈ I)
    (hpr : p ≠ r) : ∃ q, q ∈ I ∧ p ≠ q ∧ q ≠ r ∧ ∀ y ∈ I, y = p ∨ y = q ∨ y = r := by
  obtain ⟨q0, r0, hq0, hr0, h1, h2, h3, h4⟩ := other_two hab hac hbc ha hb hc hI3 hp
  rcases h4 r hr with h | h | h
  · exact absurd h.symm hpr
  · rw [h]; exact ⟨r0, hr0, h2, h3.symm, fun y hy => by have := h4 y hy; tauto⟩
  · rw [h]; exact ⟨q0, hq0, h1, h3, h4⟩

/-- Two points and a common neighbour. -/
theorem hub2 [Nonempty V] (hI : Indep G I) (hH : HallK G I) (hN : Nested G I) {a b w : V}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hw : w ∉ I) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hI2 : ∀ y ∈ I, y = a ∨ y = b) : Traceable G := by
  by_cases hf : ∃ u v, u ∉ I ∧ v ∉ I ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.Adj u a ∧ G.Adj v b
  · obtain ⟨u, v, hu, hv, huv, huw, hvw, hua, hvb⟩ := hf
    refine (kHam_of_fam hI hH hN (C := [[u, a, w, b, v]]) (fam_one (by chain_tac)
      ⟨⟨u, by simp, hu⟩, v, by simp, hv⟩ (by nodup_tac)) ?_).traceable
    intro y hy
    rcases hI2 y hy with rfl | rfl <;> simp
  · push Not at hf
    by_cases hE : ∃ E, E ∉ I ∧ E ≠ w
    · obtain ⟨E, hE, hEw⟩ := hE
      have tail : ∀ p q : V, p ∈ I → q ∈ I → p ≠ q → G.Adj w p → G.Adj w q →
          (∀ y ∈ I, y = p ∨ y = q) → G.Adj E p →
          (∀ u v, u ∉ I → v ∉ I → u ≠ v → u ≠ w → v ≠ w → G.Adj u p → ¬G.Adj v q) →
          Traceable G := by
        intro p q hp hq hpq hwp hwq hI2 hEp hf1
        have hp_all : ∀ v, v ∉ I → v ≠ w → G.Adj v p := by
          intro v hv hvw
          by_cases hvE : v = E
          · rw [hvE]; exact hEp
          · obtain ⟨s, hs, hvs⟩ := exists_adj_point hH hv
            rcases hI2 s hs with h | h
            · rw [← h]; exact hvs
            · rw [h] at hvs
              exact absurd hvs (hf1 E v hE hv (Ne.symm hvE) hEw hvw hEp)
        have ext : ∀ v, v ∉ [q, w] → v ≠ p → v ∉ I ∧ v ≠ w := by
          intro v hvQ hvp
          have hvq : v ≠ q := fun h => hvQ (by simp [h])
          have hvw : v ≠ w := fun h => hvQ (by simp [h])
          exact ⟨fun h => by rcases hI2 v h with h | h; exacts [hvp h, hvq h], hvw⟩
        have single : ∀ v v', v ∉ I → v' ∉ I → v ≠ w → v' ≠ w → v' ≠ v →
            ∀ y ∈ I, G.Adj v y → y = p := by
          intro v v' hv hv' hvw hv'w hne y hy hvy
          rcases hI2 y hy with h | h
          · exact h
          · rw [h] at hvy
            exact absurd hvy (hf1 v' v hv' hv hne hv'w hvw (hp_all v' hv' hv'w))
        refine traceable_tail (Q := [q, w]) (x := p) (by chain_tac) (by nodup_tac) (by nodup_tac)
          (link_of_last (b := w) (by simp) hwp) ?_
        intro v hvQ hvp
        obtain ⟨hvI, hvw⟩ := ext v hvQ hvp
        refine ⟨(hp_all v hvI hvw).symm, fun v' hv'Q hv'p hne => ?_⟩
        obtain ⟨hv'I, hv'w⟩ := ext v' hv'Q hv'p
        exact adj_of_single hH hvI hv'I (Ne.symm hne) (single v v' hvI hv'I hvw hv'w hne)
          (single v' v hv'I hvI hv'w hvw (Ne.symm hne))
      obtain ⟨p, hp, hEp⟩ := exists_adj_point hH hE
      rcases hI2 p hp with h | h
      · rw [h] at hEp
        exact tail a b ha hb hab hwa hwb hI2 hEp hf
      · rw [h] at hEp
        exact tail b a hb ha hab.symm hwb hwa (fun y hy => (hI2 y hy).symm) hEp
          (fun u v hu hv huv huw hvw hub hva => hf v u hv hu (Ne.symm huv) hvw huw hva hub)
    · push Not at hE
      refine traceable_of_list (l := [a, w, b]) (by chain_tac) (by nodup_tac) ?_ (by simp)
      intro v
      by_cases hv : v ∈ I
      · rcases hI2 v hv with rfl | rfl <;> simp
      · simp [hE v hv]

/-- Three points and two common neighbours. -/
theorem hub3 [Nonempty V] (hI : Indep G I) (hH : HallK G I) (hN : Nested G I)
    {a b c w1 w2 : V} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hw1 : w1 ∉ I) (hw2 : w2 ∉ I) (hw : w1 ≠ w2) (h1 : ∀ y ∈ I, G.Adj w1 y)
    (h2 : ∀ y ∈ I, G.Adj w2 y) (hI3 : ∀ y ∈ I, y = a ∨ y = b ∨ y = c) : Traceable G := by
  by_cases hf : ∃ u v p r, u ∉ I ∧ v ∉ I ∧ u ≠ v ∧ u ≠ w1 ∧ u ≠ w2 ∧ v ≠ w1 ∧ v ≠ w2 ∧ p ∈ I ∧
      r ∈ I ∧ p ≠ r ∧ G.Adj u p ∧ G.Adj v r
  · obtain ⟨u, v, p, r, hu, hv, huv, hu1, hu2, hv1, hv2, hp, hr, hpr, hup, hvr⟩ := hf
    obtain ⟨q, hq, hpq, hqr, hI3'⟩ := third_point hab hac hbc ha hb hc hI3 hp hr hpr
    have e1 := h1 p hp
    have e2 := h1 q hq
    have e3 := h2 q hq
    have e4 := h2 r hr
    refine (kHam_of_fam hI hH hN (C := [[u, p, w1, q, w2, r, v]]) (fam_one (by chain_tac)
      ⟨⟨u, by simp, hu⟩, v, by simp, hv⟩ (by nodup_tac)) ?_).traceable
    intro y hy
    rcases hI3' y hy with rfl | rfl | rfl <;> simp
  · push Not at hf
    by_cases hE : ∃ E, E ∉ I ∧ E ≠ w1 ∧ E ≠ w2
    · obtain ⟨E, hE, hE1, hE2⟩ := hE
      obtain ⟨p, hp, hEp⟩ := exists_adj_point hH hE
      obtain ⟨q, r, hq, hr, hpq, hpr, hqr, hI3'⟩ := other_two hab hac hbc ha hb hc hI3 hp
      have hp_all : ∀ v, v ∉ I → v ≠ w1 → v ≠ w2 → G.Adj v p := by
        intro v hv hv1 hv2
        by_cases hvE : v = E
        · rw [hvE]; exact hEp
        · obtain ⟨s, hs, hvs⟩ := exists_adj_point hH hv
          by_cases hsp : s = p
          · rw [← hsp]; exact hvs
          · exact absurd hvs (hf E v p s hE hv (Ne.symm hvE) hE1 hE2 hv1 hv2 hp hs
              (Ne.symm hsp) hEp)
      have ext : ∀ v, v ∉ [q, w1, r, w2] → v ≠ p → v ∉ I ∧ v ≠ w1 ∧ v ≠ w2 := by
        intro v hvQ hvp
        have hvq : v ≠ q := fun h => hvQ (by simp [h])
        have hvr : v ≠ r := fun h => hvQ (by simp [h])
        have hv1 : v ≠ w1 := fun h => hvQ (by simp [h])
        have hv2 : v ≠ w2 := fun h => hvQ (by simp [h])
        exact ⟨fun h => by rcases hI3' v h with h | h | h; exacts [hvp h, hvq h, hvr h],
          hv1, hv2⟩
      have single : ∀ v v', v ∉ I → v' ∉ I → v ≠ w1 → v ≠ w2 → v' ≠ w1 → v' ≠ w2 → v' ≠ v →
          ∀ y ∈ I, G.Adj v y → y = p := by
        intro v v' hv hv' hv1 hv2 hv'1 hv'2 hne y hy hvy
        by_contra hyp
        exact hf v' v p y hv' hv hne hv'1 hv'2 hv1 hv2 hp hy (Ne.symm hyp)
          (hp_all v' hv' hv'1 hv'2) hvy
      have e1 := h1 q hq
      have e2 := h1 r hr
      have e3 := h2 r hr
      have e4 := h2 p hp
      refine traceable_tail (Q := [q, w1, r, w2]) (x := p) (by chain_tac) (by nodup_tac)
        (by nodup_tac) (link_of_last (b := w2) (by simp) e4) ?_
      intro v hvQ hvp
      obtain ⟨hvI, hv1, hv2⟩ := ext v hvQ hvp
      refine ⟨(hp_all v hvI hv1 hv2).symm, fun v' hv'Q hv'p hne => ?_⟩
      obtain ⟨hv'I, hv'1, hv'2⟩ := ext v' hv'Q hv'p
      exact adj_of_single hH hvI hv'I (Ne.symm hne)
        (single v v' hvI hv'I hv1 hv2 hv'1 hv'2 hne)
        (single v' v hv'I hvI hv'1 hv'2 hv1 hv2 (Ne.symm hne))
    · push Not at hE
      have e1 := h1 a ha
      have e2 := h1 b hb
      have e3 := h2 b hb
      have e4 := h2 c hc
      refine traceable_of_list (l := [a, w1, b, w2, c]) (by chain_tac) (by nodup_tac) ?_
        (by simp)
      intro v
      by_cases hv : v ∈ I
      · rcases hI3 v hv with rfl | rfl | rfl <;> simp
      · by_cases hv1 : v = w1
        · simp [hv1]
        · simp [hE v hv hv1]

/-- The class `D_1`. -/
theorem case_one [Nonempty V] (h : ClassD G I 1) : Traceable G := by
  obtain ⟨hI, hH, hN, hnum⟩ := h
  have rowle : ∀ z, z ∉ I → (row G I z).card ≤ 2 := fun z hz => hnum.rowle z hz
  by_cases hp : ∃ w a b, w ∉ I ∧ a ∈ I ∧ b ∈ I ∧ a ≠ b ∧ G.Adj w a ∧ G.Adj w b
  · obtain ⟨w, a, b, hw, ha, hb, hab, hwa, hwb⟩ := hp
    refine hub2 hI hH hN ha hb hab hw hwa hwb ?_
    intro y hy
    by_contra hy'
    push Not at hy'
    obtain ⟨u, hu, hyu⟩ := one_nbr hI hy (hnum.deg y hy)
    have hwy : ¬G.Adj w y := fun hwy =>
      not_three (rowle w hw) ha hb hy hab (Ne.symm hy'.1) (Ne.symm hy'.2) hwa hwb hwy
    by_cases hua : G.Adj u a
    · have hub : ¬G.Adj u b := fun hub =>
        not_three (rowle u hu) ha hb hy hab (Ne.symm hy'.1) (Ne.symm hy'.2) hua hub hyu.symm
      exact sd2 hnum hu hw hy hb hy'.2 (by simp [hyu.symm, hwy]) (by simp [hub, hwb])
    · exact sd2 hnum hu hw hy ha hy'.1 (by simp [hyu.symm, hwy]) (by simp [hua, hwa])
  · push Not at hp
    obtain ⟨a, ha, z0, hz0, hza⟩ : ∃ a ∈ I, ∃ z0, z0 ∉ I ∧ G.Adj z0 a := by
      obtain ⟨v⟩ := ‹Nonempty V›
      by_cases hv : v ∈ I
      · obtain ⟨u, hu, hvu⟩ := one_nbr hI hv (hnum.deg v hv)
        exact ⟨v, hv, u, hu, hvu.symm⟩
      · obtain ⟨s, hs, hvs⟩ := exists_adj_point hH hv
        exact ⟨s, hs, v, hv, hvs⟩
    have hall : ∀ z, z ∉ I → G.Adj z a ∧ ∀ y ∈ I, G.Adj z y → y = a := by
      intro z hz
      have hza' : G.Adj z a := by
        by_contra hza'
        obtain ⟨s, hs, hzs⟩ := exists_adj_point hH hz
        have hsa : s ≠ a := by
          rintro rfl
          exact hza' hzs
        have h0 : ¬G.Adj z0 s := hp z0 a s hz0 ha hs (Ne.symm hsa) hza
        exact sd2 hnum hz hz0 hs ha hsa (by simp [hzs, h0]) (by simp [hza', hza])
      refine ⟨hza', fun y hy hzy => ?_⟩
      by_contra hne
      exact hp z a y hz ha hy (Ne.symm hne) hza' hzy
    have hIa : ∀ y ∈ I, y = a := by
      intro y hy
      obtain ⟨u, hu, hyu⟩ := one_nbr hI hy (hnum.deg y hy)
      exact (hall u hu).2 y hy hyu.symm
    refine traceable_tail (Q := []) (x := a) List.isChain_nil List.nodup_nil (by simp)
      (by simp) ?_
    intro v _ hva
    have hv : v ∉ I := fun h => hva (hIa v h)
    refine ⟨(hall v hv).1.symm, fun v' _ hv'a hne => ?_⟩
    have hv' : v' ∉ I := fun h => hv'a (hIa v' h)
    exact adj_of_single hH hv hv' (Ne.symm hne) (hall v hv).2 (hall v' hv').2

end W199
