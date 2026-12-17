import W199.Trace.SmallTwoA

/-!
# Proposition A.2 for `D_2`: exactly three points
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}

/-- Three points, a hub `w`, and rows `{p, q}` and `{q, r}`. -/
theorem t1b [Nonempty V] (h : ClassD G I 2) {p q r w z u : V} (hp : p ∈ I) (hq : q ∈ I)
    (hr : r ∈ I) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hw : w ∉ I) (hz : z ∉ I)
    (hu : u ∉ I) (hI3 : ∀ y ∈ I, y = p ∨ y = q ∨ y = r) (hwp : G.Adj w p) (hwq : G.Adj w q)
    (hwr : G.Adj w r) (hzp : G.Adj z p) (hzq : G.Adj z q) (hzr : ¬G.Adj z r)
    (huq : G.Adj u q) (hur : G.Adj u r) (hup : ¬G.Adj u p) : Traceable G := by
  by_cases h3 : ∃ z3, z3 ∉ I ∧ ¬G.Adj z3 q
  · obtain ⟨z3, hz3, hz3q⟩ := h3
    have hz3p : G.Adj z3 p := by
      by_contra hz3p
      obtain ⟨s, hs, hz3s⟩ := exists_adj_point h.hall hz3
      have hz3r : G.Adj z3 r := by
        rcases hI3 s hs with e | e | e <;> rw [e] at hz3s
        exacts [absurd hz3s hz3p, absurd hz3s hz3q, hz3s]
      exact sd3 h.num hz3 hz hp hq hr hpq hpr hqr (by simp [hz3p, hzp]) (by simp [hz3q, hzq])
        (by simp [hz3r, hzr])
    have hz3r : G.Adj z3 r := by
      by_contra hz3r
      exact sd3 h.num hz3 hu hp hq hr hpq hpr hqr (by simp [hz3p, hup]) (by simp [hz3q, huq])
        (by simp [hz3r, hur])
    refine (kHam_of_fam h.indep h.hall h.nested (C := [[z, p, z3, r, u, q, w]])
      (fam_one (by chain_tac) ⟨⟨z, by simp, hz⟩, w, by simp, hw⟩ (by nodup_tac)) ?_).traceable
    intro y hy
    rcases hI3 y hy with e | e | e <;> rw [e] <;> simp
  · push Not at h3
    refine traceable_of_univ h.indep h.hall h.nested hq (fun v hv => (h3 v hv).symm)
      (C := [[z, p, w, r, u]])
      (fam_one (by chain_tac) ⟨⟨z, by simp, hz⟩, u, by simp, hu⟩ (by nodup_tac))
      (by nodup_tac) ?_
    intro y hy hyq
    rcases hI3 y hy with e | e | e
    · rw [e]; simp
    · exact absurd e hyq
    · rw [e]; simp

/-- Three points with private rows, one hub and one further vertex. -/
theorem d5 [Nonempty V] (h : ClassD G I 2) {p q r w zp zq zr E : V} (hp : p ∈ I) (hq : q ∈ I)
    (hr : r ∈ I) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hI3 : ∀ y ∈ I, y = p ∨ y = q ∨ y = r) (hw : w ∉ I) (hzp : zp ∉ I) (hzq : zq ∉ I)
    (hzr : zr ∉ I) (hE : E ∉ I) (hwq : G.Adj w q) (hwr : G.Adj w r) (hzpp : G.Adj zp p)
    (hzqq : G.Adj zq q) (hzrr : G.Adj zr r) (hEp : G.Adj E p) (n1 : ¬G.Adj zq p)
    (n2 : ¬G.Adj zr p) (n3 : ¬G.Adj zr q) (e1 : zp ≠ w) (e2 : zq ≠ w) (e3 : zr ≠ w)
    (e4 : E ≠ w) (e5 : E ≠ zp) (e6 : E ≠ zq) (e7 : E ≠ zr) : Traceable G := by
  refine (kHam_of_fam h.indep h.hall h.nested (C := [[zp, p, E], [zq, q, w, r, zr]])
    (fam_two (by chain_tac) (by chain_tac) ⟨⟨zp, by simp, hzp⟩, E, by simp, hE⟩
      ⟨⟨zq, by simp, hzq⟩, zr, by simp, hzr⟩ (by nodup_tac)) ?_).traceable
  intro y hy
  rcases hI3 y hy with e | e | e <;> rw [e] <;> simp

/-- All rows lie in a three-point row. -/
theorem t1 [Nonempty V] (h : ClassD G I 2) {a b c w : V} (ha : a ∈ I) (hb : b ∈ I)
    (hc : c ∈ I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hw : w ∉ I) (hwa : G.Adj w a)
    (hwb : G.Adj w b) (hwc : G.Adj w c) (hI3 : ∀ y ∈ I, y = a ∨ y = b ∨ y = c) :
    Traceable G := by
  have all3 : ∀ v, G.Adj v a → G.Adj v b → G.Adj v c → ∀ y ∈ I, G.Adj v y := by
    intro v h1 h2 h3 y hy
    rcases hI3 y hy with e | e | e <;> rw [e] <;> assumption
  have hwall := all3 w hwa hwb hwc
  by_cases h2 : ∃ w2, w2 ∉ I ∧ w2 ≠ w ∧ G.Adj w2 a ∧ G.Adj w2 b ∧ G.Adj w2 c
  · obtain ⟨w2, hw2, hne, h2a, h2b, h2c⟩ := h2
    exact hub3 h.indep h.hall h.nested ha hb hc hab hac hbc hw hw2 (Ne.symm hne) hwall
      (all3 w2 h2a h2b h2c) hI3
  · push Not at h2
    have huniq : ∀ v, v ∉ I → v ≠ w → ¬(G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) :=
      fun v hv hvw hh => h2 v hv hvw hh.1 hh.2.1 hh.2.2
    by_cases hp : ∃ z, z ∉ I ∧ z ≠ w ∧
        ((G.Adj z a ∧ G.Adj z b) ∨ (G.Adj z a ∧ G.Adj z c) ∨ (G.Adj z b ∧ G.Adj z c))
    · obtain ⟨z, hz, hzw, hz2⟩ := hp
      have pair : ∀ p q r, p ∈ I → q ∈ I → r ∈ I → p ≠ q → p ≠ r → q ≠ r →
          (∀ y ∈ I, y = p ∨ y = q ∨ y = r) → G.Adj z p → G.Adj z q → ¬G.Adj z r →
          (∀ v, v ∉ I → v ≠ w → ¬(G.Adj v p ∧ G.Adj v q ∧ G.Adj v r)) → Traceable G := by
        intro p q r hp hq hr hpq hpr hqr hI3' hzp hzq hzr huq'
        obtain ⟨u, huw, hu, hru⟩ := other_nbr h.indep hr (h.num.deg r hr) w
        have hur := hru.symm
        by_cases hup : G.Adj u p
        · have huq : ¬G.Adj u q := fun hh => huq' u hu huw ⟨hup, hh, hur⟩
          exact t1b h hq hp hr hpq.symm hqr hpr hw hz hu
            (fun y hy => by have := hI3' y hy; tauto) (hwall q hq) (hwall p hp) (hwall r hr)
            hzq hzp hzr hup hur huq
        · have huq : G.Adj u q := by
            by_contra huq
            exact sd3 h.num hu hz hp hq hr hpq hpr hqr (by simp [hup, hzp]) (by simp [huq, hzq])
              (by simp [hur, hzr])
          exact t1b h hp hq hr hpq hpr hqr hw hz hu hI3' (hwall p hp) (hwall q hq) (hwall r hr)
            hzp hzq hzr huq hur hup
      rcases hz2 with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact pair a b c ha hb hc hab hac hbc hI3 f1 f2
          (fun f3 => huniq z hz hzw ⟨f1, f2, f3⟩) huniq
      · exact pair a c b ha hc hb hac hab hbc.symm (fun y hy => by have := hI3 y hy; tauto) f1 f2
          (fun f3 => huniq z hz hzw ⟨f1, f3, f2⟩)
          (fun v hv hvw hh => huniq v hv hvw ⟨hh.1, hh.2.2, hh.2.1⟩)
      · exact pair b c a hb hc ha hbc hab.symm hac.symm
          (fun y hy => by have := hI3 y hy; tauto) f1 f2
          (fun f3 => huniq z hz hzw ⟨f3, f1, f2⟩)
          (fun v hv hvw hh => huniq v hv hvw ⟨hh.2.2, hh.1, hh.2.1⟩)
    · push Not at hp
      have single : ∀ v, v ∉ I → v ≠ w → ∀ s ∈ I, G.Adj v s → ∀ y ∈ I, G.Adj v y → y = s := by
        intro v hv hvw s hs hvs y hy hvy
        by_contra hys
        have hnp := hp v hv hvw
        rcases hI3 s hs with e | e | e <;> rcases hI3 y hy with e' | e' | e' <;>
          rw [e] at hvs hys <;> rw [e'] at hvy hys <;> first | exact hys rfl | tauto
      have ex : ∀ s ∈ I, ∃ zs, zs ∉ I ∧ zs ≠ w ∧ G.Adj zs s ∧ ∀ y ∈ I, G.Adj zs y → y = s := by
        intro s hs
        obtain ⟨u, huw, hu, hsu⟩ := other_nbr h.indep hs (h.num.deg s hs) w
        exact ⟨u, hu, huw, hsu.symm, single u hu huw s hs hsu.symm⟩
      obtain ⟨za, hza, hzaw, hzaa, sa⟩ := ex a ha
      obtain ⟨zb, hzb, hzbw, hzbb, sb⟩ := ex b hb
      obtain ⟨zc, hzc, hzcw, hzcc, sc⟩ := ex c hc
      have nab : ¬G.Adj za b := fun hh => hab (sa b hb hh).symm
      have nac : ¬G.Adj za c := fun hh => hac (sa c hc hh).symm
      have nba : ¬G.Adj zb a := fun hh => hab (sb a ha hh)
      have nbc : ¬G.Adj zb c := fun hh => hbc (sb c hc hh).symm
      have nca : ¬G.Adj zc a := fun hh => hac (sc a ha hh)
      have ncb : ¬G.Adj zc b := fun hh => hbc (sc b hb hh)
      by_cases hE : ∃ E, E ∉ I ∧ E ≠ w ∧ E ≠ za ∧ E ≠ zb ∧ E ≠ zc
      · obtain ⟨E, hE, hEw, hEa, hEb, hEc⟩ := hE
        obtain ⟨s, hs, hEs⟩ := exists_adj_point h.hall hE
        rcases hI3 s hs with e | e | e <;> rw [e] at hEs
        · exact d5 h ha hb hc hab hac hbc hI3 hw hza hzb hzc hE hwb hwc hzaa hzbb hzcc hEs
            nba nca ncb hzaw hzbw hzcw hEw hEa hEb hEc
        · exact d5 h hb ha hc hab.symm hbc hac (fun y hy => by have := hI3 y hy; tauto) hw hzb
            hza hzc hE hwa hwc hzbb hzaa hzcc hEs nab ncb nca hzbw hzaw hzcw hEw hEb hEa hEc
        · exact d5 h hc ha hb hac.symm hbc.symm hab (fun y hy => by have := hI3 y hy; tauto) hw
            hzc hza hzb hE hwa hwb hzcc hzaa hzbb hEs nac nbc nba hzcw hzaw hzbw hEw hEc hEa hEb
      · push Not at hE
        have hbcadj : G.Adj zb zc := adj_of_incomp h.nested hzb hzc hb hc hzbb ncb hzcc nbc
        refine traceable_of_list (l := [za, a, w, b, zb, zc, c]) (by chain_tac) (by nodup_tac) ?_
          (by simp)
        intro v
        by_cases hv : v ∈ I
        · rcases hI3 v hv with e | e | e <;> rw [e] <;> simp
        · by_cases hvw : v = w
          · simp [hvw]
          · by_cases hva : v = za
            · simp [hva]
            · by_cases hvb : v = zb
              · simp [hvb]
              · simp [hE v hv hvw hva hvb]

end W199
