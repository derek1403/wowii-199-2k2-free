import W199.Trace.SmallTwoB

/-!
# Proposition A.2 for `D_2`: two different three-point rows
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace W199

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V}


/-! ## Propositional bookkeeping -/

theorem prop_exactly3 {A B C D : Prop} (m1 : ¬(¬A ∧ ¬B)) (m2 : ¬(¬A ∧ ¬C)) (m3 : ¬(¬A ∧ ¬D))
    (m4 : ¬(¬B ∧ ¬C)) (m5 : ¬(¬B ∧ ¬D)) (m6 : ¬(¬C ∧ ¬D)) (m7 : ¬(A ∧ B ∧ C ∧ D)) :
    (B ∧ C ∧ D) ∨ (A ∧ C ∧ D) ∨ (A ∧ B ∧ D) ∨ (A ∧ B ∧ C) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all

theorem prop_four {A B C D : Prop} (t1 : (B ∧ C) ∨ (B ∧ D) ∨ (C ∧ D))
    (t2 : (A ∧ C) ∨ (A ∧ D) ∨ (C ∧ D)) (t3 : (A ∧ B) ∨ (A ∧ D) ∨ (B ∧ D))
    (n1 : ¬(B ∧ C ∧ D)) (n2 : ¬(A ∧ C ∧ D)) (n3 : ¬(A ∧ B ∧ D)) (n4 : ¬(A ∧ B ∧ C)) : False := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all

theorem prop_two_of {X P Q R : Prop} (o1 : X ∨ P ∨ Q) (o2 : X ∨ P ∨ R) (o3 : X ∨ Q ∨ R)
    (hX : ¬X) : (P ∧ Q) ∨ (P ∧ R) ∨ (Q ∧ R) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp_all

theorem prop_drop {X P Q : Prop} (hX : ¬X) (t : (X ∧ P) ∨ (X ∧ Q) ∨ (P ∧ Q)) : P ∧ Q := by
  rcases t with ⟨f, -⟩ | ⟨f, -⟩ | f
  exacts [absurd f hX, absurd f hX, f]

theorem prop_two_of' {X P Q R : Prop} (t1 : (X ∧ P) ∨ (X ∧ Q) ∨ (P ∧ Q))
    (t2 : (X ∧ P) ∨ (X ∧ R) ∨ (P ∧ R)) (t3 : (X ∧ Q) ∨ (X ∧ R) ∨ (Q ∧ R)) :
    (P ∧ Q) ∨ (P ∧ R) ∨ (Q ∧ R) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp_all

theorem prop_types {A B C D : Prop} (t1 : (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C))
    (t2 : (A ∧ B) ∨ (A ∧ D) ∨ (B ∧ D)) (hnot : ¬(A ∧ B)) :
    (B ∧ C ∧ D) ∨ (A ∧ C ∧ D) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all

/-- All rows with a point outside `{a, b}` contain `a` and `b`. -/
theorem common_pair [Nonempty V] (h : ClassD G I 2) {a b c d : V} (ha : a ∈ I) (hb : b ∈ I)
    (hc : c ∈ I) (hd : d ∈ I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (hcp : ∀ v e, v ∉ I → e ∈ I → e ≠ a → e ≠ b → G.Adj v e → G.Adj v a ∧ G.Adj v b) :
    Traceable G := by
  have priv : ∀ v, v ∉ I → ∀ e ∈ I, ∀ e' ∈ I, e ≠ a → e ≠ b → e' ≠ a → e' ≠ b → G.Adj v e →
      G.Adj v e' → e' = e := by
    intro v hv e he e' he' hea heb he'a he'b hve hve'
    by_contra hne
    obtain ⟨hva, hvb⟩ := hcp v e hv he hea heb hve
    exact not_four (row3 h hv) ha hb he he' hab (Ne.symm hea) (Ne.symm he'a) (Ne.symm heb)
      (Ne.symm he'b) (Ne.symm hne) hva hvb hve hve'
  obtain ⟨u1, u1', hne1, hu1, hu1', hc1, hc1'⟩ := two_nbrs h.indep hc (h.num.deg c hc)
  obtain ⟨u2, u2', hne2, hu2, hu2', hd2, hd2'⟩ := two_nbrs h.indep hd (h.num.deg d hd)
  have hu1c := hc1.symm
  have hu1'c := hc1'.symm
  have hu2d := hd2.symm
  have hu2'd := hd2'.symm
  obtain ⟨a1, b1⟩ := hcp u1 c hu1 hc (Ne.symm hac) (Ne.symm hbc) hu1c
  obtain ⟨a1', b1'⟩ := hcp u1' c hu1' hc (Ne.symm hac) (Ne.symm hbc) hu1'c
  obtain ⟨a2, b2⟩ := hcp u2 d hu2 hd (Ne.symm had) (Ne.symm hbd) hu2d
  obtain ⟨a2', b2'⟩ := hcp u2' d hu2' hd (Ne.symm had) (Ne.symm hbd) hu2'd
  have nn : ∀ u, u ∉ I → ∀ e ∈ I, ∀ e' ∈ I, e ≠ a → e ≠ b → e' ≠ a → e' ≠ b → e' ≠ e →
      G.Adj u e → ¬G.Adj u e' :=
    fun u hu e he e' he' hea heb he'a he'b hne hue hue' =>
      hne (priv u hu e he e' he' hea heb he'a he'b hue hue')
  have n1 : ¬G.Adj u1 d := nn u1 hu1 c hc d hd (Ne.symm hac) (Ne.symm hbc) (Ne.symm had)
    (Ne.symm hbd) (Ne.symm hcd) hu1c
  have n1' : ¬G.Adj u1' d := nn u1' hu1' c hc d hd (Ne.symm hac) (Ne.symm hbc) (Ne.symm had)
    (Ne.symm hbd) (Ne.symm hcd) hu1'c
  by_cases h3 : ∃ e, e ∈ I ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d
  · obtain ⟨e, he, hea, heb, hec, hed⟩ := h3
    obtain ⟨u3, u3', hne3, hu3, hu3', he3, he3'⟩ := two_nbrs h.indep he (h.num.deg e he)
    have hu3e := he3.symm
    have hu3'e := he3'.symm
    obtain ⟨a3, b3⟩ := hcp u3 e hu3 he hea heb hu3e
    obtain ⟨a3', b3'⟩ := hcp u3' e hu3' he hea heb hu3'e
    have m1 : ¬G.Adj u3 c := nn u3 hu3 e he c hc hea heb (Ne.symm hac) (Ne.symm hbc)
      (Ne.symm hec) hu3e
    have m1' : ¬G.Adj u3' c := nn u3' hu3' e he c hc hea heb (Ne.symm hac) (Ne.symm hbc)
      (Ne.symm hec) hu3'e
    have m2 : ¬G.Adj u3 d := nn u3 hu3 e he d hd hea heb (Ne.symm had) (Ne.symm hbd)
      (Ne.symm hed) hu3e
    have m2' : ¬G.Adj u3' d := nn u3' hu3' e he d hd hea heb (Ne.symm had) (Ne.symm hbd)
      (Ne.symm hed) hu3'e
    have hC0 : PathFam G I [[u1, c, u1', a, u2, d, u2', b, u3, e, u3']] :=
      fam_one (by chain_tac) ⟨⟨u1, by simp, hu1⟩, u3', by simp, hu3'⟩ (by nodup_tac)
    have hD : ∀ x ∈ I.filter (fun y => y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ e), x ∈ I ∧
        x ∉ [[u1, c, u1', a, u2, d, u2', b, u3, e, u3']].flatten ∧ ∃ u u', u ≠ u' ∧ u ∉ I ∧
        u' ∉ I ∧ G.Adj x u ∧ G.Adj x u' ∧
        u ∉ [[u1, c, u1', a, u2, d, u2', b, u3, e, u3']].flatten ∧
        u' ∉ [[u1, c, u1', a, u2, d, u2', b, u3, e, u3']].flatten ∧
        (∀ d' ∈ I.filter (fun y => y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ e),
          G.Adj d' u → d' = x) ∧
        (∀ d' ∈ I.filter (fun y => y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ e),
          G.Adj d' u' → d' = x) := by
      intro x hx
      obtain ⟨hxI, hxa, hxb, hxc, hxd, hxe⟩ := Finset.mem_filter.1 hx
      obtain ⟨v, v', hne, hv, hv', hxv, hxv'⟩ := two_nbrs h.indep hxI (h.num.deg x hxI)
      have hvx := hxv.symm
      have hv'x := hxv'.symm
      have k1 : ¬G.Adj u1 x := nn u1 hu1 c hc x hxI (Ne.symm hac) (Ne.symm hbc) hxa hxb hxc hu1c
      have k1' : ¬G.Adj u1' x :=
        nn u1' hu1' c hc x hxI (Ne.symm hac) (Ne.symm hbc) hxa hxb hxc hu1'c
      have k2 : ¬G.Adj u2 x := nn u2 hu2 d hd x hxI (Ne.symm had) (Ne.symm hbd) hxa hxb hxd hu2d
      have k2' : ¬G.Adj u2' x :=
        nn u2' hu2' d hd x hxI (Ne.symm had) (Ne.symm hbd) hxa hxb hxd hu2'd
      have k3 : ¬G.Adj u3 x := nn u3 hu3 e he x hxI hea heb hxa hxb hxe hu3e
      have k3' : ¬G.Adj u3' x := nn u3' hu3' e he x hxI hea heb hxa hxb hxe hu3'e
      refine ⟨hxI, by nodup_tac, v, v', hne, hv, hv', hxv, hxv', by nodup_tac, by nodup_tac,
        ?_, ?_⟩
      · intro d' hd' hd'v
        obtain ⟨hd'I, hd'a, hd'b, -⟩ := Finset.mem_filter.1 hd'
        exact priv v hv x hxI d' hd'I hxa hxb hd'a hd'b hvx hd'v.symm
      · intro d' hd' hd'v
        obtain ⟨hd'I, hd'a, hd'b, -⟩ := Finset.mem_filter.1 hd'
        exact priv v' hv' x hxI d' hd'I hxa hxb hd'a hd'b hv'x hd'v.symm
    obtain ⟨C, hC, hsub, hall', -⟩ := hC0.petals _ hD
    refine (kHam_of_fam h.indep h.hall h.nested hC ?_).traceable
    intro y hy
    by_cases hyD : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ e
    · exact hall' y (Finset.mem_filter.2 ⟨hy, hyD⟩)
    · refine hsub y ?_
      have : y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = e := by
        by_contra hcon
        push Not at hcon
        exact hyD hcon
      rcases this with e' | e' | e' | e' | e' <;> rw [e'] <;> simp
  · push Not at h3
    have hI4 : ∀ y ∈ I, y = a ∨ y = b ∨ y = c ∨ y = d := by
      intro y hy
      by_contra hcon
      push Not at hcon
      exact hcon.2.2.2 (h3 y hy hcon.1 hcon.2.1 hcon.2.2.1)
    by_cases hE : ∃ E, E ∉ I ∧ E ≠ u1 ∧ E ≠ u1' ∧ E ≠ u2 ∧ E ≠ u2'
    · obtain ⟨E, hE, hE1, hE1', hE2, hE2'⟩ := hE
      have hEab : G.Adj E a ∨ G.Adj E b := by
        obtain ⟨s, hs, hEs⟩ := exists_adj_point h.hall hE
        rcases hI4 s hs with e | e | e | e <;> rw [e] at hEs
        · exact Or.inl hEs
        · exact Or.inr hEs
        · exact Or.inl (hcp E c hE hc (Ne.symm hac) (Ne.symm hbc) hEs).1
        · exact Or.inl (hcp E d hE hd (Ne.symm had) (Ne.symm hbd) hEs).1
      rcases hEab with hEa | hEb
      · refine (kHam_of_fam h.indep h.hall h.nested (C := [[E, a, u1, c, u1', b, u2, d, u2']])
          (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, u2', by simp, hu2'⟩ (by nodup_tac))
          ?_).traceable
        intro y hy
        rcases hI4 y hy with e | e | e | e <;> rw [e] <;> simp
      · refine (kHam_of_fam h.indep h.hall h.nested (C := [[E, b, u1, c, u1', a, u2, d, u2']])
          (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, u2', by simp, hu2'⟩ (by nodup_tac))
          ?_).traceable
        intro y hy
        rcases hI4 y hy with e | e | e | e <;> rw [e] <;> simp
    · push Not at hE
      refine traceable_of_list (l := [a, u1, c, u1', b, u2, d, u2']) (by chain_tac)
        (by nodup_tac) ?_ (by simp)
      intro v
      by_cases hv : v ∈ I
      · rcases hI4 v hv with e | e | e | e <;> rw [e] <;> simp
      · by_cases hv1 : v = u1
        · simp [hv1]
        · by_cases hv1' : v = u1'
          · simp [hv1']
          · by_cases hv2 : v = u2
            · simp [hv2]
            · simp [hE v hv hv1 hv1' hv2]

/-- A vertex cannot miss two points when two rows contain both and one more point each. -/
theorem miss_two (h : ClassD G I 2) {s t p q Zp Zq E : V} (hs : s ∈ I) (ht : t ∈ I)
    (hp : p ∈ I) (hq : q ∈ I) (hst : s ≠ t) (hsp : s ≠ p) (hsq : s ≠ q) (htp : t ≠ p)
    (htq : t ≠ q) (hZp : Zp ∉ I) (hZq : Zq ∉ I) (hE : E ∉ I) (ps : G.Adj Zp s)
    (pt : G.Adj Zp t) (pq : G.Adj Zp q) (pp : ¬G.Adj Zp p) (qs : G.Adj Zq s)
    (qt : G.Adj Zq t) (qq : ¬G.Adj Zq q) : ¬(¬G.Adj E s ∧ ¬G.Adj E t) := by
  rintro ⟨hEs, hEt⟩
  by_cases hEp : G.Adj E p
  · exact sd3 h.num hE hZp hs ht hp hst hsp htp (by simp [hEs, ps]) (by simp [hEt, pt])
      (by simp [hEp, pp])
  · by_cases hEq : G.Adj E q
    · exact sd3 h.num hE hZq hs ht hq hst hsq htq (by simp [hEs, qs]) (by simp [hEt, qt])
        (by simp [hEq, qq])
    · exact sd3 h.num hE hZp hs ht hq hst hsq htq (by simp [hEs, ps]) (by simp [hEt, pt])
        (by simp [hEq, pq])

/-- All four three-point rows on four points. -/
theorem four_types [Nonempty V] (h : ClassD G I 2) {a b c d Za Zb Zc Zd : V} (ha : a ∈ I)
    (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hZa : Za ∉ I) (hZb : Zb ∉ I) (hZc : Zc ∉ I)
    (hZd : Zd ∉ I) (ab : G.Adj Za b) (ac : G.Adj Za c) (ad : G.Adj Za d) (ba : G.Adj Zb a)
    (bc : G.Adj Zb c) (bd : G.Adj Zb d) (ca : G.Adj Zc a) (cb : G.Adj Zc b) (cd : G.Adj Zc d)
    (da : G.Adj Zd a) (db : G.Adj Zd b) (dc : G.Adj Zd c) : Traceable G := by
  have aa : ¬G.Adj Za a := fun hh =>
    not_four (row3 h hZa) ha hb hc hd hab hac had hbc hbd hcd hh ab ac ad
  have bb : ¬G.Adj Zb b := fun hh =>
    not_four (row3 h hZb) ha hb hc hd hab hac had hbc hbd hcd ba hh bc bd
  have cc : ¬G.Adj Zc c := fun hh =>
    not_four (row3 h hZc) ha hb hc hd hab hac had hbc hbd hcd ca cb hh cd
  have dd : ¬G.Adj Zd d := fun hh =>
    not_four (row3 h hZd) ha hb hc hd hab hac had hbc hbd hcd da db dc hh
  have hI4 : ∀ y ∈ I, y = a ∨ y = b ∨ y = c ∨ y = d := by
    intro y hy
    by_contra hcon
    push Not at hcon
    obtain ⟨hya, hyb, hyc, hyd⟩ := hcon
    obtain ⟨u, hu, hyu⟩ := one_nbr h.indep hy (by have := h.num.deg y hy; omega)
    have huy := hyu.symm
    have t1 := two_of_three_out h hZa hu hb hc hd hbc hbd hcd ab ac ad hy hyb hyc hyd huy
    have t2 := two_of_three_out h hZb hu ha hc hd hac had hcd ba bc bd hy hya hyc hyd huy
    have t3 := two_of_three_out h hZc hu ha hb hd hab had hbd ca cb cd hy hya hyb hyd huy
    have n1 : ¬(G.Adj u b ∧ G.Adj u c ∧ G.Adj u d) := fun hh => not_four (row3 h hu) hb hc hd hy
      hbc hbd (Ne.symm hyb) hcd (Ne.symm hyc) (Ne.symm hyd) hh.1 hh.2.1 hh.2.2 huy
    have n2 : ¬(G.Adj u a ∧ G.Adj u c ∧ G.Adj u d) := fun hh => not_four (row3 h hu) ha hc hd hy
      hac had (Ne.symm hya) hcd (Ne.symm hyc) (Ne.symm hyd) hh.1 hh.2.1 hh.2.2 huy
    have n3 : ¬(G.Adj u a ∧ G.Adj u b ∧ G.Adj u d) := fun hh => not_four (row3 h hu) ha hb hd hy
      hab had (Ne.symm hya) hbd (Ne.symm hyb) (Ne.symm hyd) hh.1 hh.2.1 hh.2.2 huy
    have n4 : ¬(G.Adj u a ∧ G.Adj u b ∧ G.Adj u c) := fun hh => not_four (row3 h hu) ha hb hc hy
      hab hac (Ne.symm hya) hbc (Ne.symm hyb) (Ne.symm hyc) hh.1 hh.2.1 hh.2.2 huy
    exact prop_four t1 t2 t3 n1 n2 n3 n4
  by_cases hE : ∃ E, E ∉ I ∧ E ≠ Za ∧ E ≠ Zb ∧ E ≠ Zc ∧ E ≠ Zd
  · obtain ⟨E, hE, hEa, hEb, hEc, hEd⟩ := hE
    have m1 := miss_two h ha hb hc hd hab hac had hbc hbd hZc hZd hE ca cb cd cc da db dd
    have m2 := miss_two h ha hc hb hd hac hab had hbc.symm hcd hZb hZd hE ba bc bd bb da dc dd
    have m3 := miss_two h ha hd hb hc had hab hac hbd.symm hcd.symm hZb hZc hE ba bd bc bb ca
      cd cc
    have m4 := miss_two h hb hc ha hd hbc hab.symm hbd hac.symm hcd hZa hZd hE ab ac ad aa db
      dc dd
    have m5 := miss_two h hb hd ha hc hbd hab.symm hbc had.symm hcd.symm hZa hZc hE ab ad ac aa
      cb cd cc
    have m6 := miss_two h hc hd ha hb hcd hac.symm hbc.symm had.symm hbd.symm hZa hZb hE ac ad
      ab aa bc bd bb
    have m7 : ¬(G.Adj E a ∧ G.Adj E b ∧ G.Adj E c ∧ G.Adj E d) := fun hh =>
      not_four (row3 h hE) ha hb hc hd hab hac had hbc hbd hcd hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
    have cases : (G.Adj E b ∧ G.Adj E c ∧ G.Adj E d) ∨ (G.Adj E a ∧ G.Adj E c ∧ G.Adj E d) ∨
        (G.Adj E a ∧ G.Adj E b ∧ G.Adj E d) ∨ (G.Adj E a ∧ G.Adj E b ∧ G.Adj E c) :=
      prop_exactly3 m1 m2 m3 m4 m5 m6 m7
    have hcov : ∀ (l : List V), a ∈ l → b ∈ l → c ∈ l → d ∈ l → ∀ y ∈ I, y ∈ [l].flatten := by
      intro l h1 h2 h3 h4 y hy
      rcases hI4 y hy with e | e | e | e <;> rw [e] <;> simpa
    rcases cases with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
    · exact (kHam_of_fam h.indep h.hall h.nested (C := [[E, c, Zb, d, Zc, a, Zd, b, Za]])
        (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, Za, by simp, hZa⟩ (by nodup_tac))
        (hcov _ (by simp) (by simp) (by simp) (by simp))).traceable
    · exact (kHam_of_fam h.indep h.hall h.nested (C := [[E, c, Za, d, Zc, b, Zd, a, Zb]])
        (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, Zb, by simp, hZb⟩ (by nodup_tac))
        (hcov _ (by simp) (by simp) (by simp) (by simp))).traceable
    · exact (kHam_of_fam h.indep h.hall h.nested (C := [[E, a, Zb, d, Za, c, Zd, b, Zc]])
        (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, Zc, by simp, hZc⟩ (by nodup_tac))
        (hcov _ (by simp) (by simp) (by simp) (by simp))).traceable
    · exact (kHam_of_fam h.indep h.hall h.nested (C := [[E, c, Zb, a, Zc, d, Za, b, Zd]])
        (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, Zd, by simp, hZd⟩ (by nodup_tac))
        (hcov _ (by simp) (by simp) (by simp) (by simp))).traceable
  · push Not at hE
    refine traceable_of_list (l := [d, Za, b, Zc, a, Zb, c, Zd]) (by chain_tac) (by nodup_tac)
      ?_ (by simp)
    intro v
    by_cases hv : v ∈ I
    · rcases hI4 v hv with e | e | e | e <;> rw [e] <;> simp
    · by_cases hva : v = Za
      · simp [hva]
      · by_cases hvb : v = Zb
        · simp [hvb]
        · by_cases hvc : v = Zc
          · simp [hvc]
          · simp [hE v hv hva hvb hvc]

/-- Three three-point rows through `x` on four points. -/
theorem three_types [Nonempty V] (h : ClassD G I 2) {x p q r w z z' : V} (hx : x ∈ I)
    (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I) (hxp : x ≠ p) (hxq : x ≠ q) (hxr : x ≠ r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hw : w ∉ I) (hz : z ∉ I) (hz' : z' ∉ I)
    (wx : G.Adj w x) (wp : G.Adj w p) (wq : G.Adj w q) (zx : G.Adj z x) (zp : G.Adj z p)
    (zr : G.Adj z r) (z'x : G.Adj z' x) (z'q : G.Adj z' q) (z'r : G.Adj z' r) :
    Traceable G := by
  have wr : ¬G.Adj w r := fun hh =>
    not_four (row3 h hw) hx hp hq hr hxp hxq hxr hpq hpr hqr wx wp wq hh
  have zq : ¬G.Adj z q := fun hh =>
    not_four (row3 h hz) hx hp hq hr hxp hxq hxr hpq hpr hqr zx zp hh zr
  have z'p : ¬G.Adj z' p := fun hh =>
    not_four (row3 h hz') hx hp hq hr hxp hxq hxr hpq hpr hqr z'x hh z'q z'r
  by_cases h4 : ∃ z4, z4 ∉ I ∧ ¬G.Adj z4 x
  · obtain ⟨z4, hz4, z4x⟩ := h4
    have o1 := one_of_three h hw hz4 hx hp hq hxp hxq hpq wx wp wq
    have o2 := one_of_three h hz hz4 hx hp hr hxp hxr hpr zx zp zr
    have o3 := one_of_three h hz' hz4 hx hq hr hxq hxr hqr z'x z'q z'r
    have two : (G.Adj z4 p ∧ G.Adj z4 q) ∨ (G.Adj z4 p ∧ G.Adj z4 r) ∨
        (G.Adj z4 q ∧ G.Adj z4 r) := prop_two_of o1 o2 o3 z4x
    have A : (G.Adj z4 x ∧ G.Adj z4 p) ∨ (G.Adj z4 x ∧ G.Adj z4 q) ∨
        (G.Adj z4 p ∧ G.Adj z4 q) := by
      rcases two with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact two_of_three h hw hz4 hx hp hq hxp hxq hpq wx wp wq hp hq hpq f1 f2
      · exact two_of_three h hw hz4 hx hp hq hxp hxq hpq wx wp wq hp hr hpr f1 f2
      · exact two_of_three h hw hz4 hx hp hq hxp hxq hpq wx wp wq hq hr hqr f1 f2
    have B : (G.Adj z4 x ∧ G.Adj z4 p) ∨ (G.Adj z4 x ∧ G.Adj z4 r) ∨
        (G.Adj z4 p ∧ G.Adj z4 r) := by
      rcases two with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact two_of_three h hz hz4 hx hp hr hxp hxr hpr zx zp zr hp hq hpq f1 f2
      · exact two_of_three h hz hz4 hx hp hr hxp hxr hpr zx zp zr hp hr hpr f1 f2
      · exact two_of_three h hz hz4 hx hp hr hxp hxr hpr zx zp zr hq hr hqr f1 f2
    exact four_types h hx hp hq hr hxp hxq hxr hpq hpr hqr hz4 hz' hz hw (prop_drop z4x A).1
      (prop_drop z4x A).2 (prop_drop z4x B).2 z'x z'q z'r zx zp zr wx wp wq
  · push Not at h4
    have hI4 : ∀ y ∈ I, y = x ∨ y = p ∨ y = q ∨ y = r := by
      intro y hy
      by_contra hcon
      push Not at hcon
      obtain ⟨hyx, hyp, hyq, hyr⟩ := hcon
      obtain ⟨u, hu, hyu⟩ := one_nbr h.indep hy (by have := h.num.deg y hy; omega)
      have huy := hyu.symm
      have hux := h4 u hu
      have t1 := two_of_three_out h hw hu hx hp hq hxp hxq hpq wx wp wq hy hyx hyp hyq huy
      have t2 := two_of_three_out h hz hu hx hp hr hxp hxr hpr zx zp zr hy hyx hyp hyr huy
      have t3 := two_of_three_out h hz' hu hx hq hr hxq hxr hqr z'x z'q z'r hy hyx hyq hyr huy
      have n1 : ¬(G.Adj u p ∧ G.Adj u q) := fun hh => not_four (row3 h hu) hx hp hq hy
        hxp hxq (Ne.symm hyx) hpq (Ne.symm hyp) (Ne.symm hyq) hux hh.1 hh.2 huy
      have n2 : ¬(G.Adj u p ∧ G.Adj u r) := fun hh => not_four (row3 h hu) hx hp hr hy
        hxp hxr (Ne.symm hyx) hpr (Ne.symm hyp) (Ne.symm hyr) hux hh.1 hh.2 huy
      have n3 : ¬(G.Adj u q ∧ G.Adj u r) := fun hh => not_four (row3 h hu) hx hq hr hy
        hxq hxr (Ne.symm hyx) hqr (Ne.symm hyq) (Ne.symm hyr) hux hh.1 hh.2 huy
      rcases prop_two_of' t1 t2 t3 with f | f | f
      exacts [n1 f, n2 f, n3 f]
    by_cases hE : ∃ E y, E ∉ I ∧ E ≠ w ∧ E ≠ z ∧ E ≠ z' ∧ y ∈ I ∧ y ≠ x ∧ G.Adj E y
    · obtain ⟨E, y, hE, hEw, hEz, hEz', hy, hyx, hEy⟩ := hE
      have hEx := h4 E hE
      have t1 := two_of_three h hw hE hx hp hq hxp hxq hpq wx wp wq hx hy (Ne.symm hyx) hEx hEy
      have t2 := two_of_three h hz hE hx hp hr hxp hxr hpr zx zp zr hx hy (Ne.symm hyx) hEx hEy
      have t3 := two_of_three h hz' hE hx hq hr hxq hxr hqr z'x z'q z'r hx hy (Ne.symm hyx) hEx
        hEy
      have two : (G.Adj E p ∧ G.Adj E q) ∨ (G.Adj E p ∧ G.Adj E r) ∨
          (G.Adj E q ∧ G.Adj E r) := prop_two_of' t1 t2 t3
      have hcov : ∀ (l : List V), p ∈ l → q ∈ l → r ∈ l → ∀ y ∈ I, y ≠ x → y ∈ [l].flatten := by
        intro l h1 h2 h3 y hy hyx
        rcases hI4 y hy with e | e | e | e
        · exact absurd e hyx
        all_goals rw [e]; simpa
      have hux : ∀ v, v ∉ I → G.Adj x v := fun v hv => (h4 v hv).symm
      rcases two with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact traceable_of_univ h.indep h.hall h.nested hx hux (C := [[E, p, z, r, z', q, w]])
          (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, w, by simp, hw⟩ (by nodup_tac))
          (by nodup_tac) (hcov _ (by simp) (by simp) (by simp))
      · exact traceable_of_univ h.indep h.hall h.nested hx hux (C := [[E, p, w, q, z', r, z]])
          (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, z, by simp, hz⟩ (by nodup_tac))
          (by nodup_tac) (hcov _ (by simp) (by simp) (by simp))
      · exact traceable_of_univ h.indep h.hall h.nested hx hux (C := [[E, q, w, p, z, r, z']])
          (fam_one (by chain_tac) ⟨⟨E, by simp, hE⟩, z', by simp, hz'⟩ (by nodup_tac))
          (by nodup_tac) (hcov _ (by simp) (by simp) (by simp))
    · push Not at hE
      refine traceable_tail (Q := [q, w, p, z, r, z']) (x := x) (by chain_tac) (by nodup_tac)
        (by nodup_tac) (link_of_last (b := z') (by simp) z'x) ?_
      have ext : ∀ v, v ∉ [q, w, p, z, r, z'] → v ≠ x → v ∉ I ∧ v ≠ w ∧ v ≠ z ∧ v ≠ z' := by
        intro v hvQ hvx
        have e1 : v ≠ q := fun hh => hvQ (by simp [hh])
        have e2 : v ≠ w := fun hh => hvQ (by simp [hh])
        have e3 : v ≠ p := fun hh => hvQ (by simp [hh])
        have e4 : v ≠ z := fun hh => hvQ (by simp [hh])
        have e5 : v ≠ r := fun hh => hvQ (by simp [hh])
        have e6 : v ≠ z' := fun hh => hvQ (by simp [hh])
        refine ⟨fun hv => ?_, e2, e4, e6⟩
        rcases hI4 v hv with e | e | e | e
        exacts [hvx e, e3 e, e1 e, e5 e]
      intro v hvQ hvx
      obtain ⟨hvI, hvw, hvz, hvz'⟩ := ext v hvQ hvx
      refine ⟨(h4 v hvI).symm, fun v' hv'Q hv'x hne => ?_⟩
      obtain ⟨hv'I, hv'w, hv'z, hv'z'⟩ := ext v' hv'Q hv'x
      refine adj_of_single h.hall hvI hv'I (Ne.symm hne) (s := x) ?_ ?_
      · intro y hy hvy
        by_contra hyx
        exact hE v y hvI hvw hvz hvz' hy hyx hvy
      · intro y hy hvy
        by_contra hyx
        exact hE v' y hv'I hv'w hv'z hv'z' hy hyx hvy

/-- Two different three-point rows. -/
theorem two_triples [Nonempty V] (h : ClassD G I 2) {a b c d w z : V} (ha : a ∈ I) (hb : b ∈ I)
    (hc : c ∈ I) (hd : d ∈ I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (hw : w ∉ I) (hz : z ∉ I) (wa : G.Adj w a) (wb : G.Adj w b)
    (wc : G.Adj w c) (za : G.Adj z a) (zb : G.Adj z b) (zd : G.Adj z d) : Traceable G := by
  by_cases hB : ∃ z' e, z' ∉ I ∧ e ∈ I ∧ e ≠ a ∧ e ≠ b ∧ G.Adj z' e ∧
      ¬(G.Adj z' a ∧ G.Adj z' b)
  · obtain ⟨z', e, hz', he, hea, heb, z'e, hnot⟩ := hB
    have both : ((G.Adj z' a ∧ G.Adj z' b) ∨ (G.Adj z' a ∧ G.Adj z' c) ∨
        (G.Adj z' b ∧ G.Adj z' c)) ∧ ((G.Adj z' a ∧ G.Adj z' b) ∨ (G.Adj z' a ∧ G.Adj z' d) ∨
        (G.Adj z' b ∧ G.Adj z' d)) := by
      by_cases hec : e = c
      · rw [hec] at z'e
        have t2 := two_of_three_out h hz hz' ha hb hd hab had hbd za zb zd hc (Ne.symm hac)
          (Ne.symm hbc) hcd z'e
        refine ⟨?_, t2⟩
        rcases t2 with f | ⟨f1, f2⟩ | ⟨f1, f2⟩
        · exact absurd f hnot
        · exact two_of_three h hw hz' ha hb hc hab hac hbc wa wb wc ha hd had f1 f2
        · exact two_of_three h hw hz' ha hb hc hab hac hbc wa wb wc hb hd hbd f1 f2
      · have t1 := two_of_three_out h hw hz' ha hb hc hab hac hbc wa wb wc he hea heb hec z'e
        refine ⟨t1, ?_⟩
        rcases t1 with f | ⟨f1, f2⟩ | ⟨f1, f2⟩
        · exact absurd f hnot
        · exact two_of_three h hz hz' ha hb hd hab had hbd za zb zd ha hc hac f1 f2
        · exact two_of_three h hz hz' ha hb hd hab had hbd za zb zd hb hc hbc f1 f2
    obtain ⟨t1, t2⟩ := both
    have cases : (G.Adj z' b ∧ G.Adj z' c ∧ G.Adj z' d) ∨
        (G.Adj z' a ∧ G.Adj z' c ∧ G.Adj z' d) := prop_types t1 t2 hnot
    rcases cases with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
    · exact three_types h hb ha hc hd hab.symm hbc hbd hac had hcd hw hz hz' wb wa wc zb za zd
        f1 f2 f3
    · exact three_types h ha hb hc hd hab hac had hbc hbd hcd hw hz hz' wa wb wc za zb zd
        f1 f2 f3
  · push Not at hB
    exact common_pair h ha hb hc hd hab hac had hbc hbd hcd
      (fun v e hv he hea heb hve => hB v e hv he hea heb hve)

/-- The class `D_2`. -/
theorem case_two [Nonempty V] (h : ClassD G I 2) : Traceable G := by
  by_cases hT : ∃ w, w ∉ I ∧ 3 ≤ (row G I w).card
  · obtain ⟨w, hw, h3⟩ := hT
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h3
    rw [mem_row] at ha hb hc
    obtain ⟨ha, wa⟩ := ha
    obtain ⟨hb, wb⟩ := hb
    obtain ⟨hc, wc⟩ := hc
    by_cases hout : ∃ z d, z ∉ I ∧ d ∈ I ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ G.Adj z d
    · obtain ⟨z, d, hz, hd, hda, hdb, hdc, zd⟩ := hout
      rcases two_of_three_out h hw hz ha hb hc hab hac hbc wa wb wc hd hda hdb hdc zd with
        ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact two_triples h ha hb hc hd hab hac (Ne.symm hda) hbc (Ne.symm hdb) (Ne.symm hdc)
          hw hz wa wb wc f1 f2 zd
      · exact two_triples h ha hc hb hd hac hab (Ne.symm hda) hbc.symm (Ne.symm hdc)
          (Ne.symm hdb) hw hz wa wc wb f1 f2 zd
      · exact two_triples h hb hc ha hd hbc hab.symm (Ne.symm hdb) hac.symm (Ne.symm hdc)
          (Ne.symm hda) hw hz wb wc wa f1 f2 zd
    · push Not at hout
      refine t1 h ha hb hc hab hac hbc hw wa wb wc ?_
      intro y hy
      obtain ⟨u, hu, hyu⟩ := one_nbr h.indep hy (by have := h.num.deg y hy; omega)
      by_contra hcon
      push Not at hcon
      exact hout u y hu hy hcon.1 hcon.2.1 hcon.2.2 hyu.symm
  · push Not at hT
    have hle2 : ∀ z, z ∉ I → (row G I z).card ≤ 2 := fun z hz => by
      have := hT z hz
      omega
    by_cases hP : ∃ w, w ∉ I ∧ 2 ≤ (row G I w).card
    · obtain ⟨w, hw, h2⟩ := hP
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
      rw [mem_row] at ha hb
      exact case_pair h hle2 ha.1 hb.1 hab hw ha.2 hb.2
    · push Not at hP
      exact case_singles h (fun z hz => by have := hP z hz; omega)

end W199
