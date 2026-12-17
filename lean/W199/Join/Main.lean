import W199.Join.Grow

/-!
# Theorem 3.1: joining a cover by `K`-ended paths

Lemma 3.4 (initialization) is proved here in a slightly more general form than in the
paper: the given paths need not be alternating. Deleting an end of a path then needs
no case distinction on the shape of the path, and the induction runs on
`|K| + number of paths`.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X : Finset V}

/-- Under failure, regular covers with `|X| + 2` paths cannot exist: the reserve
would grow forever. -/
theorem reg_false (hI : Indep G I) (hd : Disjoint K I) (hH : HallOn G K I)
    (hN : NestedOn G K I) (hno : ¬KHamOn G K I) :
    ∀ (d : ℕ) (X : Finset V) (C : List (List V)), I.card - X.card = d →
      RegCover G K I X C → C.length = X.card + 2 → False := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro X C hdX hC hlen
    obtain ⟨X', C', hlt, hC', hlen'⟩ := grow hI hd hH hN hno hC hlen
    have h1 := Finset.card_lt_card hlt
    have h2 := Finset.card_le_card hC'.sub
    exact ih (I.card - X'.card) (by omega) X' C' rfl hC' hlen'

/-- A Hamiltonian path avoiding one vertex `z` of `K`, together with `z` itself,
is a regular two-path cover off the empty reserve. -/
theorem two_cover_false (hI : Indep G I) (hd : Disjoint K I) (hH : HallOn G K I)
    (hN : NestedOn G K I) (hno : ¬KHamOn G K I) {z : V} (hz : z ∈ K)
    (hl : KHamOn G (K.erase z) I) : False := by
  obtain ⟨l, hc, hnd, hmem, ⟨a, ha, haK⟩, b, hb, hbK⟩ := hl
  have hzI : z ∉ I := Finset.disjoint_left.1 hd hz
  have hzl : z ∉ l := by
    intro h
    rcases (hmem z).1 h with h1 | h1
    · exact Finset.notMem_erase z K h1
    · exact hzI h1
  have hk : KEndedOn K l :=
    ⟨⟨a, ha, Finset.mem_of_mem_erase haK⟩, b, hb, Finset.mem_of_mem_erase hbK⟩
  have hflat : [l, [z]].flatten = l ++ [z] := by simp
  refine reg_false hI hd hH hN hno _ ∅ [l, [z]] rfl
    ⟨⟨?_, ?_, ?_, ?_⟩, Finset.empty_subset _, ?_, ?_⟩ (by simp)
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl
    exacts [hc, List.isChain_singleton z]
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl
    exacts [hk, ⟨⟨z, by simp, hz⟩, z, by simp, hz⟩]
  · rw [hflat]
    refine List.nodup_append.2 ⟨hnd, List.nodup_singleton z, ?_⟩
    intro x hx y hy hxy
    simp at hy
    subst hxy
    subst hy
    exact hzl hx
  · intro v
    rw [hflat, List.mem_append, hmem v]
    simp only [List.mem_singleton, Finset.notMem_empty, not_false_eq_true, and_true]
    constructor
    · rintro ((h1 | h1) | rfl)
      exacts [Or.inl (Finset.mem_of_mem_erase h1), Or.inr h1, Or.inl hz]
    · rintro (h1 | h1)
      · by_cases hvz : v = z
        · exact Or.inr hvz
        · exact Or.inl (Or.inl (Finset.mem_erase.2 ⟨hvz, h1⟩))
      · exact Or.inl (Or.inr h1)
  · intro p _ x _
    exact Or.inr (Finset.empty_subset _)
  · rw [List.pairwise_pair]
    intro x y hx _ sx
    exact absurd sx (hH.not_small_empty (hk.mem_K hx))

/-- Delete the last vertex `e` of the first path, when its row lies inside the row
of the first vertex `h` of the second path. -/
theorem erase_last (hd : Disjoint K I) {p q : List V} {C' : List (List V)} {e h : V}
    (hC : CoverOn G K I ∅ (p :: q :: C')) (he : e ∈ p.getLast?) (hh : h ∈ q.head?)
    (hsub : row G I e ⊆ row G I h) :
    ∃ C₁ : List (List V), C₁ ≠ [] ∧ C₁.length ≤ C'.length + 2 ∧
      CoverOn G (K.erase e) I ∅ C₁ := by
  obtain ⟨p0, rfl⟩ := List.getLast?_eq_some_iff.1 he
  have heK : e ∈ K := (hC.kend _ (by simp)).mem_K (Or.inr he)
  have heI : e ∉ I := Finset.disjoint_left.1 hd heK
  have hnd := hC.nodup
  simp only [List.flatten_cons] at hnd
  have hperm0 : ((p0 ++ [e]) ++ (q ++ C'.flatten)).Perm (e :: (p0 ++ (q ++ C'.flatten))) := by
    rw [List.append_assoc]
    exact List.perm_middle
  have hnd' := hperm0.nodup_iff.1 hnd
  rw [List.nodup_cons] at hnd'
  have mk : ∀ C₁ : List (List V), (∀ r ∈ C₁, r.IsChain G.Adj) → (∀ r ∈ C₁, KEndedOn K r) →
      C₁.flatten.Perm (p0 ++ (q ++ C'.flatten)) → CoverOn G (K.erase e) I ∅ C₁ := by
    intro C₁ hc hk hp
    have hmem : ∀ v, v ∈ C₁.flatten ↔ (v ∈ K ∨ v ∈ I) ∧ v ≠ e := by
      intro v
      rw [hp.mem_iff]
      have := hC.span v
      simp only [List.flatten_cons] at this
      rw [hperm0.mem_iff, List.mem_cons] at this
      constructor
      · intro hv
        exact ⟨(this.1 (Or.inr hv)).1, fun hve => hnd'.1 (hve ▸ hv)⟩
      · rintro ⟨hv, hve⟩
        rcases this.2 ⟨hv, by simp⟩ with h1 | h1
        · exact absurd h1 hve
        · exact h1
    refine ⟨hc, ?_, hp.nodup_iff.2 hnd'.2, ?_⟩
    · intro r hr
      have hne : ∀ a, IsEnd a r → a ≠ e := fun a ha =>
        ((hmem a).1 (List.mem_flatten.2 ⟨r, hr, ha.mem⟩)).2
      obtain ⟨⟨a, ha, haK⟩, b, hb, hbK⟩ := hk r hr
      exact ⟨⟨a, ha, Finset.mem_erase.2 ⟨hne a (Or.inl ha), haK⟩⟩,
        b, hb, Finset.mem_erase.2 ⟨hne b (Or.inr hb), hbK⟩⟩
    · intro v
      rw [hmem v]
      constructor
      · rintro ⟨hv | hv, hve⟩
        · exact ⟨Or.inl (Finset.mem_erase.2 ⟨hve, hv⟩), by simp⟩
        · exact ⟨Or.inr hv, by simp⟩
      · rintro ⟨hv | hv, -⟩
        · exact ⟨Or.inl (Finset.mem_of_mem_erase hv), (Finset.mem_erase.1 hv).1⟩
        · exact ⟨Or.inr hv, fun hve => heI (hve ▸ hv)⟩
  have hcp := hC.chain (p0 ++ [e]) (by simp)
  have hcq := hC.chain q (by simp)
  have hkp := hC.kend (p0 ++ [e]) (by simp)
  have hkq := hC.kend q (by simp)
  have hrc : ∀ r ∈ C', r.IsChain G.Adj := fun r hr => hC.chain r (by simp [hr])
  have hrk : ∀ r ∈ C', KEndedOn K r := fun r hr => hC.kend r (by simp [hr])
  rcases List.eq_nil_or_concat p0 with rfl | ⟨p00, y, h0⟩
  · refine ⟨q :: C', by simp, by simp, mk _ ?_ ?_ (List.Perm.of_eq (by simp))⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      exacts [hcq, hrc r hr]
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      exacts [hkq, hrk r hr]
  · rw [List.concat_eq_append] at h0
    subst h0
    have hye : G.Adj y e := by
      rw [List.isChain_append] at hcp
      exact hcp.2.2 y (by simp) e (by simp)
    have hcp0 : (p00 ++ [y]).IsChain G.Adj := (List.isChain_append.1 hcp).1
    have hhead : (p00 ++ [y] ++ [e]).head? = (p00 ++ [y]).head? :=
      List.head?_append_of_ne_nil _ (by simp)
    obtain ⟨⟨a, ha, haK⟩, -⟩ := hkp
    rw [hhead] at ha
    by_cases hyK : y ∈ K
    · refine ⟨(p00 ++ [y]) :: q :: C', by simp, by simp, mk _ ?_ ?_ (List.Perm.of_eq (by simp))⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact hcp0
        · rcases List.mem_cons.1 hr with rfl | hr
          exacts [hcq, hrc r hr]
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨⟨a, ha, haK⟩, y, by simp, hyK⟩
        · rcases List.mem_cons.1 hr with rfl | hr
          exacts [hkq, hrk r hr]
    · have hyI : y ∈ I := by
        rcases ((hC.span y).1 (by simp)).1 with h1 | h1
        · exact absurd h1 hyK
        · exact h1
      have hyh : G.Adj y h := by
        have h1 : y ∈ row G I h := hsub (by simp [row, hyI, hye.symm])
        simp only [row, Finset.mem_filter] at h1
        exact h1.2.symm
      have hqne : q ≠ [] := hkq.ne_nil
      obtain ⟨-, b, hb, hbK⟩ := hkq
      refine ⟨(p00 ++ [y] ++ q) :: C', by simp, by simp,
        mk _ ?_ ?_ (List.Perm.of_eq (by simp))⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · refine List.isChain_append.2 ⟨hcp0, hcq, fun a' ha' b' hb' => ?_⟩
          rw [Option.mem_unique ha' (show y ∈ (p00 ++ [y]).getLast? by simp),
            Option.mem_unique hb' hh]
          exact hyh
        · exact hrc r hr
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨⟨a, by rw [List.head?_append_of_ne_nil _ (by simp)]; exact ha, haK⟩,
            b, by rw [List.getLast?_append_of_ne_nil _ hqne]; exact hb, hbK⟩
        · exact hrk r hr

/-- The mirror image of `erase_last`: delete the first vertex of the second path. -/
theorem erase_head (hd : Disjoint K I) {p q : List V} {C' : List (List V)} {e h : V}
    (hC : CoverOn G K I ∅ (p :: q :: C')) (he : e ∈ p.getLast?) (hh : h ∈ q.head?)
    (hsub : row G I h ⊆ row G I e) :
    ∃ C₁ : List (List V), C₁ ≠ [] ∧ C₁.length ≤ C'.length + 2 ∧
      CoverOn G (K.erase h) I ∅ C₁ := by
  refine erase_last hd (p := q.reverse) (q := p.reverse) (C' := C') ?_
    (by rw [List.getLast?_reverse]; exact hh) (by rw [List.head?_reverse]; exact he) hsub
  refine hC.of_perm ?_ ?_ ?_
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact isChain_reverse_adj (hC.chain q (by simp))
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact isChain_reverse_adj (hC.chain p (by simp))
      · exact hC.chain r (by simp [hr])
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (hC.kend q (by simp)).reverse
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact (hC.kend p (by simp)).reverse
      · exact hC.kend r (by simp [hr])
  · simp only [List.flatten_cons]
    refine ((List.reverse_perm q).append ((List.reverse_perm p).append_right _)).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- **Theorem 3.1** for paths that need not alternate, relative to `K` and `I`. -/
theorem joinOn_aux (hI : Indep G I) :
    ∀ (n : ℕ) (K : Finset V) (C : List (List V)), K.card + C.length = n → Disjoint K I →
      HallOn G K I → NestedOn G K I → C ≠ [] → CoverOn G K I ∅ C → KHamOn G K I := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K C hn hd hH hN hne hC
    by_contra hno
    match C, hn, hne, hC with
    | [], _, hne, _ => exact hne rfl
    | [p], _, _, hC => exact hno hC.kHamOn_of_singleton
    | p :: q :: C', hn, _, hC =>
      obtain ⟨-, e, he, heK⟩ := hC.kend p (by simp)
      obtain ⟨⟨h, hh, hhK⟩, -⟩ := hC.kend q (by simp)
      have hnd := hC.nodup
      simp only [List.flatten_cons] at hnd
      have fin : ∀ z ∈ K, (∃ C₁ : List (List V), C₁ ≠ [] ∧ C₁.length ≤ C'.length + 2 ∧
          CoverOn G (K.erase z) I ∅ C₁) → False := by
        rintro z hz ⟨C₁, hne₁, hlen₁, hC₁⟩
        have hpos := Finset.card_pos.2 ⟨z, hz⟩
        have hl := ih ((K.erase z).card + C₁.length)
          (by rw [Finset.card_erase_of_mem hz]; simp at hn; omega) (K.erase z) C₁ rfl
          (hd.mono_left (Finset.erase_subset _ _))
          (fun J hJ => hH J (hJ.trans (Finset.erase_subset _ _)))
          (fun a b ha hb => hN a b (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb))
          hne₁ hC₁
        exact two_cover_false hI hd hH hN hno hz hl
      by_cases hadj : G.Adj e h
      · refine hno (ih (K.card + (C'.length + 1)) (by simp at hn; omega) K ((p ++ q) :: C') rfl
          hd hH hN (by simp) (hC.of_perm ?_ ?_ (List.Perm.of_eq (by simp))))
        · intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · refine List.isChain_append.2 ⟨hC.chain p (by simp), hC.chain q (by simp), ?_⟩
            intro a ha b hb
            rw [Option.mem_unique ha he, Option.mem_unique hb hh]
            exact hadj
          · exact hC.chain r (by simp [hr])
        · intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · have hp := hC.kend p (by simp)
            have hq := hC.kend q (by simp)
            have hpne := hp.ne_nil
            have hqne := hq.ne_nil
            obtain ⟨⟨a, ha, haK⟩, -⟩ := hp
            obtain ⟨-, b, hb, hbK⟩ := hq
            exact ⟨⟨a, by rw [List.head?_append_of_ne_nil _ hpne]; exact ha, haK⟩,
              b, by rw [List.getLast?_append_of_ne_nil _ hqne]; exact hb, hbK⟩
          · exact hC.kend r (by simp [hr])
      · have hne' : e ≠ h := (List.nodup_append.1 hnd).2.2 e (List.mem_of_mem_getLast? he) h
          (List.mem_append_left _ (List.mem_of_mem_head? hh))
        rcases hN e h heK hhK hne' hadj with hsub | hsub
        · exact fin e heK (erase_last hd hC he hh hsub)
        · exact fin h hhK (erase_head hd hC he hh hsub)

theorem joinOn (hI : Indep G I) (hd : Disjoint K I) (hH : HallOn G K I) (hN : NestedOn G K I)
    {C : List (List V)} (hne : C ≠ []) (hC : CoverOn G K I ∅ C) : KHamOn G K I :=
  joinOn_aux hI _ K C rfl hd hH hN hne hC

/-- **Theorem 3.1** (alternating path covers), in the form of the paper. -/
theorem join [Fintype V] (hI : Indep G I) (hH : HallK G I) (hN : Nested G I)
    {C : List (List V)} (hC : AltCover G I C) : KHam G I := by
  obtain ⟨hne, halt, hnd, hall⟩ := hC
  have hK : ∀ v, v ∈ Finset.univ \ I ↔ v ∉ I := fun v => by simp
  have key : KHamOn G (Finset.univ \ I) I := by
    refine joinOn hI Finset.sdiff_disjoint
      (fun J hJ => hH J (fun z hz => (hK z).1 (hJ hz)))
      (fun z w hz hw => hN z w ((hK z).1 hz) ((hK w).1 hw)) hne ⟨?_, ?_, hnd, ?_⟩
    · exact fun p hp => (halt p hp).1.imp fun _ _ h => h.1
    · intro p hp
      obtain ⟨⟨a, ha, haI⟩, b, hb, hbI⟩ := (halt p hp).2
      exact ⟨⟨a, ha, (hK a).2 haI⟩, b, hb, (hK b).2 hbI⟩
    · intro v
      refine ⟨fun _ => ⟨?_, by simp⟩, fun _ => hall v⟩
      by_cases h : v ∈ I
      · exact Or.inr h
      · exact Or.inl ((hK v).2 h)
  obtain ⟨l, hc, hn, hmem, ⟨a, ha, haK⟩, b, hb, hbK⟩ := key
  refine ⟨l, hc, hn, fun v => (hmem v).2 ?_, ⟨a, ha, (hK a).1 haK⟩, b, hb, (hK b).1 hbK⟩
  by_cases h : v ∈ I
  · exact Or.inr h
  · exact Or.inl ((hK v).2 h)

end W199
