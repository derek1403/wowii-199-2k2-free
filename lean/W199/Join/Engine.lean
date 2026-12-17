import W199.Join.Cycle

/-!
# The separation engine

After all points of `Y` are cut out of the paths of `C₀`, an edge between ends of two
different pieces yields a solution: by `sepA` when the two ends can be exposed in
different components, and by the supplied cycle handler otherwise.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X Y : Finset V}

theorem slots_append (A B : List (List V)) : slots (A ++ B) = slots A ++ slots B := by
  simp [slots]

theorem pairwise_of_perm {α : Type*} [DecidableEq α] {R : α → α → Prop} :
    ∀ C : List α, (∀ p q rest, C.Perm (p :: q :: rest) → R p q) → C.Pairwise R
  | [], _ => List.Pairwise.nil
  | c :: C', h => List.pairwise_cons.2
      ⟨fun q hq => h c q (C'.erase q) ((List.perm_cons_erase hq).cons c),
        pairwise_of_perm C' (fun p q rest hp => h p q (c :: rest)
          ((hp.cons c).trans ((List.Perm.swap p c _).trans ((List.Perm.swap q c rest).cons p))))⟩

/-- `sepA` with the bookkeeping done relative to the paths that are actually cut. -/
theorem sepA' (hH : HallOn G K I) (hN : NestedOn G K I) (hX : X ⊆ I)
    {C₀ W₀ : List (List V)} (hC : CoverOn G K I X (C₀ ++ W₀))
    (hap : (C₀ ++ W₀).Pairwise (Apart G I X)) (hlen : (C₀ ++ W₀).length = X.card + 2)
    (hW : W₀ = [] ∨ ∃ w a b, W₀ = [w] ∧ a ∈ w.head? ∧ Full G I X a ∧ a ∈ K ∧
      b ∈ w.getLast? ∧ b ∈ K)
    (hreg : ∀ p ∈ C₀, RegEnds G I X p) (hYK : ∀ y ∈ Y, y ∉ K)
    (h3 : ∀ y ∈ Y, 3 ≤ (slots C₀).countP (fun σ => decide (σ ∈ K ∧ G.Adj y σ)))
    {used rest Sn restn : List (List V)} {ra rb : List V} {a b : V} {O D : List V}
    (hperm : C₀.Perm (used ++ rest))
    (hch : ∀ r ∈ Sn, r.IsChain G.Adj) (hne : ∀ r ∈ Sn, r ≠ [])
    (hfl : Sn.flatten.Perm used.flatten) (hSn : Sn.Perm (ra :: rb :: restn))
    (ha : a ∈ endsOf ra) (hb : b ∈ endsOf rb) (hab : G.Adj a b)
    (hslots : (slots Sn ++ O).Perm (a :: b :: (slots used ++ D)))
    (hO : ∀ x ∈ O, x ∈ K) (hD : ∀ y ∈ D, y ∈ Y) (hOD : O.length + D.length = 2)
    (hSnlen : Sn.length = used.length + D.length)
    (hint : ∀ p ∈ used, p ∈ Sn ∨ NoAdjSmall G I X p) : KHamOn G K I := by
  have hrC : ∀ r ∈ rest, r ∈ C₀ := fun r hr => hperm.mem_iff.2 (List.mem_append_right _ hr)
  have hflat : (Sn ++ rest).flatten.Perm C₀.flatten := by
    refine List.Perm.trans ?_ hperm.flatten.symm
    rw [List.flatten_append, List.flatten_append]
    exact hfl.append_right _
  have hnd : C₀.flatten.Nodup := by
    have := hC.nodup
    rw [List.flatten_append] at this
    exact this.of_append_left
  have h0 : (slots C₀).Perm (slots used ++ slots rest) := by
    rw [← slots_append]
    exact slots_perm hperm
  refine sepA hH hN hX hC hap hlen hW (O := O) (D := D) (Yset := Y) (Sc := Sn ++ rest)
    (rest := restn ++ rest) (ra := ra) (rb := rb) ?_ hYK h3 ?_ ?_ hflat ha hb hab ?_ hO hD hOD
    ?_ ?_
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hx
    exact Or.inl (hreg r hr x (mem_endsOf.1 hxr))
  · refine ⟨?_, ?_, hflat.nodup_iff.2 hnd⟩
    · intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact hch r h
      · exact hC.chain r (List.mem_append_left _ (hrC r h))
    · intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact hne r h
      · exact (hC.kend r (List.mem_append_left _ (hrC r h))).ne_nil
  · exact hSn.append_right rest
  · rw [slots_append]
    have s1 : ((slots Sn ++ slots rest) ++ O).Perm ((slots Sn ++ O) ++ slots rest) := by
      perm_ms
    have s3 : ((a :: b :: (slots used ++ D)) ++ slots rest).Perm
        (a :: b :: ((slots used ++ slots rest) ++ D)) := by perm_ms
    exact s1.trans ((hslots.append_right _).trans
      (s3.trans (((h0.symm.append_right D).cons b).cons a)))
  · have := hperm.length_eq
    simp only [List.length_append] at this ⊢
    omega
  · intro p hp
    rcases List.mem_append.1 (hperm.mem_iff.1 hp) with h | h
    · rcases hint p h with h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr h'
    · exact Or.inl (List.mem_append_right _ h)

/-- In the output of `expose`, an old slot that is used is the slot of `a`. -/
theorem expose_O {p : List V} {Pc : List (List V)} {O D : List V} {a : V}
    (hE : (slots Pc ++ O).Perm (a :: (endsOf p ++ D))) (hOD : O.length + D.length = 1)
    (h1 : D = [] → Pc = [p]) : ∀ x ∈ O, x = a := by
  intro x hx
  have hpos := List.length_pos_of_mem hx
  have hD : D = [] := List.length_eq_zero_iff.1 (by omega)
  subst hD
  rw [h1 rfl] at hE
  have e : slots [p] = endsOf p := by simp [slots]
  rw [e, List.append_nil] at hE
  have h2 : (endsOf p ++ O).Perm (endsOf p ++ [a]) := hE.trans (by perm_ms)
  have h3 := (List.perm_append_left_iff _).1 h2
  simpa using h3.mem_iff.1 hx

theorem sep_engine (hI : Indep G I) (hH : HallOn G K I) (hN : NestedOn G K I) (hX : X ⊆ I)
    {C₀ W₀ : List (List V)} (hC : CoverOn G K I X (C₀ ++ W₀))
    (hap : (C₀ ++ W₀).Pairwise (Apart G I X)) (hlen : (C₀ ++ W₀).length = X.card + 2)
    (hW : W₀ = [] ∨ ∃ w a b, W₀ = [w] ∧ a ∈ w.head? ∧ Full G I X a ∧ a ∈ K ∧
      b ∈ w.getLast? ∧ b ∈ K)
    (hreg : ∀ p ∈ C₀, RegEnds G I X p) (hYI : Y ⊆ I) (hYK : ∀ y ∈ Y, y ∉ K)
    (h3 : ∀ y ∈ Y, 3 ≤ (slots C₀).countP (fun σ => decide (σ ∈ K ∧ G.Adj y σ)))
    (hnas : ∀ p ∈ C₀, (∃ y ∈ p, y ∈ Y) → NoAdjSmall G I X p)
    (hcyc : ∀ p ∈ C₀, ∀ L Zc R y0, CycleAt G Y p L Zc R y0 → KHamOn G K I) :
    (C₀.flatMap (cutAt Y)).Pairwise
      (fun π π' => ∀ a b, IsEnd a π → IsEnd b π' → G.Adj a b → KHamOn G K I) := by
  have hmem : ∀ p ∈ C₀, p ∈ C₀ ++ W₀ := fun p hp => List.mem_append_left _ hp
  have hchain : ∀ p ∈ C₀, p.IsChain G.Adj := fun p hp => hC.chain p (hmem p hp)
  have hkend : ∀ p ∈ C₀, KEndedOn K p := fun p hp => hC.kend p (hmem p hp)
  have hsubKI : ∀ p ∈ C₀, ∀ v ∈ p, v ∈ K ∨ v ∈ I := fun p hp v hv =>
    ((hC.span v).1 (List.mem_flatten.2 ⟨p, hmem p hp, hv⟩)).1
  have hpK : ∀ p ∈ C₀, ∀ π ∈ cutAt Y p, ∀ a, IsEnd a π → a ∈ K := fun p hp π hπ a ha =>
    (piece_kend hI hYI hYK (hchain p hp) (hkend p hp) (hsubKI p hp) hπ).mem_K ha
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨rest, hrest⟩ : ∃ rest, C₀.Perm (p :: rest) := ⟨_, List.perm_cons_erase hp⟩
    refine (cutAt_pairwise Y p).imp_of_mem ?_
    rintro π π' hπm hπ'm ⟨L, M, R, hpeq, hL, ⟨m1, m2, hm1, hm1Y, hm2, hm2Y⟩, hR, -, -⟩
      a b ha hb hab
    have haK := hpK p hp π hπm a ha
    have hbK := hpK p hp π' hπ'm b hb
    have hπne : π ≠ [] := by
      rintro rfl
      rcases ha with h | h <;> simp at h
    have hπ'ne : π' ≠ [] := by
      rintro rfl
      rcases hb with h | h <;> simp at h
    have hMne : M ≠ [] := by
      rintro rfl
      simp at hm1
    have hm1p : m1 ∈ p := by
      rw [hpeq]
      simp [List.mem_of_mem_head? hm1]
    have hnasp := hnas p hp ⟨m1, hm1p, hm1Y⟩
    have hpc := hchain p hp
    have hpne := (hkend p hp).ne_nil
    obtain ⟨h, hh⟩ : ∃ h, p.head? = some h := ⟨_, List.head?_eq_some_head hpne⟩
    obtain ⟨l, hl⟩ : ∃ l, p.getLast? = some l := ⟨_, List.getLast?_eq_some_getLast hpne⟩
    have eP : slots [p] = [h, l] := by simp [slots, endsOf_eq hh hl]
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · -- both ends face left: cut before `π'`
        have hp12 : p = (L ++ π ++ M) ++ (π' ++ R) := by rw [hpeq]; simp [List.append_assoc]
        have hp1ne : L ++ π ++ M ≠ [] := by simp [hMne]
        have hp2ne : π' ++ R ≠ [] := by simp [hπ'ne]
        obtain ⟨Pc, ra, O, D, hra, har, hPcfl, hPcne, hPcinf, hE, -, hDe, hODl, hPclen, hP1, -⟩ :=
          expose (Y := Y) (p := L ++ π ++ M) (L := L) (π := π) (R := M) rfl hL
            (fun x hx => by rw [Option.mem_unique hx hm1]; exact hm1Y) (mem_endsOf.2 (Or.inl ha))
        have hOa := expose_O hE hODl hP1
        have e1 : endsOf (L ++ π ++ M) = [h, m2] := by
          refine endsOf_eq ?_ ?_
          · rw [hp12, List.head?_append_of_ne_nil _ hp1ne] at hh; exact hh
          · rw [List.getLast?_append_of_ne_nil _ hMne]; exact hm2
        have e2 : endsOf (π' ++ R) = [b, l] := by
          refine endsOf_eq ?_ ?_
          · rw [List.head?_append_of_ne_nil _ hπ'ne]; exact hb
          · rw [hp12, List.getLast?_append_of_ne_nil _ hp2ne] at hl; exact hl
        rw [e1] at hE
        refine sepA' hH hN hX hC hap hlen hW hreg hYK h3 (used := [p]) (rest := rest)
          (Sn := Pc ++ [π' ++ R]) (restn := Pc.erase ra) (ra := ra) (rb := π' ++ R)
          (O := O) (D := m2 :: D) hrest ?_ ?_ ?_ ?_ har (by rw [e2]; simp) hab ?_ ?_ ?_ ?_ ?_ ?_
        · intro r hr
          rcases List.mem_append.1 hr with h1 | h1
          · obtain ⟨A, B, hAB⟩ := hPcinf r h1
            exact isChain_infix hpc (A := A) (B := B ++ (π' ++ R)) (by
              rw [hp12, hAB]; simp [List.append_assoc])
          · simp at h1
            subst h1
            exact isChain_infix hpc (A := L ++ π ++ M) (B := []) (by rw [hp12]; simp)
        · intro r hr
          rcases List.mem_append.1 hr with h1 | h1
          · exact hPcne r h1
          · simp at h1
            subst h1
            exact hp2ne
        · exact List.Perm.of_eq (by simp [hPcfl, hp12])
        · exact ((List.perm_cons_erase hra).append_right [π' ++ R]).trans
            (List.Perm.cons ra List.perm_append_comm)
        · rw [slots_append, eP]
          have e3 : slots [π' ++ R] = [b, l] := by simp [slots, e2]
          rw [e3]
          have s1 : ((slots Pc ++ [b, l]) ++ O).Perm ((slots Pc ++ O) ++ [b, l]) := by perm_ms
          exact s1.trans ((hE.append_right _).trans (by perm_ms))
        · intro x hx
          rw [hOa x hx]
          exact haK
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hm2Y
          · exact (hDe y hy).1
        · simp only [List.length_cons]
          omega
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · intro q hq
          simp at hq
          subst hq
          exact Or.inr hnasp
      · -- the outer ends: a cycle
        exact hcyc p hp L (π ++ M ++ π') R m1
          ⟨by rw [hpeq]; simp [List.append_assoc],
            ⟨a, b, by rw [List.append_assoc, List.head?_append_of_ne_nil _ hπne]; exact ha,
              by rw [List.getLast?_append_of_ne_nil _ hπ'ne]; exact hb, hab⟩,
            by simp [List.mem_of_mem_head? hm1], hm1Y, hL, hR⟩
    · -- `a` faces right: cut after `π`
      have hp12 : p = (L ++ π) ++ (M ++ π' ++ R) := by rw [hpeq]; simp [List.append_assoc]
      have hp1ne : L ++ π ≠ [] := by simp [hπne]
      have hp2ne : M ++ π' ++ R ≠ [] := by simp [hMne]
      obtain ⟨Pc, rb, O, D, hrb, hbr, hPcfl, hPcne, hPcinf, hE, -, hDe, hODl, hPclen, hP1, -⟩ :=
        expose (Y := Y) (p := M ++ π' ++ R) (L := M) (π := π') (R := R) rfl
          (fun x hx => by rw [Option.mem_unique hx hm2]; exact hm2Y) hR (mem_endsOf.2 hb)
      have hOb := expose_O hE hODl hP1
      have e1 : endsOf (L ++ π) = [h, a] := by
        refine endsOf_eq ?_ ?_
        · rw [hp12, List.head?_append_of_ne_nil _ hp1ne] at hh; exact hh
        · rw [List.getLast?_append_of_ne_nil _ hπne]; exact ha
      have e2 : endsOf (M ++ π' ++ R) = [m1, l] := by
        refine endsOf_eq ?_ ?_
        · rw [List.append_assoc, List.head?_append_of_ne_nil _ hMne]; exact hm1
        · rw [hp12, List.getLast?_append_of_ne_nil _ hp2ne] at hl; exact hl
      rw [e2] at hE
      refine sepA' hH hN hX hC hap hlen hW hreg hYK h3 (used := [p]) (rest := rest)
        (Sn := (L ++ π) :: Pc) (restn := Pc.erase rb) (ra := L ++ π) (rb := rb)
        (O := O) (D := m1 :: D) hrest ?_ ?_ ?_ ?_ (by rw [e1]; simp) hbr hab ?_ ?_ ?_ ?_ ?_ ?_
      · intro r hr
        rcases List.mem_cons.1 hr with h1 | h1
        · subst h1
          exact isChain_infix hpc (A := []) (B := M ++ π' ++ R) (by rw [hp12]; simp)
        · obtain ⟨A, B, hAB⟩ := hPcinf r h1
          exact isChain_infix hpc (A := (L ++ π) ++ A) (B := B) (by
            rw [hp12, hAB]; simp [List.append_assoc])
      · intro r hr
        rcases List.mem_cons.1 hr with h1 | h1
        · subst h1
          exact hp1ne
        · exact hPcne r h1
      · exact List.Perm.of_eq (by simp [hPcfl, hp12])
      · exact (List.perm_cons_erase hrb).cons _
      · rw [slots_cons, eP, e1]
        have s1 : (([h, a] ++ slots Pc) ++ O).Perm ([h, a] ++ (slots Pc ++ O)) := by perm_ms
        exact s1.trans ((hE.append_left _).trans (by perm_ms))
      · intro x hx
        rw [hOb x hx]
        exact hbK
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hm1Y
        · exact (hDe y hy).1
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons, List.length_nil]
        omega
      · intro q hq
        simp at hq
        subst hq
        exact Or.inr hnasp
  · refine pairwise_of_perm C₀ ?_
    intro p q rest hperm π hπ π' hπ' a b ha hb hab
    have hp : p ∈ C₀ := hperm.mem_iff.2 (by simp)
    have hq : q ∈ C₀ := hperm.mem_iff.2 (by simp)
    have haK := hpK p hp π hπ a ha
    have hbK := hpK q hq π' hπ' b hb
    obtain ⟨L, R, hpeq, hL, hR, -⟩ := cutAt_mem hπ
    obtain ⟨L', R', hqeq, hL', hR', -⟩ := cutAt_mem hπ'
    obtain ⟨Pa, ra, Oa, Da, hra, har, hPafl, hPane, hPainf, hEa, -, hDa, hODa, hPalen, hPa1, -⟩ :=
      expose hpeq hL hR (mem_endsOf.2 ha)
    obtain ⟨Pb, rb, Ob, Db, hrb, hbr, hPbfl, hPbne, hPbinf, hEb, -, hDb, hODb, hPblen, hPb1, -⟩ :=
      expose hqeq hL' hR' (mem_endsOf.2 hb)
    have hOa := expose_O hEa hODa hPa1
    have hOb := expose_O hEb hODb hPb1
    refine sepA' hH hN hX hC hap hlen hW hreg hYK h3 (used := [p, q]) (rest := rest)
      (Sn := Pa ++ Pb) (restn := Pa.erase ra ++ Pb.erase rb) (ra := ra) (rb := rb)
      (O := Oa ++ Ob) (D := Da ++ Db) hperm ?_ ?_ ?_ ?_ har hbr hab ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rcases List.mem_append.1 hr with h1 | h1
      · obtain ⟨A, B, hAB⟩ := hPainf r h1
        exact isChain_infix (hchain p hp) hAB
      · obtain ⟨A, B, hAB⟩ := hPbinf r h1
        exact isChain_infix (hchain q hq) hAB
    · intro r hr
      rcases List.mem_append.1 hr with h1 | h1
      · exact hPane r h1
      · exact hPbne r h1
    · exact List.Perm.of_eq (by simp [hPafl, hPbfl])
    · exact ((List.perm_cons_erase hra).append (List.perm_cons_erase hrb)).trans (by perm_ms)
    · have e : slots [p, q] = endsOf p ++ endsOf q := by simp [slots]
      rw [slots_append, e]
      have s1 : ((slots Pa ++ slots Pb) ++ (Oa ++ Ob)).Perm
          ((slots Pa ++ Oa) ++ (slots Pb ++ Ob)) := by perm_ms
      exact s1.trans ((hEa.append hEb).trans (by perm_ms))
    · intro x hx
      rcases List.mem_append.1 hx with h1 | h1
      · rw [hOa x h1]; exact haK
      · rw [hOb x h1]; exact hbK
    · intro y hy
      rcases List.mem_append.1 hy with h1 | h1
      · exact (hDa y h1).1
      · exact (hDb y h1).1
    · simp only [List.length_append]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl
      · rcases Da with _ | ⟨y, Da⟩
        · left; rw [hPa1 rfl]; simp
        · exact Or.inr (hnas _ hp ⟨y, (hDa y (by simp)).2, (hDa y (by simp)).1⟩)
      · rcases Db with _ | ⟨y, Db⟩
        · left; rw [hPb1 rfl]; simp
        · exact Or.inr (hnas _ hq ⟨y, (hDb y (by simp)).2, (hDb y (by simp)).1⟩)

end W199
