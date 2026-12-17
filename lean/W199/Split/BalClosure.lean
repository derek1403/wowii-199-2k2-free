import W199.Split.BalBase

/-!
# Balanced surplus: path closure with threshold `k + 1` and the bound `2c - k ≤ 1`

Lemma 2.3 for `k = m` and the first half of the proof of Proposition 7.5.
-/

namespace W199.Split

open List

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V : Type*} [DecidableEq V] {c : ℤ} {G H : SplitGraph V} {i u : V}

section BalLists

variable {a b r t : Vertex V} {l p q : List (Vertex V)}

/-- The crossing count along a list alternating for a larger graph `H`. -/
theorem bal_count {H : SplitGraph V} (ch : IsChain (Inc H) l)
    (bar : ∀ p q, l = p ++ q → ∀ r t, p.getLast? = some r → q.head? = some t →
      Inc G (cl u) r → Inc G (pt i) t → False)
    (head : l.head? = some r) (last : l.getLast? = some t) :
    score (b_itouch G (pt i)) l + score (b_itouch G (cl u)) l + b_isPt t ≤
      score b_isPt l + b_itouch G (cl u) t + b_itouch G (pt i) r := by
  induction l generalizing r with
  | nil => simp at head
  | cons x l ih =>
    simp at head
    subst r
    cases l with
    | nil =>
      simp at last
      subst t
      simp only [score, map_cons, map_nil, sum_cons, sum_nil]
      omega
    | cons y l =>
      have no := bar [x] (y :: l) rfl x y rfl rfl
      have xy := (isChain_cons_cons.mp ch).1
      have bound : b_itouch G (cl u) x + b_itouch G (pt i) y ≤ b_isPt x := by
        cases x with
        | inl a =>
          cases y with
          | inl b => exact False.elim xy
          | inr j =>
            have e1 : b_itouch G (cl u) (Sum.inl a) = 0 := if_neg id
            have e2 : b_itouch G (pt i) (Sum.inr j) = 0 := if_neg id
            rw [e1, e2]
            simp [b_isPt]
        | inr j =>
          cases y with
          | inr b => exact False.elim xy
          | inl b =>
            have e : b_isPt (Sum.inr j : Vertex V) = 1 := rfl
            rw [e]
            unfold b_itouch; split <;> split <;>
              first | omega | exact (no (by assumption) (by assumption)).elim
      have step : ∀ p q, y :: l = p ++ q → ∀ r t, p.getLast? = some r → q.head? = some t →
          Inc G (cl u) r → Inc G (pt i) t → False := by
        intro p q eq r t e f
        have np : p ≠ [] := by intro z; simp [z] at e
        exact bar (x :: p) q (by rw [eq]; rfl) r t
          (by rw [getLast?_cons_of_ne_nil np]; exact e) f
      rw [getLast?_cons_of_ne_nil (by simp)] at last
      have h := ih ch.tail step rfl last
      simp only [score, map_cons, sum_cons] at h ⊢
      omega

/-- The case of `bal_closed_edge` in which the path runs `… u i …`. -/
theorem bal_closed_core (nt : ¬ATrace G) (miss : G.edge i u ≠ true)
    (cover : Perm (p ++ cl u :: pt i :: q) (ground G))
    (ch : IsChain (Inc (plus G i u)) (p ++ cl u :: pt i :: q)) :
    deg G G.K i + row G G.I u ≤ num G.I := by
  have zz : p ++ cl u :: pt i :: q = (p ++ [cl u]) ++ (pt i :: q) := by simp
  rw [zz] at cover ch
  have nd := nodup_append.mp (cover.nodup_iff.mpr (ground_nd _))
  have split := isChain_append.mp ch
  have left := b_iplus_avoid split.1 (a := pt i)
    (fun m => nd.2.2 _ m _ mem_cons_self rfl) (Or.inl rfl)
  have right := b_iplus_avoid split.2.1 (a := cl u)
    (fun m => nd.2.2 (cl u) (by simp) _ m rfl) (Or.inr rfl)
  have lastL : (p ++ [cl u]).getLast? = some (cl u) := by simp
  obtain ⟨w, hw⟩ : ∃ w, (p ++ [cl u]).head? = some w := by
    cases p with
    | nil => exact ⟨_, rfl⟩
    | cons a p' => exact ⟨a, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, (pt i :: q).getLast? = some z := by
    cases h : (pt i :: q).getLast? with
    | none => simp at h
    | some z => exact ⟨z, rfl⟩
  have f1 : ¬ Inc G (pt i) w := by
    intro h
    apply nt
    refine ⟨(pt i :: q).reverse ++ (p ++ [cl u]), ?_, ?_⟩
    · exact ((reverse_perm _).append_right _).trans (perm_append_comm.trans cover)
    · exact b_ichain_cat (b_ichain_rev right) left (by rw [getLast?_reverse]; rfl) hw h
  have f2 : ¬ Inc G (cl u) z := by
    intro h
    apply nt
    refine ⟨(p ++ [cl u]) ++ (pt i :: q).reverse, ?_, ?_⟩
    · exact ((reverse_perm _).append_left _).trans cover
    · exact b_ichain_cat left (b_ichain_rev right) lastL (by rw [head?_reverse]; exact hz) h
  have bar : ∀ P Q, (p ++ [cl u]) ++ (pt i :: q) = P ++ Q → ∀ r t, P.getLast? = some r →
      Q.head? = some t → Inc G (cl u) r → Inc G (pt i) t → False := by
    intro P Q eq r t hP hQ ur it
    rcases append_eq_append_iff.mp eq with ⟨a', rfl, e2⟩ | ⟨c', e1, rfl⟩
    · cases a' with
      | nil =>
        rw [append_nil, lastL] at hP
        obtain rfl : cl u = r := by simpa using hP
        exact ur
      | cons b a'' =>
        have e2' : pt i :: q = b :: (a'' ++ Q) := e2
        obtain ⟨hb, hq⟩ := List.cons.inj e2'
        subst hb
        subst hq
        have la : (pt i :: a'').getLast? = some r := by
          rwa [getLast?_append_of_ne_nil _ (by simp)] at hP
        have right' : IsChain (Inc G) ((pt i :: a'') ++ Q) := right
        have cover' : Perm ((p ++ [cl u]) ++ ((pt i :: a'') ++ Q)) (ground G) := cover
        have sp := isChain_append.mp right'
        apply nt
        refine ⟨(p ++ [cl u]) ++ ((pt i :: a'').reverse ++ Q), ?_, ?_⟩
        · exact (((reverse_perm _).append_right _).append_left _).trans cover'
        · refine b_ichain_cat left (b_ichain_cat (b_ichain_rev sp.1) sp.2.1
            (by rw [getLast?_reverse]; rfl) hQ it) lastL ?_ ur
          rw [head?_append_of_ne_nil _ (by simp), head?_reverse]
          exact la
    · cases c' with
      | nil =>
        rw [append_nil] at e1
        rw [← e1, lastL] at hP
        obtain rfl : cl u = r := by simpa using hP
        exact ur
      | cons b c'' =>
        obtain rfl : b = t := by simpa using hQ
        have lc : (b :: c'').getLast? = some (cl u) := by
          have h := congrArg getLast? e1
          rw [lastL, getLast?_append_of_ne_nil _ (by simp)] at h
          exact h.symm
        rw [e1] at left cover
        have sp := isChain_append.mp left
        apply nt
        refine ⟨P ++ ((b :: c'').reverse ++ (pt i :: q)), ?_, ?_⟩
        · refine Perm.trans ?_ cover
          rw [append_assoc]
          exact ((reverse_perm _).append_right _).append_left _
        · refine b_ichain_cat sp.1 (b_ichain_cat (b_ichain_rev sp.2.1) right
            (by rw [getLast?_reverse]; rfl) rfl (b_inc_symm it)) hP ?_ (b_inc_symm ur)
          rw [head?_append_of_ne_nil _ (by simp), head?_reverse]
          exact lc
  have hd : ((p ++ [cl u]) ++ (pt i :: q)).head? = some w := by
    rw [head?_append_of_ne_nil _ (by simp)]
    exact hw
  have lt : ((p ++ [cl u]) ++ (pt i :: q)).getLast? = some z := by
    rw [getLast?_append_of_ne_nil _ (by simp)]
    exact hz
  have le := bal_count (G := G) (i := i) (u := u) ch bar hd lt
  rw [show score (b_itouch G (pt i)) _ = score (b_itouch G (pt i)) (ground G)
        from (cover.map _).sum_eq,
      show score (b_itouch G (cl u)) _ = score (b_itouch G (cl u)) (ground G)
        from (cover.map _).sum_eq,
      show score b_isPt _ = score b_isPt (ground G) from (cover.map _).sum_eq] at le
  obtain ⟨a1, a2, a3⟩ := b_itouch_score G i u
  have z1 : b_itouch G (pt i) w = 0 := if_neg f1
  have z2 : b_itouch G (cl u) z = 0 := if_neg f2
  have z3 : 0 ≤ b_isPt z := by cases z <;> simp [b_isPt]
  omega

end BalLists

/-- Path closure (Section 3): adding a missing incidence of degree sum at least `m + 1`
preserves non-existence of a spanning alternating path. -/
theorem bal_closed_edge (nt : ¬ATrace G) (yes : ATrace (plus G i u)) :
    deg G G.K i + row G G.I u ≤ num G.I := by
  obtain ⟨l, p, h⟩ := yes
  change l.Perm (ground G) at p
  obtain ⟨r, q, a, b, eq, e', n⟩ := b_ibad_edge (G := G) h (fun g => nt ⟨_, p, g⟩)
  subst eq
  rcases b_iplus_edge e' n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have eq : q.reverse ++ cl u :: pt i :: r.reverse = (r ++ pt i :: cl u :: q).reverse := by
      simp
    refine bal_closed_core nt n (p := q.reverse) (q := r.reverse) ?_ ?_ <;> rw [eq]
    · exact (reverse_perm _).trans p
    · exact b_ichain_rev h
  · exact bal_closed_core nt (fun e => n e) p h

theorem bal_close_exists (nt : ¬ATrace G) : ∃ H, ExtendsG G H ∧ ¬ATrace H ∧ ClosedG H := by
  classical
  have ex : ∃ n, ∃ H, ExtendsG G H ∧ ¬ ATrace H ∧ (holes H).card = n :=
    ⟨_, G, ExtendsG.refl G, nt, rfl⟩
  obtain ⟨H, e, b, hc⟩ := Nat.find_spec ex
  refine ⟨H, e, b, ?_⟩
  intro i hi u hu miss
  apply bal_closed_edge b
  by_contra fail
  have ext : ExtendsG G (plus H i u) :=
    ⟨e.1, e.2.1, fun j v h => by simp [plus, e.2.2 j v h]⟩
  have lt : holes (plus H i u) ⊂ holes H := by
    constructor
    · intro p hp
      simp [holes, plus] at hp ⊢
      tauto
    · intro h
      have m : (i, u) ∈ holes H := by simp [holes, hi, hu, miss]
      have a := h m
      simp [holes, plus] at a
  exact (Nat.find_min' ex ⟨_, ext, fail, rfl⟩).not_gt ((Finset.card_lt_card lt).trans_eq hc)

/-- Extensions keep (SH-prop). -/
theorem ExtendsG.shall (e : ExtendsG G H)
    (sh : ∀ S ⊂ G.I, S.Nonempty →
      S.card + 1 ≤ (G.K.filter fun u => ∃ y ∈ S, G.edge y u = true).card) :
    ∀ S ⊂ H.I, S.Nonempty →
      S.card + 1 ≤ (H.K.filter fun u => ∃ y ∈ S, H.edge y u = true).card := by
  intro S hS ne
  refine (sh S (e.2.1 ▸ hS) ne).trans (Finset.card_le_card ?_)
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  obtain ⟨hk, y, ys, yu⟩ := hu
  exact ⟨e.1 ▸ hk, y, ys, e.2.2 y u yu⟩

/-- Under (SH-prop) with `k = m ≥ 2` every row has a point different from a given one. -/
theorem other_point {J : SplitGraph V}
    (sh : ∀ S ⊂ J.I, S.Nonempty →
      S.card + 1 ≤ (J.K.filter fun u => ∃ y ∈ S, J.edge y u = true).card)
    (km : J.K.card = J.I.card) (k2 : 2 ≤ J.I.card) {u y : V} (uK : u ∈ J.K) (yI : y ∈ J.I) :
    ∃ y' ∈ J.I, y' ≠ y ∧ J.edge y' u = true := by
  have ne : (J.I.erase y).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem yI]; omega)
  have h := sh _ (Finset.erase_ssubset yI) ne
  rw [Finset.card_erase_of_mem yI] at h
  have sub : (J.K.filter fun u => ∃ y' ∈ J.I.erase y, J.edge y' u = true) ⊆ J.K :=
    Finset.filter_subset _ _
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have hu : u ∈ J.K.filter fun u => ∃ y' ∈ J.I.erase y, J.edge y' u = true := by
    rw [eq]
    exact uK
  obtain ⟨_, y', hy', e⟩ := Finset.mem_filter.mp hu
  exact ⟨y', (Finset.mem_erase.mp hy').2, (Finset.mem_erase.mp hy').1, e⟩

theorem row_two {J : SplitGraph V}
    (sh : ∀ S ⊂ J.I, S.Nonempty →
      S.card + 1 ≤ (J.K.filter fun u => ∃ y ∈ S, J.edge y u = true).card)
    (km : J.K.card = J.I.card) (k2 : 2 ≤ J.I.card) {u : V} (uK : u ∈ J.K) :
    2 ≤ row J J.I u := by
  obtain ⟨y0, h0⟩ := Finset.card_pos.mp (by omega : 0 < J.I.card)
  obtain ⟨y1, y1I, _, e1⟩ := other_point sh km k2 uK h0
  obtain ⟨y2, y2I, n2, e2⟩ := other_point sh km k2 uK y1I
  rw [row_card]
  have : 1 < (J.I.filter (fun i => J.edge i u = true)).card :=
    Finset.one_lt_card.mpr ⟨y1, Finset.mem_filter.mpr ⟨y1I, e1⟩, y2,
      Finset.mem_filter.mpr ⟨y2I, e2⟩, n2.symm⟩
  unfold num
  omega

/-- Section 6: `δ = 2c - k ≤ 1`. -/
theorem bal_delta (hc : 3 ≤ c) (s : Num G c) (km : num G.K = num G.I)
    (sh : ∀ S ⊂ G.I, S.Nonempty →
      S.card + 1 ≤ (G.K.filter fun u => ∃ y ∈ S, G.edge y u = true).card)
    (ne : G.I.Nonempty) (nt : ¬ATrace G) : 2 * c - num G.K ≤ 1 := by
  classical
  by_contra bad
  push Not at bad
  obtain ⟨H, e, ntH, clH⟩ := bal_close_exists nt
  have shH := e.shall sh
  have degH := e.deg_bound (c := c) s.deg
  have hk : num G.K = num H.K := by rw [e.1]
  have hmI : num G.I = num H.I := by rw [e.2.1]
  have Ine : H.I.Nonempty := e.2.1 ▸ ne
  have kmH : num H.K = num H.I := by rw [← hk, ← hmI, km]
  have kmc : H.K.card = H.I.card := by unfold num at kmH; exact_mod_cast kmH
  rw [hk, kmH] at bad
  have dH : ∀ y ∈ H.I, c ≤ deg H H.K y := fun y hy => by
    rw [deg_card]
    exact degH y hy
  have kc : c ≤ num H.I := by
    obtain ⟨y, hy⟩ := Ine
    have h1 := (dH y hy).trans (b_deg_le_num H H.K y)
    omega
  have k2 : 2 ≤ H.I.card := by unfold num at kc; omega
  by_cases comp : ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u = true
  · exact ntH (bal_complete comp kmc Ine)
  push Not at comp
  obtain ⟨x0, x0I, v0, v0K, x0v0⟩ := comp
  let NU := H.I.filter (fun i => ∃ u ∈ H.K, H.edge i u ≠ true)
  have NUne : NU.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨x0I, v0, v0K, by simpa using x0v0⟩⟩
  obtain ⟨x, xNU, xmin⟩ := Finset.exists_min_image NU (fun i => deg H H.K i) NUne
  obtain ⟨xi, u0, u0K, xu0⟩ := Finset.mem_filter.mp xNU
  obtain ⟨r, hr⟩ : ∃ r, r = deg H H.K x := ⟨_, rfl⟩
  rw [← hr] at xmin
  have rc : c ≤ r := hr ▸ dH x xi
  have rowle : ∀ u ∈ H.K, (∃ i ∈ H.I, H.edge i u ≠ true) → row H H.I u ≤ num H.I - r := by
    rintro u uK ⟨i, iI, iu⟩
    have h1 := clH i iI u uK iu
    have h2 := xmin i (Finset.mem_filter.mpr ⟨iI, u, uK, iu⟩)
    linarith
  let Nx := H.K.filter (fun u => H.edge x u = true)
  have NxK : Nx ⊆ H.K := Finset.filter_subset _ _
  have nNx : num Nx = r := by rw [hr, deg_card]
  have M2 : r + 2 ≤ num H.I := by
    have h1 := rowle u0 u0K ⟨x, xi, xu0⟩
    have h2 := row_two shH kmc k2 u0K
    omega
  have dall : ∀ y ∈ H.I, r ≤ deg H H.K y := by
    intro y yI
    by_cases h : y ∈ NU
    · exact xmin y h
    · have h1 : deg H H.K y = num H.K := by
        rw [deg_card]
        congr 1
        apply Finset.filter_true_of_mem
        intro u uK
        by_contra no
        exact h (Finset.mem_filter.mpr ⟨yI, u, uK, no⟩)
      omega
  have gH : ∀ u, row G G.I u ≤ row H H.I u := fun u => by
    rw [e.2.1]
    exact e.row_le _ _
  have inc : c * num H.I ≤ (∑ v ∈ H.K \ Nx, row G G.I v) + ∑ v ∈ Nx, row G G.I v := by
    rw [Finset.sum_sdiff NxK, ← hmI, e.1]
    exact incN s Finset.Subset.rfl
  have up : ∀ u ∈ H.K, row G G.I u ≤ c + 1 := fun u uK => b_rowN s (e.1 ▸ uK)
  have out : ∀ u ∈ H.K \ Nx, row G G.I u ≤ num H.I - r := by
    intro u hu
    obtain ⟨uK, un⟩ := Finset.mem_sdiff.mp hu
    exact (gH u).trans (rowle u uK ⟨x, xi, fun t => un (Finset.mem_filter.mpr ⟨uK, t⟩)⟩)
  have nout : num (H.K \ Nx) = num H.I - r := by rw [num_sub NxK, nNx, kmH]
  obtain ⟨M, hM⟩ : ∃ M, M = num H.I - r := ⟨_, rfl⟩
  rw [← hM] at out
  have M_ge : 2 ≤ M := by omega
  have M_le : M ≤ num H.I - c := by omega
  have P1 := mul_nonneg (show 0 ≤ M - 2 by omega) (show 0 ≤ num H.I - c - M by omega)
  have P2 := mul_nonneg (show 0 ≤ M - 2 by omega) (show 0 ≤ 2 * c - num H.I - 2 by omega)
  have rM : r = num H.I - M := by omega
  by_cases all : ∀ u ∈ H.K \ Nx, row G G.I u ≤ M - 1
  · have b1 := bound all
    have b2 := bound (S := Nx) (f := fun v => row G G.I v) (c := c + 1) (fun u hu => up u (NxK hu))
    rw [nout] at b1
    rw [nNx] at b2
    subst rM
    nlinarith [P1, P2, b1, b2, inc]
  · push Not at all
    obtain ⟨u, hu, big⟩ := all
    obtain ⟨uK, un⟩ := Finset.mem_sdiff.mp hu
    have xu : H.edge x u ≠ true := fun t => un (Finset.mem_filter.mpr ⟨uK, t⟩)
    have ruH : row H H.I u = M := by
      have h1 := gH u
      have h2 := rowle u uK ⟨x, xi, xu⟩
      omega
    let R := H.I.filter (fun i => H.edge i u = true)
    have RI : R ⊆ H.I := Finset.filter_subset _ _
    have nR : num R = M := by rw [← ruH, row_card]
    have nS : num (H.I \ R) = r := by rw [num_sub RI, nR]; omega
    have Smem : ∀ i ∈ H.I \ R, i ∈ H.I ∧ H.edge i u ≠ true := by
      intro i hi
      obtain ⟨iI, iR⟩ := Finset.mem_sdiff.mp hi
      exact ⟨iI, fun t => iR (Finset.mem_filter.mpr ⟨iI, t⟩)⟩
    have Sdeg : ∀ i ∈ H.I \ R, deg H H.K i = r := by
      intro i hi
      obtain ⟨iI, iu⟩ := Smem i hi
      have h1 := clH i iI u uK iu
      have h2 := dall i iI
      omega
    have exw : ∃ w ∈ Nx, ∃ i ∈ H.I, H.edge i w ≠ true := by
      by_contra no
      push Not at no
      have same : ∀ i ∈ H.I \ R, H.K.filter (fun w => H.edge i w = true) = Nx := by
        intro i hi
        have sub : Nx ⊆ H.K.filter (fun w => H.edge i w = true) :=
          fun w hw => Finset.mem_filter.mpr ⟨NxK hw, no w hw i (Smem i hi).1⟩
        have h1 := Sdeg i hi
        rw [deg_card, ← nNx] at h1
        exact (Finset.eq_of_subset_of_card_le sub (by unfold num at h1; omega)).symm
      have Sne : (H.I \ R).Nonempty :=
        ⟨x, Finset.mem_sdiff.mpr ⟨xi, fun t => xu (Finset.mem_filter.mp t).2⟩⟩
      have Spr : H.I \ R ⊂ H.I := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun eq => ?_⟩
        have h5 : num (H.I \ R) = num H.I := by rw [eq]
        omega
      have hh := shH (H.I \ R) Spr Sne
      have sub : (H.K.filter fun w => ∃ y ∈ H.I \ R, H.edge y w = true) ⊆ Nx := by
        intro w hw
        obtain ⟨wK, y, yS, yw⟩ := Finset.mem_filter.mp hw
        rw [← same y yS]
        exact Finset.mem_filter.mpr ⟨wK, yw⟩
      have h3 := Finset.card_le_card sub
      have h4 : num Nx = Nx.card := rfl
      have h5 : num (H.I \ R) = (H.I \ R).card := rfl
      omega
    obtain ⟨w, wN, i, iI, iw⟩ := exw
    have rw' : row G G.I w ≤ M := by
      have h1 := gH w
      have h2 := rowle w (NxK wN) ⟨i, iI, iw⟩
      omega
    have b1 := bound out
    have b2 := bound (S := Nx.erase w) (f := fun v => row G G.I v) (c := c + 1)
      (fun u hu => up u (NxK (Finset.mem_of_mem_erase hu)))
    have ne' : num (Nx.erase w) = r - 1 := by
      have h1 := Finset.card_erase_of_mem wN
      have h2 := Finset.card_pos.mpr ⟨w, wN⟩
      have h4 : num Nx = Nx.card := rfl
      have h5 : num (Nx.erase w) = (Nx.erase w).card := rfl
      omega
    have sp := Finset.add_sum_erase Nx (fun v => row G G.I v) wN
    rw [nout] at b1
    rw [ne'] at b2
    subst rM
    nlinarith [P1, P2, b1, b2, inc, sp, rw']

end W199.Split
