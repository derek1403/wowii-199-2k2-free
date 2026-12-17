import W199.Split.Alt
import W199.Split.Closure

/-!
# Negative surplus (Proposition 7.3)

If `k < m` then the numerical conditions alone give a spanning alternating path.
-/

namespace W199.Split

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V : Type*} [DecidableEq V] {c : ℤ} {G H : SplitGraph V} {i u v x : V}

/-! ## Counting from `Num` -/

section Counting

open Finset

theorem degN (n : Num G c) (h : i ∈ G.I) : c ≤ deg G G.K i := by
  rw [deg_card]
  exact n.deg _ h

theorem rowN (n : Num G c) (h : u ∈ G.K) : row G G.I u ≤ c + 1 := by
  rw [row_card]
  exact n.row _ h

theorem deg_le_num (G : SplitGraph V) (S : Finset V) (i : V) : deg G S i ≤ num S := by
  rw [deg_card]
  exact Int.ofNat_le.mpr (card_filter_le _ _)

theorem diffN (n : Num G c) (hu : u ∈ G.K) (hv : v ∈ G.K) :
    ∑ i ∈ G.I, diff G u v i ≤ c := by
  let Z := (G.R u \ G.R v) ∪ (G.R v \ G.R u)
  have eq : Z = G.I.filter (fun i => G.edge i u ≠ G.edge i v) := by
    ext i
    simp only [Z,SplitGraph.R,mem_union,mem_sdiff,mem_filter]
    cases G.edge i u <;> cases G.edge i v <;> simp
  apply le_trans _ (n.dist u hu v hv)
  change _ ≤ num Z
  rw [eq,num,← sum_boole]
  apply sum_le_sum
  intro i _
  unfold diff bit
  cases G.edge i u <;> cases G.edge i v <;> decide

theorem plotN (n : Num G c) :
    2 * ∑ i ∈ G.I, deg G G.K i * (num G.K-deg G G.K i) ≤
    c*num G.K*(num G.K-1) := by
  have h : ∀ u ∈ G.K, (∑ v ∈ G.K, ∑ i ∈ G.I, diff G u v i) ≤ (num G.K-1)*c := by
    intro u hu
    rw [← add_sum_erase _ _ hu]
    have b := bound (S:=G.K.erase u) (f:=fun v => ∑ i ∈ G.I, diff G u v i)
      (fun v hv => diffN n hu (mem_erase.mp hv).2)
    have n := card_pos.mpr (show G.K.Nonempty from ⟨u,hu⟩)
    rw [show num (G.K.erase u) = num G.K-1 by unfold num; rw [card_erase_of_mem hu]; omega] at b
    simpa [diff_self] using b
  have z := bound h
  rw [pair_count] at z
  rw [mul_sum,show c*num G.K*(num G.K-1)=num G.K*((num G.K-1)*c) by ring]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) z
  intro i _
  ring

theorem deg_total (n : Num G c) :
    c * num G.I ≤ ∑ i ∈ G.I, deg G G.K i ∧ ∑ i ∈ G.I, deg G G.K i ≤ num G.K * (c + 1) := by
  constructor
  · rw [mul_comm]
    exact lower fun i hi => degN n hi
  · rw [sum_rows]
    exact bound fun u hu => rowN n hu

/-- Steps 1 and 2: `c ≤ k < 2c`. -/
theorem neg_k (hc : 3 ≤ c) (n : Num G c) (km : num G.K < num G.I) :
    c ≤ num G.K ∧ num G.K < 2 * c := by
  have kn : 0 ≤ num G.K := by unfold num; omega
  have ne : G.I.Nonempty := by
    rw [← card_pos]; unfold num at km kn; omega
  obtain ⟨y, hy⟩ := ne
  have ck : c ≤ num G.K := (degN n hy).trans (deg_le_num G G.K y)
  refine ⟨ck, ?_⟩
  by_contra big
  have big := not_lt.mp big
  obtain ⟨_, up⟩ := deg_total n
  have per : ∀ i ∈ G.I, c * (num G.K - deg G G.K i) ≤ deg G G.K i * (num G.K - deg G G.K i) := by
    intro i hi
    exact mul_le_mul_of_nonneg_right (degN n hi) (sub_nonneg.mpr (deg_le_num G G.K i))
  have a := sum_le_sum per
  have e : ∑ i ∈ G.I, c * (num G.K - deg G G.K i) =
      c * (num G.I * num G.K - ∑ i ∈ G.I, deg G G.K i) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rfl
  rw [e] at a
  have p := plotN n
  have cpos : 0 ≤ c := by omega
  have b := mul_le_mul_of_nonneg_left up cpos
  have pos : 0 < c * num G.K := mul_pos (by omega) (by omega)
  have t : (1 : ℤ) ≤ 2 * num G.I - 2 * c - 1 - num G.K := by omega
  have q := mul_le_mul_of_nonneg_left t pos.le
  linarith only [a, p, b, pos, q]

/-- Step 2: `m = k + 1`. -/
theorem neg_m (hc : 3 ≤ c) (n : Num G c) (km : num G.K < num G.I)
    (k2 : num G.K < 2 * c) : num G.I = num G.K + 1 := by
  obtain ⟨lo, up⟩ := deg_total n
  by_contra ne
  have t : num G.K + 2 ≤ num G.I := by omega
  have q := mul_le_mul_of_nonneg_left t (show 0 ≤ c by omega)
  linarith only [lo, up, q, k2]

/-- Step 4, the count: a closed extension with a missing incidence is impossible. -/
theorem neg_final (hc : 3 ≤ c) (n : Num G c) (m1 : num G.I = num G.K + 1)
    (k2 : num G.K < 2 * c) (e : ExtendsG G H)
    (closed : ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u ≠ true →
      deg H H.K i + row H H.I u ≤ num H.I - 1)
    (hx : x ∈ G.I) (hu : u ∈ G.K) (miss : H.edge x u ≠ true) : False := by
  obtain ⟨hK, hI, he⟩ := e
  rw [hK, hI] at closed
  have rc : c ≤ deg H G.K x :=
    (degN n hx).trans (ExtendsG.deg_le ⟨hK, hI, he⟩ G.K x)
  have rk : deg H G.K x ≤ num G.K - 1 := by
    rw [deg_card]
    have lt := card_lt_card (filter_ssubset.mpr ⟨u, hu, miss⟩ :
      G.K.filter (fun w => H.edge x w = true) ⊂ G.K)
    unfold num
    omega
  have per : ∀ w ∈ G.K, row G G.I w ≤
      bit H w x * (c + 1) + (1 - bit H w x) * (num G.K - deg H G.K x) := by
    intro w hw
    by_cases h : H.edge x w = true
    · have b : bit H w x = 1 := by simp [bit, h]
      rw [b]
      have := rowN n hw
      linarith only [this]
    · have b : bit H w x = 0 := by simp [bit, h]
      rw [b]
      have c1 := closed x hx w hw h
      have c2 := ExtendsG.row_le ⟨hK, hI, he⟩ G.I w
      linarith only [c1, c2, m1]
  have s := sum_le_sum per
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at s
  change _ ≤ deg H G.K x * (c + 1) + (num G.K - deg H G.K x) * (num G.K - deg H G.K x) at s
  obtain ⟨lo, _⟩ := deg_total n
  rw [sum_rows] at lo
  rw [m1] at lo
  have h1 := mul_nonneg (show 0 ≤ num G.K - deg H G.K x - 1 by omega)
    (show 0 ≤ deg H G.K x - c by omega)
  have h2 := mul_nonneg (show 0 ≤ 2 * c - num G.K - 1 by omega)
    (show 0 ≤ num G.K - deg H G.K x - 1 by omega)
  linarith only [s, lo, h1, h2, rk, k2]

end Counting

open List

/-! ## Alternating chains -/

section NegLists

variable {a b r t : Vertex V} {l p q : List (Vertex V)}

theorem inc_symm (h : Inc G a b) : Inc G b a := by
  cases a <;> cases b <;> exact h

theorem ichain_rev (h : l.IsChain (Inc G)) : l.reverse.IsChain (Inc G) :=
  isChain_reverse.mpr (h.imp fun _ _ e => inc_symm e)

theorem ichain_cat (h : p.IsChain (Inc G)) (g : q.IsChain (Inc G))
    (e : p.getLast? = some a) (f : q.head? = some b) (ab : Inc G a b) :
    (p ++ q).IsChain (Inc G) := by
  apply h.append g
  simpa [e, f] using ab

/-- The ends of an alternating chain determine its bias. -/
theorem ichain_bias (ch : IsChain (Inc G) l) (head : l.head? = some r)
    (last : l.getLast? = some t) : 2 * score bias l = bias r + bias t := by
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
      rw [getLast?_cons_of_ne_nil (by simp)] at last
      have h := ih ch.tail rfl last
      have xy := (isChain_cons_cons.mp ch).1
      have z : bias x + bias y = 0 := by
        cases x <;> cases y <;> first | exact False.elim xy | simp [bias]
      simp only [score, map_cons, sum_cons] at h ⊢
      omega

noncomputable def itouch (G : SplitGraph V) (a b : Vertex V) : ℤ := by
  classical
  exact if Inc G a b then 1 else 0

def isPt : Vertex V → ℤ
  | .inl _ => 0
  | .inr _ => 1

/-- The crossing count along an alternating chain. -/
theorem neg_alt_count (ch : IsChain (Inc G) l)
    (bar : ∀ p q, l = p ++ q → ∀ r t, p.getLast? = some r → q.head? = some t →
      Inc G (cl u) r → Inc G (pt i) t → False)
    (head : l.head? = some r) (last : l.getLast? = some t) :
    score (itouch G (pt i)) l + score (itouch G (cl u)) l + isPt t ≤
      score isPt l + itouch G (cl u) t + itouch G (pt i) r := by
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
      have bound : itouch G (cl u) x + itouch G (pt i) y ≤ isPt x := by
        cases x with
        | inl a =>
          cases y with
          | inl b => exact False.elim xy
          | inr j =>
            have e1 : itouch G (cl u) (Sum.inl a) = 0 := if_neg id
            have e2 : itouch G (pt i) (Sum.inr j) = 0 := if_neg id
            rw [e1, e2]
            simp [isPt]
        | inr j =>
          cases y with
          | inr b => exact False.elim xy
          | inl b =>
            have e : isPt (Sum.inr j : Vertex V) = 1 := rfl
            rw [e]
            unfold itouch; split <;> split <;>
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

theorem ibad_edge {H : SplitGraph V} (h : IsChain (Inc H) l) (g : ¬ IsChain (Inc G) l) :
    ∃ p q a b, l = p ++ a :: b :: q ∧ Inc H a b ∧ ¬ Inc G a b := by
  induction l with
  | nil => simp at g
  | cons a l ih =>
    cases l with
    | nil => simp at g
    | cons b t =>
      by_cases e : Inc G a b
      · obtain ⟨p, q, c, d, f, z⟩ := ih h.tail (fun x => g (isChain_cons_cons.mpr ⟨e, x⟩))
        exact ⟨a :: p, q, c, d, by rw [f]; rfl, z⟩
      · exact ⟨[], t, a, b, rfl, (isChain_cons_cons.mp h).1, e⟩

theorem iplus_edge (e : Inc (plus G i u) a b) (n : ¬ Inc G a b) :
    (a = pt i ∧ b = cl u) ∨ (a = cl u ∧ b = pt i) := by
  cases a with
  | inl v =>
    cases b with
    | inl => exact False.elim e
    | inr j =>
      simp only [Inc, plus, Bool.or_eq_true, decide_eq_true_eq] at e n
      obtain ⟨rfl, rfl⟩ := e.resolve_right n
      exact Or.inr ⟨rfl, rfl⟩
  | inr j =>
    cases b with
    | inr => exact False.elim e
    | inl v =>
      simp only [Inc, plus, Bool.or_eq_true, decide_eq_true_eq] at e n
      obtain ⟨rfl, rfl⟩ := e.resolve_right n
      exact Or.inl ⟨rfl, rfl⟩

theorem iplus_avoid (h : l.IsChain (Inc (plus G i u))) (miss : a ∉ l)
    (which : a = pt i ∨ a = cl u) : l.IsChain (Inc G) := by
  by_contra fail
  obtain ⟨p, q, x, y, rfl, e, n⟩ := ibad_edge h fail
  rcases iplus_edge e n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases which with rfl | rfl <;>
    simp at miss

theorem itouch_score (G : SplitGraph V) (i u : V) :
    score (itouch G (pt i)) (ground G) = deg G G.K i ∧
    score (itouch G (cl u)) (ground G) = row G G.I u ∧
    score isPt (ground G) = num G.I := by
  classical
  have f : ∀ v, itouch G (pt i) (cl v) = bit G v i := by
    intro v; unfold itouch bit
    by_cases h : G.edge i v = true <;> simp [pt, cl, Inc, h]
  have g : ∀ y, itouch G (cl u) (pt y) = bit G u y := by
    intro y; unfold itouch bit
    by_cases h : G.edge y u = true <;> simp [pt, cl, Inc, h]
  have zero : ∀ y, itouch G (pt i) (pt y) = 0 := fun _ => if_neg id
  have zero' : ∀ v, itouch G (cl u) (cl v) = 0 := fun _ => if_neg id
  have p1 : ∀ y : V, isPt (pt y) = 1 := fun _ => rfl
  have p0 : ∀ v : V, isPt (cl v) = 0 := fun _ => rfl
  simp only [score, ground, map_append, map_map, Function.comp_def,
    sum_append, f, g, zero, zero', p0, p1, Finset.sum_map_toList]
  simp [num, deg, row]

/-- The case of `aclosed_edge` in which the path runs `… i u …`. -/
theorem aclosed_core (km : num G.I = num G.K + 1) (nt : ¬ATrace G)
    (cover : Perm (p ++ pt i :: cl u :: q) (ground G))
    (ch : IsChain (Inc (plus G i u)) (p ++ pt i :: cl u :: q)) :
    deg G G.K i + row G G.I u ≤ num G.I - 1 := by
  have zz : p ++ pt i :: cl u :: q = (p ++ [pt i]) ++ (cl u :: q) := by simp
  rw [zz] at cover ch
  have nd := nodup_append.mp (cover.nodup_iff.mpr (ground_nd _))
  have split := isChain_append.mp ch
  have left := iplus_avoid split.1 (a := cl u)
    (fun m => nd.2.2 _ m _ mem_cons_self rfl) (Or.inr rfl)
  have right := iplus_avoid split.2.1 (a := pt i)
    (fun m => nd.2.2 (pt i) (by simp) _ m rfl) (Or.inl rfl)
  obtain ⟨r0, hr⟩ : ∃ r0, (p ++ [pt i]).head? = some r0 := by
    cases p <;> simp
  obtain ⟨t0, ht⟩ : ∃ t0, (cl u :: q).getLast? = some t0 := by
    cases h : (cl u :: q).getLast? with
    | none => simp at h
    | some t => exact ⟨t, rfl⟩
  have hb := ichain_bias ch (r := r0) (t := t0)
    (by rw [head?_append_of_ne_nil _ (by simp)]; exact hr)
    (by rw [getLast?_append_of_ne_nil _ (by simp)]; exact ht)
  have sb : score bias ((p ++ [pt i]) ++ (cl u :: q)) = -1 := by
    rw [show score bias ((p ++ [pt i]) ++ (cl u :: q)) = score bias (ground G)
      from (cover.map _).sum_eq, ground_bias]
    unfold num at km
    omega
  rw [sb] at hb
  obtain ⟨y0, rfl⟩ : ∃ y0, r0 = pt y0 := by
    cases r0 with
    | inr y => exact ⟨y, rfl⟩
    | inl v => cases t0 <;> simp only [bias] at hb <;> omega
  obtain ⟨yk, rfl⟩ : ∃ yk, t0 = pt yk := by
    cases t0 with
    | inr y => exact ⟨y, rfl⟩
    | inl v =>
      simp only [bias, pt] at hb
      omega
  have lastB : (cl u :: q).reverse.getLast? = some (cl u) := by
    rw [getLast?_reverse]; rfl
  have headA : (p ++ [pt i]).reverse.head? = some (pt i) := by simp
  have lastA : (p ++ [pt i]).getLast? = some (pt i) := by simp
  -- the virtual crossing
  have v0 : itouch G (cl u) (pt y0) = 0 := by
    unfold itouch
    split
    · rename_i e
      exact (nt ⟨(cl u :: q).reverse ++ (p ++ [pt i]),
        ((reverse_perm _).append_right _).trans (perm_append_comm.trans cover),
        ichain_cat (ichain_rev right) left lastB hr e⟩).elim
    · rfl
  have barA : ∀ p1 q1, (p ++ [pt i]).reverse = p1 ++ q1 → ∀ r t, p1.getLast? = some r →
      q1.head? = some t → Inc G (cl u) r → Inc G (pt i) t → False := by
    intro p1 q1 eq r t h k ur it
    have np : p1 ≠ [] := by intro e; simp [e] at h
    have eA : p ++ [pt i] = q1.reverse ++ p1.reverse := by
      rw [← reverse_append, ← eq, reverse_reverse]
    have hp1 : p1.head? = some (pt i) := by
      have z := headA
      rw [eq, head?_append_of_ne_nil _ np] at z
      exact z
    rw [eA] at left cover
    obtain ⟨c1, c2, _⟩ := isChain_append.mp left
    have c1' : q1.IsChain (Inc G) := by simpa using ichain_rev c1
    apply nt
    refine ⟨(cl u :: q).reverse ++ (p1.reverse ++ q1), ?_, ?_⟩
    · exact ((reverse_perm _).append
        (perm_append_comm.trans ((reverse_perm q1).symm.append_right _))).trans
        (perm_append_comm.trans cover)
    · exact ichain_cat (ichain_rev right)
        (ichain_cat c2 c1' (by rw [getLast?_reverse]; exact hp1) k it) lastB
        (by rw [head?_append_of_ne_nil _ (by simpa using np), head?_reverse]; exact h) ur
  have barB : ∀ p1 q1, (cl u :: q).reverse = p1 ++ q1 → ∀ r t, p1.getLast? = some r →
      q1.head? = some t → Inc G (cl u) r → Inc G (pt i) t → False := by
    intro p1 q1 eq r t h k ur it
    have nq : q1 ≠ [] := by intro e; simp [e] at k
    have eB : cl u :: q = q1.reverse ++ p1.reverse := by
      rw [← reverse_append, ← eq, reverse_reverse]
    have hq1 : q1.getLast? = some (cl u) := by
      have z := lastB
      rw [eq, getLast?_append_of_ne_nil _ nq] at z
      exact z
    rw [eB] at right cover
    obtain ⟨c1, c2, _⟩ := isChain_append.mp right
    have c1' : q1.IsChain (Inc G) := by simpa using ichain_rev c1
    apply nt
    refine ⟨(p ++ [pt i]) ++ (q1 ++ p1.reverse), ?_, ?_⟩
    · exact (((reverse_perm q1).symm.append_right _).append_left _).trans cover
    · exact ichain_cat left
        (ichain_cat c1' c2 hq1 (by rw [head?_reverse]; exact h) ur) lastA
        (by rw [head?_append_of_ne_nil _ nq]; exact k) it
  have cA := neg_alt_count (ichain_rev left) barA (r := pt i) (t := pt y0) headA
    (by rw [getLast?_reverse]; exact hr)
  have cB := neg_alt_count (ichain_rev right) barB (r := pt yk) (t := cl u)
    (by rw [head?_reverse]; exact ht) lastB
  have tot : ∀ f : Vertex V → ℤ, score f (p ++ [pt i]).reverse +
      score f (cl u :: q).reverse = score f (ground G) := by
    intro f
    have z := (cover.map f).sum_eq
    have a1 : score f (p ++ [pt i]).reverse = score f (p ++ [pt i]) :=
      ((reverse_perm _).map f).sum_eq
    have a2 : score f (cl u :: q).reverse = score f (cl u :: q) :=
      ((reverse_perm _).map f).sum_eq
    rw [a1, a2]
    rw [map_append, sum_append] at z
    exact z
  obtain ⟨f1, f2, f3⟩ := itouch_score G i u
  have s1 : itouch G (pt i) (pt i) = 0 := if_neg id
  have s2 : itouch G (cl u) (cl u) = 0 := if_neg id
  have s3 : itouch G (pt i) (pt yk) = 0 := if_neg id
  have s4 : isPt (pt y0) = 1 := rfl
  have s5 : isPt (cl u) = 0 := rfl
  have t1 := tot (itouch G (pt i))
  have t2 := tot (itouch G (cl u))
  have t3 := tot isPt
  rw [s4, v0, s1] at cA
  rw [s5, s2, s3] at cB
  linarith only [cA, cB, t1, t2, t3, f1, f2, f3]

end NegLists

/-- Closure for spanning alternating paths when `m = k + 1`: adding a missing incidence of
degree sum at least `m` preserves non-existence of a spanning alternating path. -/
theorem aclosed_edge (km : num G.I = num G.K + 1) (nt : ¬ATrace G)
    (yes : ATrace (plus G i u)) : deg G G.K i + row G G.I u ≤ num G.I - 1 := by
  obtain ⟨l, p, h⟩ := yes
  change l.Perm (ground G) at p
  obtain ⟨r, q, a, b, eq, e', n⟩ := ibad_edge (G := G) h (fun g => nt ⟨_, p, g⟩)
  subst eq
  rcases iplus_edge e' n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact aclosed_core km nt p h
  · have eq : q.reverse ++ pt i :: cl u :: r.reverse = (r ++ cl u :: pt i :: q).reverse := by
      simp
    apply aclosed_core km nt (p := q.reverse) (q := r.reverse) <;> rw [eq]
    · exact (reverse_perm _).trans p
    · exact ichain_rev h

/-- Every missing incidence has degree sum at most `m - 1`. -/
def AClosed (H : SplitGraph V) : Prop :=
  ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u ≠ true → deg H H.K i + row H H.I u ≤ num H.I - 1

theorem aclose_exists (km : num G.I = num G.K + 1) (nt : ¬ATrace G) :
    ∃ H, ExtendsG G H ∧ ¬ATrace H ∧ AClosed H := by
  classical
  have ex : ∃ n, ∃ H, ExtendsG G H ∧ ¬ ATrace H ∧ (holes H).card = n :=
    ⟨_, G, ExtendsG.refl G, nt, rfl⟩
  obtain ⟨H, e, b, hc⟩ := Nat.find_spec ex
  refine ⟨H, e, b, ?_⟩
  intro i hi u hu miss
  have km' : num H.I = num H.K + 1 := by rw [e.1, e.2.1]; exact km
  apply aclosed_edge km' b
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

/-! ## The complete case -/

theorem interleave (us : List V) : ∀ ys : List V, us.length = ys.length → ∀ y0,
    (∀ u ∈ us, ∀ y ∈ y0 :: ys, G.edge y u = true) →
    ∃ l : List (Vertex V), l.Perm (us.map cl ++ (y0 :: ys).map pt) ∧ l.IsChain (Inc G) ∧
      l.head? = some (pt y0) := by
  induction us with
  | nil =>
    intro ys len y0 _
    cases ys with
    | nil => exact ⟨[pt y0], by simp, by simp, rfl⟩
    | cons => simp at len
  | cons u us ih =>
    intro ys len y0 all
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨l, pl, ch, hl⟩ := ih ys (by simpa using len) y
        (fun v hv z hz => all v (mem_cons_of_mem _ hv) z (mem_cons_of_mem _ hz))
      refine ⟨pt y0 :: cl u :: l, ?_, ?_, rfl⟩
      · have a : (pt y0 :: cl u :: l).Perm
            (pt y0 :: ((cl u :: us.map cl) ++ (pt y :: ys.map pt))) := (pl.cons _).cons _
        exact a.trans (perm_middle (l₁ := cl u :: us.map cl) (a := pt y0)
          (l₂ := pt y :: ys.map pt)).symm
      · cases l with
        | nil => simp at hl
        | cons w l =>
          obtain rfl : w = pt y := by simpa using hl
          have e1 : Inc G (pt y0) (cl u) := all u mem_cons_self y0 mem_cons_self
          have e2 : Inc G (cl u) (pt y) := all u mem_cons_self y (by simp)
          exact isChain_cons_cons.mpr ⟨e1, isChain_cons_cons.mpr ⟨e2, ch⟩⟩

theorem complete_atrace (km : num G.I = num G.K + 1)
    (comp : ∀ i ∈ G.I, ∀ u ∈ G.K, G.edge i u = true) : ATrace G := by
  have lenI : G.I.toList.length = G.I.card := Finset.length_toList _
  have lenK : G.K.toList.length = G.K.card := Finset.length_toList _
  unfold num at km
  cases h : G.I.toList with
  | nil =>
    rw [h] at lenI
    simp at lenI
    omega
  | cons y0 ys =>
    rw [h] at lenI
    simp at lenI
    obtain ⟨l, pl, ch, _⟩ := interleave (G := G) G.K.toList ys (by omega) y0
      (fun u hu y hy => comp y (Finset.mem_toList.mp (h ▸ hy)) u (Finset.mem_toList.mp hu))
    exact ⟨l, by unfold ground; rw [h]; exact pl, ch⟩

/-- Proposition 7.3 (negative surplus). -/
theorem neg_atrace (hc : 3 ≤ c) (n : Num G c) (km : num G.K < num G.I) : ATrace G := by
  by_contra nt
  obtain ⟨kc, k2⟩ := neg_k hc n km
  have m1 := neg_m hc n km k2
  obtain ⟨H, e, nH, closed⟩ := aclose_exists m1 nt
  by_cases comp : ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u = true
  · exact nH (complete_atrace (by rw [e.1, e.2.1]; exact m1) comp)
  · push Not at comp
    obtain ⟨x, hx, u0, hu0, miss⟩ := comp
    exact neg_final hc n m1 k2 e closed (e.2.1 ▸ hx) (e.1 ▸ hu0) miss

end W199.Split

open W199.Split in
#print axioms neg_atrace
