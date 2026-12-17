import W199.Split.Alt
import W199.Split.ALower

/-!
# Balanced surplus: basic tools

Single alternating blocks, the trivial absence of clique-ended paths when `k = m`, and the
counting lemmas of `Dist.lean`/`Tuple.lean` restated from `Num`.
-/

namespace W199.Split

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V : Type*} [DecidableEq V] {c : ℤ} {G : SplitGraph V} {x : V}

section Blocks

open List

theorem Alt.inc {L : Block V} (b : Alt G L) : IsChain (Inc G) L.vs := by
  induction b with
  | one u => simp [tip]
  | @join L R y l r a b il ir =>
    have h : IsChain (Inc G) ([pt y] ++ R.vs) := by
      apply IsChain.append (by simp) ir
      simpa [r.ends.1, Inc, cl, pt] using b
    apply il.append h
    simpa [l.ends.2, Inc, cl, pt] using a

/-- A legal single block whose last vertex sees `x` gives a spanning alternating path. -/
theorem atrace_of_block {D : Block V} (old : Legal G x [D]) (e : Sees G x D.b) :
    ATrace G := by
  have g := old.1 D (by simp)
  refine ⟨D.vs ++ [pt x], ?_, ?_⟩
  · have h := old.2
    simp only [flat, flatMap_cons, flatMap_nil, append_nil] at h
    exact perm_append_comm.trans h
  · apply g.inc.append (by simp)
    simpa [g.ends.2, Inc, cl, pt] using e

/-- With `k = m` there is no clique-ended Hamiltonian path. -/
theorem no_ktrace (km : num G.K = num G.I) : ¬KTrace G := by
  rintro ⟨l, p, ch, e⟩
  have h := ended_score ch e
  rw [show score bias l = score bias (ground G) from (p.map _).sum_eq, ground_bias] at h
  unfold num at km
  omega

theorem single_block (km : num G.K = num G.I) {F : List (Block V)} (old : Legal G x F) :
    ∃ D, F = [D] := by
  have h := number_blocks old
  unfold num at km
  have : F.length = 1 := by omega
  exact List.length_eq_one_iff.mp this

theorem bal_protected (km : num G.K = num G.I) (nt : ¬ATrace G) : Protected G x [] :=
  Or.inl ⟨rfl, fun D T l e => by
    obtain ⟨D', h⟩ := single_block km l
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact nt (atrace_of_block l e)⟩

theorem legal_of_cov {D : Block V} (cv : Cov G [D] G.K (G.I.erase x)) (xi : x ∈ G.I) :
    Legal G x [D] := by
  obtain ⟨g, nd, ca, cb⟩ := cv
  refine ⟨g, ?_⟩
  have nd' : (pt x :: flat [D]).Nodup :=
    nodup_cons.mpr ⟨fun m => Finset.notMem_erase x G.I ((cb x).mp m), nd⟩
  rw [perm_ext_iff_of_nodup nd' (ground_nd G)]
  rintro (v | i)
  · simpa [ground, cl, pt] using ca v
  · have h := cb i
    rw [Finset.mem_erase] at h
    have e1 : (Sum.inr i : Vertex V) ∈ ground G ↔ i ∈ G.I := by simp [ground, cl, pt]
    have e2 : (Sum.inr i : Vertex V) ∈ pt x :: flat [D] ↔ i = x ∨ pt i ∈ flat [D] := by
      simp [pt]
    rw [e1, e2, h]
    constructor
    · rintro (rfl | h)
      exacts [xi, h.2]
    · intro hi
      by_cases e : i = x
      exacts [Or.inl e, Or.inr ⟨e, hi⟩]

/-- A complete balanced graph has a spanning alternating path. -/
theorem bal_complete {H : SplitGraph V} (comp : ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u = true)
    (km : H.K.card = H.I.card) (ne : H.I.Nonempty) : ATrace H := by
  classical
  obtain ⟨x, xi⟩ := ne
  have ip := Finset.card_pos.mpr ⟨x, xi⟩
  have kp : 0 < H.K.card := by omega
  obtain ⟨u1, u1K⟩ := Finset.card_pos.mp kp
  have c0 := cov_tip (cov_nil H) (u := u1) (by simp)
  have e1 : (H.K \ insert u1 ∅).card + 1 = H.K.card := by
    rw [Finset.sdiff_insert, Finset.sdiff_empty, Finset.card_erase_of_mem u1K]
    omega
  have e2 : (H.I.erase x).card + 1 = H.I.card := by
    rw [Finset.card_erase_of_mem xi]
    omega
  obtain ⟨D, A, cv, db, sub, cnt⟩ := cov_chain (Hs := H.K) (H.I.erase x) c0
    (fun z hz h hh => comp z (Finset.mem_of_mem_erase hz) h hh)
    (Finset.disjoint_empty_right _) (show (tip u1).b ∈ H.K from u1K) (by omega)
  have AK : A = H.K := by
    apply Finset.Subset.antisymm
    · intro u hu
      rcases sub u hu with h | h
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact u1K
        · exact absurd h (Finset.notMem_empty _)
      · exact h
    · have z : (H.K \ A).card = 0 := by omega
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp z)
  rw [AK, Finset.empty_union] at cv
  exact atrace_of_block (legal_of_cov cv xi) (comp x xi _ db)

/-- Deleting a point of a balanced graph with (SH-prop) gives a graph of `ClassF`. -/
theorem dropN (s : Num G c) (kne : G.K.Nonempty)
    (sh : ∀ S ⊂ G.I, S.Nonempty →
      S.card + 1 ≤ (G.K.filter fun u => ∃ y ∈ S, G.edge y u = true).card)
    (xi : x ∈ G.I) : ClassF (Drop G x) c := by
  have vs : ∀ u y, y ∈ (Drop G x).R u ↔ y ∈ G.R u ∧ y ≠ x := by
    intro u y
    rw [SplitGraph.R, Finset.mem_filter, SplitGraph.R, Finset.mem_filter]
    simp only [Drop, Finset.mem_erase]
    tauto
  refine ⟨kne, fun i h => s.deg i (Finset.mem_erase.mp h).2, ?_, ?_, ?_⟩
  · intro u hu
    apply le_trans _ (s.row u hu)
    exact Int.ofNat_le.mpr (Finset.card_le_card (fun y h => ((vs u y).mp h).1))
  · intro u hu v hv
    apply le_trans _ (s.dist u hu v hv)
    apply Int.ofNat_le.mpr
    apply Finset.card_le_card
    intro y h
    simp only [Finset.mem_union, Finset.mem_sdiff, vs] at h ⊢
    tauto
  · intro S hS ne
    exact sh S (Finset.ssubset_of_subset_of_ssubset hS (Finset.erase_ssubset xi)) ne

end Blocks

/-! ## Counting from `Num` -/

section Counting

open Finset

variable {A B S Q : Finset V} {i u v : V}

theorem b_degN (n : Num G c) (h : i ∈ G.I) : c ≤ deg G G.K i := by
  rw [deg_card]
  exact n.deg _ h

theorem b_rowN (n : Num G c) (h : u ∈ G.K) : row G G.I u ≤ c + 1 := by
  rw [row_card]
  exact n.row _ h

theorem b_deg_le_num (G : SplitGraph V) (S : Finset V) (i : V) : deg G S i ≤ num S := by
  rw [deg_card]
  exact Int.ofNat_le.mpr (card_filter_le _ _)

theorem b_diffN (n : Num G c) (hu : u ∈ G.K) (hv : v ∈ G.K) :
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

theorem b_plotN (n : Num G c) :
    2 * ∑ i ∈ G.I, deg G G.K i * (num G.K-deg G G.K i) ≤
    c*num G.K*(num G.K-1) := by
  have h : ∀ u ∈ G.K, (∑ v ∈ G.K, ∑ i ∈ G.I, diff G u v i) ≤ (num G.K-1)*c := by
    intro u hu
    rw [← add_sum_erase _ _ hu]
    have b := bound (S:=G.K.erase u) (f:=fun v => ∑ i ∈ G.I, diff G u v i)
      (fun v hv => b_diffN n hu (mem_erase.mp hv).2)
    have n := card_pos.mpr (show G.K.Nonempty from ⟨u,hu⟩)
    rw [show num (G.K.erase u) = num G.K-1 by unfold num; rw [card_erase_of_mem hu]; omega] at b
    simpa [diff_self] using b
  have z := bound h
  rw [pair_count] at z
  rw [mul_sum,show c*num G.K*(num G.K-1)=num G.K*((num G.K-1)*c) by ring]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) z
  intro i _
  ring

theorem b_deg_total (n : Num G c) :
    c * num G.I ≤ ∑ i ∈ G.I, deg G G.K i ∧ ∑ i ∈ G.I, deg G G.K i ≤ num G.K * (c + 1) := by
  constructor
  · rw [mul_comm]
    exact lower fun i hi => b_degN n hi
  · rw [sum_rows]
    exact bound fun u hu => b_rowN n hu


theorem incN (s : Num G c) (sub : S ⊆ G.I) : c * num S ≤ ∑ v ∈ G.K, row G S v := by
  rw [← sum_rows, mul_comm]
  exact lower fun i m => b_degN s (sub m)

theorem num_ge (s : Num G c) (xi : x ∈ G.I) : c ≤ num G.K :=
  (b_degN s xi).trans (b_deg_le_num G G.K x)

/-- First bound of (3). -/
theorem excess1N (s : Num G c) (d : Cut G A B Q) :
    (∑ i ∈ G.I \ Q, (deg G G.K i - c)) ≤
      (c + 1) * num B - c * num Q + (num A - c) * (num G.I - num Q) := by
  have h1 : ∑ i ∈ G.I \ Q, deg G A i ≤ num (G.I \ Q) * num A :=
    bound (fun i _ => by rw [deg_card]; exact Int.ofNat_le.mpr (card_filter_le _ _))
  rw [num_sub d.qi] at h1
  have h2 : ∑ i ∈ G.I, deg G B i ≤ num B * (c + 1) := by
    rw [sum_rows]
    exact bound fun u hu => b_rowN s (d.bsub hu)
  have h3 : num Q * c ≤ ∑ i ∈ Q, deg G B i :=
    lower fun i hi => by rw [(d.onQ hi).2]; exact b_degN s (d.qi hi)
  have h4 := sum_sdiff (f := deg G B) d.qi
  have h5 : ∀ i ∈ G.I \ Q, deg G G.K i - c = deg G B i + deg G A i - c :=
    fun i _ => by rw [d.split i]
  rw [sum_congr rfl h5, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    show ((G.I \ Q).card : ℤ) = num G.I - num Q from num_sub d.qi]
  linarith only [h1, h2, h3, h4]

/-- The cross-distance count with loss `max 0 (c - e)`, using `d(y) ≤ p` for all points. -/
theorem crossN (s : Num G c) (d : Cut G A B Q)
    (du : ∀ i ∈ G.I, deg G G.K i ≤ num B) :
    (num G.I - num Q) * (4 * c * (num G.K - c) - (num A - num B) ^ 2) ≤
    4 * max 0 (c - num A) * (∑ i ∈ G.I \ Q, (deg G G.K i - c)) +
      8 * c * num A * (num B - num Q) := by
  have an : 0 ≤ num A := by unfold num; omega
  have all : (∑ i ∈ G.I, sep G A B i) ≤ num B * (num A * c) := by
    unfold sep
    rw [← pair_count]
    exact bound fun u hu => bound fun v hv => b_diffN s (d.bsub hu) (d.ak hv)
  have q := lower (S := Q) (f := sep G A B) (c := num A * c) (by
    intro i h
    unfold sep
    rw [(d.onQ h).1, (d.onQ h).2]
    simpa using mul_le_mul_of_nonneg_left (b_degN s (d.qi h)) an)
  have w : num G.K = num B + num A := by rw [d.bk, num_sub d.ak]; omega
  have point : ∀ i ∈ G.I \ Q,
      4 * c * (num G.K - c) - (num A - num B) ^ 2 -
        4 * max 0 (c - num A) * (deg G G.K i - c) ≤ 8 * sep G A B i := by
    intro i hi
    have a := du i (mem_sdiff.mp hi).1
    have b := b_degN s (mem_sdiff.mp hi).1
    have l : c - num A ≤ max 0 (c - num A) := le_max_right _ _
    have z : c * (num G.K - c) - max 0 (c - num A) * (deg G G.K i - c) ≤
        deg G G.K i * (num G.K - deg G G.K i) := by
      linarith only [mul_nonneg (sub_nonneg.mpr b)
        (show 0 ≤ num G.K - c - deg G G.K i + max 0 (c - num A) by linarith)]
    have sq := sq_nonneg (2 * deg G B i - 2 * deg G A i + num A - num B)
    unfold sep
    rw [w, ← d.split i] at z ⊢
    linarith only [sq, z]
  have a := sum_le_sum point
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum] at a
  rw [show ((G.I \ Q).card : ℤ) = num G.I - num Q from num_sub d.qi] at a
  linarith only [a, all, q, sum_sdiff (f := sep G A B) d.qi]

/-- `k ≤ 2c` when no point is universal (Section 5). -/
theorem upperN (s : Num G c) (hc : 3 ≤ c) (km : num G.K = num G.I) (kp : 1 ≤ num G.K)
    (du : ∀ i ∈ G.I, deg G G.K i ≤ num G.K - 1) : num G.K ≤ 2 * c := by
  have point : ∀ i ∈ G.I, c * (num G.K - 1) ≤
      (c - 1) * deg G G.K i + deg G G.K i * (num G.K - deg G G.K i) := by
    intro i hi
    linarith only [mul_nonneg (sub_nonneg.mpr (b_degN s hi)) (sub_nonneg.mpr (du i hi))]
  have a := lower point
  rw [sum_add_distrib, ← mul_sum, ← km] at a
  have r2 := mul_le_mul_of_nonneg_left (b_deg_total s).2 (show 0 ≤ c - 1 by omega)
  have ps := b_plotN s
  by_contra h
  push Not at h
  have h1 := mul_le_mul_of_nonneg_left (show 2 * c ≤ num G.K - 1 by omega)
    (show 0 ≤ c by omega)
  have big : 0 < num G.K * (c * (num G.K - 1) - 2 * c ^ 2 + 2) :=
    mul_pos (by omega) (by linarith)
  linarith only [a, r2, ps, big]

/-- The final computation of Section 7. -/
theorem bal_numeric {c k e p q t X : ℤ} (hc : 3 ≤ c) (pk : p = k - e)
    (mc : k = q + 2 * (p - q + 1) + t) (ec : e = (p - q + 1) + t + 1)
    (t0 : 0 ≤ t) (q1 : 1 ≤ q) (qp : q + 1 ≤ p) (cp : c ≤ p)
    (k2c : k ≤ 2 * c) (d1 : 2 * c - k ≤ 1)
    (X1 : X ≤ (c + 1) * p - c * q + (e - c) * (k - q))
    (X4 : (k - q) * (4 * c * (k - c) - (e - p) ^ 2) ≤
      4 * max 0 (c - e) * X + 8 * c * e * (p - q)) : False := by
  have ce : e ≤ c := by omega
  rw [max_eq_right (by omega)] at X4
  have hq : q = t + 2 - e + p := by omega
  subst hq
  subst pk
  have e3 : 3 ≤ e := by omega
  have LX := mul_le_mul_of_nonneg_left X1 (show 0 ≤ 4 * (c - e) by omega)
  have key : 4 * (c - e) * (c * e - (k - e)) + 4 * c * e * (t + 2) ≤
      (2 * e - t - 2) * (4 * e * (2 * c - k) + (2 * c - k) ^ 2) := by
    linarith only [LX, X4]
  have h3 : 0 ≤ (e - 3) * c := mul_nonneg (by omega) (by omega)
  have A1 : 0 ≤ (c - e) * (c * e - (k - e)) := mul_nonneg (by omega) (by linarith)
  have A2 : 0 ≤ c * e * t := mul_nonneg (mul_nonneg (by omega) (by omega)) t0
  have A3 : 0 ≤ e * (c - e) := mul_nonneg (by omega) (by omega)
  have A4 : 0 ≤ e * t := mul_nonneg (by omega) t0
  have hk : k = 2 * c ∨ k = 2 * c - 1 := by omega
  rcases hk with rfl | rfl
  · linarith only [key, A1, A2, h3, hc]
  · linarith only [key, A1, A2, A3, A4, e3, t0]

end Counting

/-! ## Alternating chains (as in `Neg.lean`) -/

section BalChains

open List

variable {a b r t : Vertex V} {l p q : List (Vertex V)} {i u : V}

theorem b_inc_symm (h : Inc G a b) : Inc G b a := by
  cases a <;> cases b <;> exact h

theorem b_ichain_rev (h : l.IsChain (Inc G)) : l.reverse.IsChain (Inc G) :=
  isChain_reverse.mpr (h.imp fun _ _ e => b_inc_symm e)

theorem b_ichain_cat (h : p.IsChain (Inc G)) (g : q.IsChain (Inc G))
    (e : p.getLast? = some a) (f : q.head? = some b) (ab : Inc G a b) :
    (p ++ q).IsChain (Inc G) := by
  apply h.append g
  simpa [e, f] using ab


noncomputable def b_itouch (G : SplitGraph V) (a b : Vertex V) : ℤ := by
  classical
  exact if Inc G a b then 1 else 0

def b_isPt : Vertex V → ℤ
  | .inl _ => 0
  | .inr _ => 1

theorem b_ibad_edge {H : SplitGraph V} (h : IsChain (Inc H) l) (g : ¬ IsChain (Inc G) l) :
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

theorem b_iplus_edge (e : Inc (plus G i u) a b) (n : ¬ Inc G a b) :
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

theorem b_iplus_avoid (h : l.IsChain (Inc (plus G i u))) (miss : a ∉ l)
    (which : a = pt i ∨ a = cl u) : l.IsChain (Inc G) := by
  by_contra fail
  obtain ⟨p, q, x, y, rfl, e, n⟩ := b_ibad_edge h fail
  rcases b_iplus_edge e n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases which with rfl | rfl <;>
    simp at miss

theorem b_itouch_score (G : SplitGraph V) (i u : V) :
    score (b_itouch G (pt i)) (ground G) = deg G G.K i ∧
    score (b_itouch G (cl u)) (ground G) = row G G.I u ∧
    score b_isPt (ground G) = num G.I := by
  classical
  have f : ∀ v, b_itouch G (pt i) (cl v) = bit G v i := by
    intro v; unfold b_itouch bit
    by_cases h : G.edge i v = true <;> simp [pt, cl, Inc, h]
  have g : ∀ y, b_itouch G (cl u) (pt y) = bit G u y := by
    intro y; unfold b_itouch bit
    by_cases h : G.edge y u = true <;> simp [pt, cl, Inc, h]
  have zero : ∀ y, b_itouch G (pt i) (pt y) = 0 := fun _ => if_neg id
  have zero' : ∀ v, b_itouch G (cl u) (cl v) = 0 := fun _ => if_neg id
  have p1 : ∀ y : V, b_isPt (pt y) = 1 := fun _ => rfl
  have p0 : ∀ v : V, b_isPt (cl v) = 0 := fun _ => rfl
  simp only [score, ground, map_append, map_map, Function.comp_def,
    sum_append, f, g, zero, zero', p0, p1, Finset.sum_map_toList]
  simp [num, deg, row]


end BalChains

end W199.Split
