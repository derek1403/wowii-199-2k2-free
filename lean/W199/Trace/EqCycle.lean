import Mathlib

/-!
# Hamiltonian cycles in balanced bipartite graphs (Moon–Moser via closure)

A bipartite graph between disjoint finsets `A` and `S` of equal size `ℓ ≥ 2` is given by a
relation `E a s` (`a ∈ A`, `s ∈ S`). If `d(a) + d(s) ≥ ℓ + 1` for all `a ∈ A`, `s ∈ S`, then
there is a Hamiltonian cycle, presented as a spanning list path with linked ends.
-/

namespace W199.EqCyc

open List
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {E : V → V → Prop} {A S T : Finset V} {a s x y : V}
  {l p q : List V}

/-- The symmetric adjacency of the bipartite graph. -/
def Lk (E : V → V → Prop) (x y : V) : Prop := E x y ∨ E y x

theorem Lk.symm {x y : V} (h : Lk E x y) : Lk E y x := Or.symm h

/-- A spanning path of `T` from `x` to `y`, as a list. -/
structure Pth (E : V → V → Prop) (T : Finset V) (l : List V) (x y : V) : Prop where
  chain : l.IsChain (Lk E)
  nodup : l.Nodup
  mem : ∀ v, v ∈ l ↔ v ∈ T
  head : l.head? = some x
  last : l.getLast? = some y

/-- A Hamiltonian cycle on `T`: a spanning path whose ends are linked. -/
def HamCyc (E : V → V → Prop) (T : Finset V) : Prop :=
  ∃ l x y, Pth E T l x y ∧ Lk E y x

theorem chain_rev (h : l.IsChain (Lk E)) : l.reverse.IsChain (Lk E) :=
  isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

theorem Pth.rev (h : Pth E T l x y) : Pth E T l.reverse y x :=
  ⟨chain_rev h.chain, nodup_reverse.mpr h.nodup, fun v => by rw [mem_reverse]; exact h.mem v,
    by rw [head?_reverse]; exact h.last, by rw [getLast?_reverse]; exact h.head⟩

/-- Rotation of a cycle. -/
theorem Pth.rot {r t : V} (h : Pth E T (p ++ q) x y) (w : Lk E y x)
    (hr : p.getLast? = some r) (ht : q.head? = some t) :
    Pth E T (q ++ p) t r ∧ Lk E r t := by
  have np : p ≠ [] := by rintro rfl; simp at hr
  have nq : q ≠ [] := by rintro rfl; simp at ht
  obtain ⟨cp, cq, mid⟩ := isChain_append.mp h.chain
  have hx : p.head? = some x := by rw [← head?_append_of_ne_nil _ np]; exact h.head
  have hy : q.getLast? = some y := by rw [← getLast?_append_of_ne_nil _ nq]; exact h.last
  refine ⟨⟨isChain_append.mpr ⟨cq, cp, ?_⟩, ?_, ?_, ?_, ?_⟩,
    mid r (Option.mem_def.mpr hr) t (Option.mem_def.mpr ht)⟩
  · intro u hu v hv
    obtain rfl : y = u := Option.some.inj (hy.symm.trans (Option.mem_def.mp hu))
    obtain rfl : x = v := Option.some.inj (hx.symm.trans (Option.mem_def.mp hv))
    exact w
  · exact (perm_append_comm.nodup_iff).mp h.nodup
  · intro v
    rw [← h.mem v, mem_append, mem_append, or_comm]
  · rw [head?_append_of_ne_nil _ nq]; exact ht
  · rw [getLast?_append_of_ne_nil _ np]; exact hr

theorem bad_edge {E' : V → V → Prop} {l : List V} (h : l.IsChain (Lk E'))
    (g : ¬ l.IsChain (Lk E)) :
    ∃ p q u v, l = p ++ u :: v :: q ∧ Lk E' u v ∧ ¬ Lk E u v := by
  induction l with
  | nil => simp at g
  | cons a l ih =>
    cases l with
    | nil => simp at g
    | cons b t =>
      by_cases e : Lk E a b
      · obtain ⟨p, q, c, d, f, z⟩ := ih h.tail (fun x => g (isChain_cons_cons.mpr ⟨e, x⟩))
        exact ⟨a :: p, q, c, d, by rw [f]; rfl, z⟩
      · exact ⟨[], t, a, b, rfl, (isChain_cons_cons.mp h).1, e⟩

/-- Add the edge `a s`. -/
def plus (E : V → V → Prop) (a s : V) : V → V → Prop := fun x y => E x y ∨ (x = a ∧ y = s)

theorem plus_edge {u v : V} (e : Lk (plus E a s) u v) (n : ¬ Lk E u v) :
    (u = a ∧ v = s) ∨ (u = s ∧ v = a) := by
  unfold Lk plus at e
  unfold Lk at n
  tauto

/-- A path of `E + as` whose ends are `a` and `s` and which has at least three vertices does
not use the new edge. -/
theorem ends_chain (h : Pth (plus E a s) T l x y) (xy : (x = a ∧ y = s) ∨ (x = s ∧ y = a))
    (len : 3 ≤ l.length) : l.IsChain (Lk E) := by
  by_contra fail
  obtain ⟨p, q, u, v, rfl, e, n⟩ := bad_edge h.chain fail
  have nd := h.nodup
  have hd := h.head
  have lt := h.last
  have uv := plus_edge e n
  obtain ⟨_, n2, n3⟩ := nodup_append.mp nd
  obtain ⟨n4, n5⟩ := nodup_cons.mp n2
  obtain ⟨n6, _⟩ := nodup_cons.mp n5
  have une : u ≠ v := fun k => n4 (by simp [k])
  have up : u ∉ p := fun m => n3 u m u (by simp) rfl
  have vp : v ∉ p := fun m => n3 v m v (by simp) rfl
  have hx : x ∈ p ∨ (p = [] ∧ x = u) := by
    cases p with
    | nil => simp at hd; exact Or.inr ⟨rfl, hd.symm⟩
    | cons b p => simp at hd; exact Or.inl (by simp [hd])
  have hy : y ∈ q ∨ (q = [] ∧ y = v) := by
    rw [getLast?_append_of_ne_nil _ (by simp), getLast?_cons_of_ne_nil (by simp)] at lt
    cases q with
    | nil => simp at lt; exact Or.inr ⟨rfl, lt.symm⟩
    | cons b q =>
      rw [getLast?_cons_of_ne_nil (by simp)] at lt
      obtain ⟨ys, hys⟩ := getLast?_eq_some_iff.mp lt
      exact Or.inl (by rw [hys]; simp)
  have key : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    rcases uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases xy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      subst h1 h2 h3 <;> subst h4 <;> simp
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hx with m | ⟨rfl, -⟩
    · exact up m
    rcases hy with m | ⟨rfl, -⟩
    · exact n6 m
    simp at len
  · rcases hx with m | ⟨-, k⟩
    · exact vp m
    · exact une k.symm

theorem count_pred {P Q : V → Bool} : ∀ l : List V,
    (∀ p q r t, l = p ++ r :: t :: q → Q t = true → P r = true) →
    l.tail.countP Q ≤ l.dropLast.countP P
  | [], _ => by simp
  | [x], _ => by simp
  | x :: y :: l, bar => by
    have ih := count_pred (y :: l) (fun p q r t e => bar (x :: p) q r t (by rw [e]; rfl))
    have b := bar [] l x y rfl
    rw [tail_cons] at ih ⊢
    rw [dropLast_cons_cons, countP_cons (a := y), countP_cons (a := x)]
    have b' : (if Q y = true then 1 else 0) ≤ (if P x = true then 1 else 0) := by
      split_ifs <;> simp_all
    omega

theorem countP_card {P : V → Prop} (hn : l.Nodup) (hm : ∀ v, v ∈ l ↔ v ∈ T) :
    l.countP (fun v => decide (P v)) = (T.filter P).card := by
  rw [countP_eq_length_filter, ← toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext v
  simp [hm]

theorem path_count {P Q : V → Prop} {m : List V} (hn : l.Nodup) (hmem : ∀ v, v ∈ l ↔ v ∈ T)
    (hm : l = a :: m) (naa : ¬ Q a) (bar : ∀ p q r t, l = p ++ r :: t :: q → Q t → P r) :
    (T.filter Q).card ≤ (T.filter P).card := by
  have cp := count_pred (P := fun r => decide (P r)) (Q := fun t => decide (Q t)) l
    (fun p q r t e hq => decide_eq_true (bar p q r t e (of_decide_eq_true hq)))
  have e1 : l.tail.countP (fun t => decide (Q t)) = l.countP (fun t => decide (Q t)) := by
    rw [hm, tail_cons, countP_cons]; simp [naa]
  have e2 := (dropLast_sublist l).countP_le (p := fun r => decide (P r))
  rw [e1, countP_card hn hmem] at cp
  rw [countP_card hn hmem] at e2
  omega

/-- If there is no Hamiltonian cycle, a spanning path from `a` to `s` has no crossing. -/
theorem no_cross (nt : ¬ HamCyc E T) (h : Pth E T l a s) :
    ∀ p q r t, l = p ++ r :: t :: q → ¬ (Lk E s r ∧ Lk E a t) := by
  rintro p q r t rfl ⟨sr, at'⟩
  apply nt
  have e : p ++ r :: t :: q = (p ++ [r]) ++ (t :: q) := by simp
  have hc := h.chain
  rw [e] at hc
  obtain ⟨c1, c2, _⟩ := isChain_append.mp hc
  have hd : (p ++ [r]).head? = some a := by
    have := h.head
    rw [e, head?_append_of_ne_nil _ (by simp)] at this
    exact this
  have lt : (t :: q).getLast? = some s := by
    have := h.last
    rw [e, getLast?_append_of_ne_nil _ (by simp)] at this
    exact this
  refine ⟨(p ++ [r]) ++ (t :: q).reverse, a, t, ⟨?_, ?_, ?_, ?_, ?_⟩, at'.symm⟩
  · refine isChain_append.mpr ⟨c1, chain_rev c2, ?_⟩
    intro u hu v hv
    rw [getLast?_concat] at hu
    rw [head?_reverse, lt] at hv
    obtain rfl : r = u := Option.some.inj (Option.mem_def.mp hu)
    obtain rfl : s = v := Option.some.inj (Option.mem_def.mp hv)
    exact sr.symm
  · have := h.nodup
    rw [e] at this
    exact ((reverse_perm (t :: q)).append_left (p ++ [r])).nodup_iff.mpr this
  · intro v
    rw [← h.mem v, e]
    simp only [mem_append, mem_reverse]
  · rw [head?_append_of_ne_nil _ (by simp)]; exact hd
  · rw [getLast?_append_of_ne_nil _ (by simp), getLast?_reverse]; rfl

/-- The crossing count for a spanning path from `a ∈ A` to `s ∈ S`. -/
theorem path_bound (disj : Disjoint A S) (bip : ∀ x y, E x y → x ∈ A ∧ y ∈ S)
    (ha : a ∈ A) (hs : s ∈ S) (nt : ¬ HamCyc E (A ∪ S)) (h : Pth E (A ∪ S) l a s) :
    (S.filter (E a)).card + (A.filter (fun r => E r s)).card ≤ A.card := by
  have nc := no_cross nt h
  have bar : ∀ p q r t, l = p ++ r :: t :: q → E a t → r ∈ A ∧ ¬ E r s := by
    intro p q r t e hq
    have hc := h.chain
    rw [e] at hc
    have rt : Lk E r t := (isChain_append_cons_cons.mp hc).2.1
    have tS := (bip _ _ hq).2
    have rA : r ∈ A := by
      rcases rt with k | k
      · exact (bip _ _ k).1
      · exact absurd tS (Finset.disjoint_left.mp disj (bip _ _ k).1)
    exact ⟨rA, fun k => nc p q r t e ⟨Or.inr k, Or.inl hq⟩⟩
  obtain ⟨m, hm⟩ := head?_eq_some_iff.mp h.head
  have naa : ¬ E a a := fun e => Finset.disjoint_left.mp disj ha (bip _ _ e).2
  have cp := path_count (P := fun r => r ∈ A ∧ ¬ E r s) (Q := fun t => E a t)
    h.nodup h.mem hm naa bar
  rw [← Finset.card_filter_add_card_filter_not (s := A) (fun r => E r s), add_comm]
  refine Nat.add_le_add_left
    (le_trans (Finset.card_le_card ?_) (le_trans cp (Finset.card_le_card ?_))) _
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
    exact ⟨Or.inr hv.1, hv.2⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
    exact hv.2

/-- Closure step: adding a missing edge of degree sum at least `ℓ + 1` preserves the absence
of a Hamiltonian cycle. -/
theorem closed_edge (disj : Disjoint A S) (bip : ∀ x y, E x y → x ∈ A ∧ y ∈ S)
    (ha : a ∈ A) (hs : s ∈ S) (big : 3 ≤ (A ∪ S).card)
    (nt : ¬ HamCyc E (A ∪ S)) (yes : HamCyc (plus E a s) (A ∪ S)) :
    (S.filter (E a)).card + (A.filter (fun r => E r s)).card ≤ A.card := by
  obtain ⟨l, x, y, h, w⟩ := yes
  have stepA : ∃ l x y, Pth (plus E a s) (A ∪ S) l x y ∧ Lk (plus E a s) y x ∧ ¬ Lk E y x := by
    by_cases w' : Lk E y x
    · have nc : ¬ l.IsChain (Lk E) :=
        fun c => nt ⟨l, x, y, ⟨c, h.nodup, h.mem, h.head, h.last⟩, w'⟩
      obtain ⟨p, q, u, v, rfl, e, n⟩ := bad_edge h.chain nc
      have e' : p ++ u :: v :: q = (p ++ [u]) ++ (v :: q) := by simp
      rw [e'] at h
      obtain ⟨h2, w2⟩ := h.rot w (r := u) (t := v) (by simp) rfl
      exact ⟨_, v, u, h2, w2, n⟩
    · exact ⟨l, x, y, h, w, w'⟩
  obtain ⟨l, x, y, h, w, n⟩ := stepA
  have xy := plus_edge w n
  have len : l.length = (A ∪ S).card := by
    rw [← toFinset_card_of_nodup h.nodup]
    congr 1
    ext v
    simp [h.mem]
  have ch := ends_chain h (by tauto) (by omega)
  have hE : Pth E (A ∪ S) l x y := ⟨ch, h.nodup, h.mem, h.head, h.last⟩
  rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact path_bound disj bip ha hs nt hE.rev
  · exact path_bound disj bip ha hs nt hE

/-- Interleave two lists. -/
def inter : List V → List V → List V
  | a :: la, s :: ls => a :: s :: inter la ls
  | _, _ => []

theorem inter_mem : ∀ (la ls : List V), la.length = ls.length →
    ∀ v, v ∈ inter la ls ↔ v ∈ la ∨ v ∈ ls
  | [], [], _, v => by simp [inter]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: la, s :: ls, h, v => by
    simp only [inter, mem_cons, inter_mem la ls (by simpa using h) v]
    tauto

theorem inter_head : ∀ (la ls : List V) (x : V), (inter la ls).head? = some x → x ∈ la
  | a :: la, s :: ls, x, h => by simp [inter] at h; simp [h]
  | [], _, x, h => by simp [inter] at h
  | _ :: _, [], x, h => by simp [inter] at h

theorem inter_last : ∀ (la ls : List V) (y : V), (inter la ls).getLast? = some y → y ∈ ls
  | a :: la, s :: ls, y, h => by
    by_cases e : inter la ls = []
    · simp [inter, e] at h; simp [h]
    · rw [inter, getLast?_cons_of_ne_nil (by simp), getLast?_cons_of_ne_nil e] at h
      exact mem_cons_of_mem _ (inter_last la ls y h)
  | [], _, _, h => by simp [inter] at h
  | _ :: _, [], _, h => by simp [inter] at h

theorem inter_chain : ∀ (la ls : List V), (∀ a ∈ la, ∀ s ∈ ls, E a s) →
    (inter la ls).IsChain (Lk E)
  | a :: la, s :: ls, comp => by
    rw [inter, isChain_cons_cons]
    refine ⟨Or.inl (comp a (by simp) s (by simp)), IsChain.cons
      (inter_chain la ls (fun a ha s hs => comp a (by simp [ha]) s (by simp [hs]))) ?_⟩
    intro y hy
    exact Or.inr (comp y (mem_cons_of_mem _ (inter_head _ _ _ (Option.mem_def.mp hy))) s (by simp))
  | [], _, _ => by simp [inter]
  | _ :: _, [], _ => by simp [inter]

theorem inter_nodup : ∀ (la ls : List V), la.Nodup → ls.Nodup → (∀ v ∈ la, v ∉ ls) →
    la.length = ls.length → (inter la ls).Nodup
  | a :: la, s :: ls, h1, h2, h3, h4 => by
    have hl : la.length = ls.length := by simpa using h4
    obtain ⟨a1, a2⟩ := nodup_cons.mp h1
    obtain ⟨s1, s2⟩ := nodup_cons.mp h2
    have ih := inter_nodup la ls a2 s2 (fun v hv hv' => h3 v (by simp [hv]) (by simp [hv'])) hl
    have as : a ≠ s := fun k => h3 a (by simp) (by simp [k])
    have als : a ∉ ls := fun k => h3 a (by simp) (by simp [k])
    have sla : s ∉ la := fun k => h3 s (by simp [k]) (by simp)
    rw [inter, nodup_cons, nodup_cons, mem_cons, inter_mem la ls hl, inter_mem la ls hl]
    tauto
  | [], _, _, _, _, _ => by simp [inter]
  | _ :: _, [], _, _, _, _ => by simp [inter]

/-- The complete balanced bipartite graph has a Hamiltonian cycle. -/
theorem complete_cyc (card : A.card = S.card) (ne : A.Nonempty) (disj : Disjoint A S)
    (comp : ∀ a ∈ A, ∀ s ∈ S, E a s) : HamCyc E (A ∪ S) := by
  have hl : A.toList.length = S.toList.length := by simp [card]
  have nn : inter A.toList S.toList ≠ [] := by
    obtain ⟨a, ha⟩ := ne
    intro e
    have := (inter_mem _ _ hl a).mpr (Or.inl (Finset.mem_toList.mpr ha))
    rw [e] at this
    simp at this
  obtain ⟨x, hx⟩ : ∃ x, (inter A.toList S.toList).head? = some x := by
    cases h : (inter A.toList S.toList).head? with
    | none => exact absurd (head?_eq_none_iff.mp h) nn
    | some x => exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, (inter A.toList S.toList).getLast? = some y := by
    cases h : (inter A.toList S.toList).getLast? with
    | none => exact absurd (getLast?_eq_none_iff.mp h) nn
    | some y => exact ⟨y, rfl⟩
  have xA : x ∈ A := Finset.mem_toList.mp (inter_head _ _ _ hx)
  have yS : y ∈ S := Finset.mem_toList.mp (inter_last _ _ _ hy)
  refine ⟨_, x, y, ⟨inter_chain _ _ ?_, inter_nodup _ _ A.nodup_toList S.nodup_toList ?_ hl,
    ?_, hx, hy⟩, Or.inr (comp x xA y yS)⟩
  · intro a ha s hs
    exact comp a (Finset.mem_toList.mp ha) s (Finset.mem_toList.mp hs)
  · intro v hv hv'
    exact Finset.disjoint_left.mp disj (Finset.mem_toList.mp hv) (Finset.mem_toList.mp hv')
  · intro v
    rw [inter_mem _ _ hl, Finset.mem_toList, Finset.mem_toList, Finset.mem_union]

noncomputable def holes (A S : Finset V) (E : V → V → Prop) : Finset (V × V) :=
  (A ×ˢ S).filter (fun p => ¬ E p.1 p.2)

/-- **Moon–Moser.** A balanced bipartite graph with parts of size `ℓ ≥ 2` in which every
cross pair has degree sum at least `ℓ + 1` has a Hamiltonian cycle. -/
theorem hamCyc_of_ore (disj : Disjoint A S) (bip : ∀ x y, E x y → x ∈ A ∧ y ∈ S)
    (card : A.card = S.card) (two : 2 ≤ A.card)
    (ore : ∀ a ∈ A, ∀ s ∈ S,
      A.card + 1 ≤ (S.filter (E a)).card + (A.filter (fun r => E r s)).card) :
    HamCyc E (A ∪ S) := by
  by_contra nt
  have ex : ∃ n, ∃ H : V → V → Prop, (∀ x y, E x y → H x y) ∧
      (∀ x y, H x y → x ∈ A ∧ y ∈ S) ∧ ¬ HamCyc H (A ∪ S) ∧ (holes A S H).card = n :=
    ⟨_, E, fun _ _ h => h, bip, nt, rfl⟩
  obtain ⟨H, ext, hb, hn, hc⟩ := Nat.find_spec ex
  have big : 3 ≤ (A ∪ S).card := by
    rw [Finset.card_union_of_disjoint disj]; omega
  have full : ∀ a ∈ A, ∀ s ∈ S, H a s := by
    intro a ha s hs
    by_contra miss
    have yes : HamCyc (plus H a s) (A ∪ S) := by
      by_contra fail
      have lt : holes A S (plus H a s) ⊂ holes A S H := by
        constructor
        · intro p hp
          rw [holes, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨hp.1, fun k => hp.2 (Or.inl k)⟩
        · intro h
          have m : (a, s) ∈ holes A S H := by simp [holes, ha, hs, miss]
          have := h m
          simp [holes, plus] at this
      have pb : ∀ x y, plus H a s x y → x ∈ A ∧ y ∈ S := by
        rintro x y (h | ⟨rfl, rfl⟩)
        · exact hb _ _ h
        · exact ⟨ha, hs⟩
      exact (Nat.find_min' ex ⟨plus H a s, fun x y h => Or.inl (ext x y h), pb, fail, rfl⟩).not_gt
        ((Finset.card_lt_card lt).trans_eq hc)
    have le := closed_edge disj hb ha hs big hn yes
    have o := ore a ha s hs
    have m1 : (S.filter (E a)).card ≤ (S.filter (H a)).card :=
      Finset.card_le_card (fun v hv => by
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, ext _ _ hv.2⟩)
    have m2 : (A.filter (fun r => E r s)).card ≤ (A.filter (fun r => H r s)).card :=
      Finset.card_le_card (fun v hv => by
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, ext _ _ hv.2⟩)
    omega
  exact hn (complete_cyc card (Finset.card_pos.mp (by omega)) disj full)

end W199.EqCyc
