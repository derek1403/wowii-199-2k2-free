import W199.Split.Ends
import W199.Split.Initial

/-!
# Closure for clique-ended Hamiltonian paths (Lemmas 2.3 and 2.4)
-/

namespace W199.Split

open List

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {c : ℤ} {G H : SplitGraph V} {i u : V}

/-- Add the incidence `i u`. -/
def plus (G : SplitGraph V) (i u : V) : SplitGraph V :=
  ⟨G.K, G.I, fun j v => decide (j = i ∧ v = u) || G.edge j v⟩

def ExtendsG (G H : SplitGraph V) : Prop :=
  H.K = G.K ∧ H.I = G.I ∧ ∀ i u, G.edge i u = true → H.edge i u = true

/-- Every missing incidence has degree sum at most `m`. -/
def ClosedG (H : SplitGraph V) : Prop :=
  ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u ≠ true → deg H H.K i + row H H.I u ≤ num H.I

/-- A nonempty spanning family of alternating blocks gives a clique-ended Hamiltonian path. -/
theorem ktrace_of_blocks {F : List (Block V)} (ne : F ≠ []) (good : ∀ B ∈ F, Alt G B)
    (cover : Perm (flat F) (ground G)) : KTrace G :=
  ⟨flat F, cover, (flatten_chain good ne).1, (flatten_chain good ne).2⟩

/-- Conversely a clique-ended Hamiltonian path splits into alternating blocks. -/
theorem blocks_of_ktrace (h : KTrace G) :
    ∃ F : List (Block V), F ≠ [] ∧ (∀ B ∈ F, Alt G B) ∧ Perm (flat F) (ground G) := by
  obtain ⟨l, p, ch, e⟩ := h
  obtain ⟨B, F, g, f, _⟩ := parse ch e
  exact ⟨B :: F, by simp, g, f ▸ p⟩

section Lists

variable {a b r t : Vertex V} {l p q : List (Vertex V)}

theorem link_symm (h : Link G a b) : Link G b a := by
  cases a <;> cases b <;> exact h

theorem chain_rev (h : l.IsChain (Link G)) : l.reverse.IsChain (Link G) :=
  isChain_reverse.mpr (h.imp fun _ _ e => link_symm e)

theorem chain_cat (h : p.IsChain (Link G)) (g : q.IsChain (Link G))
    (e : p.getLast? = some a) (f : q.head? = some b) (ab : Link G a b) :
    (p ++ q).IsChain (Link G) := by
  apply h.append g
  simpa [e, f] using ab

/-- A clique-ended chain has more clique vertices than points. -/
theorem ended_score (ch : IsChain (Link G) l) (ends : CliqueEnded l) : 1 ≤ score bias l := by
  induction l using List.twoStepInduction with
  | nil => simp [CliqueEnded] at ends
  | singleton v =>
    obtain ⟨u, h⟩ := ends.1
    simp at h
    subst v
    simp [score, bias, cl]
  | cons_cons v w t ih ih1 =>
    obtain ⟨⟨u, h⟩, ⟨b, hb⟩⟩ := ends
    simp at h
    subst v
    rw [getLast?_cons_of_ne_nil (by simp)] at hb
    cases w with
    | inl w =>
      have := ih1 _ ch.tail ⟨⟨w, rfl⟩, b, hb⟩
      simp only [score, map_cons, sum_cons, bias, cl] at this ⊢
      omega
    | inr j =>
      cases t with
      | nil => simp [cl] at hb
      | cons a t =>
        obtain ⟨_, tail⟩ := isChain_cons_cons.mp ch
        obtain ⟨r, tt⟩ := isChain_cons_cons.mp tail
        cases a with
        | inr => exact False.elim r
        | inl a =>
          rw [getLast?_cons_of_ne_nil (by simp)] at hb
          have := ih tt ⟨⟨a, rfl⟩, b, hb⟩
          simp only [score, map_cons, sum_cons, bias, cl] at this ⊢
          omega

noncomputable def touch (G : SplitGraph V) (a b : Vertex V) : ℤ := by
  classical
  exact if Link G a b then 1 else 0

theorem touch_bound (G : SplitGraph V) (a b : Vertex V) : touch G a b ≤ 1 := by
  unfold touch; split <;> omega

def Barrier (G : SplitGraph V) (a b : Vertex V) (l : List (Vertex V)) :=
  ∀ p q, l = p ++ q → ∀ r t, p.getLast? = some r → q.head? = some t →
    Link G b r → Link G a t → False

theorem barrier_count (bar : Barrier G a b l) (head : l.head? = some r)
    (last : l.getLast? = some t) :
    score (touch G a) l + score (touch G b) l ≤
      (l.length : ℤ) - 1 + touch G a r + touch G b t := by
  induction l generalizing r with
  | nil => simp at head
  | cons x l ih =>
    simp at head
    subst r
    cases l with
    | nil =>
      simp at last
      subst t
      simp [score]
    | cons y l =>
      have no := bar [x] (y :: l) rfl x y rfl rfl
      have bound : touch G b x + touch G a y ≤ 1 := by
        unfold touch; split <;> split <;>
          first | omega | contradiction | exact (no (by assumption) (by assumption)).elim
      have step : Barrier G a b (y :: l) := by
        intro p q eq u v e f
        have np : p ≠ [] := by intro z; simp [z] at e
        exact bar (x :: p) q (by rw [eq]; rfl) u v
          (by rw [getLast?_cons_of_ne_nil np]; exact e) f
      rw [getLast?_cons_of_ne_nil (by simp)] at last
      have h := ih step (r := y) rfl last
      simp only [score, map_cons, sum_cons, length_cons, Nat.cast_add, Nat.cast_one] at h ⊢
      omega

/-- If `G` has no clique-ended Hamiltonian path, a Hamiltonian chain from the point `i` to `b`
with more clique vertices than points admits no crossing. -/
theorem barrier_of_nt (nt : ¬KTrace G) (big : 1 ≤ score bias l) (cover : l.Perm (ground G))
    (ch : l.IsChain (Link G)) (head : l.head? = some (pt i)) (last : l.getLast? = some b) :
    Barrier G (pt i) b l := by
  intro p q eq r t h k br at'
  subst l
  have np : p ≠ [] := by intro e; simp [e] at h
  have nq : q ≠ [] := by intro e; simp [e] at k
  rw [head?_append_of_ne_nil _ np] at head
  rw [getLast?_append_of_ne_nil _ nq] at last
  obtain ⟨pl, ql, _⟩ := isChain_append.mp ch
  obtain ⟨p', rfl⟩ : ∃ p', p = pt i :: p' := by
    cases p with
    | nil => simp at h
    | cons x p' =>
      simp at head
      exact ⟨p', by rw [head]⟩
  have cyc : IsChain (Link G) (pt i :: p' ++ q.reverse) :=
    chain_cat pl (chain_rev ql) h (by simpa using last) (link_symm br)
  have sc : 2 ≤ score bias (p' ++ q.reverse) := by
    simp [score, bias, pt] at big ⊢
    omega
  obtain ⟨a, d, x, y, e⟩ := adjacent_pair sc
  have lt : (cl y :: d).getLast? = some t := by
    have : (p' ++ q.reverse).getLast? = some t := by
      rw [getLast?_append_of_ne_nil _ (by simpa using nq), getLast?_reverse]
      exact k
    rw [e, getLast?_append_of_ne_nil _ (by simp), getLast?_cons_of_ne_nil (by simp)] at this
    exact this
  have re : pt i :: p' ++ q.reverse = (pt i :: a ++ [cl x]) ++ (cl y :: d) := by
    rw [cons_append, e]; simp
  rw [re] at cyc
  obtain ⟨c1, c2, _⟩ := isChain_append.mp cyc
  apply nt
  refine ⟨(cl y :: d) ++ (pt i :: a ++ [cl x]), ?_, ?_, ⟨y, rfl⟩, ⟨x, by rw [← append_assoc, getLast?_concat]⟩⟩
  · refine (perm_append_comm.trans ?_).trans cover
    rw [← re]
    exact Perm.append_left _ (reverse_perm q)
  · exact chain_cat c2 c1 lt rfl (link_symm at')

theorem bad_edge {H : SplitGraph V} (h : IsChain (Link H) l) (g : ¬ IsChain (Link G) l) :
    ∃ p q a b, l = p ++ a :: b :: q ∧ Link H a b ∧ ¬ Link G a b := by
  induction l with
  | nil => simp at g
  | cons a l ih =>
    cases l with
    | nil => simp at g
    | cons b t =>
      by_cases e : Link G a b
      · obtain ⟨p, q, c, d, f, z⟩ := ih h.tail (fun x => g (isChain_cons_cons.mpr ⟨e, x⟩))
        exact ⟨a :: p, q, c, d, by rw [f]; rfl, z⟩
      · exact ⟨[], t, a, b, rfl, (isChain_cons_cons.mp h).1, e⟩

theorem plus_edge (e : Link (plus G i u) a b) (n : ¬ Link G a b) :
    (a = pt i ∧ b = cl u) ∨ (a = cl u ∧ b = pt i) := by
  cases a with
  | inl v =>
    cases b with
    | inl => exact (n trivial).elim
    | inr j =>
      simp only [Link, plus, Bool.or_eq_true, decide_eq_true_eq] at e n
      obtain ⟨rfl, rfl⟩ := e.resolve_right n
      exact Or.inr ⟨rfl, rfl⟩
  | inr j =>
    cases b with
    | inr => exact False.elim e
    | inl v =>
      simp only [Link, plus, Bool.or_eq_true, decide_eq_true_eq] at e n
      obtain ⟨rfl, rfl⟩ := e.resolve_right n
      exact Or.inl ⟨rfl, rfl⟩

theorem plus_avoid (h : l.IsChain (Link (plus G i u))) (miss : a ∉ l)
    (which : a = pt i ∨ a = cl u) : l.IsChain (Link G) := by
  by_contra fail
  obtain ⟨p, q, x, y, rfl, e, n⟩ := bad_edge h fail
  rcases plus_edge e n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases which with rfl | rfl <;>
    simp at miss

theorem touch_score (G : SplitGraph V) (i u : V) :
    score (touch G (pt i)) (ground G) = deg G G.K i ∧
    score (touch G (cl u)) (ground G) = num G.K + row G G.I u := by
  classical
  have f : ∀ v, touch G (pt i) (cl v) = bit G v i := by
    intro v; unfold touch bit
    by_cases h : G.edge i v = true <;> simp [pt, cl, Link, h]
  have g : ∀ y, touch G (cl u) (pt y) = bit G u y := by
    intro y; unfold touch bit
    by_cases h : G.edge y u = true <;> simp [pt, cl, Link, h]
  have zero : ∀ y, touch G (pt i) (pt y) = 0 := fun _ => if_neg id
  have one : ∀ v, touch G (cl u) (cl v) = 1 :=
    fun v => if_pos (show Link G (cl u) (cl v) from trivial)
  simp only [score, ground, map_append, map_map, Function.comp_def,
    sum_append, f, g, zero, one, Finset.sum_map_toList]
  simp [num, deg, row]

/-- The case of `closed_edge` in which the path runs `… u i …`. -/
theorem closed_core (nt : ¬KTrace G)
    (cover : Perm (p ++ cl u :: pt i :: q) (ground G))
    (ch : IsChain (Link (plus G i u)) (p ++ cl u :: pt i :: q))
    (ends : CliqueEnded (p ++ cl u :: pt i :: q)) :
    deg G G.K i + row G G.I u ≤ num G.I := by
  have big := ended_score ch ends
  have hL : ∃ w, (p ++ [cl u]).head? = some (cl w) := by
    cases p with
    | nil => exact ⟨u, rfl⟩
    | cons x p' =>
      obtain ⟨w, h⟩ := ends.1
      exact ⟨w, by simpa using h⟩
  have hR : ∃ v, (pt i :: q).getLast? = some (cl v) := by
    obtain ⟨v, h⟩ := ends.2
    rw [getLast?_append_of_ne_nil _ (by simp), getLast?_cons_of_ne_nil (by simp)] at h
    exact ⟨v, h⟩
  have zz : p ++ cl u :: pt i :: q = (p ++ [cl u]) ++ (pt i :: q) := by simp
  rw [zz] at cover ch big
  have nd := nodup_append.mp (cover.nodup_iff.mpr (ground_nd _))
  have split := isChain_append.mp ch
  have left := plus_avoid split.1 (a := pt i)
    (fun m => nd.2.2 _ m _ mem_cons_self rfl) (Or.inl rfl)
  have right := plus_avoid split.2.1 (a := cl u)
    (fun m => nd.2.2 (cl u) (by simp) _ m rfl) (Or.inr rfl)
  obtain ⟨w, hw⟩ := hL
  obtain ⟨v, hv⟩ := hR
  have wch : IsChain (Link G) ((pt i :: q) ++ (p ++ [cl u])) :=
    chain_cat right left hv hw trivial
  have pw : Perm ((pt i :: q) ++ (p ++ [cl u])) (ground G) := perm_append_comm.trans cover
  have fr : ((pt i :: q) ++ (p ++ [cl u])).head? = some (pt i) := rfl
  have bk : ((pt i :: q) ++ (p ++ [cl u])).getLast? = some (cl u) := by
    rw [← append_assoc, getLast?_concat]
  have big' : 1 ≤ score bias ((pt i :: q) ++ (p ++ [cl u])) := by
    rw [show score bias ((pt i :: q) ++ (p ++ [cl u])) = score bias ((p ++ [cl u]) ++ (pt i :: q))
      from (perm_append_comm.map _).sum_eq]
    exact big
  have le := barrier_count (barrier_of_nt nt big' pw wch fr bk) fr bk
  rw [show score (touch G (pt i)) _ = score (touch G (pt i)) (ground G) from (pw.map _).sum_eq,
      show score (touch G (cl u)) _ = score (touch G (cl u)) (ground G) from (pw.map _).sum_eq,
      pw.length_eq] at le
  have len : ((ground G).length : ℤ) = num G.K + num G.I := by
    simp [ground, num]
  have self : touch G (pt i) (pt i) = 0 := if_neg id
  have cl1 := touch_bound G (cl u) (cl u)
  obtain ⟨f, g⟩ := touch_score G i u
  omega

end Lists

/-- Lemma 2.3 in the form used: adding a missing incidence of degree sum at least `m + 1`
preserves non-existence of a clique-ended Hamiltonian path. -/
theorem closed_edge (nt : ¬KTrace G) (ii : i ∈ G.I) (uu : u ∈ G.K)
    (yes : KTrace (plus G i u)) : deg G G.K i + row G G.I u ≤ num G.I := by
  obtain ⟨l, p, h, e⟩ := yes
  change l.Perm (ground G) at p
  obtain ⟨r, q, a, b, eq, e', n⟩ := bad_edge (G := G) h (fun g => nt ⟨_, p, g, e⟩)
  subst eq
  rcases plus_edge e' n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have eq : q.reverse ++ cl u :: pt i :: r.reverse = (r ++ pt i :: cl u :: q).reverse := by
      simp
    apply closed_core nt (p := q.reverse) (q := r.reverse) <;> rw [eq]
    · exact (reverse_perm _).trans p
    · exact chain_rev h
    · refine ⟨?_, ?_⟩
      · rw [head?_reverse]; exact e.2
      · rw [getLast?_reverse]; exact e.1
  · exact closed_core nt p h e

def holes (G : SplitGraph V) : Finset (V × V) :=
  (G.I ×ˢ G.K).filter (fun p => G.edge p.1 p.2 ≠ true)

theorem plus_extends (G : SplitGraph V) (i u : V) : ExtendsG G (plus G i u) :=
  ⟨rfl, rfl, fun j v h => by simp [plus, h]⟩

theorem ExtendsG.refl (G : SplitGraph V) : ExtendsG G G := ⟨rfl, rfl, fun _ _ h => h⟩

theorem ExtendsG.trans {J : SplitGraph V} (a : ExtendsG G H) (b : ExtendsG H J) :
    ExtendsG G J :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun i u h => b.2.2 i u (a.2.2 i u h)⟩

theorem ExtendsG.bit_le (e : ExtendsG G H) (u i : V) : bit G u i ≤ bit H u i := by
  by_cases h : G.edge i u = true
  · simp [bit, h, e.2.2 i u h]
  · have z : bit G u i = 0 := by simp [bit, h]
    rcases bit01 H u i with k | k <;> omega

theorem ExtendsG.deg_le (e : ExtendsG G H) (S : Finset V) (i : V) : deg G S i ≤ deg H S i :=
  Finset.sum_le_sum fun u _ => e.bit_le u i

theorem ExtendsG.row_le (e : ExtendsG G H) (S : Finset V) (u : V) : row G S u ≤ row H S u :=
  Finset.sum_le_sum fun i _ => e.bit_le u i

theorem ExtendsG.N_sub (e : ExtendsG G H) (y : V) : G.N y ⊆ H.N y := by
  intro u hu
  simp only [SplitGraph.N, Finset.mem_filter] at hu ⊢
  exact ⟨e.1 ▸ hu.1, e.2.2 y u hu.2⟩

theorem ExtendsG.R_sub (e : ExtendsG G H) (u : V) : G.R u ⊆ H.R u := by
  intro y hy
  simp only [SplitGraph.R, Finset.mem_filter] at hy ⊢
  exact ⟨e.2.1 ▸ hy.1, e.2.2 y u hy.2⟩

/-- Extensions keep the degree lower bound of `ClassF`. -/
theorem ExtendsG.deg_bound (e : ExtendsG G H) (d : ∀ y ∈ G.I, c ≤ ((G.N y).card : ℤ)) :
    ∀ y ∈ H.I, c ≤ ((H.N y).card : ℤ) := by
  intro y hy
  exact (d y (e.2.1 ▸ hy)).trans (Int.ofNat_le.mpr (Finset.card_le_card (e.N_sub y)))

/-- Extensions keep the strict Hall condition of `ClassF`. -/
theorem ExtendsG.hall (e : ExtendsG G H)
    (hall : ∀ S ⊆ G.I, S.Nonempty →
      S.card + 1 ≤ (G.K.filter fun u => ∃ y ∈ S, G.edge y u = true).card) :
    ∀ S ⊆ H.I, S.Nonempty →
      S.card + 1 ≤ (H.K.filter fun u => ∃ y ∈ S, H.edge y u = true).card := by
  intro S hS ne
  refine (hall S (e.2.1 ▸ hS) ne).trans (Finset.card_le_card ?_)
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  obtain ⟨hk, y, ys, yu⟩ := hu
  exact ⟨e.1 ▸ hk, y, ys, e.2.2 y u yu⟩

theorem close_exists (nt : ¬KTrace G) : ∃ H, ExtendsG G H ∧ ¬KTrace H ∧ ClosedG H := by
  classical
  have ex : ∃ n, ∃ H, ExtendsG G H ∧ ¬ KTrace H ∧ (holes H).card = n :=
    ⟨_, G, ⟨rfl, rfl, fun _ _ h => h⟩, nt, rfl⟩
  obtain ⟨H, e, b, c⟩ := Nat.find_spec ex
  refine ⟨H, e, b, ?_⟩
  intro i hi u hu miss
  apply closed_edge b hi hu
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
  exact (Nat.find_min' ex ⟨_, ext, fail, rfl⟩).not_gt ((Finset.card_lt_card lt).trans_eq c)

end W199.Split

open W199.Split in
#print axioms ktrace_of_blocks
open W199.Split in
#print axioms blocks_of_ktrace
open W199.Split in
#print axioms closed_edge
open W199.Split in
#print axioms close_exists
