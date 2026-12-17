import W199.Split.BaseSeg
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Base range, part 2: greedy decomposition of the ordinary incidence graph

If every non-hub row has at most two points (`Thin`), the points can be covered by
disjoint segments such that every free point end is paid for by the weight `w2` of
points with few ordinary neighbours.
-/

namespace W199.Split

open List

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V : Type*} [DecidableEq V] {H : SplitGraph V}

/-- Every non-hub row has at most two points. -/
def Thin (H : SplitGraph V) : Prop :=
  ∀ u ∈ H.K, ¬Hub H u → ∀ a ∈ H.I, ∀ b ∈ H.I, ∀ d ∈ H.I,
    H.edge a u = true → H.edge b u = true → H.edge d u = true → a = b ∨ a = d ∨ b = d

/-- The ordinary (non-hub) neighbours of a point. -/
noncomputable def ords (H : SplitGraph V) (y : V) : Finset V := by
  classical exact H.K.filter (fun u => H.edge y u = true ∧ ¬Hub H u)

theorem mem_ords {u y : V} : u ∈ ords H y ↔ u ∈ H.K ∧ H.edge y u = true ∧ ¬Hub H u := by
  classical simp [ords]

noncomputable def w2 (H : SplitGraph V) (y : V) : ℕ :=
  match (ords H y).card with
  | 0 => 4
  | 1 => 2
  | 2 => 1
  | _ => 0

theorem w2_cases (H : SplitGraph V) (y : V) :
    ((ords H y).card = 0 ∧ w2 H y = 4) ∨ ((ords H y).card = 1 ∧ w2 H y = 2) ∨
    ((ords H y).card = 2 ∧ w2 H y = 1) ∨ (3 ≤ (ords H y).card ∧ w2 H y = 0) := by
  unfold w2
  generalize (ords H y).card = n
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n + 3 => simp

noncomputable def wv (H : SplitGraph V) : Vertex V → ℕ
  | .inl _ => 0
  | .inr y => w2 H y

noncomputable def wsum (H : SplitGraph V) (l : List (Vertex V)) : ℕ := (l.map (wv H)).sum

@[simp] theorem wsum_nil : wsum H [] = 0 := rfl
@[simp] theorem wsum_cl (u : V) (l : List (Vertex V)) : wsum H (cl u :: l) = wsum H l := by
  simp [wsum, wv, cl]
@[simp] theorem wsum_pt (y : V) (l : List (Vertex V)) :
    wsum H (pt y :: l) = w2 H y + wsum H l := by
  simp [wsum, wv, pt]
@[simp] theorem wsum_append (l l' : List (Vertex V)) :
    wsum H (l ++ l') = wsum H l + wsum H l' := by
  simp [wsum]
@[simp] theorem wsum_reverse (l : List (Vertex V)) : wsum H l.reverse = wsum H l := by
  simp [wsum]

theorem wsum_eq : ∀ (l : List (Vertex V)) (S : Finset V), l.Nodup →
    (∀ y, pt y ∈ l ↔ y ∈ S) → wsum H l = ∑ y ∈ S, w2 H y
  | [], S, _, h => by
    have : S = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by simpa using (h y).mpr hy
    simp [this]
  | .inl u :: l, S, nd, h => by
    have := wsum_eq l S (nodup_cons.mp nd).2 (fun y => by
      rw [← h y]; simp [pt])
    simpa [wsum, wv] using this
  | .inr y :: l, S, nd, h => by
    have yS : y ∈ S := (h y).mp (by simp [pt])
    have := wsum_eq l (S.erase y) (nodup_cons.mp nd).2 (fun z => by
      rw [Finset.mem_erase, ← h z]
      constructor
      · intro m
        refine ⟨?_, mem_cons_of_mem _ m⟩
        rintro rfl
        exact (nodup_cons.mp nd).1 m
      · rintro ⟨ne, m⟩
        rcases mem_cons.mp m with e | m
        · exact (ne (Sum.inr.inj e)).elim
        · exact m)
    rw [← Finset.add_sum_erase S _ yS, ← this]
    simp [wsum, wv]

theorem exists_max_len {α : Type*} {P : List α → Prop} (N : ℕ)
    (bd : ∀ p, P p → p.length ≤ N) (ex : ∃ p, P p) :
    ∃ p, P p ∧ ∀ q, P q → q.length ≤ p.length := by
  by_contra no
  push Not at no
  have all : ∀ n, ∃ p, P p ∧ n ≤ p.length := by
    intro n
    induction n with
    | zero =>
      obtain ⟨p, hp⟩ := ex
      exact ⟨p, hp, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨p, hp, le⟩ := ih
      obtain ⟨q, hq, lt⟩ := no p hp
      exact ⟨q, hq, by omega⟩
  obtain ⟨p, hp, le⟩ := all (N + 1)
  have := bd p hp
  omega

/-- The neighbours of a row inside an incidence chain. -/
theorem row_nbrs {p A B : List (Vertex V)} {s : V} (ch : IsChain (OLink H) p)
    (e : p = A ++ cl s :: B) :
    (A = [] ∨ ∃ A' a, A = A' ++ [pt a] ∧ H.edge a s = true) ∧
    (B = [] ∨ ∃ b B', B = pt b :: B' ∧ H.edge b s = true) := by
  subst e
  constructor
  · rcases A.eq_nil_or_concat with rfl | ⟨A', x, rfl⟩
    · exact Or.inl rfl
    · right
      rw [concat_eq_append] at ch ⊢
      have h := (isChain_append.mp ch).2.2 x (by simp) (cl s) (by simp)
      cases x with
      | inl w => exact h.elim
      | inr a => exact ⟨A', a, rfl, h⟩
  · cases B with
    | nil => exact Or.inl rfl
    | cons x B' =>
      right
      have h2 := (isChain_cons_cons.mp (isChain_append.mp ch).2.1).1
      cases x with
      | inl w => exact h2.elim
      | inr b => exact ⟨b, B', rfl, h2⟩

variable {F : Fam V} {p q : List (Vertex V)}

/-- A path of uncovered points and unused ordinary rows, with point ends. -/
structure Fresh (H : SplitGraph V) (F : Fam V) (p : List (Vertex V)) : Prop where
  ch : IsChain (OLink H) p
  good : ∀ v ∈ p, Good H v
  nd : p.Nodup
  dis : ∀ v ∈ p, v ∉ F.flat
  hp : hP p
  lp : lP p

theorem Fresh.rev (f : Fresh H F p) : Fresh H F p.reverse where
  ch := isChain_reverse.mpr (f.ch.imp fun _ _ e => olink_symm e)
  good := by simpa using f.good
  nd := nodup_reverse.mpr f.nd
  dis := by simpa using f.dis
  hp := by
    obtain ⟨y, h⟩ := f.lp
    exact ⟨y, by rw [head?_reverse]; exact h⟩
  lp := by
    obtain ⟨y, h⟩ := f.hp
    exact ⟨y, by rw [getLast?_reverse]; exact h⟩

theorem Fresh.head_ne (f : Fresh H F p) {s : V} {B : List (Vertex V)} : p ≠ cl s :: B := by
  rintro rfl
  obtain ⟨z, hz⟩ := f.hp
  simp [cl, pt] at hz

theorem Fresh.last_ne (f : Fresh H F p) {s : V} {A : List (Vertex V)} : p ≠ A ++ [cl s] := by
  rintro rfl
  obtain ⟨z, hz⟩ := f.lp
  rw [getLast?_concat] at hz
  simp [cl, pt] at hz

/-- A row of a fresh path seeing the last point is the last row. -/
theorem penult (thin : Thin H) (f : Fresh H F p) {y s : V} (hl : p.getLast? = some (pt y))
    (sk : s ∈ H.K) (nh : ¬Hub H s) (e : H.edge y s = true) (m : cl s ∈ p) :
    ∃ A, p = A ++ [cl s, pt y] := by
  obtain ⟨A, B, rfl⟩ := append_of_mem m
  obtain ⟨ha, hb⟩ := row_nbrs f.ch rfl
  have yi : y ∈ H.I := f.good _ (mem_of_getLast? hl)
  have nd := nodup_append.mp f.nd
  rcases hb with rfl | ⟨b, B', rfl, eb⟩
  · exact (f.last_ne rfl).elim
  have bi : b ∈ H.I := f.good (pt b) (by simp)
  have lastB : (pt b :: B').getLast? = some (pt y) := by
    rw [getLast?_append_of_ne_nil _ (by simp), getLast?_cons_cons] at hl
    exact hl
  rcases ha with rfl | ⟨A', a, rfl, ea⟩
  · exact (f.head_ne rfl).elim
  have ai : a ∈ H.I := f.good (pt a) (by simp)
  rcases thin s sk nh a ai b bi y yi ea eb e with h | h | h
  · subst h
    exact (nd.2.2 (pt a) (by simp) (pt a) (by simp) rfl).elim
  · subst h
    exact (nd.2.2 (pt a) (by simp) (pt a)
      (mem_cons_of_mem _ (mem_of_getLast? lastB)) rfl).elim
  · subst h
    cases B' with
    | nil => exact ⟨A' ++ [pt a], by simp⟩
    | cons x B'' =>
      rw [getLast?_cons_cons] at lastB
      have n2 := (nodup_cons.mp (nodup_cons.mp nd.2.1).2).1
      exact (n2 (mem_of_getLast? lastB)).elim

/-- Every point seeing a row of a fresh path is on the path. -/
theorem link_inv (thin : Thin H) (f : Fresh H F p) {r y : V} (m : cl r ∈ p) (yi : y ∈ H.I)
    (e : H.edge y r = true) : pt y ∈ p := by
  obtain ⟨A, B, rfl⟩ := append_of_mem m
  obtain ⟨ha, hb⟩ := row_nbrs f.ch rfl
  have rg : r ∈ H.K ∧ ¬Hub H r := f.good (cl r) m
  have nd := nodup_append.mp f.nd
  rcases ha with rfl | ⟨A', a, rfl, ea⟩
  · exact (f.head_ne rfl).elim
  rcases hb with rfl | ⟨b, B', rfl, eb⟩
  · exact (f.last_ne rfl).elim
  rcases thin r rg.1 rg.2 a (f.good (pt a) (by simp)) b (f.good (pt b) (by simp)) y yi
    ea eb e with h | h | h
  · subst h
    exact (nd.2.2 (pt a) (by simp) (pt a) (by simp) rfl).elim
  · subst h; simp
  · subst h; simp

/-- The invariant of the greedy construction. -/
structure Part (H : SplitGraph V) (F : Fam V) : Prop where
  ok : F.Ok H
  inv : ∀ u, cl u ∈ F.flat → ∀ y ∈ H.I, H.edge y u = true → pt y ∈ F.flat
  acct : 4 * F.T.length + 2 * F.E.length ≤ wsum H F.flat

/-- A candidate stub at the point `y` of the path `p`. -/
def Cand (H : SplitGraph V) (p : List (Vertex V)) (y s : V) : Prop :=
  s ∈ H.K ∧ ¬Hub H s ∧ H.edge y s = true ∧ cl s ∉ p

theorem cand_rev {y s : V} : Cand H p.reverse y s ↔ Cand H p y s := by
  simp [Cand]

theorem end_stub (pa : Part H F) (f : Fresh H F p)
    (mx : ∀ q, Fresh H F q → q.length ≤ p.length) {y s : V}
    (hl : p.getLast? = some (pt y)) (c : Cand H p y s) :
    cl s ∉ F.flat ∧ ∀ w ∈ H.I, H.edge w s = true → pt w ∈ p ∨ pt w ∈ F.flat := by
  obtain ⟨sk, nh, e, ns⟩ := c
  have yp : pt y ∈ p := mem_of_getLast? hl
  have yi : y ∈ H.I := f.good _ yp
  have nf : cl s ∉ F.flat := fun m => f.dis _ yp (pa.inv s m y yi e)
  refine ⟨nf, ?_⟩
  intro w wi ew
  by_contra no
  push Not at no
  have fr : Fresh H F (p ++ [cl s, pt w]) := by
    refine ⟨chain_cat' f.ch (isChain_pair.mpr ew) hl rfl e, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_append.mp hv with h | h
      · exact f.good v h
      · simp only [mem_cons, not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨sk, nh⟩
        · exact wi
    · refine nodup_append.mpr ⟨f.nd, by simp [cl, pt], ?_⟩
      intro a ha b hb ab
      subst ab
      simp only [mem_cons, not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ns ha
      · exact no.1 ha
    · intro v hv
      rcases mem_append.mp hv with h | h
      · exact f.dis v h
      · simp only [mem_cons, not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact nf
        · exact no.2
    · obtain ⟨z, hz⟩ := f.hp
      have ne : p ≠ [] := by rintro rfl; simp at hz
      exact ⟨z, by rw [head?_append_of_ne_nil _ ne]; exact hz⟩
    · exact ⟨w, by rw [getLast?_append_of_ne_nil _ (by simp)]; rfl⟩
  have := mx _ fr
  simp at this

theorem end_unique (thin : Thin H) (f : Fresh H F p) {y s s' : V}
    (hl : p.getLast? = some (pt y))
    (sk : s ∈ H.K) (nh : ¬Hub H s) (e : H.edge y s = true) (m : cl s ∈ p)
    (sk' : s' ∈ H.K) (nh' : ¬Hub H s') (e' : H.edge y s' = true) (m' : cl s' ∈ p) :
    s = s' := by
  obtain ⟨A, hA⟩ := penult thin f hl sk nh e m
  obtain ⟨A', hA'⟩ := penult thin f hl sk' nh' e' m'
  have h := congrArg (fun l => l.reverse.tail.head?) (hA.symm.trans hA')
  simpa [cl] using h

/-- Bounds on the ordinary degree of the last point of a maximal fresh path. -/
theorem end_ords (thin : Thin H) (f : Fresh H F p) {y : V}
    (hl : p.getLast? = some (pt y)) (S : Finset V)
    (hS : ∀ s, Cand H p y s → s ∈ S) :
    (ords H y).card ≤ S.card + 1 ∧ (p = [pt y] → (ords H y).card ≤ S.card) := by
  classical
  let Q := (ords H y).filter (fun s => cl s ∈ p)
  have sub : ords H y ⊆ S ∪ Q := by
    intro s hs
    obtain ⟨sk, e, nh⟩ := mem_ords.mp hs
    by_cases m : cl s ∈ p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, m⟩)
    · exact Finset.mem_union_left _ (hS s ⟨sk, nh, e, m⟩)
  have q1 : Q.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    obtain ⟨ak, ae, an⟩ := mem_ords.mp ha1
    obtain ⟨bk, be, bn⟩ := mem_ords.mp hb1
    exact end_unique thin f hl ak an ae ha2 bk bn be hb2
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  refine ⟨by omega, ?_⟩
  intro single
  have q0 : Q = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro s hs
    have := (Finset.mem_filter.mp hs).2
    rw [single] at this
    simp [cl, pt] at this
  rw [q0] at le
  simpa using le

/-- Head and last of a nodup list with point ends. -/
theorem ends_split {y z : V} (h : p.head? = some (pt y)) (l : p.getLast? = some (pt z)) :
    (p = [pt y] ∧ y = z) ∨ ∃ q, p = pt y :: (q ++ [pt z]) := by
  obtain ⟨t, rfl⟩ := head?_eq_some_iff.mp h
  rcases t.eq_nil_or_concat with rfl | ⟨q, x, rfl⟩
  · left
    simp [pt] at l
    exact ⟨rfl, l⟩
  · right
    rw [concat_eq_append] at l ⊢
    rw [← cons_append, getLast?_concat] at l
    exact ⟨q, by rw [Option.some.inj l]⟩

theorem wsum_ends {y z : V} (h : p.head? = some (pt y)) (l : p.getLast? = some (pt z)) :
    w2 H y ≤ wsum H p ∧ w2 H z ≤ wsum H p ∧
      (p = [pt y] ∨ w2 H y + w2 H z ≤ wsum H p) := by
  rcases ends_split h l with ⟨rfl, rfl⟩ | ⟨q, rfl⟩
  · simp
  · simp only [wsum_pt, wsum_append, wsum_nil]
    refine ⟨by omega, by omega, Or.inr (by omega)⟩

/-- Data needed to add a segment to a family. -/
structure Piece (H : SplitGraph V) (F : Fam V) (q : List (Vertex V)) : Prop where
  seg : Seg H q
  nd : q.Nodup
  dis : ∀ v ∈ q, v ∉ F.flat
  inv : ∀ u, cl u ∈ q → ∀ y ∈ H.I, H.edge y u = true → pt y ∈ q ∨ pt y ∈ F.flat

theorem Piece.rev (pc : Piece H F q) : Piece H F q.reverse :=
  ⟨pc.seg.rev, nodup_reverse.mpr pc.nd, by simpa using pc.dis, by simpa using pc.inv⟩

theorem Piece.of_fresh (thin : Thin H) (f : Fresh H F p) : Piece H F p :=
  ⟨⟨f.ch, f.good⟩, f.nd, f.dis, fun u m y yi e => Or.inl (link_inv thin f m yi e)⟩

theorem Piece.cons (pc : Piece H F q) {y s : V} (h : q.head? = some (pt y))
    (sk : s ∈ H.K) (nh : ¬Hub H s) (e : H.edge y s = true) (ns : cl s ∉ q)
    (nf : cl s ∉ F.flat)
    (pts : ∀ w ∈ H.I, H.edge w s = true → pt w ∈ q ∨ pt w ∈ F.flat) :
    Piece H F (cl s :: q) := by
  refine ⟨⟨?_, ?_⟩, nodup_cons.mpr ⟨ns, pc.nd⟩, ?_, ?_⟩
  · simpa using chain_cat' (p := [cl s]) (a := cl s) (b := pt y) (by simp) pc.seg.1 rfl h e
  · intro v hv
    rcases mem_cons.mp hv with rfl | hv
    · exact ⟨sk, nh⟩
    · exact pc.seg.2 v hv
  · intro v hv
    rcases mem_cons.mp hv with rfl | hv
    · exact nf
    · exact pc.dis v hv
  · intro u hu w wi ew
    rcases mem_cons.mp hu with hu | hu
    · have : u = s := Sum.inl.inj hu
      subst this
      rcases pts w wi ew with h | h
      · exact Or.inl (mem_cons_of_mem _ h)
      · exact Or.inr h
    · rcases pc.inv u hu w wi ew with h | h
      · exact Or.inl (mem_cons_of_mem _ h)
      · exact Or.inr h

theorem Part.add (pa : Part H F) {F' : Fam V} {σ : List (Vertex V)}
    (pf : Perm F'.flat (σ ++ F.flat)) (pc : Piece H F σ)
    (hz : ∀ τ ∈ F'.Z, Seg H τ ∧ hC τ ∧ lC τ) (he : ∀ τ ∈ F'.E, Seg H τ ∧ hC τ ∧ lP τ)
    (ht : ∀ τ ∈ F'.T, Seg H τ ∧ hP τ ∧ lP τ)
    (acct : 4 * F'.T.length + 2 * F'.E.length ≤ 4 * F.T.length + 2 * F.E.length + wsum H σ) :
    Part H F' := by
  refine ⟨⟨hz, he, ht, pf.nodup_iff.mpr (nodup_append.mpr ⟨pc.nd, pa.ok.nd,
    fun a ha b hb e => pc.dis a ha (e ▸ hb)⟩)⟩, ?_, ?_⟩
  · intro u hu y yi e
    rw [pf.mem_iff, mem_append] at hu ⊢
    rcases hu with h | h
    · exact pc.inv u h y yi e
    · exact Or.inr (pa.inv u h y yi e)
  · have : wsum H F'.flat = wsum H σ + wsum H F.flat := by
      rw [← wsum_append]
      unfold wsum
      exact (pf.map _).sum_eq
    have := pa.acct
    omega

theorem flat_Z (F : Fam V) (σ : List (Vertex V)) :
    Perm (Fam.flat ⟨σ :: F.Z, F.E, F.T⟩) (σ ++ F.flat) := by
  simp [Fam.flat]

theorem flat_E (F : Fam V) (σ : List (Vertex V)) :
    Perm (Fam.flat ⟨F.Z, σ :: F.E, F.T⟩) (σ ++ F.flat) := by
  rw [perm_cnt]
  intro a
  simp only [Fam.flat, flatten_cons, count_append]
  omega

theorem flat_T (F : Fam V) (σ : List (Vertex V)) :
    Perm (Fam.flat ⟨F.Z, F.E, σ :: F.T⟩) (σ ++ F.flat) := by
  rw [perm_cnt]
  intro a
  simp only [Fam.flat, flatten_cons, count_append]
  omega

theorem flat_lt {F' : Fam V} {σ : List (Vertex V)} (pf : Perm F'.flat (σ ++ F.flat))
    (ne : σ ≠ []) : F.flat.length < F'.flat.length := by
  have := pf.length_eq
  rw [length_append] at this
  have := length_pos_iff.mpr ne
  omega

theorem Part.flat_le (pa : Part H F) : F.flat.length ≤ (ground H).length :=
  pa.ok.nd.length_le_of_subset fun v hv => good_ground (pa.ok.good v hv)

theorem w2_of_le {y : V} :
    ((ords H y).card ≤ 0 → w2 H y = 4) ∧ ((ords H y).card ≤ 1 → 2 ≤ w2 H y) ∧
    ((ords H y).card ≤ 2 → 1 ≤ w2 H y) := by
  rcases w2_cases H y with h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro <;> omega

/-- One step of the greedy construction: a maximal fresh path with its stubs. -/
theorem greedy_step (thin : Thin H) (pa : Part H F) {y0 : V} (y0i : y0 ∈ H.I)
    (un : pt y0 ∉ F.flat) : ∃ F', Part H F' ∧ F.flat.length < F'.flat.length := by
  classical
  have ex : ∃ p, Fresh H F p := by
    refine ⟨[pt y0], by simp, ?_, by simp, ?_, ⟨y0, rfl⟩, ⟨y0, rfl⟩⟩
    · intro v hv
      rw [mem_singleton] at hv
      subst hv
      exact y0i
    · intro v hv
      rw [mem_singleton] at hv
      subst hv
      exact un
  obtain ⟨p, f, mx⟩ := exists_max_len (ground H).length
    (fun p (f : Fresh H F p) => f.nd.length_le_of_subset fun v hv => good_ground (f.good v hv)) ex
  obtain ⟨y1, h1⟩ := f.hp
  obtain ⟨yn, hn⟩ := f.lp
  have pne : p ≠ [] := by rintro rfl; simp at h1
  have hr1 : p.reverse.getLast? = some (pt y1) := by rw [getLast?_reverse]; exact h1
  have hrn : p.reverse.head? = some (pt yn) := by rw [head?_reverse]; exact hn
  have mxr : ∀ q, Fresh H F q → q.length ≤ p.reverse.length := by simpa using mx
  have pc := Piece.of_fresh thin f
  have ws := wsum_ends (H := H) h1 hn
  have sing : p = [pt y1] → p = [pt yn] := by
    intro e
    rw [e] at hn
    simp [pt] at hn
    rw [e, hn]
  have singr : p = [pt y1] → p.reverse = [pt y1] := by
    intro e
    rw [e]
    rfl
  by_cases hz : ∃ s' s, Cand H p y1 s' ∧ Cand H p yn s ∧ s' ≠ s
  · -- both stubs: a closed segment
    obtain ⟨s', s, c1, cn, ne⟩ := hz
    obtain ⟨n1, i1⟩ := end_stub pa f.rev mxr hr1 (cand_rev.mpr c1)
    obtain ⟨nn, inn⟩ := end_stub pa f mx hn cn
    have pc1 := pc.cons h1 c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 n1
      (fun w wi ew => by simpa using i1 w wi ew)
    have pc2 := pc1.rev.cons (y := yn) (s := s)
      (by rw [reverse_cons, head?_append_of_ne_nil _ (by simpa using pne)]; exact hrn)
      cn.1 cn.2.1 cn.2.2.1
      (by
        intro m
        rcases mem_cons.mp (mem_reverse.mp m) with e | m
        · exact ne (Sum.inl.inj e).symm
        · exact cn.2.2.2 m)
      nn
      (fun w wi ew => by
        rcases inn w wi ew with h | h
        · exact Or.inl (mem_reverse.mpr (mem_cons_of_mem _ h))
        · exact Or.inr h)
    refine ⟨⟨(cl s :: (cl s' :: p).reverse) :: F.Z, F.E, F.T⟩,
      pa.add (flat_Z F _) pc2 ?_ pa.ok.e pa.ok.t (Nat.le_add_right _ _),
      flat_lt (flat_Z F _) (by simp)⟩
    intro τ m
    rcases mem_cons.mp m with rfl | m
    · exact ⟨pc2.seg, ⟨s, rfl⟩, ⟨s', by rw [reverse_cons, ← cons_append]; exact getLast?_concat⟩⟩
    · exact pa.ok.z τ m
  · push Not at hz
    by_cases hc : ∃ s, Cand H p yn s
    · -- a stub at the last point only
      obtain ⟨s, cn⟩ := hc
      obtain ⟨nn, inn⟩ := end_stub pa f mx hn cn
      have pc1 := pc.rev.cons hrn cn.1 cn.2.1 cn.2.2.1 (by simpa using cn.2.2.2) nn
        (fun w wi ew => by simpa using inn w wi ew)
      have w : 2 ≤ wsum H p := by
        by_cases h1c : Cand H p y1 s
        · have a1 := end_ords thin f.rev hr1 {s}
            (fun t ht => by
              have := hz t s (cand_rev.mp ht) cn
              simp [this])
          have an := end_ords thin f hn {s}
            (fun t ht => by
              have := hz s t h1c ht
              simp [this])
          rcases ws.2.2 with e | e
          · have := a1.2 (singr e)
            have := (w2_of_le (H := H) (y := y1)).2.1 (by simpa using this)
            omega
          · have b1 := (w2_of_le (H := H) (y := y1)).2.2 (by simpa using a1.1)
            have bn := (w2_of_le (H := H) (y := yn)).2.2 (by simpa using an.1)
            omega
        · have a1 := end_ords thin f.rev hr1 ∅
            (fun t ht => by
              have := hz t s (cand_rev.mp ht) cn
              subst this
              exact (h1c (cand_rev.mp ht)).elim)
          have := (w2_of_le (H := H) (y := y1)).2.1 (by simpa using a1.1)
          omega
      refine ⟨⟨F.Z, (cl s :: p.reverse) :: F.E, F.T⟩,
        pa.add (flat_E F _) pc1 pa.ok.z ?_ pa.ok.t (by simp; omega),
        flat_lt (flat_E F _) (by simp)⟩
      intro τ m
      rcases mem_cons.mp m with rfl | m
      · exact ⟨pc1.seg, ⟨s, rfl⟩, ⟨y1, by
          rw [getLast?_cons_of_ne_nil (by simpa using pne)]; exact hr1⟩⟩
      · exact pa.ok.e τ m
    · push Not at hc
      have an := end_ords thin f hn ∅ (fun t ht => (hc t ht).elim)
      have bn := (w2_of_le (H := H) (y := yn)).2.1 (by simpa using an.1)
      by_cases hd : ∃ s', Cand H p y1 s'
      · -- a stub at the first point only
        obtain ⟨s', c1⟩ := hd
        obtain ⟨n1, i1⟩ := end_stub pa f.rev mxr hr1 (cand_rev.mpr c1)
        have pc1 := pc.cons h1 c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 n1
          (fun w wi ew => by simpa using i1 w wi ew)
        refine ⟨⟨F.Z, (cl s' :: p) :: F.E, F.T⟩,
          pa.add (flat_E F _) pc1 pa.ok.z ?_ pa.ok.t (by simp; omega),
          flat_lt (flat_E F _) (by simp)⟩
        intro τ m
        rcases mem_cons.mp m with rfl | m
        · exact ⟨pc1.seg, ⟨s', rfl⟩, ⟨yn, by rw [getLast?_cons_of_ne_nil pne]; exact hn⟩⟩
        · exact pa.ok.e τ m
      · -- no stub: a two-ended segment
        push Not at hd
        have a1 := end_ords thin f.rev hr1 ∅ (fun t ht => (hd t (cand_rev.mp ht)).elim)
        have b1 := (w2_of_le (H := H) (y := y1)).2.1 (by simpa using a1.1)
        have w : 4 ≤ wsum H p := by
          rcases ws.2.2 with e | e
          · have := a1.2 (singr e)
            have := (w2_of_le (H := H) (y := y1)).1 (by simpa using this)
            omega
          · omega
        refine ⟨⟨F.Z, F.E, p :: F.T⟩,
          pa.add (flat_T F _) pc pa.ok.z pa.ok.e ?_ (by simp; omega),
          flat_lt (flat_T F _) pne⟩
        intro τ m
        rcases mem_cons.mp m with rfl | m
        · exact ⟨pc.seg, ⟨y1, h1⟩, ⟨yn, hn⟩⟩
        · exact pa.ok.t τ m

/-- The greedy decomposition. -/
theorem greedy (thin : Thin H) : ∃ F : Fam V, F.Ok H ∧ (∀ y ∈ H.I, pt y ∈ F.flat) ∧
    4 * F.T.length + 2 * F.E.length ≤ ∑ y ∈ H.I, w2 H y := by
  have key : ∀ n, ∀ F : Fam V, Part H F → (ground H).length - F.flat.length ≤ n →
      ∃ F', Part H F' ∧ ∀ y ∈ H.I, pt y ∈ F'.flat := by
    intro n
    induction n with
    | zero =>
      intro F pa hle
      refine ⟨F, pa, ?_⟩
      intro y yi
      by_contra un
      obtain ⟨F', pa', lt⟩ := greedy_step thin pa yi un
      have := pa'.flat_le
      omega
    | succ n ih =>
      intro F pa hle
      by_cases all : ∀ y ∈ H.I, pt y ∈ F.flat
      · exact ⟨F, pa, all⟩
      · push Not at all
        obtain ⟨y, yi, un⟩ := all
        obtain ⟨F', pa', lt⟩ := greedy_step thin pa yi un
        have := pa'.flat_le
        exact ih F' pa' (by omega)
  have p0 : Part H (⟨[], [], []⟩ : Fam V) :=
    ⟨⟨by simp, by simp, by simp, by simp [Fam.flat]⟩, by simp [Fam.flat], by simp⟩
  obtain ⟨F, pa, cov⟩ := key _ _ p0 le_rfl
  refine ⟨F, pa.ok, cov, ?_⟩
  rw [← wsum_eq F.flat H.I pa.ok.nd (fun y => ⟨fun m => pa.ok.good _ m, cov y⟩)]
  exact pa.acct

end W199.Split
