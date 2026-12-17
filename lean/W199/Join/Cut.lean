import W199.Join.Prelim

/-!
# Cutting a path at a set of points

`cutAt Y p` lists the maximal segments of `p` avoiding `Y`, in order. The lemmas
describe a piece as an infix `p = L ++ π ++ R`, two pieces as
`p = L ++ π ++ M ++ π' ++ R`, and `expose` makes an end of a piece into an end of a
path by at most one cut.
-/

set_option linter.unusedSectionVars false

namespace W199

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K I X Y : Finset V}

/-- Every element of the option lies in `Y`. -/
def OptIn (Y : Finset V) (o : Option V) : Prop := ∀ x ∈ o, x ∈ Y

/-- A nonempty segment whose first and last vertices lie in `Y`. -/
def Gap (Y : Finset V) (M : List V) : Prop :=
  ∃ m1 m2, M.head? = some m1 ∧ m1 ∈ Y ∧ M.getLast? = some m2 ∧ m2 ∈ Y

/-- The segments of `p` between consecutive points of `Y`. -/
def cutAt (Y : Finset V) : List V → List (List V)
  | [] => [[]]
  | v :: l =>
    if v ∈ Y then [] :: cutAt Y l
    else
      match cutAt Y l with
      | [] => [[v]]
      | π :: t => (v :: π) :: t

/-- `Pieces Y p S`: `S` lists the segments of `p` between the points of `Y`. -/
inductive Pieces (Y : Finset V) : List V → List (List V) → Prop
  | single (π : List V) (h : ∀ v ∈ π, v ∉ Y) : Pieces Y π [π]
  | cons (π : List V) (y : V) (h : ∀ v ∈ π, v ∉ Y) (hy : y ∈ Y) {l : List V}
      {S : List (List V)} : Pieces Y l S → Pieces Y (π ++ y :: l) (π :: S)

theorem Pieces.push {v : V} (hv : v ∉ Y) {l : List V} {S : List (List V)}
    (h : Pieces Y l S) : ∃ π t, S = π :: t ∧ Pieces Y (v :: l) ((v :: π) :: t) := by
  induction h with
  | single π0 h0 =>
    exact ⟨π0, [], rfl, Pieces.single (v :: π0) (by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hv
      · exact h0 w hw)⟩
  | @cons π0 y h0 hy l' S' hrest _ =>
    exact ⟨π0, S', rfl, Pieces.cons (v :: π0) y (by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hv
      · exact h0 w hw) hy hrest⟩

theorem pieces_cutAt (Y : Finset V) (p : List V) : Pieces Y p (cutAt Y p) := by
  induction p with
  | nil => exact Pieces.single [] (by simp)
  | cons v l ih =>
    by_cases hv : v ∈ Y
    · have e : cutAt Y (v :: l) = [] :: cutAt Y l := by simp [cutAt, hv]
      rw [e]
      exact Pieces.cons [] v (by simp) hv ih
    · obtain ⟨π, t, hS, hP⟩ := Pieces.push hv ih
      have e : cutAt Y (v :: l) = (v :: π) :: t := by simp [cutAt, hv, hS]
      rw [e]
      exact hP

theorem optIn_getLast_cons {y : V} (hy : y ∈ Y) {L : List V} (hL : OptIn Y L.getLast?)
    (A : List V) : OptIn Y (A ++ y :: L).getLast? := by
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  cases L with
  | nil =>
    intro x hx
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hy
  | cons c t =>
    rw [List.getLast?_cons_cons]
    exact hL

theorem gap_cons {y : V} (hy : y ∈ Y) {L : List V} (hL : OptIn Y L.getLast?) :
    Gap Y (y :: L) := by
  cases L with
  | nil => exact ⟨y, y, rfl, hy, rfl, hy⟩
  | cons c t =>
    obtain ⟨m, hm⟩ : ∃ m, (c :: t).getLast? = some m :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    exact ⟨y, m, rfl, hy, by rw [List.getLast?_cons_cons, hm], hL m hm⟩

theorem pieces_mem {p : List V} {S : List (List V)} (hS : Pieces Y p S) {π : List V}
    (h : π ∈ S) :
    ∃ L R, p = L ++ π ++ R ∧ OptIn Y L.getLast? ∧ OptIn Y R.head? ∧ ∀ v ∈ π, v ∉ Y := by
  induction hS with
  | single π0 h0 =>
    rw [List.mem_singleton] at h
    subst h
    exact ⟨[], [], by simp, by simp [OptIn], by simp [OptIn], h0⟩
  | @cons π0 y h0 hy l S' hrest ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · exact ⟨[], y :: l, by simp, by simp [OptIn], by simp [OptIn, hy], h0⟩
    · obtain ⟨L, R, e, hL, hR, hπ⟩ := ih h'
      subst e
      exact ⟨π0 ++ y :: L, R, by simp, optIn_getLast_cons hy hL π0, hR, hπ⟩

theorem pieces_pairwise {p : List V} {S : List (List V)} (hS : Pieces Y p S) :
    S.Pairwise (fun π π' => ∃ L M R, p = L ++ π ++ M ++ π' ++ R ∧
      OptIn Y L.getLast? ∧ Gap Y M ∧ OptIn Y R.head? ∧ (∀ v ∈ π, v ∉ Y) ∧
      ∀ v ∈ π', v ∉ Y) := by
  induction hS with
  | single π0 h0 => exact List.pairwise_singleton _ _
  | @cons π0 y h0 hy l S' hrest ih =>
    refine List.pairwise_cons.2 ⟨fun π' hπ' => ?_, ih.imp (fun {π π'} hh => ?_)⟩
    · obtain ⟨L, R, e, hL, hR, hπ⟩ := pieces_mem hrest hπ'
      subst e
      exact ⟨[], y :: L, R, by simp, by simp [OptIn], gap_cons hy hL, hR, h0, hπ⟩
    · obtain ⟨L, M, R, e, hL, hM, hR, h1, h2⟩ := hh
      subst e
      exact ⟨π0 ++ y :: L, M, R, by simp, optIn_getLast_cons hy hL π0, hM, hR, h1, h2⟩

theorem pieces_flatten {p : List V} {S : List (List V)} (hS : Pieces Y p S) :
    S.flatten = p.filter (fun v => decide (v ∉ Y)) := by
  induction hS with
  | single π0 h0 =>
    have e : π0.filter (fun v => decide (v ∉ Y)) = π0 :=
      List.filter_eq_self.2 (fun a ha => by simpa using h0 a ha)
    rw [e]
    simp
  | @cons π0 y h0 hy l S' hrest ih =>
    have e : π0.filter (fun v => decide (v ∉ Y)) = π0 :=
      List.filter_eq_self.2 (fun a ha => by simpa using h0 a ha)
    have e2 : (y :: l).filter (fun v => decide (v ∉ Y)) =
        l.filter (fun v => decide (v ∉ Y)) := by
      simp [hy]
    rw [List.flatten_cons, ih, List.filter_append, e, e2]

theorem pieces_length {p : List V} {S : List (List V)} (hS : Pieces Y p S) :
    S.length = p.countP (fun v => decide (v ∈ Y)) + 1 := by
  induction hS with
  | single π0 h0 =>
    have e : π0.countP (fun v => decide (v ∈ Y)) = 0 :=
      List.countP_eq_zero.2 (fun a ha => by simpa using h0 a ha)
    rw [e]
    rfl
  | @cons π0 y h0 hy l S' hrest ih =>
    have e : π0.countP (fun v => decide (v ∈ Y)) = 0 :=
      List.countP_eq_zero.2 (fun a ha => by simpa using h0 a ha)
    have e2 : (y :: l).countP (fun v => decide (v ∈ Y)) =
        l.countP (fun v => decide (v ∈ Y)) + 1 := by
      simp [hy]
    rw [List.length_cons, ih, List.countP_append, e, e2, Nat.zero_add]

theorem pieces_eq_self {p : List V} {S : List (List V)} (hS : Pieces Y p S)
    (h : ∀ v ∈ p, v ∉ Y) : S = [p] := by
  induction hS with
  | single π0 h0 => rfl
  | @cons π0 y h0 hy l S' hrest ih => exact absurd hy (h y (by simp))

theorem cutAt_mem {p π : List V} (h : π ∈ cutAt Y p) :
    ∃ L R, p = L ++ π ++ R ∧ OptIn Y L.getLast? ∧ OptIn Y R.head? ∧ ∀ v ∈ π, v ∉ Y :=
  pieces_mem (pieces_cutAt Y p) h

theorem cutAt_pairwise (Y : Finset V) (p : List V) :
    (cutAt Y p).Pairwise (fun π π' => ∃ L M R, p = L ++ π ++ M ++ π' ++ R ∧
      OptIn Y L.getLast? ∧ Gap Y M ∧ OptIn Y R.head? ∧ (∀ v ∈ π, v ∉ Y) ∧
      ∀ v ∈ π', v ∉ Y) :=
  pieces_pairwise (pieces_cutAt Y p)

theorem cutAt_flatten (Y : Finset V) (p : List V) :
    (cutAt Y p).flatten = p.filter (fun v => decide (v ∉ Y)) :=
  pieces_flatten (pieces_cutAt Y p)

theorem cutAt_length (Y : Finset V) (p : List V) :
    (cutAt Y p).length = p.countP (fun v => decide (v ∈ Y)) + 1 :=
  pieces_length (pieces_cutAt Y p)

theorem cutAt_eq_self {p : List V} (h : ∀ v ∈ p, v ∉ Y) : cutAt Y p = [p] :=
  pieces_eq_self (pieces_cutAt Y p) h

/-- An infix of a path is a path. -/
theorem isChain_infix {p A r B : List V} (hp : p.IsChain G.Adj) (h : p = A ++ r ++ B) :
    r.IsChain G.Adj := by
  subst h
  exact (List.isChain_append.1 (List.isChain_append.1 hp).1).2.1

theorem piece_chain {p π : List V} (hp : p.IsChain G.Adj) (h : π ∈ cutAt Y p) :
    π.IsChain G.Adj := by
  obtain ⟨L, R, e, -⟩ := cutAt_mem h
  exact isChain_infix hp e

/-- In a path with ends in `K`, cut at independent points outside `K`, no piece is
empty. -/
theorem piece_ne_nil (hI : Indep G I) (hYI : Y ⊆ I) (hYK : ∀ y ∈ Y, y ∉ K) {p π : List V}
    (hp : p.IsChain G.Adj) (hk : KEndedOn K p) (h : π ∈ cutAt Y p) : π ≠ [] := by
  obtain ⟨L, R, e, hL, hR, -⟩ := cutAt_mem h
  rintro rfl
  have e' : p = L ++ R := by simpa using e
  clear e h
  subst e'
  by_cases hLn : L = []
  · subst hLn
    rw [List.nil_append] at hk
    obtain ⟨⟨a, ha, haK⟩, -⟩ := hk
    exact hYK a (hR a ha) haK
  · by_cases hRn : R = []
    · subst hRn
      rw [List.append_nil] at hk
      obtain ⟨-, b, hb, hbK⟩ := hk
      exact hYK b (hL b hb) hbK
    · obtain ⟨x, hx⟩ : ∃ x, L.getLast? = some x := ⟨_, List.getLast?_eq_some_getLast hLn⟩
      obtain ⟨z, hz⟩ : ∃ z, R.head? = some z := ⟨_, List.head?_eq_some_head hRn⟩
      exact hI x (hYI (hL x hx)) z (hYI (hR z hz)) ((List.isChain_append.1 hp).2.2 x hx z hz)

/-- The ends of every piece lie in `K`. -/
theorem piece_kend (hI : Indep G I) (hYI : Y ⊆ I) (hYK : ∀ y ∈ Y, y ∉ K) {p π : List V}
    (hp : p.IsChain G.Adj) (hk : KEndedOn K p) (hsub : ∀ v ∈ p, v ∈ K ∨ v ∈ I)
    (h : π ∈ cutAt Y p) : KEndedOn K π := by
  have hne := piece_ne_nil hI hYI hYK hp hk h
  obtain ⟨L, R, e, hL, hR, -⟩ := cutAt_mem h
  clear h
  subst e
  obtain ⟨a, ha⟩ : ∃ a, π.head? = some a := ⟨_, List.head?_eq_some_head hne⟩
  obtain ⟨b, hb⟩ : ∃ b, π.getLast? = some b := ⟨_, List.getLast?_eq_some_getLast hne⟩
  have haπ : a ∈ π := List.mem_of_mem_head? ha
  have hbπ : b ∈ π := List.mem_of_mem_getLast? hb
  refine ⟨⟨a, ha, ?_⟩, b, hb, ?_⟩
  · by_cases hLn : L = []
    · subst hLn
      obtain ⟨⟨a', ha', ha'K⟩, -⟩ := hk
      rw [List.nil_append, List.head?_append_of_ne_nil _ hne] at ha'
      rwa [Option.mem_unique ha ha']
    · obtain ⟨x, hx⟩ : ∃ x, L.getLast? = some x := ⟨_, List.getLast?_eq_some_getLast hLn⟩
      have hadj : G.Adj x a := by
        rw [List.append_assoc] at hp
        exact (List.isChain_append.1 hp).2.2 x hx a
          (by rw [List.head?_append_of_ne_nil _ hne]; exact ha)
      have haI : a ∉ I := fun haI => hI x (hYI (hL x hx)) a haI hadj
      rcases hsub a (by simp [haπ]) with h1 | h1
      · exact h1
      · exact absurd h1 haI
  · by_cases hRn : R = []
    · subst hRn
      obtain ⟨-, b', hb', hb'K⟩ := hk
      rw [List.append_nil, List.getLast?_append_of_ne_nil _ hne] at hb'
      rwa [Option.mem_unique hb hb']
    · obtain ⟨z, hz⟩ : ∃ z, R.head? = some z := ⟨_, List.head?_eq_some_head hRn⟩
      have hadj : G.Adj b z :=
        (List.isChain_append.1 hp).2.2 b
          (by rw [List.getLast?_append_of_ne_nil _ hne]; exact hb) z hz
      have hbI : b ∉ I := fun hbI => hI b hbI z (hYI (hR z hz)) hadj
      rcases hsub b (by simp [hbπ]) with h1 | h1
      · exact h1
      · exact absurd h1 hbI

/-- An end of the path that lies on an infix is an end of the infix. -/
theorem end_of_infix {p L π R : List V} {x : V} (hnd : p.Nodup) (h : p = L ++ π ++ R)
    (hx : x ∈ π) (he : IsEnd x p) : IsEnd x π := by
  subst h
  have hne : π ≠ [] := List.ne_nil_of_mem hx
  have hLπ : ∀ a ∈ L, ∀ b ∈ π, a ≠ b := fun a ha b hb =>
    (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 a ha b hb
  have hπR : ∀ a ∈ π, ∀ b ∈ R, a ≠ b := fun a ha b hb =>
    (List.nodup_append.1 hnd).2.2 a (List.mem_append_right _ ha) b hb
  rcases he with he | he
  · refine Or.inl ?_
    by_cases hLn : L = []
    · subst hLn
      rwa [List.nil_append, List.head?_append_of_ne_nil _ hne] at he
    · rw [List.append_assoc, List.head?_append_of_ne_nil _ hLn] at he
      exact absurd rfl (hLπ x (List.mem_of_mem_head? he) x hx)
  · refine Or.inr ?_
    by_cases hRn : R = []
    · subst hRn
      rwa [List.append_nil, List.getLast?_append_of_ne_nil _ hne] at he
    · rw [List.getLast?_append_of_ne_nil _ hRn] at he
      exact absurd rfl (hπR x hx x (List.mem_of_mem_getLast? he))

/-- The case of `expose` without a cut. -/
theorem expose_whole {p π : List V} {a : V} (hne : p ≠ []) (haE : a ∈ endsOf p)
    (hsub : ∀ v ∈ π, v ∈ p) :
    ∃ (Pc : List (List V)) (ra : List V) (O D : List V), ra ∈ Pc ∧ a ∈ endsOf ra ∧
      Pc.flatten = p ∧ (∀ r ∈ Pc, r ≠ []) ∧ (∀ r ∈ Pc, ∃ A B, p = A ++ r ++ B) ∧
      (slots Pc ++ O).Perm (a :: (endsOf p ++ D)) ∧ (∀ x ∈ O, x ∈ endsOf p) ∧
      (∀ y ∈ D, y ∈ Y ∧ y ∈ p) ∧ O.length + D.length = 1 ∧ Pc.length = 1 + D.length ∧
      (D = [] → Pc = [p]) ∧ ∀ v ∈ π, v ∈ ra := by
  refine ⟨[p], p, [a], [], by simp, haE, by simp, ?_, ?_, ?_, ?_, by simp, by simp, by simp,
    fun _ => rfl, hsub⟩
  · intro r hr
    rw [List.mem_singleton] at hr
    rw [hr]
    exact hne
  · intro r hr
    rw [List.mem_singleton] at hr
    rw [hr]
    exact ⟨[], [], by simp⟩
  · have : slots [p] = endsOf p := by simp [slots]
    rw [this, List.append_nil]
    exact List.perm_append_singleton a _
  · intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact haE

/-- The data of a cut between `A` and `B`. -/
theorem expose_cut {A B : List V} {y z : V} (hy : A.getLast? = some y)
    (hz : B.head? = some z) :
    [A, B].flatten = A ++ B ∧ (∀ r ∈ [A, B], r ≠ []) ∧
    (∀ r ∈ [A, B], ∃ A' B', A ++ B = A' ++ r ++ B') ∧
    (slots [A, B] ++ []).Perm (z :: (endsOf (A ++ B) ++ [y])) ∧
    (slots [A, B] ++ []).Perm (y :: (endsOf (A ++ B) ++ [z])) ∧ y ∈ A ++ B ∧ z ∈ A ++ B := by
  have hA : A ≠ [] := by rintro rfl; simp at hy
  have hB : B ≠ [] := by rintro rfl; simp at hz
  obtain ⟨h1, hh1⟩ : ∃ h1, A.head? = some h1 := ⟨_, List.head?_eq_some_head hA⟩
  obtain ⟨e, he⟩ : ∃ e, B.getLast? = some e := ⟨_, List.getLast?_eq_some_getLast hB⟩
  have hs : slots [A, B] ++ [] = [h1, y, z, e] := by
    rw [slots_cons, slots_cons, endsOf_eq hh1 hy, endsOf_eq hz he]
    simp [slots]
  have hE : endsOf (A ++ B) = [h1, e] :=
    endsOf_eq (by rw [List.head?_append_of_ne_nil _ hA]; exact hh1)
      (by rw [List.getLast?_append_of_ne_nil _ hB]; exact he)
  rw [hs, hE]
  refine ⟨by simp, ?_, ?_, ?_, ?_, List.mem_append_left _ (List.mem_of_mem_getLast? hy),
    List.mem_append_right _ (List.mem_of_mem_head? hz)⟩
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with hr | hr
    · rw [hr]; exact hA
    · rw [hr]; exact hB
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with hr | hr
    · rw [hr]; exact ⟨[], B, by simp⟩
    · rw [hr]; exact ⟨A, [], by simp⟩
  · exact ((List.Perm.swap z y [e]).cons h1).trans ((List.Perm.swap z h1 [y, e]).trans
      (((List.Perm.swap e y []).cons h1).cons z))
  · exact (List.Perm.swap y h1 [z, e]).trans (((List.Perm.swap e z []).cons h1).cons y)

/-- An end of a piece becomes an end of a path after at most one cut next to a
point of `Y`. `Pc` is `[p]` or the two parts, `ra` the part having `a` as an end,
`O` is `[a]` if `a` was already an end of `p`, and `D` the point at the cut. -/
theorem expose {p L π R : List V} {a : V} (hp : p = L ++ π ++ R) (hL : OptIn Y L.getLast?)
    (hR : OptIn Y R.head?) (ha : a ∈ endsOf π) :
    ∃ (Pc : List (List V)) (ra : List V) (O D : List V), ra ∈ Pc ∧ a ∈ endsOf ra ∧
      Pc.flatten = p ∧ (∀ r ∈ Pc, r ≠ []) ∧ (∀ r ∈ Pc, ∃ A B, p = A ++ r ++ B) ∧
      (slots Pc ++ O).Perm (a :: (endsOf p ++ D)) ∧ (∀ x ∈ O, x ∈ endsOf p) ∧
      (∀ y ∈ D, y ∈ Y ∧ y ∈ p) ∧ O.length + D.length = 1 ∧ Pc.length = 1 + D.length ∧
      (D = [] → Pc = [p]) ∧ ∀ v ∈ π, v ∈ ra := by
  subst hp
  have hπ : π ≠ [] := by
    rintro rfl
    simp [endsOf] at ha
  rcases mem_endsOf.1 ha with ha' | ha'
  · by_cases hLn : L = []
    · subst hLn
      rw [List.nil_append]
      exact expose_whole (by simp [hπ])
        (mem_endsOf.2 (Or.inl (by rw [List.head?_append_of_ne_nil _ hπ]; exact ha')))
        (fun v hv => List.mem_append_left _ hv)
    · obtain ⟨y, hy⟩ : ∃ y, L.getLast? = some y := ⟨_, List.getLast?_eq_some_getLast hLn⟩
      have hBh : (π ++ R).head? = some a := by
        rw [List.head?_append_of_ne_nil _ hπ]; exact ha'
      obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := expose_cut hy hBh
      rw [List.append_assoc]
      refine ⟨[L, π ++ R], π ++ R, [], [y], by simp, mem_endsOf.2 (Or.inl hBh), h1, h2, h3, h4,
        by simp, ?_, by simp, by simp, by simp, fun v hv => List.mem_append_left _ hv⟩
      intro y' hy'
      rw [List.mem_singleton] at hy'
      rw [hy']
      exact ⟨hL y hy, h6⟩
  · by_cases hRn : R = []
    · subst hRn
      rw [List.append_nil]
      exact expose_whole (by simp [hπ])
        (mem_endsOf.2 (Or.inr (by rw [List.getLast?_append_of_ne_nil _ hπ]; exact ha')))
        (fun v hv => List.mem_append_right _ hv)
    · obtain ⟨z, hz⟩ : ∃ z, R.head? = some z := ⟨_, List.head?_eq_some_head hRn⟩
      have hAl : (L ++ π).getLast? = some a := by
        rw [List.getLast?_append_of_ne_nil _ hπ]; exact ha'
      obtain ⟨h1, h2, h3, -, h5, -, h7⟩ := expose_cut hAl hz
      refine ⟨[L ++ π, R], L ++ π, [], [z], by simp, mem_endsOf.2 (Or.inr hAl), h1, h2, h3, h5,
        by simp, ?_, by simp, by simp, by simp, fun v hv => List.mem_append_right _ hv⟩
      intro y' hy'
      rw [List.mem_singleton] at hy'
      rw [hy']
      exact ⟨hR z hz, h7⟩

end W199
