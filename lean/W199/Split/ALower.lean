import W199.Split.Forest
import W199.Split.Closure

/-!
# The lower bound `a = k - 2c ≥ -s` (Section 1 of the split endpoint theorem)

The proof only uses `ClassF G c` and `¬KTrace G` (no minimality, and empty rows are
harmless).  Spanning families of alternating blocks are built with the predicate `Cov`.
-/

namespace W199.Split

open List

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V : Type*} [DecidableEq V] {c : ℤ} {G : SplitGraph V} {x : V} {F P : List (Block V)}

/-! ## Partial covers by alternating blocks -/

/-- `F` is a family of alternating blocks of `G` using every vertex at most once, with clique
vertices exactly `A` and points exactly `B`. -/
def Cov (G : SplitGraph V) (F : List (Block V)) (A B : Finset V) : Prop :=
  (∀ D ∈ F, Alt G D) ∧ (flat F).Nodup ∧ (∀ u, cl u ∈ flat F ↔ u ∈ A) ∧
    ∀ y, pt y ∈ flat F ↔ y ∈ B

theorem cov_nil (G : SplitGraph V) : Cov G [] ∅ ∅ :=
  ⟨by simp, by simp [flat], by simp [flat], by simp [flat]⟩

/-- Add a one-vertex block. -/
theorem cov_tip {A B : Finset V} {u : V} (h : Cov G F A B) (hu : u ∉ A) :
    Cov G (tip u :: F) (insert u A) B := by
  obtain ⟨g, nd, ca, cb⟩ := h
  have e : flat (tip u :: F) = cl u :: flat F := by simp [flat, tip]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D hD
    rcases List.mem_cons.mp hD with rfl | h
    · exact .one u
    · exact g D h
  · rw [e]
    exact nodup_cons.mpr ⟨fun m => hu ((ca u).mp m), nd⟩
  · intro v
    rw [e, List.mem_cons, Finset.mem_insert, ca]
    simp [cl]
  · intro y
    rw [e, List.mem_cons, cb]
    simp [cl, pt]

/-- Extend the first block by a point and a clique vertex. -/
theorem cov_ext {A B : Finset V} {D : Block V} {y u : V} (h : Cov G (D :: F) A B)
    (hy : y ∉ B) (hu : u ∉ A) (e1 : G.edge y D.b = true) (e2 : G.edge y u = true) :
    Cov G (cat D y (tip u) :: F) (insert u A) (insert y B) := by
  obtain ⟨g, nd, ca, cb⟩ := h
  have p : Perm (flat (cat D y (tip u) :: F)) (pt y :: cl u :: flat (D :: F)) := by
    have e : flat (cat D y (tip u) :: F) = (D.vs ++ [pt y, cl u]) ++ flat F := by
      simp [flat, cat, tip]
    rw [e]
    exact (perm_append_comm.append_right _).trans (by simp [flat])
  refine ⟨?_, p.nodup_iff.mpr ?_, fun v => ?_, fun z => ?_⟩
  · intro E hE
    rcases List.mem_cons.mp hE with rfl | h
    · exact .join (g D (by simp)) (.one u) e1 e2
    · exact g E (List.mem_cons_of_mem _ h)
  · refine nodup_cons.mpr ⟨?_, nodup_cons.mpr ⟨fun m => hu ((ca u).mp m), nd⟩⟩
    intro m
    rcases List.mem_cons.mp m with e | m
    · simp [pt, cl] at e
    · exact hy ((cb y).mp m)
  · rw [p.mem_iff, List.mem_cons, List.mem_cons, ca, Finset.mem_insert]
    simp [cl, pt]
  · rw [p.mem_iff, List.mem_cons, List.mem_cons, cb, Finset.mem_insert]
    simp [cl, pt]

theorem cov_trace (h : Cov G F G.K G.I) (ne : F ≠ []) : KTrace G := by
  obtain ⟨g, nd, ca, cb⟩ := h
  refine ktrace_of_blocks ne g ?_
  rw [perm_ext_iff_of_nodup nd (ground_nd G)]
  rintro (v | i)
  · simpa [ground, cl, pt] using ca v
  · simpa [ground, cl, pt] using cb i

/-- Unused clique vertices can be added as one-vertex blocks. -/
theorem cov_fill {A B : Finset V} (h : Cov G F A B) (ne : F ≠ []) (T : Finset V)
    (dis : Disjoint T A) : ∃ F', F' ≠ [] ∧ Cov G F' (A ∪ T) B := by
  induction T using Finset.induction_on with
  | empty => exact ⟨F, ne, by simpa using h⟩
  | @insert u T hu ih =>
    obtain ⟨F', ne', cv⟩ := ih (dis.mono_left (Finset.subset_insert _ _))
    refine ⟨tip u :: F', by simp, ?_⟩
    have uA : u ∉ A := Finset.disjoint_left.mp dis (Finset.mem_insert_self u T)
    have := cov_tip cv (u := u) (by simp [uA, hu])
    rwa [Finset.union_insert]

/-- A nonempty cover of all points by alternating blocks gives a clique-ended Hamiltonian
path. -/
theorem cov_done {A B : Finset V} (h : Cov G F A B) (ne : F ≠ []) (hB : B = G.I)
    (hA : A ⊆ G.K) : KTrace G := by
  obtain ⟨F', ne', cv⟩ := cov_fill h ne (G.K \ A) Finset.sdiff_disjoint
  rw [Finset.union_sdiff_of_subset hA, hB] at cv
  exact cov_trace cv ne'

/-- Extend the first block, which ends in a hub, alternately by the points of `Z` and fresh
hubs. -/
theorem cov_chain {Hs : Finset V} (Z : Finset V) :
    ∀ {D : Block V} {A B : Finset V}, Cov G (D :: F) A B →
      (∀ z ∈ Z, ∀ h ∈ Hs, G.edge z h = true) → Disjoint Z B → D.b ∈ Hs →
      Z.card ≤ (Hs \ A).card →
      ∃ D' A', Cov G (D' :: F) A' (B ∪ Z) ∧ D'.b ∈ Hs ∧ (∀ u ∈ A', u ∈ A ∨ u ∈ Hs) ∧
        (Hs \ A').card + Z.card = (Hs \ A).card := by
  induction Z using Finset.induction_on with
  | empty =>
    intro D A B cv _ _ db _
    exact ⟨D, A, by simpa using cv, db, fun u h => Or.inl h, by simp⟩
  | @insert z Z hz ih =>
    intro D A B cv hub dis db cnt
    rw [Finset.card_insert_of_notMem hz] at cnt ⊢
    obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < (Hs \ A).card)
    obtain ⟨hH, hA⟩ := Finset.mem_sdiff.mp hh
    have zB : z ∉ B := Finset.disjoint_left.mp dis (Finset.mem_insert_self z Z)
    have cv' := cov_ext cv zB hA (hub z (Finset.mem_insert_self _ _) _ db)
      (hub z (Finset.mem_insert_self _ _) h hH)
    have c1 : (Hs \ insert h A).card + 1 = (Hs \ A).card := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hh]
      have := Finset.card_pos.mpr ⟨h, hh⟩
      omega
    have dis' : Disjoint Z (insert z B) :=
      Finset.disjoint_insert_right.mpr ⟨hz, dis.mono_left (Finset.subset_insert _ _)⟩
    obtain ⟨D', A', cv2, db', sub, cnt'⟩ := ih cv'
      (fun z' hz' => hub z' (Finset.mem_insert_of_mem hz')) dis'
      (show (cat D z (tip h)).b ∈ Hs from hH) (by omega)
    refine ⟨D', A', ?_, db', ?_, by omega⟩
    · rwa [show B ∪ insert z Z = insert z B ∪ Z by ext w; simp]
    · intro u hu
      rcases sub u hu with h1 | h1
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact Or.inr hH
        · exact Or.inl h2
      · exact Or.inr h1

/-- A new block `u1 y1 h z h … z h y2 u2` through the points of `Z` and `|Z| + 1` fresh
hubs. -/
theorem cov_seg {Hs Z A B : Finset V} {y1 y2 u1 u2 : V} (cv : Cov G F A B)
    (hub : ∀ h ∈ Hs, ∀ z ∈ G.I, G.edge z h = true)
    (ZI : Z ⊆ G.I) (y1I : y1 ∈ G.I) (y2I : y2 ∈ G.I)
    (y1B : y1 ∉ B) (y2B : y2 ∉ B) (y12 : y1 ≠ y2) (ZB : Disjoint Z B)
    (y1Z : y1 ∉ Z) (y2Z : y2 ∉ Z)
    (u1A : u1 ∉ A) (u2A : u2 ∉ A) (u12 : u1 ≠ u2) (u1H : u1 ∉ Hs) (u2H : u2 ∉ Hs)
    (e1 : G.edge y1 u1 = true) (e2 : G.edge y2 u2 = true)
    (cnt : Z.card + 1 ≤ (Hs \ A).card) :
    ∃ F' A', F' ≠ [] ∧ Cov G F' A' (insert y2 (insert y1 B ∪ Z)) ∧
      (∀ u ∈ A', u ∈ A ∨ u ∈ Hs ∨ u = u1 ∨ u = u2) ∧
      (Hs \ A').card + Z.card + 1 = (Hs \ A).card := by
  have c0 := cov_tip cv u1A
  have s0 : Hs \ insert u1 A = Hs \ A := by
    rw [Finset.sdiff_insert]
    exact Finset.erase_eq_of_notMem (fun m => u1H (Finset.mem_sdiff.mp m).1)
  obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < (Hs \ A).card)
  obtain ⟨hH, hA⟩ := Finset.mem_sdiff.mp hh
  have hA' : h ∉ insert u1 A := by
    intro m
    rcases Finset.mem_insert.mp m with rfl | m
    · exact u1H hH
    · exact hA m
  have c1 := cov_ext c0 y1B hA' (show G.edge y1 (tip u1).b = true from e1) (hub h hH y1 y1I)
  have k1 : (Hs \ insert h (insert u1 A)).card + 1 = (Hs \ A).card := by
    rw [Finset.sdiff_insert, s0, Finset.card_erase_of_mem hh]
    have := Finset.card_pos.mpr ⟨h, hh⟩
    omega
  have dis : Disjoint Z (insert y1 B) := Finset.disjoint_insert_right.mpr ⟨y1Z, ZB⟩
  obtain ⟨D', A', c2, db, sub, k2⟩ := cov_chain Z c1 (fun z hz h hh => hub h hh z (ZI hz)) dis
    (show (cat (tip u1) y1 (tip h)).b ∈ Hs from hH) (by omega)
  have u2A' : u2 ∉ A' := by
    intro m
    rcases sub u2 m with m | m
    · rcases Finset.mem_insert.mp m with rfl | m
      · exact u2H hH
      · rcases Finset.mem_insert.mp m with rfl | m
        · exact u12 rfl
        · exact u2A m
    · exact u2H m
  have y2n : y2 ∉ insert y1 B ∪ Z := by
    intro m
    rcases Finset.mem_union.mp m with m | m
    · rcases Finset.mem_insert.mp m with rfl | m
      · exact y12 rfl
      · exact y2B m
    · exact y2Z m
  have c3 := cov_ext c2 y2n u2A' (hub _ db y2 y2I) e2
  refine ⟨_, _, by simp, c3, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases sub u hu with m | m
      · rcases Finset.mem_insert.mp m with rfl | m
        · exact Or.inr (Or.inl hH)
        · rcases Finset.mem_insert.mp m with rfl | m
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl m
      · exact Or.inr (Or.inl m)
  · have s1 : Hs \ insert u2 A' = Hs \ A' := by
      rw [Finset.sdiff_insert]
      exact Finset.erase_eq_of_notMem (fun m => u2H (Finset.mem_sdiff.mp m).1)
    rw [s1]
    omega

theorem seg_all {I : Finset V} {y1 y2 : V} (h1 : y1 ∈ I) (h2 : y2 ∈ I) :
    insert y2 (insert y1 ∅ ∪ (I.erase y1).erase y2) = I := by
  ext w
  have a : w = y1 → w ∈ I := fun h => h ▸ h1
  have b : w = y2 → w ∈ I := fun h => h ▸ h2
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.notMem_empty,
    or_false]
  tauto

/-- `u` is a row of `G` whose only point is `y`. -/
def Priv (G : SplitGraph V) (u y : V) : Prop :=
  u ∈ G.K ∧ G.edge y u = true ∧ ∀ z ∈ G.I, G.edge z u = true → z = y

/-- If every point has two private rows, the blocks `u y u'` cover all points. -/
theorem cov_private (two : ∀ y ∈ G.I, ∃ u u', u ≠ u' ∧ Priv G u y ∧ Priv G u' y)
    (B : Finset V) (hB : B ⊆ G.I) :
    ∃ F A, Cov G F A B ∧ (B.Nonempty → F ≠ []) ∧
      ∀ u ∈ A, u ∈ G.K ∧ ∃ y ∈ B, G.edge y u = true := by
  induction B using Finset.induction_on with
  | empty => exact ⟨[], ∅, cov_nil G, by simp, by simp⟩
  | @insert y B hy ih =>
    obtain ⟨F, A, cv, _, pa⟩ := ih ((Finset.subset_insert _ _).trans hB)
    have yI := hB (Finset.mem_insert_self y B)
    obtain ⟨u, u', ne, p, p'⟩ := two y yI
    have fresh : ∀ w, Priv G w y → w ∉ A := by
      intro w pw hw
      obtain ⟨_, z, zB, zw⟩ := pa w hw
      have := pw.2.2 z (hB (Finset.mem_insert_of_mem zB)) zw
      exact hy (this ▸ zB)
    have c1 := cov_tip cv (fresh u p)
    have u'A : u' ∉ insert u A := by
      intro m
      rcases Finset.mem_insert.mp m with rfl | m
      · exact ne rfl
      · exact fresh u' p' m
    have c2 := cov_ext c1 hy u'A (show G.edge y (tip u).b = true from p.2.1) p'.2.1
    refine ⟨_, _, c2, fun _ => by simp, ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨p'.1, y, Finset.mem_insert_self _ _, p'.2.1⟩
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨p.1, y, Finset.mem_insert_self _ _, p.2.1⟩
      · obtain ⟨a, z, zB, e⟩ := pa w hw
        exact ⟨a, z, Finset.mem_insert_of_mem zB, e⟩

/-! ## The complete case and the case `M = 1` -/

variable {H : SplitGraph V}

/-- A complete split graph with `k ≥ m + 1` and `m ≥ 2` has a clique-ended Hamiltonian
path. -/
theorem complete_ktrace (comp : ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u = true)
    (m2 : 2 ≤ H.I.card) (km : H.I.card + 1 ≤ H.K.card) : KTrace H := by
  classical
  obtain ⟨y1, y1I, y2, y2I, y12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.I.card)
  obtain ⟨u1, u1K, u2, u2K, u12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.K.card)
  have hsc : ((H.K.erase u1).erase u2).card + 2 = H.K.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨u12.symm, u2K⟩),
      Finset.card_erase_of_mem u1K]
    omega
  have zc : ((H.I.erase y1).erase y2).card + 2 = H.I.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨y12.symm, y2I⟩),
      Finset.card_erase_of_mem y1I]
    omega
  obtain ⟨F, A, ne, cv, sub, _⟩ := cov_seg (cov_nil H) (Z := (H.I.erase y1).erase y2)
    (Hs := (H.K.erase u1).erase u2) (y1 := y1) (y2 := y2) (u1 := u1) (u2 := u2)
    (fun h hh z zI => comp z zI h (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh)))
    (fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)) y1I y2I
    (by simp) (by simp) y12 (Finset.disjoint_empty_right _) (by simp) (by simp)
    (by simp) (by simp) u12 (by simp) (by simp) (comp y1 y1I u1 u1K) (comp y2 y2I u2 u2K)
    (by rw [Finset.sdiff_empty]; omega)
  refine cov_done cv ne (seg_all y1I y2I) ?_
  intro u hu
  rcases sub u hu with h | h | rfl | rfl
  · exact absurd h (Finset.notMem_empty _)
  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
  · exact u1K
  · exact u2K

/-- The case `M = 1`: all points have degree at least `m - 1`, all non-universal rows have at
most one point, and some point has degree at most `m - 1`. -/
theorem m_one
    (hall : ∀ S ⊆ H.I, S.Nonempty →
      S.card + 1 ≤ (H.K.filter fun u => ∃ y ∈ S, H.edge y u = true).card)
    (m4 : 4 ≤ H.I.card)
    (hd : ∀ y ∈ H.I, num H.I - 1 ≤ deg H H.K y)
    (hr : ∀ u ∈ H.K, (∃ i ∈ H.I, H.edge i u ≠ true) → row H H.I u ≤ 1)
    {x : V} (xi : x ∈ H.I) (dx : deg H H.K x ≤ num H.I - 1) : KTrace H := by
  classical
  let Hs := H.K.filter (fun u => ∀ i ∈ H.I, H.edge i u = true)
  have hubK : Hs ⊆ H.K := Finset.filter_subset _ _
  have hub : ∀ h ∈ Hs, ∀ z ∈ H.I, H.edge z h = true := fun h hh => (Finset.mem_filter.mp hh).2
  have priv : ∀ y ∈ H.I, ∀ u ∈ H.K, u ∉ Hs → H.edge y u = true → Priv H u y := by
    intro y yI u uK uH yu
    refine ⟨uK, yu, fun z zI zu => ?_⟩
    have ex : ∃ i ∈ H.I, H.edge i u ≠ true := by
      by_contra no
      push Not at no
      exact uH (Finset.mem_filter.mpr ⟨uK, no⟩)
    have h1 := hr u uK ex
    rw [row_card] at h1
    have h2 : (H.I.filter (fun i => H.edge i u = true)).card ≤ 1 := by
      unfold num at h1
      exact_mod_cast h1
    exact Finset.card_le_one.mp h2 z (Finset.mem_filter.mpr ⟨zI, zu⟩) y
      (Finset.mem_filter.mpr ⟨yI, yu⟩)
  have nb : ∀ y ∈ H.I, H.I.card ≤
      (H.K.filter (fun u => H.edge y u = true) \ Hs).card + Hs.card + 1 := by
    intro y yI
    have sub : Hs ⊆ H.K.filter (fun u => H.edge y u = true) :=
      fun h hh => Finset.mem_filter.mpr ⟨hubK hh, hub h hh y yI⟩
    have h1 := hd y yI
    rw [deg_card] at h1
    have e := Finset.card_sdiff_of_subset sub
    have h2 := Finset.card_le_card sub
    unfold num at h1
    omega
  have hx : Hs.card + 1 ≤ H.I.card := by
    have sub : Hs ⊆ H.K.filter (fun u => H.edge x u = true) :=
      fun h hh => Finset.mem_filter.mpr ⟨hubK hh, hub h hh x xi⟩
    have h2 := Finset.card_le_card sub
    rw [deg_card] at dx
    unfold num at dx
    omega
  have pne : ∀ {u u' y y' : V}, Priv H u y → Priv H u' y' → y ∈ H.I → y ≠ y' → u ≠ u' := by
    rintro u u' y y' p p' yI ne rfl
    exact ne (p'.2.2 y yI p.2.1)
  by_cases c1 : Hs.card + 3 ≤ H.I.card
  · have two : ∀ y ∈ H.I, ∃ u u', u ≠ u' ∧ Priv H u y ∧ Priv H u' y := by
      intro y yI
      have h1 := nb y yI
      obtain ⟨u, hu, u', hu', ne⟩ := Finset.one_lt_card.mp
        (by omega : 1 < (H.K.filter (fun u => H.edge y u = true) \ Hs).card)
      obtain ⟨hf, hH⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨uK, yu⟩ := Finset.mem_filter.mp hf
      obtain ⟨hf', hH'⟩ := Finset.mem_sdiff.mp hu'
      obtain ⟨uK', yu'⟩ := Finset.mem_filter.mp hf'
      exact ⟨u, u', ne, priv y yI u uK hH yu, priv y yI u' uK' hH' yu'⟩
    obtain ⟨F, A, cv, ne, pa⟩ := cov_private two H.I Finset.Subset.rfl
    exact cov_done cv (ne ⟨x, xi⟩) rfl (fun u hu => (pa u hu).1)
  by_cases c2 : Hs.card + 2 = H.I.card
  · have one : ∀ y ∈ H.I, ∃ u, u ∉ Hs ∧ Priv H u y := by
      intro y yI
      have h1 := nb y yI
      obtain ⟨u, hu⟩ := Finset.card_pos.mp
        (by omega : 0 < (H.K.filter (fun u => H.edge y u = true) \ Hs).card)
      obtain ⟨hf, hH⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨uK, yu⟩ := Finset.mem_filter.mp hf
      exact ⟨u, hH, priv y yI u uK hH yu⟩
    obtain ⟨y1, y1I, y2, y2I, y12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.I.card)
    have z0 : ((H.I.erase y1).erase y2).card + 2 = H.I.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨y12.symm, y2I⟩),
        Finset.card_erase_of_mem y1I]
      omega
    obtain ⟨y3, y3Z, y4, y4Z, y34⟩ := Finset.one_lt_card.mp
      (by omega : 1 < ((H.I.erase y1).erase y2).card)
    obtain ⟨y32, y3e⟩ := Finset.mem_erase.mp y3Z
    obtain ⟨y31, y3I⟩ := Finset.mem_erase.mp y3e
    obtain ⟨y42, y4e⟩ := Finset.mem_erase.mp y4Z
    obtain ⟨y41, y4I⟩ := Finset.mem_erase.mp y4e
    let Z := (((H.I.erase y1).erase y2).erase y3).erase y4
    have zc : Z.card + 2 = ((H.I.erase y1).erase y2).card := by
      simp only [Z]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨y34.symm, y4Z⟩),
        Finset.card_erase_of_mem y3Z]
      omega
    have memZ : ∀ w, w ∈ Z ↔ w ≠ y4 ∧ w ≠ y3 ∧ w ≠ y2 ∧ w ≠ y1 ∧ w ∈ H.I := by
      intro w
      simp only [Z, Finset.mem_erase]
    obtain ⟨u1, u1H, p1⟩ := one y1 y1I
    obtain ⟨u2, u2H, p2⟩ := one y2 y2I
    obtain ⟨u3, u3H, p3⟩ := one y3 y3I
    obtain ⟨u4, u4H, p4⟩ := one y4 y4I
    obtain ⟨F1, A1, ne1, cv1, sub1, k1⟩ := cov_seg (cov_nil H) (Z := ∅) (Hs := Hs)
      (y1 := y1) (y2 := y2) (u1 := u1) (u2 := u2) hub (Finset.empty_subset _) y1I y2I
      (by simp) (by simp) y12 (Finset.disjoint_empty_right _) (by simp) (by simp)
      (by simp) (by simp) (pne p1 p2 y1I y12) u1H u2H p1.2.1 p2.2.1
      (by rw [Finset.sdiff_empty, Finset.card_empty]; omega)
    rw [Finset.sdiff_empty, Finset.card_empty] at k1
    have mB : ∀ w, w ∈ insert y2 (insert y1 (∅ : Finset V) ∪ ∅) ↔ w = y2 ∨ w = y1 := by
      intro w
      simp
    have sub1' : ∀ u ∈ A1, (u ∈ Hs ∨ u = u1 ∨ u = u2) := by
      intro u hu
      rcases sub1 u hu with h | h
      · exact absurd h (Finset.notMem_empty _)
      · exact h
    obtain ⟨F2, A2, ne2, cv2, sub2, _⟩ := cov_seg cv1 (Z := Z) (Hs := Hs)
      (y1 := y3) (y2 := y4) (u1 := u3) (u2 := u4) hub
      (fun z hz => ((memZ z).mp hz).2.2.2.2) y3I y4I
      (by rw [mB]; rintro (h | h); exacts [y32 h, y31 h])
      (by rw [mB]; rintro (h | h); exacts [y42 h, y41 h]) y34
      (Finset.disjoint_left.mpr (fun w hw hb => by
        rcases (mB w).mp hb with h | h
        exacts [((memZ w).mp hw).2.2.1 h, ((memZ w).mp hw).2.2.2.1 h]))
      (fun h => ((memZ _).mp h).2.1 rfl) (fun h => ((memZ _).mp h).1 rfl)
      (fun m => by
        rcases sub1' u3 m with h | h | h
        · exact u3H h
        · exact pne p3 p1 y3I y31 h
        · exact pne p3 p2 y3I y32 h)
      (fun m => by
        rcases sub1' u4 m with h | h | h
        · exact u4H h
        · exact pne p4 p1 y4I y41 h
        · exact pne p4 p2 y4I y42 h)
      (pne p3 p4 y3I y34) u3H u4H p3.2.1 p4.2.1 (by omega)
    refine cov_done cv2 ne2 ?_ ?_
    · ext w
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | (h | hb) | hz)
        · exact h ▸ y4I
        · exact h ▸ y3I
        · rcases (mB w).mp hb with h | h
          · exact h ▸ y2I
          · exact h ▸ y1I
        · exact ((memZ w).mp hz).2.2.2.2
      · intro hw
        by_cases h4 : w = y4
        · exact Or.inl h4
        by_cases h3 : w = y3
        · exact Or.inr (Or.inl (Or.inl h3))
        by_cases h2 : w = y2
        · exact Or.inr (Or.inl (Or.inr ((mB w).mpr (Or.inl h2))))
        by_cases h1 : w = y1
        · exact Or.inr (Or.inl (Or.inr ((mB w).mpr (Or.inr h1))))
        exact Or.inr (Or.inr ((memZ w).mpr ⟨h4, h3, h2, h1, hw⟩))
    · intro u hu
      rcases sub2 u hu with h | h | rfl | rfl
      · rcases sub1' u h with h | rfl | rfl
        · exact hubK h
        · exact p1.1
        · exact p2.1
      · exact hubK h
      · exact p3.1
      · exact p4.1
  by_cases c3 : Hs.card + 1 = H.I.card
  · have pick : ∀ y ∈ H.I, ∃ y' ∈ H.I, y' ≠ y ∧ ∃ u ∈ H.K, u ∉ Hs ∧ H.edge y' u = true := by
      intro y yI
      have ne : (H.I.erase y).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem yI]; omega)
      have h := hall _ (Finset.erase_subset _ _) ne
      rw [Finset.card_erase_of_mem yI] at h
      obtain ⟨u, hu, uH⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : Hs.card < (H.K.filter fun u => ∃ y' ∈ H.I.erase y, H.edge y' u = true).card)
      obtain ⟨uK, y', hy', e⟩ := Finset.mem_filter.mp hu
      exact ⟨y', (Finset.mem_erase.mp hy').2, (Finset.mem_erase.mp hy').1, u, uK, uH, e⟩
    obtain ⟨y1, y1I, -, u1, u1K, u1H, e1⟩ := pick x xi
    obtain ⟨y2, y2I, y21, u2, u2K, u2H, e2⟩ := pick y1 y1I
    have u12 : u1 ≠ u2 := by
      rintro rfl
      exact y21 ((priv y1 y1I u1 u1K u1H e1).2.2 y2 y2I e2)
    have zc : ((H.I.erase y1).erase y2).card + 2 = H.I.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨y21, y2I⟩),
        Finset.card_erase_of_mem y1I]
      omega
    obtain ⟨F, A, ne, cv, sub, _⟩ := cov_seg (cov_nil H) (Z := (H.I.erase y1).erase y2)
      (Hs := Hs) (y1 := y1) (y2 := y2) (u1 := u1) (u2 := u2) hub
      (fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)) y1I y2I
      (by simp) (by simp) y21.symm (Finset.disjoint_empty_right _) (by simp) (by simp)
      (by simp) (by simp) u12 u1H u2H e1 e2 (by rw [Finset.sdiff_empty]; omega)
    refine cov_done cv ne (seg_all y1I y2I) ?_
    intro u hu
    rcases sub u hu with h | h | rfl | rfl
    · exact absurd h (Finset.notMem_empty _)
    · exact hubK h
    · exact u1K
    · exact u2K
  omega

/-! ## The lower bound -/

/-- `a = k - 2c ≥ -s` for every counterexample with `m ≥ c + 3`; minimality is not used. -/
theorem a_lower_class (hc : 3 ≤ c) (s : ClassF G c) (nt : ¬KTrace G) (hm : c + 3 ≤ num G.I) :
    -(num G.K - num G.I) ≤ num G.K - 2 * c := by
  classical
  by_contra bad
  push Not at bad
  obtain ⟨H, e, ntH, clH⟩ := close_exists nt
  have hallH := e.hall s.hall
  have degH := e.deg_bound (c := c) s.deg
  have hk : num G.K = num H.K := by rw [e.1]
  have hmI : num G.I = num H.I := by rw [e.2.1]
  rw [hk, hmI] at bad
  rw [hmI] at hm
  have mI : num H.I = H.I.card := rfl
  have mK : num H.K = H.K.card := rfl
  have Ine : H.I.Nonempty := Finset.card_pos.mp (by omega)
  have km : num H.I + 1 ≤ num H.K := by
    have h1 := hallH H.I Finset.Subset.rfl Ine
    have h2 := Finset.card_filter_le H.K (fun u => ∃ y ∈ H.I, H.edge y u = true)
    omega
  have dH : ∀ y ∈ H.I, c ≤ deg H H.K y := fun y hy => by
    rw [deg_card]
    exact degH y hy
  by_cases comp : ∀ i ∈ H.I, ∀ u ∈ H.K, H.edge i u = true
  · exact ntH (complete_ktrace comp (by omega) (by omega))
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
  have rowpos : ∀ u, 0 ≤ row H H.I u := by
    intro u
    rw [row_card]
    unfold num
    omega
  let Nx := H.K.filter (fun u => H.edge x u = true)
  have NxK : Nx ⊆ H.K := Finset.filter_subset _ _
  have nNx : num Nx = r := by rw [hr, deg_card]
  have rm : r ≤ num H.I - 1 := by
    by_contra h
    push Not at h
    have r_le : r ≤ num H.I := by
      have h1 := rowle u0 u0K ⟨x, xi, xu0⟩
      have h2 := rowpos u0
      omega
    have hh := hallH H.I Finset.Subset.rfl Ine
    have sub : (H.K.filter fun u => ∃ y ∈ H.I, H.edge y u = true) ⊆ Nx := by
      intro u hu
      obtain ⟨uK, y, yI, yu⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨uK, ?_⟩
      by_contra no
      have h1 := rowle u uK ⟨x, xi, no⟩
      have one : 1 ≤ row H H.I u := by
        rw [row_card]
        have := Finset.card_pos.mpr (show (H.I.filter (fun i => H.edge i u = true)).Nonempty
          from ⟨y, Finset.mem_filter.mpr ⟨yI, yu⟩⟩)
        unfold num
        omega
      omega
    have h3 := Finset.card_le_card sub
    have h4 : num Nx = Nx.card := rfl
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
  by_cases M1 : r = num H.I - 1
  · exact ntH (m_one hallH (by omega)
      (fun y yI => by have := dall y yI; omega)
      (fun u uK h => by have := rowle u uK h; omega) xi (by omega))
  have M2 : r + 2 ≤ num H.I := by omega
  -- the incidence count in `G`
  have gH : ∀ u, row G G.I u ≤ row H H.I u := fun u => by
    rw [e.2.1]
    exact e.row_le _ _
  have inc : c * num H.I ≤ (∑ v ∈ H.K \ Nx, row G G.I v) + ∑ v ∈ Nx, row G G.I v := by
    rw [Finset.sum_sdiff NxK, ← hmI, e.1]
    exact incidence_bound s Finset.Subset.rfl
  have up : ∀ u ∈ H.K, row G G.I u ≤ c + 1 := fun u uK => row_upper s (e.1 ▸ uK)
  have out : ∀ u ∈ H.K \ Nx, row G G.I u ≤ num H.I - r := by
    intro u hu
    obtain ⟨uK, un⟩ := Finset.mem_sdiff.mp hu
    exact (gH u).trans (rowle u uK ⟨x, xi, fun t => un (Finset.mem_filter.mpr ⟨uK, t⟩)⟩)
  have nout : num (H.K \ Nx) = num H.K - r := by rw [num_sub NxK, nNx]
  obtain ⟨M, hM⟩ : ∃ M, M = num H.I - r := ⟨_, rfl⟩
  rw [← hM] at out
  have M_ge : 2 ≤ M := by omega
  have M_le : M ≤ num H.I - c := by omega
  have P1 := mul_nonneg (show 0 ≤ M - 2 by omega) (show 0 ≤ num H.I - c - M by omega)
  have P2 := mul_nonneg (show 0 ≤ M - 2 by omega) (show 0 ≤ 2 * c - num H.K - 1 by omega)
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
      have hh := hallH (H.I \ R) Finset.sdiff_subset Sne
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
    have ne : num (Nx.erase w) = r - 1 := by
      have h1 := Finset.card_erase_of_mem wN
      have h2 := Finset.card_pos.mpr ⟨w, wN⟩
      have h4 : num Nx = Nx.card := rfl
      have h5 : num (Nx.erase w) = (Nx.erase w).card := rfl
      omega
    have sp := Finset.add_sum_erase Nx (fun v => row G G.I v) wN
    rw [nout] at b1
    rw [ne] at b2
    subst rM
    nlinarith [P1, P2, b1, b2, inc, sp, rw']

/-- Lemma 4.4: `a = k - 2c ≥ -s`. -/
theorem a_lower' (hc : 3 ≤ c) (mi : Minimal c G) (hm : c + 3 ≤ num G.I) :
    -(num G.K - num G.I) ≤ num G.K - 2 * c :=
  a_lower_class hc mi.1 mi.2.1 hm

end W199.Split

open W199.Split in
#print axioms a_lower'
