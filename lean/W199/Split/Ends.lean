import W199.Split.Exchange
import W199.Split.Dist
namespace W199.Split
open List
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {V : Type*} [DecidableEq V]
variable {G : SplitGraph V} {F P T : List (Block V)} {x y : V} {u : CVertex V} {D : Block V}

noncomputable def outer (G : SplitGraph V) (F : List (Block V)) : Finset V := by
  classical
  exact G.K.filter (fun u => Outside G F u)

noncomputable def layer (G : SplitGraph V) (F : List (Block V)) (i : ℤ) :=
  G.I.filter (fun y => mass y (mark G F) F = i)

theorem layer_num (G : SplitGraph V) (F : List (Block V)) (i : ℤ) :
    num (layer G F i) = tally G F i := by
  unfold tally
  rw [Finset.sum_map_toList,Finset.sum_boole]
  rfl

theorem outer_num (G : SplitGraph V) (F : List (Block V)) :
    num (outer G F) = sizeA G F := by
  classical
  unfold sizeA mark
  rw [Finset.sum_map_toList,Finset.sum_boole]
  rfl

def endsOf (F : List (Block V)) (v : CVertex V) := ∃ D ∈ F, EndOf D v
def endList (F : List (Block V)) := F.flatMap (fun D => [cl D.a,cl D.b])
open scoped Classical
noncomputable def endRows (G : SplitGraph V) (F : List (Block V)) :=
  G.K.filter (fun u => cl u ∈ endList F)

theorem end_mem : cl u ∈ endList F ↔ endsOf F u := by
  simp [endList,endsOf,EndOf,cl,eq_comm]

theorem end_outside (h : endsOf F u) : Outside G F u := by
  obtain ⟨D,d,a|b⟩ := h
  · obtain ⟨T,o,_⟩ := (Orbit.base (G:=G) (F:=F)).front d
    exact ⟨_,_,o.move .reverse,a⟩
  · obtain ⟨T,o,_⟩ := (Orbit.base (G:=G) (F:=F)).front d
    exact ⟨_,_,o,b⟩

theorem end_sub : endRows G F ⊆ outer G F := by
  intro v h
  have b := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨b.1,end_outside (end_mem.mp b.2)⟩

theorem clique_of_outside (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬KTrace G) (o : Outside G F u) : u ∈ G.K := by
  have h := mark_supported old o
  have e := old.2.mem_iff.mp (mem_cons_of_mem _
    (show cl u ∈ flat (F++P) by rw [flat,flatMap_append]; exact mem_append_left _ h))
  simpa [ground,pt,cl] using e

theorem end_card (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬KTrace G) (all : ∀ B ∈ F, single B = 0) :
    num (endRows G F) = 2*F.length := by
  have good : ∀ D ∈ F, Alt G D := fun D d => old.1 _ (mem_append_left _ d)
  have sub : ∀ H : List (Block V), (∀ D ∈ H, Alt G D) → (∀ D ∈ H, single D = 0) →
      endList H <+ flat H := by
    intro H
    induction H with
    | nil => intros; exact .slnil
    | cons B H ih =>
      intro g a
      simp only [forall_mem_cons] at g a
      have part : [cl B.a,cl B.b] <+ B.vs := by
        have ne := a.1
        cases g.1 with
        | one u => simp [single,tip] at ne
        | @join L R y l r e f =>
          have head : cl L.a ∈ L.vs := by
            have m := l.ends.1
            cases h : L.vs with
            | nil => simp [h] at m
            | cons a t => simp [h] at m; simp [m]
          have last : cl R.b ∈ R.vs := by
            obtain ⟨t,h⟩ := getLast?_eq_some_iff.mp r.ends.2
            rw [h]; simp
          exact (singleton_sublist.mpr head).append
            (singleton_sublist.mpr (mem_cons_of_mem (pt y) last))
      exact part.append (ih g.2 a.2)
  have nd := old.nd
  rw [flat,flatMap_append,nodup_append] at nd
  have nl := nd.1.sublist (sub F good all)
  have eq : (endRows G F).image (fun v => cl v) = (endList F).toFinset := by
    ext a
    rw [Finset.mem_image,mem_toFinset]
    constructor
    · rintro ⟨v,h,rfl⟩
      exact (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨B,b,m⟩ := mem_flatMap.mp h
      have e : ∃ u, a = cl u := by
        simp only [mem_cons,not_mem_nil,or_false] at m
        rcases m with rfl|rfl <;> exact ⟨_,rfl⟩
      obtain ⟨u,rfl⟩ := e
      have k := clique_of_outside old pr nt (end_outside (end_mem.mp h))
      exact ⟨u,Finset.mem_filter.mpr ⟨k,h⟩,rfl⟩
  have card := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ (by intro a b h; simpa [cl] using h),
    toFinset_card_of_nodup nl] at card
  have len : ∀ H : List (Block V), (endList H).length = 2*H.length := by
    intro H
    induction H with
    | nil => rfl
    | cons B H ih =>
      change ([cl B.a,cl B.b] ++ endList H).length = _
      rw [length_append,ih,length_cons]
      simp; omega
  unfold num
  rw [card,len]
  omega

theorem cap_location (old : Legal G x (F++P)) (one : mass y (mark G F) F = 1) :
    ∃ L R T, Orbit G F (cat L y R :: T) ∧ Alt G L ∧ Alt G R ∧
      ¬ Outside G F L.b ∧ ∀ v, endsOf F v → endsOf (cat L y R :: T) v := by
  classical
  have m : pt y ∈ flat F := by
    by_contra h
    have z : mass y (mark G F) F = 0 :=
      mass_absent (fun B b => old.1 _ (mem_append_left _ b)) h
    omega
  obtain ⟨D,d,mem⟩ := mem_flatMap.mp m
  obtain ⟨L,R,rfl,l,r⟩ := (old.1 D (mem_append_left _ d)).split mem
  obtain ⟨T,o,p⟩ := (Orbit.base (G:=G) (F:=F)).front d
  have loc := o.slot old l r
  have e : ∀ v, endsOf F v → endsOf (cat L y R :: T) v := by
    rintro v ⟨D,b,g⟩
    exact ⟨_,p.mem_iff.mp b,g⟩
  by_cases h : Outside G F L.b
  · have fr : ¬ Outside G F R.a := by
      intro z
      rw [show mark G F L.b = 1 from if_pos h,show mark G F R.a = 1 from if_pos z] at loc
      omega
    have rev := o.move .reverse
    rw [show flipB (cat L y R) = cat (flipB R) y (flipB L) by simp [flipB,cat]] at rev
    refine ⟨_,_,_,rev,r.flip,l.flip,fr,?_⟩
    intro v hv
    obtain ⟨D,b,g⟩ := e v hv
    rcases mem_cons.mp b with rfl|b
    · exact ⟨_,mem_cons_self,Or.symm g⟩
    · exact ⟨_,mem_cons_of_mem _ b,g⟩
  · exact ⟨_,_,_,o,l,r,h,e⟩

theorem cap_row (old : Legal G x (F++P)) (m : mass y (mark G F) F = 1) :
    deg G (endRows G F) y ≤ 1 := by
  obtain ⟨L,R,T,o,l,r,h,e⟩ := cap_location old m
  rw [deg_card,num]
  apply Int.ofNat_le.mpr
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have cut : ∀ v ∈ (endRows G F).filter (fun w => G.edge y w), v = R.b := by
    intro v hv
    obtain ⟨i,z⟩ := Finset.mem_filter.mp hv
    have ed := e _ (end_mem.mp (Finset.mem_filter.mp i).2)
    exact cap_property o l r h ed z
  exact (cut a ha).trans (cut b hb).symm

theorem cap_total_edges (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ KTrace G) (y : V) (yi : y ∈ G.I) (not2 : y ∉ layer G F 2) :
    deg G (endRows G F) y ≤ if y ∈ layer G F 1 then 1 else 0 := by
  split
  · rename_i h
    exact cap_row old (Finset.mem_filter.mp h).2
  · rename_i h
    have zero : mass y (mark G F) F = 0 := by
      by_cases m : pt y ∈ flat F
      · rcases slot_cases old m with h0|h1|h2
        · exact h0
        · exact (h (Finset.mem_filter.mpr ⟨yi,h1⟩)).elim
        · exact (not2 (Finset.mem_filter.mpr ⟨yi,h2⟩)).elim
      · exact mass_absent (fun B b => old.1 _ (mem_append_left _ b)) m
    have free := (outside_zero_iff old pr nt yi).mp zero
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro v hv
    have n : G.edge y v ≠ true := free v (Finset.mem_filter.mp (end_sub hv)).2
    simp [bit,n]

theorem cut_data (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ KTrace G) :
    Cut G (outer G F) (G.K \ outer G F) (layer G F 0) := by
  refine ⟨Finset.filter_subset _ _,rfl,Finset.filter_subset _ _,?_⟩
  intro i h u b
  obtain ⟨yi,z⟩ := Finset.mem_filter.mp h
  have n : G.edge i u ≠ true :=
    (outside_zero_iff old pr nt yi).mp z u (Finset.mem_filter.mp b).2
  simp [bit,n]

theorem x_layer (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ KTrace G) : x ∈ layer G F 0 := by
  have xi : x ∈ G.I := by
    have a := old.2.mem_iff.mp mem_cons_self
    simpa [ground,cl,pt] using a
  exact Finset.mem_filter.mpr ⟨xi,(outside_zero_iff old pr nt xi).mpr
    (fun v h => outside_disjoint nt old pr h)⟩

variable {A B Q : Finset V} {c : ℤ}

theorem base_neighbors (cut : Cut G A B Q) (yi : y ∈ Q) : G.N y ⊆ B := by
  intro u b
  rw [cut.bk]
  have h := Finset.mem_filter.mp b
  refine Finset.mem_sdiff.mpr ⟨h.1,fun m => ?_⟩
  have z := cut.zero y yi u m
  simp [bit,h.2] at z

theorem protected_end (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ KTrace G) (s : ClassF G c)
    (h : P.length = 1) (p : num (G.K \ outer G F) = c)
    (ne : (layer G F 1).Nonempty) :
    ∃ v ∈ G.K \ outer G F, ∀ i ∈ layer G F 1, bit G v i = 0 := by
  have cut := cut_data old pr nt
  have xi := x_layer old pr nt
  have n := base_neighbors cut xi
  have eq : G.N x = G.K \ outer G F := by
    apply Finset.eq_of_subset_of_card_le n
    have d := s.deg x (cut.qi xi)
    unfold num at p
    omega
  have sees : ∀ v, cl v ∈ flat (F++P) → ¬Outside G F v → Sees G x v := by
    intro v m b
    have vk : v ∈ G.K := by
      have a := old.2.mem_iff.mp (mem_cons_of_mem _ m)
      simpa [ground,pt,cl] using a
    have t : v ∈ G.N x := by
      rw [eq]
      exact Finset.mem_sdiff.mpr ⟨vk,fun o => b (Finset.mem_filter.mp o).2⟩
    exact (Finset.mem_filter.mp t).2
  rcases pr with ⟨rfl,_⟩|⟨D,rfl,e,_⟩
  · simp at h
  have miss : ∀ y ∈ layer G F 1, ¬Sees G y D.a := by
    intro i b a
    obtain ⟨L,R,T,o,l,r,fr,_⟩ := cap_location old (Finset.mem_filter.mp b).2
    have le := (o.attach [D]).preserves old
    have perm : Perm ((cat L i R :: T) ++ [D]) (D :: cat L i R :: T) := by
      simpa using (perm_middle (l₁:=cat L i R :: T) (l₂:=[]) (a:=D))
    have h1 := (Step.reorder perm).preserves le
    have h2 := (Step.reverse (G:=G) (L:=D) (F:=cat L i R::T)).preserves h1
    have h3 := (Step.reorder (Perm.swap _ _ _)).preserves h2
    have h4 := (Step.other l r a (D:=flipB D)).preserves h3
    have h5 := (Step.reorder (Perm.swap _ _ _)).preserves h4
    apply nt
    apply two_blocks h5 e
    apply sees _ _ fr
    have ml : cl L.b ∈ L.vs := by
      obtain ⟨t,eq⟩ := getLast?_eq_some_iff.mp l.ends.2
      simp [eq]
    have mm : cl L.b ∈ flat ((cat L i R :: T) ++ [D]) :=
      mem_flatMap.mpr ⟨cat L i R,by simp,mem_append_left _ ml⟩
    exact ((perm_cons _).mp (le.2.trans old.2.symm)).mem_iff.mp mm
  have head : cl D.a ∈ D.vs := by
    have hh := (old.1 D (by simp)).ends.1
    cases d : D.vs with
    | nil => simp [d] at hh
    | cons a t => simp [d] at hh; simp [hh]
  have here : cl D.a ∈ flat [D] := mem_flatMap.mpr ⟨D,mem_cons_self,head⟩
  have outside : ¬Outside G F D.a := by
    intro o
    have nd := old.nd
    rw [flat,flatMap_append,nodup_append] at nd
    exact nd.2.2 _ (mark_supported old o) _ here rfl
  have md : cl D.a ∈ flat (F++[D]) := by rw [flat,flatMap_append]; exact mem_append_right _ here
  have vs := sees _ md outside
  have vk : D.a ∈ G.K := by
    have t := old.2.mem_iff.mp (mem_cons_of_mem _ md)
    simpa [ground,pt,cl] using t
  refine ⟨D.a,Finset.mem_sdiff.mpr ⟨vk,fun o => outside (Finset.mem_filter.mp o).2⟩,?_⟩
  intro i m
  have n : G.edge i D.a ≠ true := miss i m
  simp [bit,n]

end W199.Split
