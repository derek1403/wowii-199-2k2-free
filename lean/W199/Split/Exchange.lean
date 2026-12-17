import W199.Split.Counts
import Mathlib.Data.Nat.Find
namespace W199.Split
open List
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {V : Type*} [DecidableEq V]
variable {G : SplitGraph V} {x y : V} {L R D : Block V} {F H P T : List (Block V)} {u v w : CVertex V}

def single (D : Block V) : ℕ := if D.vs.length = 1 then 1 else 0
def singles (F : List (Block V)) := (F.map single).sum
def Optimal (G : SplitGraph V) (F : List (Block V)) := ∀ H, Orbit G F H → singles F ≤ singles H

theorem Orbit.transitive {U} (o : Orbit G F H) (s : Orbit G H U) : Orbit G F U := by
  induction s with
  | base => exact o
  | move _ a ih => exact ih.move a

theorem choose_optimal (G : SplitGraph V) (F : List (Block V)) :
    ∃ H, Orbit G F H ∧ Optimal G H := by
  classical
  have e : ∃ n, ∃ H, Orbit G F H ∧ singles H = n := ⟨_,F,.base,rfl⟩
  obtain ⟨H,o,h⟩ := Nat.find_spec e
  refine ⟨H,o,fun U u => ?_⟩
  rw [h]
  exact Nat.find_min' e ⟨U,o.transitive u,rfl⟩

theorem single_cat (L R : Block V) (y : V) (l : Alt G L) :
    single (cat L y R) = 0 := by
  have pos : 0 < L.vs.length := by
    have h := l.ends.1
    cases e : L.vs with
    | nil => simp [e] at h
    | cons => simp
  simp [single,cat]; omega

theorem single_tip (l : Alt G L) (h : 0 < single L) : ∃ u, L = tip u := by
  cases l with
  | one u => exact ⟨u,rfl⟩
  | join l r a b => rw [single_cat _ _ _ l] at h; omega

theorem forced_tip (opt : Optimal G F) (o : Orbit G F (cat L y R :: tip u :: T))
    (eq : singles (cat L y R :: tip u :: T) = singles F)
    (l : Alt G L) (r : Alt G R) (edge : Sees G y u) :
    (∃ v, L = tip v) ∧ (∃ w, R = tip w) := by
  have a := opt _ (o.move (.other l r edge))
  have ofl := o.move .reverse
  rw [show flipB (cat L y R) = cat (flipB R) y (flipB L) by simp [flipB,cat]] at ofl
  have b := opt _ (ofl.move (.other r.flip l.flip edge))
  rw [← eq] at a b
  have s : single (flipB R) = single R := by simp [single,flipB]
  simp only [singles,map_cons,sum_cons,single_cat _ _ _ l,
    single_cat _ _ _ (Alt.one (G:=G) u),s,show single (tip u) = 1 from rfl] at a b
  exact ⟨single_tip l (by omega),single_tip r (by omega)⟩

/-- Exchanges are restricted to singleton and one-point components.
The two orientations of a one-point block are interchangeable. -/
abbrev unitB (v : CVertex V) (y : V) (w : CVertex V) := cat (tip v) y (tip w)

inductive Exchange (G : SplitGraph V) (F : List (Block V)) : List (Block V) → Prop
  | base : Exchange G F F
  | perm {H T : List (Block V)} : Exchange G F H → Perm H T → Exchange G F T
  | rev {v w : CVertex V} {y : V} {T : List (Block V)} :
      Exchange G F (unitB v y w :: T) → Exchange G F (unitB w y v :: T)
  | swap {v w u : CVertex V} {y : V} {T : List (Block V)} :
      Exchange G F (unitB v y w :: tip u :: T) → Sees G y u →
      Exchange G F (tip v :: unitB u y w :: T)

theorem Exchange.sound (s : Exchange G F H) :
    Orbit G F H ∧ singles H = singles F := by
  induction s with
  | base => exact ⟨.base,rfl⟩
  | perm _ p ih => exact ⟨ih.1.move (.reorder p), (p.symm.map single).sum_eq.trans ih.2⟩
  | rev _ ih => exact ⟨ih.1.move .reverse, ih.2⟩
  | swap _ edge ih =>
    refine ⟨ih.1.move (.other (.one _) (.one _) edge),?_⟩
    rw [← ih.2]
    simp [singles,single,unitB,tip,cat]

def Uset (G : SplitGraph V) (F : List (Block V)) (u : CVertex V) :=
  ∃ T, Exchange G F (tip u :: T)
def Yset (G : SplitGraph V) (F : List (Block V)) (y : V) :=
  ∃ u, Uset G F u ∧ Sees G y u

theorem U_out (h : Uset G F u) : Outside G F u := by
  obtain ⟨T,o⟩ := h
  exact ⟨_,_,o.sound.1,rfl⟩

def Removed (G : SplitGraph V) (F : List (Block V)) (D : Block V) :=
  (∃ u, D = tip u ∧ Uset G F u) ∨
  ∃ v y w, D = unitB v y w ∧ Uset G F v ∧ Yset G F y ∧ Uset G F w

def Covered (G : SplitGraph V) (F H : List (Block V)) (a : Vertex V) :=
  ∃ D ∈ H, Removed G F D ∧ a ∈ D.vs

theorem swap_sets (s : Exchange G F (unitB v y w :: tip u :: T)) (edge : Sees G y u) :
    Uset G F v ∧ Uset G F w ∧ Uset G F u ∧ Yset G F y := by
  have h : Uset G F u := ⟨_,s.perm (Perm.swap _ _ _)⟩
  exact ⟨⟨_,s.swap edge⟩,⟨_,s.rev.swap edge⟩,h,u,h,edge⟩

theorem Exchange.back {a : Vertex V} (s : Exchange G F H) :
    Covered G F H a → Covered G F F a := by
  induction s with
  | base => exact id
  | perm _ p ih =>
    rintro ⟨D,d,g,m⟩
    exact ih ⟨_,p.mem_iff.mpr d,g,m⟩
  | @rev v w y T _ ih =>
    rintro ⟨D,d,g,m⟩
    apply ih
    rcases mem_cons.mp d with rfl|d
    · have hh : Uset G F w ∧ Yset G F y ∧ Uset G F v := by
        simpa [Removed,unitB,tip,cat,Block.mk.injEq,cl,pt] using g
      exact ⟨_,mem_cons_self,Or.inr ⟨v,y,w,rfl,hh.2.2,hh.2.1,hh.1⟩,
        by simpa [unitB,cat,tip,or_comm,or_left_comm,or_assoc] using m⟩
    · exact ⟨_,mem_cons_of_mem _ d,g,m⟩
  | @swap v w u y T s edge ih =>
    rintro ⟨D,d,g,m⟩
    apply ih
    obtain ⟨hv,hw,hu,hy⟩ := swap_sets s edge
    have cv : Removed G F (unitB v y w) := Or.inr ⟨_,_,_,rfl,hv,hy,hw⟩
    have cu : Removed G F (tip u) := Or.inl ⟨_,rfl,hu⟩
    simp only [mem_cons] at d
    rcases d with rfl|rfl|d
    · exact ⟨_,mem_cons_self,cv,by simp [tip] at m; simp [unitB,cat,tip,m]⟩
    · simp [unitB,cat,tip] at m
      rcases m with rfl|m
      · exact ⟨_,by simp,cu,by simp [tip]⟩
      · exact ⟨_,mem_cons_self,cv,by simp [unitB,cat,tip,m]⟩
    · exact ⟨D,by simp [d],g,m⟩

theorem removed_points (old : Legal G x (F++P)) (nt : ¬ KTrace G)
    (pr : Protected G x P) (opt : Optimal G F) (hy : Yset G F y) (yi : y ∈ G.I) :
    Covered G F F (pt y) := by
  obtain ⟨u,hu,e⟩ := hy
  have ne : y ≠ x := by
    rintro rfl
    exact outside_disjoint nt old pr (U_out hu) e
  obtain ⟨T,s⟩ := hu
  have g := (s.sound.1.attach P).preserves old
  have il : pt y ∈ ground G := by simp [cl,pt,ground,yi]
  have m := (mem_cons.mp (g.2.mem_iff.mpr il)).resolve_left (fun h => ne (Sum.inr.inj h))
  obtain ⟨D,d,m⟩ := mem_flatMap.mp m
  rcases mem_append.mp d with d | d
  · rcases mem_cons.mp d with rfl | d
    · simp [tip,pt,cl] at m
    obtain ⟨L,R,rfl,l,r⟩ := (g.1 D (by simp [d])).split m
    obtain ⟨U,V,rfl⟩ := mem_iff_append.mp d
    have ss := (s.perm (Perm.cons _ perm_middle)).perm (Perm.swap _ _ _)
    obtain ⟨⟨v,rfl⟩,⟨w,rfl⟩⟩ := forced_tip opt ss.sound.1 ss.sound.2 l r e
    obtain ⟨hv,hw,_,hy⟩ := swap_sets ss e
    exact ss.back ⟨_,mem_cons_self,Or.inr ⟨v,y,w,rfl,hv,hy,hw⟩,by simp [cat]⟩
  · exact (protected_points old pr d m _ (U_out ⟨_,s⟩) e).elim

theorem removed_clique (hu : Uset G F u) : Covered G F F (cl u) := by
  obtain ⟨T,s⟩ := hu
  exact s.back ⟨_,mem_cons_self,Or.inl ⟨u,rfl,T,s⟩,by simp [tip]⟩

def RemovedVertex (G : SplitGraph V) (F : List (Block V)) : Vertex V → Prop
  | .inl u => Uset G F u
  | .inr i => Yset G F i

theorem covered_only {a : Vertex V} (h : Covered G F F a) : RemovedVertex G F a := by
  obtain ⟨D,d,g,m⟩ := h
  rcases g with ⟨u,rfl,hu⟩|⟨u,i,w,rfl,hu,hi,hw⟩
  · simp [tip] at m
    subst a
    exact hu
  · simp [unitB,cat,tip] at m
    rcases m with rfl|rfl|rfl
    · exact hu
    · exact hi
    · exact hw

noncomputable def rest (G : SplitGraph V) (F : List (Block V)) : SplitGraph V := by
  classical
  exact ⟨G.K.filter (fun v => ¬ Uset G F v), G.I.filter (fun i => ¬ Yset G F i), G.edge⟩

theorem rest_support :
    (rest G F).K ⊆ G.K ∧ (rest G F).I ⊆ G.I ∧
    ∀ i ∈ (rest G F).I, (rest G F).N i = G.N i ∧ G.N i ⊆ (rest G F).K := by
  classical
  refine ⟨Finset.filter_subset _ _,Finset.filter_subset _ _,?_⟩
  intro i hi
  have good : G.N i ⊆ (rest G F).K := by
    intro u b
    have r := Finset.mem_filter.mp b
    exact Finset.mem_filter.mpr ⟨r.1,fun hu =>
      (Finset.mem_filter.mp hi).2 ⟨u,hu,r.2⟩⟩
  refine ⟨?_,good⟩
  ext v
  exact ⟨fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp
      (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩,
    fun h => Finset.mem_filter.mpr ⟨good h,(Finset.mem_filter.mp h).2⟩⟩

theorem rest_class {c : ℤ} (s : ClassF G c) (nx : (rest G F).I.Nonempty) :
    ClassF (rest G F) c := by
  classical
  obtain ⟨i,hi⟩ := nx
  obtain ⟨k,m,r⟩ := rest_support (G:=G) (F:=F)
  have vs : ∀ u y, y ∈ (rest G F).R u ↔ y ∈ G.R u ∧ y ∈ (rest G F).I := by
    intro u y
    simp only [SplitGraph.R,Finset.mem_filter]
    exact ⟨fun h => ⟨⟨m h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · have b := s.hall {i} (by simpa using m hi) (by simp)
    have e : G.K.filter (fun u => ∃ y ∈ ({i} : Finset V), G.edge y u = true) = G.N i := by
      ext u; simp [SplitGraph.N]
    rw [e,Finset.card_singleton] at b
    have d := Finset.card_le_card (r i hi).2
    exact Finset.card_pos.mp (by omega)
  · intro j hj
    rw [(r j hj).1]
    exact s.deg j (m hj)
  · intro u hu
    apply le_trans _ (s.row u (k hu))
    exact Int.ofNat_le.mpr (Finset.card_le_card (fun y h => ((vs u y).mp h).1))
  · intro u hu v hv
    apply le_trans _ (s.dist u (k hu) v (k hv))
    apply Int.ofNat_le.mpr
    apply Finset.card_le_card
    intro y h
    simp only [Finset.mem_union,Finset.mem_sdiff,vs] at h ⊢
    rcases h with h|h
    · exact Or.inl ⟨h.1.1,fun b => h.2 ⟨b,h.1.2⟩⟩
    · exact Or.inr ⟨h.1.1,fun b => h.2 ⟨b,h.1.2⟩⟩
  · -- deleting the removed blocks keeps the whole neighbourhood of every remaining point
    intro S hS ne
    have e : (rest G F).K.filter (fun u => ∃ y ∈ S, (rest G F).edge y u = true) =
        G.K.filter (fun u => ∃ y ∈ S, G.edge y u = true) := by
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨a,b⟩
        exact ⟨k a,b⟩
      · rintro ⟨a,y,ys,e⟩
        exact ⟨(r y (hS ys)).2 (Finset.mem_filter.mpr ⟨a,e⟩),y,ys,e⟩
    rw [e]
    exact s.hall S (hS.trans m) ne

def bias : Vertex V → ℤ
  | .inl _ => 1
  | .inr _ => -1

theorem flatten_chain (g : ∀ D ∈ F, Alt G D) (h : F ≠ []) :
    IsChain (Link G) (flat F) ∧ CliqueEnded (flat F) := by
  induction F with
  | nil => contradiction
  | cons D F ih =>
    simp only [forall_mem_cons] at g
    cases F with
    | nil => simpa [flat] using
        (show D.vs.IsChain (Link G) ∧ CliqueEnded D.vs from
          ⟨g.1.chain,⟨_,g.1.ends.1⟩,⟨_,g.1.ends.2⟩⟩)
    | cons E F =>
      obtain ⟨ch,⟨v,hv⟩,⟨w,hw⟩⟩ := ih g.2 (by simp)
      change IsChain _ (D.vs ++ flat (E::F)) ∧ CliqueEnded (D.vs ++ flat (E::F))
      exact ⟨g.1.chain.append ch (by simp [g.1.ends.2,hv,cl,Link]),
        ⟨D.a,by simp [head?_append,g.1.ends.1]⟩,⟨w,by simp [getLast?_append,hw]⟩⟩

/-- The removed blocks are appended at the end of a clique-ended path of the rest. -/
theorem insert_clique_path {l t : List (Vertex V)} (chain : IsChain (Link G) l)
    (le : CliqueEnded l) (bridge : IsChain (Link G) t) (ends : CliqueEnded t) :
    IsChain (Link G) (l++t) ∧ CliqueEnded (l++t) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ends
  obtain ⟨⟨a',ha'⟩,⟨b',hb'⟩⟩ := le
  exact ⟨chain.append bridge (by simp [hb',ha,cl,Link]),
    ⟨a',by simp [head?_append,ha']⟩,⟨b,by simp [getLast?_append,hb]⟩⟩

theorem ground_bias (G : SplitGraph V) :
    score bias (ground G) = (G.K.card : ℤ) - G.I.card := by
  have a : ∀ l : List V, score bias (l.map cl) = (l.length:ℤ) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp [score,cl,bias] at ih ⊢
      omega
  have b : ∀ l : List V, score bias (l.map pt) = -(l.length:ℤ) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp [score,pt,bias] at ih ⊢
      omega
  unfold ground score
  rw [map_append,sum_append]
  simpa [score,sub_eq_add_neg] using congrArg₂ (· + ·) (a G.K.toList) (b G.I.toList)

noncomputable def takeRemoved (G : SplitGraph V) (F : List (Block V)) : List (Block V) := by
  classical
  exact F.filter (fun D => decide (Removed G F D))

theorem takeRemoved_mem {a : Vertex V} :
    a ∈ flat (takeRemoved G F) ↔ Covered G F F a := by
  classical
  simp [flat,takeRemoved,Covered,and_assoc]

theorem full {c : ℤ} (minimal : Minimal c G)
    (old : Legal G x (F++P)) (pr : Protected G x P) (opt : Optimal G F) :
    ∀ B ∈ F, single B = 0 := by
  classical
  intro B b
  by_contra h
  obtain ⟨u,rfl⟩ := single_tip (old.1 B (mem_append_left _ b)) (by omega)
  have hu : Uset G F u := by
    obtain ⟨l,r,rfl⟩ := mem_iff_append.mp b
    exact ⟨_,Exchange.base.perm perm_middle⟩
  have nt := minimal.2.1
  have supports : ∀ a, Covered G F F a → a ∈ ground G := by
    intro a cv
    obtain ⟨D,d,g,n⟩ := cv
    have m : a ∈ flat F := mem_flatMap.mpr ⟨_,d,n⟩
    exact old.2.mem_iff.mp (mem_cons_of_mem _
      (show a ∈ flat (F++P) by rw [flat,flatMap_append]; exact mem_append_left _ m))
  have ku : (rest G F).K ⊂ G.K := by
    refine ⟨rest_support.1,?_⟩
    have vk : u ∈ G.K := by
      have i := supports (cl u) (removed_clique hu)
      simpa [ground,cl,pt] using i
    exact fun e => (Finset.mem_filter.mp (e vk)).2 hu
  have ix : x ∈ G.I := by
    have e := old.2.mem_iff.mp mem_cons_self
    simpa [ground,cl,pt] using e
  have nx : (rest G F).I.Nonempty := by
    refine ⟨x,Finset.mem_filter.mpr ⟨ix,?_⟩⟩
    rintro ⟨v,hv,e⟩
    exact outside_disjoint nt old pr (U_out hv) e
  have less := Finset.card_lt_card ku
  have im := (rest_support (G:=G) (F:=F)).2.1
  have ic := Finset.card_le_card im
  obtain ⟨l,lp,lc,le⟩ := minimal.2.2 _ (rest_class minimal.1 nx) (by omega)
  have ne : takeRemoved G F ≠ [] := by
    have m := takeRemoved_mem.mpr (removed_clique hu)
    intro e
    simp [e,flat] at m
  obtain ⟨chain,ends⟩ := flatten_chain (G:=G) (F:=takeRemoved G F) (by
    intro D e
    exact old.1 _ (mem_append_left _ (mem_filter.mp e).1)) ne
  have ch : IsChain (Link G) l := lc
  obtain ⟨joined,ce⟩ := insert_clique_path ch le chain ends
  apply nt
  refine ⟨l ++ flat (takeRemoved G F),(lp.append_right _).trans ?_,joined,ce⟩
  have nd : (flat (takeRemoved G F)).Nodup := by
    have perm := filter_append_perm (fun D => decide (Removed G F D)) F
    have nd := old.nd
    rw [flat,flatMap_append,nodup_append] at nd
    have e := perm.flatMap (f:=Block.vs) (g:=Block.vs) (fun D _ => .refl _)
    rw [flatMap_append] at e
    exact (nodup_append.mp (e.nodup_iff.mpr nd.1)).1
  have re : ∀ a, a ∈ ground (rest G F) ↔ a ∈ ground G ∧ ¬ RemovedVertex G F a := by
    rintro (u|i) <;> simp [ground,rest,cl,pt,RemovedVertex]
  rw [perm_ext_iff_of_nodup (nodup_append.mpr ⟨ground_nd _,nd,?_⟩) (ground_nd _)]
  · intro a
    rw [mem_append,re,takeRemoved_mem]
    constructor
    · rintro (h|h)
      · exact h.1
      · obtain ⟨D,d,g,m⟩ := h
        exact supports a ⟨_,d,g,m⟩
    · intro i
      by_cases r : RemovedVertex G F a
      · right
        cases a with
        | inl v => exact removed_clique r
        | inr y => exact removed_points old nt pr opt r (by simpa [ground,cl,pt] using i)
      · exact Or.inl ⟨i,r⟩
  · rintro a h b m rfl
    exact (re a).mp h |>.2 (covered_only (takeRemoved_mem.mp m))

end W199.Split
