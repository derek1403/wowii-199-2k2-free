import W199.Split.Exchange
namespace W199.Split
open List
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {V : Type*} [DecidableEq V]
variable {G : SplitGraph V} {x : V} {c : ℤ}

def Drop (G : SplitGraph V) (x : V) : SplitGraph V := ⟨G.K,G.I.erase x,G.edge⟩

theorem drop_class (s : ClassF G c) (x : V) : ClassF (Drop G x) c := by
  have vs : ∀ u y, y ∈ (Drop G x).R u ↔ y ∈ G.R u ∧ y ≠ x := by
    intro u y
    rw [SplitGraph.R, Finset.mem_filter, SplitGraph.R, Finset.mem_filter]
    simp only [Drop,Finset.mem_erase]
    tauto
  refine ⟨s.ne,fun i h => s.deg i (Finset.mem_erase.mp h).2,?_,?_,?_⟩
  · intro u hu
    apply le_trans _ (s.row u hu)
    exact Int.ofNat_le.mpr (Finset.card_le_card (fun y h => ((vs u y).mp h).1))
  · intro u hu v hv
    apply le_trans _ (s.dist u hu v hv)
    apply Int.ofNat_le.mpr
    apply Finset.card_le_card
    intro y h
    simp only [Finset.mem_union,Finset.mem_sdiff,vs] at h ⊢
    tauto
  · intro S hS ne
    exact s.hall S (hS.trans (Finset.erase_subset _ _)) ne

theorem drop_perm (xi : x ∈ G.I) : Perm (pt x :: ground (Drop G x)) (ground G) := by
  rw [perm_ext_iff_of_nodup (nodup_cons.mpr ⟨?_,ground_nd _⟩) (ground_nd G)]
  · rintro (v|i)
    · simp [ground,Drop,cl,pt]
    · by_cases e : i=x <;> simp [ground,Drop,cl,pt,e,xi]
  · simp [ground,Drop,cl,pt]

theorem adjacent_pair {l : List (Vertex V)} (pos : 2 ≤ score bias l) :
    ∃ a b u v, l = a ++ cl u :: cl v :: b := by
  induction l using List.twoStepInduction with
  | nil => simp [score] at pos
  | singleton v => cases v <;> simp [score,bias] at pos
  | cons_cons v w t ih _ =>
    by_cases h : 2 ≤ score bias t
    · obtain ⟨a,b,u,z,e⟩ := ih h
      exact ⟨v::w::a,b,u,z,by simp [e]⟩
    · cases v <;> cases w
      · exact ⟨[],_,_,_,rfl⟩
      all_goals simp only [score,map_cons,sum_cons,bias] at pos h
      all_goals omega

theorem parse {l : List (Vertex V)} (ch : IsChain (Link G) l) (ends : CliqueEnded l) :
    ∃ B F, (∀ D ∈ B::F, Alt G D) ∧ flat (B::F) = l ∧ l.head? = some (cl B.a) := by
  induction l using List.twoStepInduction with
  | nil => simp [CliqueEnded] at ends
  | singleton v =>
    obtain ⟨u,h⟩ := ends.1
    simp at h
    subst v
    exact ⟨tip u,[],by simp [Alt.one],by simp [tip,flat],rfl⟩
  | cons_cons v w t ih ih1 =>
    obtain ⟨⟨u,h⟩,⟨b,hb⟩⟩ := ends
    simp at h
    subst v
    rw [getLast?_cons_of_ne_nil (by simp)] at hb
    cases w with
    | inl w =>
      obtain ⟨D,F,g,eq,_⟩ := ih1 _ ch.tail ⟨⟨w,rfl⟩,b,hb⟩
      exact ⟨tip u,D::F,by simp only [forall_mem_cons] at *; exact ⟨.one _,g⟩,
        by change cl u::flat (D::F) = _; rw [eq],rfl⟩
    | inr i =>
      cases t with
      | nil => simp [cl] at hb
      | cons a t =>
        obtain ⟨l,tail⟩ := isChain_cons_cons.mp ch
        obtain ⟨r,tt⟩ := isChain_cons_cons.mp tail
        cases a with
        | inr => exact False.elim r
        | inl a =>
          rw [getLast?_cons_of_ne_nil (by simp)] at hb
          obtain ⟨D,F,g,eq,head⟩ := ih tt ⟨⟨a,rfl⟩,b,hb⟩
          have ad : a=D.a := by simpa [cl] using head
          subst a
          simp only [forall_mem_cons] at g
          refine ⟨cat (tip u) i D,F,?_,?_,rfl⟩
          · exact forall_mem_cons.mpr ⟨.join (.one _) g.1 l r,g.2⟩
          · change cl u::pt i::flat (D::F) = _
            rw [eq]; rfl

theorem initial_forest (mi : Minimal c G) (xi : x ∈ G.I) :
    ∃ F, Legal G x F := by
  have drop := Finset.card_erase_of_mem xi
  have pp := Finset.card_pos.mpr (show G.I.Nonempty from ⟨x,xi⟩)
  obtain ⟨l,lp,lc,le⟩ := mi.2.2 _ (drop_class mi.1 x) (by change G.K.card+(G.I.erase x).card < G.K.card+G.I.card; rw [drop]; omega)
  have ch : IsChain (Link G) l := lc
  obtain ⟨D,F,g,f,_⟩ := parse ch le
  refine ⟨D::F,g,?_⟩
  rw [f]
  exact (Perm.cons _ lp).trans (drop_perm xi)

theorem extremal (mi : Minimal c G) (xi : x ∈ G.I) :
    ∃ F P, Legal G x (F++P) ∧ Protected G x P ∧ Optimal G F := by
  classical
  have choose : ∃ F P, Legal G x (F++P) ∧ Protected G x P := by
    by_cases h : ∃ n, ∃ D T, Legal G x (D::T) ∧ Sees G x D.b ∧ D.vs.length=n
    · obtain ⟨D,T,l,e,q⟩ := Nat.find_spec h
      have p : Perm (D::T) (T++[D]) := by simpa using (perm_middle (a:=D) (l₁:=T) (l₂:=[])).symm
      exact ⟨T,[D],(Step.reorder p).preserves l, Or.inr ⟨D,rfl,e,fun B F g a =>
        q.trans_le (Nat.find_min' h ⟨B,F,g,a,rfl⟩)⟩⟩
    · obtain ⟨F,g⟩ := initial_forest mi xi
      exact ⟨F,[],by simpa using g, Or.inl ⟨rfl,fun D T l e => h ⟨_,D,T,l,e,rfl⟩⟩⟩
  obtain ⟨F,P,g,pr⟩ := choose
  obtain ⟨H,o,h⟩ := choose_optimal G F
  exact ⟨H,P,(o.attach P).preserves g,pr,h⟩
end W199.Split
