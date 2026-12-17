import W199.Split.Base

/-!
# Blocks, legal forests and rotations

Port of the block part of `paper1/B.lean` to the setting of `W199.Split.Base`
(no virtual clique vertex, arbitrary vertex type, clique-ended Hamiltonian paths).
-/

namespace W199.Split
open List
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

abbrev CVertex (V : Type*) := V

/-- The point `y` is adjacent to the clique vertex `u`. -/
abbrev Sees (G : SplitGraph V) (y : V) (u : CVertex V) : Prop := G.edge y u = true

structure Block (V : Type*) where
  a : CVertex V
  b : CVertex V
  vs : List (Vertex V)

def tip (u : CVertex V) : Block V := ⟨u,u,[cl u]⟩
def cat (L : Block V) (y : V) (R : Block V) : Block V :=
  ⟨L.a,R.b,L.vs ++ pt y :: R.vs⟩
def flipB (B : Block V) : Block V := ⟨B.b,B.a,B.vs.reverse⟩

inductive Alt (G : SplitGraph V) : Block V → Prop
  | one (u) : Alt G (tip u)
  | join {L R y} : Alt G L → Alt G R → Sees G y L.b → Sees G y R.a → Alt G (cat L y R)

variable {G : SplitGraph V} {x y : V} {L R D : Block V} {F H : List (Block V)}

theorem Alt.flip (b : Alt G L) : Alt G (flipB L) := by
  induction b with
  | one u => exact .one u
  | @join L R y l r a b il ir =>
    have : flipB (cat L y R) = cat (flipB R) y (flipB L) := by
      simp [flipB,cat]
    rw [this]
    exact .join ir il b a

theorem Alt.ends (b : Alt G L) :
    L.vs.head? = some (cl L.a) ∧ L.vs.getLast? = some (cl L.b) := by
  induction b with
  | one u => simp [tip]
  | @join L R y l r a b il ir =>
    have nr : R.vs ≠ [] := by
      intro e
      have := ir.2
      simp [e] at this
    simp [cat,List.head?_append,List.getLast?_append,il.1]
    simp [List.getLast?_cons,ir.2]

theorem Alt.chain (b : Alt G L) : IsChain (Link G) L.vs := by
  induction b with
  | one u => simp [tip]
  | @join L R y l r a b il ir =>
    have h : IsChain (Link G) ([pt y] ++ R.vs) := by
      apply IsChain.append (by simp) ir
      simpa [r.ends.1,Link,cl,pt] using b
    apply il.append h
    simpa [l.ends.2,Link,cl,pt] using a

def flat (F : List (Block V)) := F.flatMap Block.vs
def Legal (G : SplitGraph V) (x : V) (F : List (Block V)) : Prop :=
  (∀ B ∈ F, Alt G B) ∧ Perm (pt x :: flat F) (ground G)

inductive Step (G : SplitGraph V) : List (Block V) → List (Block V) → Prop
  | reorder {F H : List (Block V)} (e : Perm F H) : Step G F H
  | reverse {L : Block V} {F : List (Block V)} : Step G (L :: F) (flipB L :: F)
  | other {L R : Block V} {y : V} {D : Block V} {F : List (Block V)} (l : Alt G L) (r : Alt G R) (edge : Sees G y D.b) :
      Step G (cat L y R :: D :: F) (L :: cat D y R :: F)
  | same {L R : Block V} {y : V} {F : List (Block V)} (l : Alt G L) (r : Alt G R) (edge : Sees G y L.a) (proper : L.a ≠ L.b) :
      Step G (cat L y R :: F) (cat (flipB L) y R :: F)

theorem Alt.cut (l : Alt G (cat L y R)) (hL : Alt G L) (hR : Alt G R) :
    Sees G y L.b ∧ Sees G y R.a := by
  have ch := l.chain
  change IsChain (Link G) (L.vs ++ pt y :: R.vs) at ch
  rw [show L.vs ++ pt y :: R.vs = L.vs ++ [pt y] ++ R.vs by simp] at ch
  have k := (isChain_append.mp ch).2.2
  have j := (isChain_append.mp (isChain_append.mp ch).1).2.2
  constructor
  · simpa [hL.ends.2,Link,cl,pt] using j
  · simpa [getLast?_append,hR.ends.1,Link,cl,pt] using k

theorem Step.preserves (s : Step G F H) (old : Legal G x F) : Legal G x H := by
  rcases old with ⟨good,cover⟩
  cases s with
  | reorder e =>
    refine ⟨fun B b => good B (e.mem_iff.mpr b), ?_⟩
    exact (Perm.cons _ (e.symm.flatMap (fun a _ => Perm.refl a.vs))).trans cover
  | reverse =>
    simp only [Legal,forall_mem_cons] at good ⊢
    refine ⟨⟨good.1.flip,good.2⟩, ?_⟩
    apply Perm.trans _ cover
    simp only [flat,flatMap_cons,flipB,perm_cons]
    exact Perm.append_right _ (reverse_perm _)
  | @other L R y D F l r edge =>
    simp only [Legal,forall_mem_cons] at good ⊢
    refine ⟨⟨l,.join good.2.1 r edge (good.1.cut l r).2,good.2.2⟩,?_⟩
    apply Perm.trans _ cover
    simp only [flat,flatMap_cons,cat,append_assoc,cons_append,perm_cons]
    exact Perm.append_left _ (perm_append_comm_assoc D.vs (pt y :: R.vs) _)
  | @same L R y F l r edge proper =>
    simp only [Legal,forall_mem_cons] at good ⊢
    refine ⟨⟨.join l.flip r edge (good.1.cut l r).2,good.2⟩,?_⟩
    apply Perm.trans _ cover
    simp only [flat,flatMap_cons,cat,flipB,append_assoc,cons_append,perm_cons]
    exact Perm.append_right _ (reverse_perm _)

inductive Orbit (G : SplitGraph V) (F : List (Block V)) : List (Block V) → Prop
  | base : Orbit G F F
  | move {U V} : Orbit G F U → Step G U V → Orbit G F V

theorem Orbit.preserves (s : Orbit G F H) (old : Legal G x F) : Legal G x H := by
  induction s with
  | base => exact old
  | move _ step ih => exact step.preserves ih

private theorem stitch (l : Alt G L) (good : ∀ B ∈ F, Alt G B) :
    IsChain (Link G) (L.vs ++ flat F) ∧
    (L.vs ++ flat F).head? = some (cl L.a) ∧
    ∃ v, (L.vs ++ flat F).getLast? = some (cl v) := by
  induction F generalizing L with
  | nil =>
    simp only [flat,flatMap_nil,append_nil]
    exact ⟨l.chain,l.ends.1,_,l.ends.2⟩
  | cons D F ih =>
    simp only [forall_mem_cons] at good
    have sub := ih good.1 good.2
    obtain ⟨v,hv⟩ := sub.2.2
    rw [show flat (D::F) = D.vs ++ flat F by simp [flat]]
    refine ⟨l.chain.append sub.1 ?_,?_,v,?_⟩
    · simp [l.ends.2,sub.2.1,Link,cl]
    · simp [head?_append,l.ends.1]
    · simp [getLast?_append,hv]

theorem two_blocks (old : Legal G x (L :: R :: F))
    (a : Sees G x L.a) (b : Sees G x R.b) : KTrace G := by
  rcases old with ⟨good,cover⟩
  simp only [forall_mem_cons] at good
  have seq := stitch good.1 good.2.2
  obtain ⟨v,hv⟩ := seq.2.2
  let w := L.vs ++ flat F
  have start : IsChain (Link G) ([pt x] ++ w) := by
    apply IsChain.append (by simp) seq.1
    simpa [w,seq.2.1,cl,pt,Link] using a
  refine ⟨R.vs ++ ([pt x] ++ w),?_,?_,⟨R.a,?_⟩,⟨v,?_⟩⟩
  · apply Perm.trans _ cover
    apply perm_middle.trans
    apply Perm.cons
    change Perm (R.vs ++ (L.vs ++ flat F)) (L.vs ++ (R.vs ++ flat F))
    exact perm_append_comm_assoc _ _ _
  · apply good.2.1.chain.append start
    simpa [good.2.1.ends.2,cl,pt,Link] using b
  · simp [head?_append,good.2.1.ends.1]
  · rw [getLast?_append,getLast?_append]
    change ((L.vs ++ flat F).getLast?.or _).or _ = _
    rw [hv]
    simp

variable {P T : List (Block V)} {u : CVertex V}

theorem Step.attach (s : Step G F H) (P : List (Block V)) : Step G (F ++ P) (H ++ P) := by
  cases s with
  | reorder e => exact .reorder (e.append_right P)
  | reverse => exact .reverse
  | other l r e => exact .other l r e
  | same l r e n => exact .same l r e n

theorem Orbit.attach (s : Orbit G F H) (P : List (Block V)) : Orbit G (F ++ P) (H ++ P) := by
  induction s with
  | base => exact .base
  | move _ step ih => exact .move ih (step.attach P)

def Outside (G : SplitGraph V) (F : List (Block V)) (v : CVertex V) : Prop :=
  ∃ D T, Orbit G F (D :: T) ∧ D.b = v

def Protected (G : SplitGraph V) (x : V) (P : List (Block V)) : Prop :=
  (P = [] ∧ ∀ D T, Legal G x (D :: T) → ¬ Sees G x D.b) ∨
  (∃ D, P = [D] ∧ Sees G x D.b ∧
    ∀ E T, Legal G x (E :: T) → Sees G x E.b → D.vs.length ≤ E.vs.length)

theorem outside_disjoint (nt : ¬ KTrace G) (old : Legal G x (F ++ P))
    (protect : Protected G x P) (out : Outside G F u) : ¬ Sees G x u := by
  obtain ⟨D,T,o,rfl⟩ := out
  have le := (o.attach P).preserves old
  rcases protect with ⟨rfl,no⟩ | ⟨B,rfl,b,_⟩
  · exact no D T (by simpa using le)
  · have p : Perm ((D::T) ++ [B]) (D::B::T) := Perm.cons _ (by simp)
    have v := (Step.reorder p).preserves le
    have w := (Step.reverse (G:=G) (L:=D) (F:=B::T)).preserves v
    exact fun d => nt (two_blocks w d b)

def EndOf (D : Block V) (v : CVertex V) := D.a = v ∨ D.b = v

theorem cap_property (o : Orbit G F (cat L y R :: T))
    (l : Alt G L) (r : Alt G R) (fixed : ¬ Outside G F L.b)
    (endpt : ∃ D ∈ cat L y R :: T, EndOf D u) (see : Sees G y u) :
    u = R.b := by
  obtain ⟨D,d,ed⟩ := endpt
  rcases List.mem_cons.mp d with rfl|dt
  · rcases ed with h|h
    · change L.a = u at h
      subst u
      by_cases eq : L.a = L.b
      · exact (fixed ⟨_,_,o.move .reverse,eq⟩).elim
      · exact (fixed ⟨_,_,(o.move (.same l r see eq)).move .reverse,rfl⟩).elim
    · exact h.symm
  · obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp dt
    have or1 := o.move (.reorder (Perm.cons _ perm_middle))
    rcases ed with h|h
    · subst u
      have or2 := ((or1.move (.reorder (Perm.swap _ _ _))).move .reverse).move
        (.reorder (Perm.swap _ _ _))
      exact (fixed ⟨_,_,or2.move (.other l r see),rfl⟩).elim
    · subst u
      exact (fixed ⟨_,_,or1.move (.other l r see),rfl⟩).elim

end W199.Split
