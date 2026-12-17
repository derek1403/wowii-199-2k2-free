import W199.Split.Blocks
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
namespace W199.Split
open List
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {V : Type*} [DecidableEq V]
variable {G : SplitGraph V} {x y : V} {L R D : Block V} {F H P T : List (Block V)} {u : CVertex V}

/-- A particular occurrence of a point cuts its block into two segments. -/
theorem Alt.split (h : Alt G D) (mem : pt y ∈ D.vs) :
    ∃ L R, D = cat L y R ∧ Alt G L ∧ Alt G R := by
  induction h with
  | one u => simp [tip,pt,cl] at mem
  | @join A B i a b l r ia ib =>
    simp only [cat,mem_append,mem_cons] at mem
    rcases mem with left | eq | right
    · obtain ⟨L,R,rfl,g,h⟩ := ia left
      exact ⟨L,cat R i B,by simp [cat],g,.join h b l r⟩
    · have : y=i := Sum.inr.inj eq
      exact ⟨A,B,by rw [this],a,b⟩
    · obtain ⟨L,R,rfl,g,h⟩ := ib right
      exact ⟨cat A i L,R,by simp [cat],.join a g l r,h⟩

theorem ground_nd (G : SplitGraph V) : (ground G).Nodup := by
  rw [ground,nodup_append]
  refine ⟨Nodup.map ?_ (Finset.nodup_toList _),Nodup.map ?_ (Finset.nodup_toList _),?_⟩
  · intro a b e; simpa [cl] using e
  · intro a b e; exact Sum.inr.inj e
  · simp [cl,pt]

theorem Legal.nd (h : Legal G x F) : (flat F).Nodup :=
  (nodup_cons.mp (h.2.nodup_iff.mpr (ground_nd G))).2

theorem Orbit.front (o : Orbit G F H) (d : D ∈ H) :
    ∃ T, Orbit G F (D::T) ∧ Perm H (D::T) := by
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp d
  exact ⟨_,o.move (.reorder perm_middle),perm_middle⟩

def OutFree (G : SplitGraph V) (F : List (Block V)) (y : V) :=
  ∀ v, Outside G F v → ¬ Sees G y v

theorem protected_points (old : Legal G x (F ++ P)) (pr : Protected G x P)
    (d : D ∈ P) (m : pt y ∈ D.vs) : OutFree G F y := by
  rcases pr with ⟨rfl,_⟩ | ⟨B,rfl,b,minimal⟩
  · simp at d
  simp only [mem_singleton] at d
  subst D
  obtain ⟨L,R,rfl,l,r⟩ := (old.1 B (by simp)).split m
  intro v hv edge
  obtain ⟨E,T,o,rfl⟩ := hv
  have le := (o.attach [cat L y R]).preserves old
  have p : Perm ((E::T) ++ [cat L y R]) (cat L y R::E::T) := by
    simpa using (perm_middle (l₁:=E::T) (a:=cat L y R) (l₂:=[]))
  have lr := (le.1 _ (by simp : cat L y R ∈ (E::T) ++ [cat L y R])).cut l r
  have e := le.1 E (by simp)
  have alt : Alt G (cat L y (flipB E)) := .join l e.flip lr.1 edge
  have sh : Legal G x (R :: cat L y (flipB E) :: T) := by
    refine ⟨by simp only [forall_mem_cons]; exact ⟨r,alt,fun D hd => le.1 _ (by simp [hd])⟩,?_⟩
    have ss := (Step.reorder p).preserves le
    apply Perm.trans _ ss.2
    simp only [flat,flatMap_cons,cat,flipB,append_assoc,cons_append,perm_cons]
    apply Perm.trans (perm_append_comm_assoc R.vs L.vs _)
    apply Perm.append_left
    apply Perm.trans perm_middle
    apply Perm.cons
    exact Perm.append_left _ (Perm.append_right _ (reverse_perm _))
  have lt := minimal R _ sh b
  simp [cat] at lt
  omega

noncomputable def mark (G : SplitGraph V) (F : List (Block V)) (v : CVertex V) : ℤ := by
  classical
  exact if Outside G F v then 1 else 0

def pair (y : V) (w : CVertex V → ℤ) : Vertex V → Vertex V → ℤ
  | .inl v, .inr i | .inr i, .inl v => if i=y then w v else 0
  | _, _ => 0

def cost (f : Vertex V → Vertex V → ℤ) : List (Vertex V) → ℤ
  | [] => 0
  | [_] => 0
  | a::b::l => f a b + cost f (b::l)

theorem cost_add {f : Vertex V → Vertex V → ℤ} {l r : List (Vertex V)} {u v}
    (a : l.getLast? = some u) (b : r.head? = some v) :
    cost f (l ++ r) = cost f l + f u v + cost f r := by
  induction l with
  | nil => simp at a
  | cons i l ih =>
    cases l with
    | nil =>
      simp at a
      subst u
      cases r with
      | nil => simp at b
      | cons j r =>
        simp at b
        subst v
        simp [cost]
    | cons j l =>
      have h : (j::l).getLast? = some u := by simpa using a
      have k := ih h
      simp only [cons_append,cost] at k ⊢
      omega

def weight (y : V) (w : CVertex V → ℤ) (B : Block V) := cost (pair y w) B.vs
def mass (y : V) (w : CVertex V → ℤ) (F : List (Block V)) := (F.map (weight y w)).sum

theorem weight_cat {i : V} {w : CVertex V → ℤ} (l : Alt G L) (r : Alt G R) :
    weight y w (cat L i R) = weight y w L + weight y w R +
      (if i = y then w L.b + w R.a else 0) := by
  unfold weight
  simp only [cat]
  rw [cost_add l.ends.2 (show (pt i :: R.vs).head? = some (pt i) from rfl)]
  rw [show pt i :: R.vs = [pt i] ++ R.vs from rfl,
      cost_add (show [pt i].getLast? = some (pt i) from rfl) r.ends.1]
  by_cases h : i=y <;> simp [pair,cl,pt,cost,h]
  omega

theorem weight_flip {w : CVertex V → ℤ} (l : Alt G L) :
    weight y w (flipB L) = weight y w L := by
  induction l with
  | one u => rfl
  | @join L R i l r a b il ir =>
    rw [show flipB (cat L i R) = cat (flipB R) i (flipB L) by simp [flipB,cat],
      weight_cat r.flip l.flip, weight_cat l r,il,ir]
    simp only [flipB,add_comm]

theorem mark_of_end (o : Orbit G F (D::T)) :
    mark G F D.a = 1 ∧ mark G F D.b = 1 := by
  classical
  exact ⟨if_pos ⟨_,_,o.move .reverse,rfl⟩,if_pos ⟨D,T,o,rfl⟩⟩

theorem Orbit.mass_eq (o : Orbit G F H) (old : Legal G x (F ++ P)) (y : V) :
    mass y (mark G F) H = mass y (mark G F) F := by
  induction o with
  | base => rfl
  | @move U V o s ih =>
    apply Eq.trans _ ih
    have g : ∀ B ∈ U, Alt G B := fun B h =>
      ((o.attach P).preserves old).1 B (mem_append_left P h)
    have o' := o.move s
    cases s with
    | reorder e => exact (e.symm.map _).sum_eq
    | reverse =>
      simp only [mass,map_cons,sum_cons,weight_flip (g _ mem_cons_self)]
    | @other L R i D T l r edge =>
      have l1 := (mark_of_end o').2
      have d1 := (mark_of_end (o.move (.reorder (Perm.swap _ _ _)))).2
      have d := g D (by simp)
      simp only [mass,map_cons,sum_cons,weight_cat l r,weight_cat d r,l1,d1]
      omega
    | @same L R i T l r edge proper =>
      have l1 : mark G F L.b = 1 := (mark_of_end o').1
      have l2 : mark G F L.a = 1 := (mark_of_end o).1
      simp only [mass,map_cons,sum_cons,weight_cat l r,weight_cat l.flip r,weight_flip l]
      simp only [flipB,l1,l2]

theorem weight_absent {w : CVertex V → ℤ} (g : Alt G L) (abs : pt y ∉ L.vs) :
    weight y w L = 0 := by
  induction g with
  | one => rfl
  | @join L R i l r a b il ir =>
    simp only [cat,mem_append,mem_cons,not_or] at abs
    have neq : i ≠ y := fun h => abs.2.1 (by rw [h])
    rw [weight_cat l r, il abs.1, ir abs.2.2, if_neg neq]
    rfl

theorem mass_absent {w : CVertex V → ℤ} (g : ∀ B ∈ F, Alt G B)
    (abs : pt y ∉ flat F) : mass y w F = 0 := by
  induction F with
  | nil => rfl
  | cons D T ih =>
    simp only [flat,flatMap_cons,mem_append,not_or] at abs
    simp only [forall_mem_cons] at g
    change weight y w D + mass y w T = 0
    rw [weight_absent g.1 abs.1,ih g.2 abs.2,zero_add]

theorem mass_cut {w : CVertex V → ℤ} (l : Alt G L) (r : Alt G R)
    (g : ∀ B ∈ T, Alt G B)
    (nd : (flat (cat L y R::T)).Nodup) :
    mass y w (cat L y R :: T) = w L.b+w R.a := by
  change (L.vs ++ pt y :: R.vs ++ flat T).Nodup at nd
  rw [append_assoc,cons_append,nodup_append] at nd
  have nl : pt y ∉ L.vs := fun h => nd.2.2 _ h _ mem_cons_self rfl
  have nr := (nodup_cons.mp nd.2.1).1
  rw [mem_append,not_or] at nr
  change weight y w (cat L y R) + mass y w T = _
  rw [weight_cat l r,weight_absent l nl,weight_absent r nr.1,mass_absent g nr.2,if_pos rfl]
  omega

theorem Orbit.slot (o : Orbit G F (cat L y R::T)) (old : Legal G x (F++P))
    (l : Alt G L) (r : Alt G R) :
    mass y (mark G F) F = mark G F L.b + mark G F R.a := by
  rw [← o.mass_eq old]
  have g := (o.attach P).preserves old
  apply mass_cut l r
  · exact fun B b => g.1 B (by simp [b])
  · have nd := g.nd
    rw [show flat ((cat L y R::T) ++ P) = flat (cat L y R::T) ++ flat P by
      simp [flat]] at nd
    exact (nodup_append.mp nd).1

theorem mass_zero_iff (old : Legal G x (F++P)) (my : pt y ∈ flat F) :
    mass y (mark G F) F = 0 ↔ OutFree G F y := by
  classical
  constructor
  · intro zero u out edge
    obtain ⟨D,T,o,rfl⟩ := out
    have g := (o.attach P).preserves old
    have mf : pt y ∈ flat (D::T) := by
      have e := old.nd
      have m : pt y ∈ flat (F++P) := by simp [flat] at my ⊢; exact Or.inl my
      have n : pt y ∉ flat P := by
        rw [show flat (F++P) = flat F ++ flat P by simp [flat]] at e
        exact fun h => (nodup_append.mp e).2.2 _ my _ h rfl
      have mm := ((perm_cons _).mp (old.2.trans g.2.symm)).mem_iff.mp m
      rw [show flat ((D::T)++P) = flat (D::T) ++ flat P by simp [flat]] at mm
      exact (mem_append.mp mm).resolve_right n
    have aux : ∀ {L R : Block V} {U}, Orbit G F (cat L y R::U) →
        Alt G L → Alt G R → ¬ Outside G F L.b := by
      intro L R U oo ll rr no
      have a := oo.slot old ll rr
      have : mark G F L.b = 1 := if_pos no
      have nn : 0 ≤ mark G F R.a := by unfold mark; split <;> omega
      omega
    rcases mem_append.mp mf with left|right
    · obtain ⟨L,R,rfl,l,r⟩ := (g.1 D (by simp)).split left
      have rev := o.move .reverse
      rw [show flipB (cat L y R) = cat (flipB R) y (flipB L) by simp [flipB,cat]] at rev
      apply aux rev r.flip l.flip
      by_cases eq : (flipB R).a = (flipB R).b
      · exact ⟨_,_,rev.move .reverse,eq⟩
      · exact ⟨_,_,(rev.move (.same r.flip l.flip edge eq)).move .reverse,rfl⟩
    · obtain ⟨B,bt,by'⟩ := List.mem_flatMap.mp right
      obtain ⟨L,R,rfl,l,r⟩ := (g.1 B (by simp [bt])).split by'
      obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp bt
      have oo := (o.move (.reorder (Perm.cons _ perm_middle))).move
        (.reorder (Perm.swap _ _ _))
      exact aux oo l r ⟨_,_,oo.move (.other l r edge),rfl⟩
  · intro free
    obtain ⟨B,b,m⟩ := List.mem_flatMap.mp my
    have ab := old.1 _ (mem_append_left P b)
    obtain ⟨L,R,rfl,l,r⟩ := ab.split m
    obtain ⟨T,o,_⟩ := (Orbit.base (G:=G) (F:=F)).front b
    have h := ab.cut l r
    rw [o.slot old l r,show mark G F L.b = 0 from if_neg (fun v => free _ v h.1),
      show mark G F R.a = 0 from if_neg (fun v => free _ v h.2),zero_add]

def charge (w : CVertex V → ℤ) (d : V → ℤ) : Vertex V → ℤ
  | .inl u => 2*w u
  | .inr i => -(d i)

def score (f : Vertex V → ℤ) (l : List (Vertex V)) := (l.map f).sum

theorem block_charge {w : CVertex V → ℤ} {d : V → ℤ}
    (l : Alt G L) (nd : L.vs.Nodup)
    (locald : ∀ i, pt i ∈ L.vs → d i = weight i w L) :
    score (charge w d) L.vs = w L.a+w L.b := by
  induction l with
  | one u => simp [score,tip,charge,cl]; omega
  | @join L R y l r a b il ir =>
    simp only [cat,nodup_append,nodup_cons] at nd
    have nl : pt y ∉ L.vs := fun h => nd.2.2 _ h _ mem_cons_self rfl
    have atY := locald y (by simp [cat])
    rw [weight_cat l r,weight_absent l nl,weight_absent r nd.2.1.1,if_pos rfl] at atY
    have sl := il nd.1 (by
      intro i m
      have ni : pt i ∉ pt y :: R.vs := fun h => nd.2.2 _ m _ h rfl
      have iy : y ≠ i := by intro e; subst i; exact nl m
      have z := locald i (by simp [cat,m])
      rw [weight_cat l r,weight_absent r (fun h => ni (mem_cons_of_mem _ h)),if_neg iy] at z
      omega)
    have sr := ir nd.2.1.2 (by
      intro i m
      have ni : pt i ∉ L.vs := fun h => nd.2.2 _ h _ (mem_cons_of_mem _ m) rfl
      have iy : y ≠ i := by intro e; subst i; exact nd.2.1.1 m
      have z := locald i (by simp [cat,m])
      rw [weight_cat l r,weight_absent l ni,if_neg iy] at z
      omega)
    change score (charge w d) (L.vs ++ pt y :: R.vs) = w L.a + w R.b
    unfold score at *
    rw [map_append,sum_append,map_cons,sum_cons]
    change _ + (-d y + _) = _
    omega

theorem forest_charge (w : CVertex V → ℤ) (g : ∀ B ∈ F, Alt G B)
    (nd : (flat F).Nodup) (d : V → ℤ) (locald : ∀ i, pt i ∈ flat F → d i = mass i w F) :
    score (charge w d) (flat F) = (F.map (fun B => w B.a+w B.b)).sum := by
  induction F with
  | nil => rfl
  | cons D F ih =>
    simp only [forall_mem_cons] at g
    change (D.vs ++ flat F).Nodup at nd
    rw [nodup_append] at nd
    have b := block_charge (w:=w) (d:=d) g.1 nd.1 (by
      intro i m
      have h := locald i (mem_append_left _ m)
      change d i = weight i w D + mass i w F at h
      rw [mass_absent g.2 (fun e => nd.2.2 _ m _ e rfl),add_zero] at h
      exact h)
    have t := ih g.2 nd.2.1 (by
      intro i m
      have h := locald i (mem_append_right _ m)
      change d i = weight i w D + mass i w F at h
      rw [weight_absent g.1 (fun e => nd.2.2 _ e _ m rfl),zero_add] at h
      exact h)
    change score _ (D.vs ++ flat F) = _
    simp only [score,map_append,sum_append,map_cons,sum_cons] at b t ⊢
    rw [b,t]

theorem slot_cases (old : Legal G x (F ++ P)) (m : pt y ∈ flat F) :
    mass y (mark G F) F = 0 ∨ mass y (mark G F) F = 1 ∨ mass y (mark G F) F = 2 := by
  obtain ⟨D,d,h⟩ := mem_flatMap.mp m
  obtain ⟨L,R,rfl,l,r⟩ := (old.1 D (mem_append_left P d)).split h
  obtain ⟨T,o,_⟩ := (Orbit.base (G:=G) (F:=F)).front d
  rw [o.slot old l r]
  unfold mark
  split <;> split <;> omega

theorem mark_supported (old : Legal G x (F ++ P)) (out : Outside G F u) :
    cl u ∈ flat F := by
  obtain ⟨D,T,o,rfl⟩ := out
  have g := (o.attach P).preserves old
  have h : D.vs.reverse.head? = some (cl D.b) := (g.1 D (by simp)).flip.ends.1
  have d : cl D.b ∈ D.vs := by
    rw [← mem_reverse]
    generalize D.vs.reverse = l at *
    cases l with
    | nil => simp at h
    | cons a l => simp at h; simp [h]
  have eq := (perm_cons _).mp (g.2.trans old.2.symm)
  simp only [flat,flatMap_append] at eq
  exact ((perm_append_right_iff _).mp eq).mem_iff.mp (mem_append_left _ d)

/-- Numbers of points with each outside degree. -/
noncomputable def tally (G : SplitGraph V) (F : List (Block V)) (i : ℤ) : ℤ :=
  (G.I.toList.map (fun y => if mass y (mark G F) F = i then (1:ℤ) else 0)).sum

noncomputable def sizeA (G : SplitGraph V) (F : List (Block V)) : ℤ :=
  (G.K.toList.map (fun u => mark G F u)).sum

private theorem sum_const {α : Type*} (l : List α) (f : α → ℤ) (v : ℤ)
    (h : ∀ a ∈ l, f a = v) : (l.map f).sum = l.length * v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [forall_mem_cons] at h
    simp only [map_cons,sum_cons,h.1,ih h.2,length_cons,Nat.cast_add,Nat.cast_one]
    linarith

private theorem sum_scale {α : Type*} (l : List α) (f : α → ℤ) (v : ℤ) :
    (l.map (fun i => v*f i)).sum = v*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,mul_add]

theorem balance (old : Legal G x F) (w : CVertex V → ℤ) (d : V → ℤ)
    (locald : ∀ i, pt i ∈ flat F → d i = mass i w F) :
    -d x + (F.map (fun B => w B.a+w B.b)).sum =
    2*(G.K.toList.map (fun u => w u)).sum -
      (G.I.toList.map d).sum := by
  have h := (old.2.map (charge w d)).sum_eq
  rw [← forest_charge w old.1 old.nd d locald]
  unfold score
  have neg : (G.I.toList.map (fun i => -d i)).sum = -(G.I.toList.map d).sum := by
    simpa using sum_scale G.I.toList d (-1)
  simp only [ground,map_cons,sum_cons,map_append,sum_append,map_map,Function.comp_def,
    pt,cl,charge] at h
  rw [neg,sum_scale] at h
  exact h

theorem number_blocks (old : Legal G x F) :
    (F.length : ℤ) = (G.K.card : ℤ)-G.I.card+1 := by
  have h := balance old (fun _ => 1) (fun _ => 2) (by
    intro i m
    obtain ⟨B,b,h⟩ := mem_flatMap.mp m
    obtain ⟨L,R,rfl,l,r⟩ := (old.1 B b).split h
    obtain ⟨U,V,rfl⟩ := mem_iff_append.mp b
    have p : Perm (U ++ cat L i R :: V) (cat L i R :: (U++V)) := perm_middle
    have g := (Step.reorder p).preserves old
    unfold mass
    rw [(p.map (weight i (fun _ => 1))).sum_eq]
    exact (mass_cut (w:=fun _ => 1) l r (fun D d => g.1 D (by simp [d])) g.nd).symm
    )
  rw [sum_const F _ 2 (by intros; rfl),sum_const G.K.toList _ 1 (by intros; rfl),
    sum_const G.I.toList _ 2 (by intros; rfl),Finset.length_toList,Finset.length_toList] at h
  omega

theorem outside_degree (old : Legal G x (F ++ P)) (pr : Protected G x P) (nt : ¬ KTrace G) :
    (G.I.toList.map (fun y => mass y (mark G F) F)).sum =
    2*sizeA G F - 2*F.length := by
  let w := mark G F
  have nd := old.nd
  rw [show flat (F++P) = flat F ++ flat P by simp [flat],nodup_append] at nd
  have free : ∀ u, cl u ∈ flat P → w u = 0 := by
    intro v m
    exact if_neg (fun out => nd.2.2 _ (mark_supported old out) _ m rfl)
  have zero : ∀ i, mass i w P = 0 := by
    intro i
    have van : ∀ D, Alt G D → (∀ u, cl u ∈ D.vs → w u = 0) → weight i w D = 0 := by
      intro D a
      induction a with
      | one => intro; rfl
      | @join L R y l r a b il ir =>
        intro v
        have vl : ∀ u, cl u ∈ L.vs → w u = 0 := fun u m => v u (by simp [cat,m])
        have vr : ∀ u, cl u ∈ R.vs → w u = 0 := fun u m => v u (by simp [cat,m])
        have head : ∀ B, Alt G B → cl B.a ∈ B.vs := by
          intro B g
          have hh := g.ends.1
          cases e : B.vs with
          | nil => simp [e] at hh
          | cons z t => simp [e] at hh; simp [hh]
        have lm : cl L.b ∈ L.vs := by simpa [flipB] using head _ l.flip
        rw [weight_cat l r,il vl,ir vr,vl _ lm,vr _ (head _ r)]
        simp
    unfold mass
    rw [sum_const P _ 0 (by
      intro D d
      exact van D (old.1 D (mem_append_right _ d))
        (fun v m => free v (mem_flatMap.mpr ⟨D,d,m⟩))),mul_zero]
  have hx : mass x w F = 0 := by
    refine mass_absent (fun B b => old.1 _ (mem_append_left _ b)) ?_
    intro m
    have inall : pt x ∈ flat (F++P) := by rw [flat,flatMap_append]; exact mem_append_left _ m
    exact (nodup_cons.mp (old.2.nodup_iff.mpr (ground_nd G))).1 inall
  have bal := balance old w (fun i => mass i w F) (by
    intro i m
    have zz := zero i
    simp only [mass,map_append,sum_append] at zz ⊢
    rw [zz,add_zero])
  have h1 : ∀ B ∈ F, w B.a + w B.b = 2 := by
    intro B b
    obtain ⟨_,o,_⟩ := (Orbit.base (G:=G) (F:=F)).front b
    exact (congrArg₂ (· + ·) (mark_of_end o).1 (mark_of_end o).2)
  have h2 : ∀ B ∈ P, w B.a + w B.b = 0 := by
    intro B b
    have g := old.1 B (mem_append_right _ b)
    have head : ∀ D, Alt G D → cl D.a ∈ D.vs := by
      intro D h
      have hh := h.ends.1
      cases e : D.vs with
      | nil => simp [e] at hh
      | cons z t => simp [e] at hh; simp [hh]
    rw [free _ (mem_flatMap.mpr ⟨B,b,head B g⟩),
      free _ (mem_flatMap.mpr ⟨B,b,by simpa [flipB] using head _ g.flip⟩),add_zero]
  rw [map_append,sum_append,sum_const F _ 2 h1,sum_const P _ 0 h2,hx] at bal
  change (G.I.toList.map (fun i => mass i w F)).sum =
    2*(G.K.toList.map (fun u => w u)).sum - 2*F.length
  omega

theorem outside_zero_iff (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ KTrace G) (yi : y ∈ G.I) :
    mass y (mark G F) F = 0 ↔ OutFree G F y := by
  by_cases m : pt y ∈ flat F
  · exact mass_zero_iff old m
  have z := mass_absent (w:=mark G F) (fun B b => old.1 B (mem_append_left P b)) m
  refine iff_of_true z ?_
  have mem : pt y ∈ ground G := by simp [ground,yi,pt,cl]
  have inall := old.2.mem_iff.mpr mem
  rcases mem_cons.mp inall with e|e
  · have : y=x := Sum.inr.inj e
    subst y
    exact fun v o => outside_disjoint nt old pr o
  · rw [flat,flatMap_append] at e
    obtain ⟨D,d,b⟩ := mem_flatMap.mp ((mem_append.mp e).resolve_left m)
    exact protected_points old pr d b

theorem counts (old : Legal G x (F++P)) (pr : Protected G x P)
    (nt : ¬ KTrace G) :
    let k : ℤ := G.K.card
    let m : ℤ := G.I.card
    let h : ℤ := P.length
    let r : ℤ := F.length
    let e := sizeA G F
    let p := k-e
    let q := tally G F 0
    let t := tally G F 2
    let n := p-q+1-h
    (∀ y ∈ G.I, mass y (mark G F) F = 0 ↔ OutFree G F y) ∧
    r = k-m+1-h ∧ tally G F 1 = 2*n ∧ m = q+2*n+t ∧ e=n+t+r := by
  dsimp only
  refine ⟨fun y hy => outside_zero_iff old pr nt hy,?_⟩
  have nb := number_blocks old
  rw [length_append,Nat.cast_add] at nb
  have dd := outside_degree old pr nt
  let d := fun y => mass y (mark G F) F
  have h : ∀ i, d i = 0 ∨ d i = 1 ∨ d i = 2 := by
    intro i
    by_cases m : pt i ∈ flat F
    · exact slot_cases old m
    · exact Or.inl (mass_absent (fun B b => old.1 B (mem_append_left P b)) m)
  have sum : ∀ l : List V,
      ((l.map (fun i => if d i=0 then (1:ℤ) else 0)).sum +
       (l.map (fun i => if d i=1 then (1:ℤ) else 0)).sum +
       (l.map (fun i => if d i=2 then (1:ℤ) else 0)).sum = l.length) ∧
      (l.map d).sum = (l.map (fun i => if d i=1 then (1:ℤ) else 0)).sum +
       2*(l.map (fun i => if d i=2 then (1:ℤ) else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rcases h i with h'|h'|h' <;> simp [h'] <;> omega
  have y := sum G.I.toList
  rw [Finset.length_toList] at y
  unfold tally
  dsimp only [d] at y
  omega

end W199.Split
