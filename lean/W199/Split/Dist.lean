import W199.Split.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace W199.Split
open Finset
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V]
variable {G : SplitGraph V} {c : ℤ} {A B S Q E : Finset V} {i u v : V}
def num (S : Finset V) : ℤ := S.card
def bit (G : SplitGraph V) (u i : V) : ℤ := if G.edge i u then 1 else 0
def deg (G : SplitGraph V) (S : Finset V) (i : V) := ∑ u ∈ S, bit G u i
def row (G : SplitGraph V) (S : Finset V) (u : V) := ∑ i ∈ S, bit G u i
def diff (G : SplitGraph V) (u v i : V) :=
  bit G u i + bit G v i - 2*bit G u i*bit G v i

theorem deg_card : deg G S i = num (S.filter (fun u => G.edge i u)) :=
  sum_boole _ _
theorem row_card : row G S u = num (S.filter (fun i => G.edge i u)) :=
  sum_boole _ _

theorem num_sub (b : S ⊆ A) : num (A \ S) = num A-num S := by
  unfold num
  rw [card_sdiff_of_subset b]
  have := card_le_card b
  omega

theorem bound {f : V → ℤ} (h : ∀ i ∈ S, f i ≤ c) : ∑ i ∈ S, f i ≤ num S*c := by
  simpa [num] using sum_le_card_nsmul S f c h
theorem lower {f : V → ℤ} (h : ∀ i ∈ S, c ≤ f i) : num S*c ≤ ∑ i ∈ S, f i := by
  simpa [num] using sum_le_sum h

theorem bit01 (G : SplitGraph V) (u i : V) : bit G u i = 0 ∨ bit G u i = 1 := by
  unfold bit; split <;> simp

theorem degree_lower (s : ClassF G c) (h : i ∈ G.I) : c ≤ deg G G.K i := by
  rw [deg_card]
  exact s.deg _ h
theorem row_upper (s : ClassF G c) (h : u ∈ G.K) : row G G.I u ≤ c+1 := by
  rw [row_card]
  exact s.row _ h

theorem diff_upper (s : ClassF G c) (hu : u ∈ G.K) (hv : v ∈ G.K) :
    ∑ i ∈ G.I, diff G u v i ≤ c := by
  let Z := (G.R u \ G.R v) ∪ (G.R v \ G.R u)
  have eq : Z = G.I.filter (fun i => G.edge i u ≠ G.edge i v) := by
    ext i
    simp only [Z,SplitGraph.R,mem_union,mem_sdiff,mem_filter]
    cases G.edge i u <;> cases G.edge i v <;> simp
  apply le_trans _ (s.dist u hu v hv)
  change _ ≤ num Z
  rw [eq,num,← sum_boole]
  apply sum_le_sum
  intro i _
  unfold diff bit
  cases G.edge i u <;> cases G.edge i v <;> decide

theorem diff_self (G : SplitGraph V) (u i : V) : diff G u u i = 0 := by
  unfold diff; rcases bit01 G u i with h|h <;> rw [h] <;> decide

theorem sum_rows (G : SplitGraph V) (A S : Finset V) :
    ∑ i ∈ S, deg G A i = ∑ u ∈ A, row G S u := sum_comm

theorem incidence_bound (s : ClassF G c) (sub : S ⊆ G.I) :
    c*num S ≤ ∑ v ∈ G.K, row G S v := by
  rw [← sum_rows,mul_comm]
  exact lower fun i m => degree_lower s (sub m)

theorem pair_count (G : SplitGraph V) (A B S : Finset V) :
    ∑ u ∈ A, ∑ v ∈ B, ∑ i ∈ S, diff G u v i =
      ∑ i ∈ S, (num B * deg G A i + num A * deg G B i - 2*deg G A i*deg G B i) := by
  simp_rw [sum_comm (s:=B) (t:=S)]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [diff,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul,deg,num]

theorem plot_sum (s : ClassF G c) :
    2 * ∑ i ∈ G.I, deg G G.K i * (num G.K-deg G G.K i) ≤
    c*num G.K*(num G.K-1) := by
  have h : ∀ u ∈ G.K, (∑ v ∈ G.K, ∑ i ∈ G.I, diff G u v i) ≤ (num G.K-1)*c := by
    intro u hu
    rw [← add_sum_erase _ _ hu]
    have b := bound (S:=G.K.erase u) (f:=fun v => ∑ i ∈ G.I, diff G u v i)
      (fun v hv => diff_upper s hu (mem_erase.mp hv).2)
    have n := card_pos.mpr (show G.K.Nonempty from ⟨u,hu⟩)
    rw [show num (G.K.erase u) = num G.K-1 by unfold num; rw [card_erase_of_mem hu]; omega] at b
    simpa [diff_self] using b
  have z := bound h
  rw [pair_count] at z
  rw [mul_sum,show c*num G.K*(num G.K-1)=num G.K*((num G.K-1)*c) by ring]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) z
  intro i _
  ring

def loss (G : SplitGraph V) (c : ℤ) := max 0 (c-(num G.K-num G.I)-1)

theorem excess_sum (s : ClassF G c) (sub : S ⊆ G.I) :
    (∑ i ∈ S, (deg G G.K i-c)) ≤ num G.K+c*(num G.K-num G.I) := by
  have le := sum_le_sum_of_subset_of_nonneg sub (f:=fun i => deg G G.K i-c)
    (fun i hi _ => sub_nonneg.mpr (degree_lower s hi))
  refine le.trans ?_
  rw [sum_sub_distrib,sum_rows,sum_const,nsmul_eq_mul]
  have h := bound (fun u hu => row_upper s hu)
  unfold num at *
  linarith

theorem degree_est (s : ClassF G c)
    (du : ∀ i ∈ G.I, deg G G.K i ≤ num G.I-1) (hi : i ∈ G.I) :
    c*(num G.K-c)-loss G c*(deg G G.K i-c) ≤ deg G G.K i*(num G.K-deg G G.K i) := by
  have a := du i hi
  have b := degree_lower s hi
  have l : c-(num G.K-num G.I)-1 ≤ loss G c := le_max_right _ _
  linarith only [mul_nonneg (sub_nonneg.mpr b)
    (show 0 ≤ num G.K-c-deg G G.K i+loss G c by omega)]

theorem plot (s : ClassF G c) (du : ∀ i ∈ G.I, deg G G.K i ≤ num G.I-1) :
    2*num G.I*c*(num G.K-c)-2*loss G c*(num G.K+c*(num G.K-num G.I))
      ≤ c*num G.K*(num G.K-1) := by
  have a := sum_le_sum (fun i hi => degree_est s du hi)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at a
  have b := mul_le_mul_of_nonneg_left (excess_sum s (Subset.refl G.I))
    (show 0 ≤ loss G c from le_max_left _ _)
  change num G.I * _ - _ ≤ _ at a
  linarith only [a,b,plot_sum s]

structure Cut (G : SplitGraph V) (A B Q : Finset V) : Prop where
  ak : A ⊆ G.K
  bk : B = G.K \ A
  qi : Q ⊆ G.I
  zero : ∀ i ∈ Q, ∀ v ∈ A, bit G v i = 0

theorem Cut.bsub (d : Cut G A B Q) : B ⊆ G.K := d.bk ▸ sdiff_subset
theorem Cut.split (d : Cut G A B Q) (i : V) :
    deg G B i + deg G A i = deg G G.K i := by rw [d.bk]; exact sum_sdiff d.ak
theorem Cut.onQ (d : Cut G A B Q) (h : i ∈ Q) :
    deg G A i = 0 ∧ deg G B i = deg G G.K i := by
  have a : deg G A i = 0 := sum_eq_zero fun v hv => d.zero i h v hv
  exact ⟨a,by simpa [a] using d.split i⟩

def sep (G : SplitGraph V) (A B : Finset V) (i : V) :=
  num A * deg G B i + num B * deg G A i - 2*deg G B i*deg G A i

theorem cross (s : ClassF G c) (du : ∀ i ∈ G.I, deg G G.K i ≤ num G.I-1)
    (d : Cut G A B Q) :
    (num G.I-num Q)*(4*c*(num G.K-c)-(num A-num B)^2) ≤
    4*loss G c*(num G.K+c*(num G.K-num G.I))+8*c*num A*(num B-num Q) := by
  have an : 0 ≤ num A := by unfold num; omega
  have all : (∑ i ∈ G.I, sep G A B i) ≤ num B*(num A*c) := by
    unfold sep
    rw [← pair_count]
    exact bound fun u hu => bound fun v hv => diff_upper s (d.bsub hu) (d.ak hv)
  have q := lower (S:=Q) (f:=sep G A B) (c:=num A*c) (by
    intro i h
    unfold sep
    rw [(d.onQ h).1,(d.onQ h).2]
    simpa using mul_le_mul_of_nonneg_left (degree_lower s (d.qi h)) an)
  have w : num G.K = num B + num A := by rw [d.bk,num_sub d.ak]; omega
  have point : ∀ i ∈ G.I \ Q,
      4*c*(num G.K-c)-(num A-num B)^2 - 4*loss G c*(deg G G.K i-c) ≤ 8*sep G A B i := by
    intro i hi
    have z := degree_est s du (mem_sdiff.mp hi).1
    have sq := sq_nonneg (2*deg G B i-2*deg G A i+num A-num B)
    unfold sep
    rw [w,← d.split i] at z ⊢
    linarith only [sq,z]
  have a := sum_le_sum point
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at a
  rw [show ((G.I \ Q).card : ℤ) = num G.I-num Q from num_sub d.qi] at a
  have b := mul_le_mul_of_nonneg_left (excess_sum s (show G.I \ Q ⊆ G.I from sdiff_subset))
    (show 0 ≤ 4*loss G c from mul_nonneg (by decide) (le_max_left _ _))
  linarith only [a,b,all,q,sum_sdiff (f:=sep G A B) d.qi]

theorem rows (s : ClassF G c) (d : Cut G A B Q) :
    num B*c*num G.I ≤ num B*((c+1)*num B+num A)+2*c*num A*(num B-num Q) := by
  have qr : num Q*c ≤ ∑ u ∈ B, row G Q u := by
    rw [← sum_rows]
    exact lower fun i hi => by rw [(d.onQ hi).2]; exact degree_lower s (d.qi hi)
  have sharp : ∀ v ∈ A, num B * row G G.I v ≤ num B+2*c*(num B-num Q) := by
    intro v hv
    have pair : ∀ u ∈ B, row G G.I v + 2*row G Q u ≤ 2*c+1 := by
      intro u hu
      have p := sum_le_sum (s:=G.I)
        (f:=fun i => bit G v i + 2*(if i ∈ Q then bit G u i else 0))
        (g:=fun i => bit G u i + diff G u v i) (by
          intro i _
          unfold diff
          by_cases h : i ∈ Q
          · rw [if_pos h,d.zero i h v hv]; linarith
          · rw [if_neg h]
            rcases bit01 G u i with e|e <;> rcases bit01 G v i with f|f <;>
              rw [e,f] <;> decide)
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,
        filter_mem_eq_inter,inter_eq_right.mpr d.qi] at p
      have q := row_upper s (d.bsub hu)
      unfold row at *
      linarith only [q,p,diff_upper s (d.bsub hu) (d.ak hv)]
    have hh := bound pair
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hh
    change num B * _ + _ ≤ _ at hh
    linarith only [qr,hh]
  have q := bound sharp
  rw [← mul_sum] at q
  have b := bound (S:=B) (f:=row G G.I) (c:=c+1) (fun u hu => row_upper s (d.bsub hu))
  have t := incidence_bound s (Subset.refl G.I)
  have eq : (∑ u ∈ B, row G G.I u) + (∑ u ∈ A, row G G.I u) =
      ∑ u ∈ G.K, row G G.I u := by rw [d.bk]; exact sum_sdiff d.ak
  rw [← eq] at t
  have bp : 0 ≤ num B := by unfold num; omega
  linarith only [q,mul_le_mul_of_nonneg_left b bp,mul_le_mul_of_nonneg_left t bp]

theorem restrict_row (sub : S ⊆ G.I) (s : ClassF G c) (hu : u ∈ G.K) :
    row G S u ≤ c+1 := by
  refine le_trans ?_ (row_upper s hu)
  exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by rcases bit01 G u i with h|h <;> omega)

theorem end_bound (s : ClassF G c) (sub : S ⊆ G.I) (ek : E ⊆ G.K)
    {b : ℤ} (ee : ∑ i ∈ S, deg G E i ≤ b) :
    c*num S ≤ (c+1)*(num G.K-num E)+b := by
  have a := bound (S:=G.K \ E) (f:=row G S) (c:=c+1) (fun u h => restrict_row sub s (mem_sdiff.mp h).1)
  rw [num_sub ek] at a
  rw [sum_rows] at ee
  linarith only [incidence_bound s sub, a,ee,sum_sdiff (f:=row G S) ek]

variable {C T : Finset V}

theorem cap_all (s : ClassF G c) (ek : E ⊆ G.K) (ci : C ⊆ G.I) (ti : T ⊆ G.I)
    (ends : ∀ i ∈ G.I, i ∉ T → deg G E i ≤ if i ∈ C then 1 else 0) :
    c*(num G.I-num T) ≤ (c+1)*(num G.K-num E)+num C ∧
    c*num G.I ≤ (c+1)*(num G.K-num E)+num C+num E*num T := by
  have a : (∑ i ∈ G.I \ T, deg G E i) ≤ num C := by
    have b := sum_le_sum (s:=G.I \ T) (f:=deg G E)
      (g:=fun i => if i ∈ C then (1:ℤ) else 0)
      (fun i hi => ends i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
    rw [sum_boole,filter_mem_eq_inter] at b
    exact b.trans (Int.ofNat_le.mpr (card_le_card inter_subset_right))
  have h := end_bound s sdiff_subset ek a
  rw [num_sub ti] at h
  refine ⟨h,?_⟩
  have dd : ∀ i ∈ T, deg G E i ≤ num E := by
    intro i _
    rw [deg_card]
    exact Int.ofNat_le.mpr (card_filter_le _ _)
  rw [add_assoc]
  exact end_bound s (Subset.refl _) ek (by
    linarith only [sum_sdiff (f:=deg G E) ti,a,bound dd])

theorem special_count (s : ClassF G c) (cut : Cut G A B Q)
    (ci : C ⊆ G.I) (dis : ∀ i ∈ Q, i ∉ C)
    (ea : E ⊆ A) (caps : ∀ i ∈ C, deg G E i ≤ 1)
    (bc : num B = c) (vB : v ∈ B) (miss : ∀ i ∈ C, bit G v i = 0)
    {n t r : ℤ} (nq : n=c+1-num Q) (cn : num C=2*n) (ne : 2 ≤ n)
    (mq : 1 ≤ num Q) (ae : num A-num E=n+t-r) :
    r ≤ t := by
  have sees : ∀ i ∈ Q, ∀ u ∈ B, bit G u i = 1 := by
    intro i hi u hu
    have h := degree_lower s (cut.qi hi)
    rw [← (cut.onQ hi).2, deg_card,← bc] at h
    have a := eq_of_subset_of_card_le (filter_subset (fun w => G.edge i w = true) B) (Int.ofNat_le.mp h)
    have e := (mem_filter.mp ((show u ∈ B.filter (fun w => G.edge i w) by rw [a]; exact hu))).2
    simp [bit,e]
  have onB : ∀ u ∈ B, row G C u ≤ n := by
    intro u hu
    have b := sum_le_sum (s:=G.I)
      (f:=fun i => (if i ∈ C then bit G u i else 0) + if i ∈ Q then (1:ℤ) else 0)
      (g:=bit G u) (by
        intro i _
        by_cases h : i ∈ Q
        · simp [h,dis i h,sees i h u hu]
        · rw [if_neg h]
          rcases bit01 G u i with a|a <;> rw [a] <;> split <;> omega)
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ci,
      sum_boole,filter_mem_eq_inter,inter_eq_right.mpr cut.qi] at b
    have a := row_upper s (cut.bsub hu)
    unfold num row at *
    omega
  have onA : ∀ u ∈ A, row G C u ≤ n-1 := by
    intro u hu
    have b := sum_le_sum (s:=G.I)
      (f:=fun i => (if i ∈ C then bit G u i else 0) + if i ∈ Q then (1:ℤ) else 0)
      (g:=diff G u v) (by
        intro i _
        unfold diff
        by_cases h : i ∈ Q
        · simp [h,dis i h,sees i h v vB,cut.zero i h u hu]
        by_cases a : i ∈ C
        · simp [h,a,miss i a]
        rw [if_neg a,if_neg h]
        rcases bit01 G u i with z|z <;> rcases bit01 G v i with w|w <;>
          rw [z,w] <;> decide)
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ci,
      sum_boole,filter_mem_eq_inter,inter_eq_right.mpr cut.qi] at b
    have a := diff_upper s (cut.ak hu) (cut.bsub vB)
    unfold num row at *
    omega
  have bk := bound (S:=B.erase v) (f:=row G C) (c:=n) (fun u h => onB u (mem_erase.mp h).2)
  have pos := card_pos.mpr (show B.Nonempty from ⟨v,vB⟩)
  rw [show num (B.erase v)=c-1 by rw [← bc]; unfold num; rw [card_erase_of_mem vB]; omega] at bk
  have ak := bound (S:=A \ E) (f:=row G C) (c:=n-1) (fun u h => onA u (mem_sdiff.mp h).1)
  rw [num_sub ea,ae] at ak
  have ek := bound caps
  rw [sum_rows,cn] at ek
  have tot := incidence_bound s ci
  rw [cn,← sum_sdiff (f:=row G C) cut.ak,← cut.bk,← add_sum_erase _ _ vB,
    show row G C v=0 from sum_eq_zero miss] at tot
  have l : n*(num Q-1) ≤ (n-1)*(t-r) := by
    linarith only [bk,ak,ek,tot,sum_sdiff (f:=row G C) ea,
      congrArg (fun z : ℤ => n*z) nq]
  by_contra! bad
  linarith only [l,mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ num Q-1 by omega),
    mul_neg_of_pos_of_neg (show 0 < n-1 by omega) (show t-r < 0 by omega)]
end W199.Split
