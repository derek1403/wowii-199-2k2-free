import W199.Split.Ends
import W199.Split.Initial
import W199.Split.Numeric

/-!
# The rotation forest of a minimal counterexample (Sections 4–6)

`Data` packages a minimal counterexample together with a maximum-degree point `x`, a
legal forest `F ++ P` with protected part `P` and an optimal outside part `F`.
-/

namespace W199.Split

open List

variable {V : Type*} [DecidableEq V] {c : ℤ} {G : SplitGraph V} {x : V} {F P : List (Block V)}

structure Data (c : ℤ) (G : SplitGraph V) (x : V) (F P : List (Block V)) : Prop where
  mi : Minimal c G
  xi : x ∈ G.I
  xmax : ∀ y ∈ G.I, deg G G.K y ≤ deg G G.K x
  old : Legal G x (F ++ P)
  pr : Protected G x P
  opt : Optimal G F

theorem data_exists (mi : Minimal c G) (ne : G.I.Nonempty) : ∃ x F P, Data c G x F P := by
  obtain ⟨x, xi, hx⟩ := Finset.exists_max_image G.I (fun y => deg G G.K y) ne
  obtain ⟨F, P, old, pr, opt⟩ := extremal mi xi
  exact ⟨x, F, P, mi, xi, hx, old, pr, opt⟩

end W199.Split
