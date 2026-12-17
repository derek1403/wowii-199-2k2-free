import W199.Split.Forest
import W199.Split.Large
import W199.Split.Finite
import W199.Split.Tuple
import W199.Split.Closure
import W199.Split.Except
import W199.Split.ALower
import W199.Split.BaseRange

/-!
# Theorem 4.1 in the split-graph setting

Assembly of Sections 4–6 of the paper.
-/

namespace W199.Split

variable {V : Type*} [DecidableEq V] {c : ℤ} {G : SplitGraph V} {x : V} {F P : List (Block V)}

theorem minimal_false (hc : 3 ≤ c) (mi : Minimal c G) : False := by
  have hm := base_range' hc mi
  have ne : G.I.Nonempty := by
    apply Finset.card_pos.1
    unfold num at hm
    omega
  obtain ⟨x, F, P, d⟩ := data_exists mi ne
  have T := tuple_of_data' hc d hm (a_lower' hc mi hm)
  have h := if h31 : c ≤ 31 then tuple_small' hc h31 T else tuple_large' (by omega) T
  exact exceptional_false' hc d hm h.1 h.2

/-- **Theorem 4.1.** -/
theorem split_class {c : ℤ} (hc : 3 ≤ c) {G : SplitGraph V} (s : ClassF G c) : KTrace G := by
  by_contra nt
  have key : ∀ n : ℕ, ∀ J : SplitGraph V, J.K.card + J.I.card = n → ClassF J c → KTrace J := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro J hn sJ
      by_contra ntJ
      exact minimal_false hc (G := J)
        ⟨sJ, ntJ, fun J' s' lt => ih _ (hn ▸ lt) J' rfl s'⟩
  exact nt (key _ G rfl s)

end W199.Split
