import W199.Split.Alt
import W199.Split.Theorem
import W199.Split.BalOrbit

namespace W199.Split

open List

variable {V : Type*} [DecidableEq V] {c : ℤ} {G : SplitGraph V}

/-- Lemma 7.4 and Proposition 7.5 (balanced surplus). -/
theorem bal_atrace (hc : 3 ≤ c) (n : Num G c) (km : num G.K = num G.I)
    (sh : ∀ S ⊂ G.I, S.Nonempty →
      S.card + 1 ≤ (G.K.filter fun u => ∃ y ∈ S, G.edge y u = true).card) : ATrace G := by
  by_cases ne : G.I.Nonempty
  swap
  · have hI : G.I = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    have h0 : (G.K.card : ℤ) = 0 := by
      have h := km
      unfold num at h
      rw [h, hI]
      simp
    have hK : G.K = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast h0)
    exact ⟨[], by simp [ground, hI, hK], by simp⟩
  by_contra nt
  obtain ⟨x, xi, hx⟩ := Finset.exists_max_image G.I (fun y => deg G G.K y) ne
  have kne : G.K.Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_pos.mpr ne
    unfold num at km
    omega
  have cls := dropN n kne sh xi
  obtain ⟨l, lp, lc, le⟩ := split_class hc cls
  have ch : IsChain (Link G) l := lc
  obtain ⟨D, F, g, f, _⟩ := parse ch le
  have leg : Legal G x (D :: F) :=
    ⟨g, by rw [f]; exact (Perm.cons _ lp).trans (drop_perm xi)⟩
  obtain ⟨D', h⟩ := single_block km leg
  rw [h] at leg
  exact bal_false hc n km sh nt leg hx

end W199.Split

open W199.Split in
#print axioms bal_atrace
