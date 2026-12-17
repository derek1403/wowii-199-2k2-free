import W199.Split.BalClosure

/-!
# Balanced surplus: the rotation orbit of a single path and the final count

Lemma 7.4 and the second half of the proof of Proposition 7.5.
-/

namespace W199.Split

open Finset

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V : Type*} [DecidableEq V] {c : ℤ} {G : SplitGraph V} {x : V} {F P : List (Block V)}

/-- The forest counts for one outside block and no protected block. -/
theorem counts01 (old : Legal G x (F ++ P)) (pr : Protected G x P) (nt : ¬KTrace G)
    (hF : F.length = 1) (hP : P.length = 0) :
    num (layer G F 1) = 2 * (num G.K - num (outer G F) - num (layer G F 0) + 1) ∧
    num G.I = num (layer G F 0) +
      2 * (num G.K - num (outer G F) - num (layer G F 0) + 1) + num (layer G F 2) ∧
    num (outer G F) =
      (num G.K - num (outer G F) - num (layer G F 0) + 1) + num (layer G F 2) + 1 := by
  have cts := counts old pr nt
  dsimp only at cts
  rw [← layer_num, ← layer_num, ← layer_num, ← outer_num, hF, hP] at cts
  obtain ⟨_, fr, cn, mc, ec⟩ := cts
  unfold num at *
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Lemma 7.4 and Proposition 7.5 for a given alternating path off a maximum-degree point. -/
theorem bal_false (hc : 3 ≤ c) (s : Num G c) (km : num G.K = num G.I)
    (sh : ∀ S ⊂ G.I, S.Nonempty →
      S.card + 1 ≤ (G.K.filter fun u => ∃ y ∈ S, G.edge y u = true).card)
    (nt : ¬ATrace G) {D : Block V} (old : Legal G x [D])
    (xmax : ∀ y ∈ G.I, deg G G.K y ≤ deg G G.K x) : False := by
  have ntK := no_ktrace km
  have pr : Protected G x [] := bal_protected km nt
  have old' : Legal G x ([D] ++ []) := old
  have ct := cut_data old' pr ntK
  have qi := x_layer old' pr ntK
  obtain ⟨cn, mc, ec⟩ := counts01 old' pr ntK rfl rfl
  have pk := num_sub ct.ak
  have xi : x ∈ G.I := ct.qi qi
  have kc := num_ge s xi
  have len : D.vs.length + 1 = G.K.card + G.I.card := by
    have h := old.2.length_eq
    simp [flat, ground] at h
    omega
  have all : ∀ B ∈ [D], single B = 0 := by
    intro B hB
    rw [List.mem_singleton] at hB
    rw [hB]
    unfold single
    rw [if_neg]
    unfold num at km kc
    omega
  have ee := end_card old' pr ntK all
  have ea : num (endRows G [D]) ≤ num (outer G [D]) :=
    Int.ofNat_le.mpr (card_le_card end_sub)
  have ee2 : num (endRows G [D]) = 2 := by rw [ee]; simp
  have t0 : 0 ≤ num (layer G [D] 2) := by unfold num; omega
  have n0 : 0 ≤ num (layer G [D] 1) := by unfold num; omega
  have q1 : 1 ≤ num (layer G [D] 0) := by
    have a := card_pos.mpr (show (layer G [D] 0).Nonempty from ⟨_, qi⟩)
    unfold num; omega
  have qp : num (layer G [D] 0) + 1 ≤ num (G.K \ outer G [D]) := by
    by_cases hQ : layer G [D] 0 = G.I
    · have : num (layer G [D] 0) = num G.I := by rw [hQ]
      omega
    · have h := (sh (layer G [D] 0) (Finset.ssubset_iff_subset_ne.mpr ⟨ct.qi, hQ⟩) ⟨x, qi⟩).trans
        (card_le_card (fun u hu => by
          obtain ⟨uk, y, yq, e⟩ := mem_filter.mp hu
          exact base_neighbors ct yq (mem_filter.mpr ⟨uk, e⟩)))
      unfold num; omega
  have dmax : ∀ i ∈ G.I, deg G G.K i ≤ num (G.K \ outer G [D]) := by
    intro i hi
    refine (xmax i hi).trans ?_
    rw [← (ct.onQ qi).2]
    exact b_deg_le_num _ _ _
  have cp : c ≤ num (G.K \ outer G [D]) := (b_degN s xi).trans (dmax x xi)
  have du : ∀ i ∈ G.I, deg G G.K i ≤ num G.K - 1 :=
    fun i hi => (dmax i hi).trans (by omega)
  have k2c := upperN s hc km (by omega) du
  have d1 := bal_delta hc s km sh ⟨x, xi⟩ nt
  have X1 := excess1N s ct
  have X4 := crossN s ct dmax
  rw [← km] at X1 X4
  exact bal_numeric (k := num G.K) (e := num (outer G [D])) (p := num (G.K \ outer G [D]))
    (q := num (layer G [D] 0)) (t := num (layer G [D] 2)) hc pk (by omega) (by omega)
    t0 q1 qp cp k2c d1 X1 X4

end W199.Split
