import W199.Split.Numeric

/-!
# Proposition 6.4: the range `c ≥ 32`

Pure integer inequality reasoning on the conditions collected in `Tuple`.
Notation: `a = k - 2c`, `e = k - p`, `j = p - c`, `v = p - q`, `g = e - s`,
`u = g - v`; for `a < 0` we put `d = -a`, so that `L = c - e = d + j`.
-/

namespace W199

namespace Large

theorem cancel {x y z : ℤ} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y :=
  le_of_mul_le_mul_left h hz

/-! ## Nonnegative `a` -/

/-- `j ≤ a / 4`. -/
theorem nn_j4 {a e j : ℤ} (ha : 0 ≤ a) (hae : a ≤ e) (he : 0 < e)
    (h4 : 4 * e * j ≤ a ^ 2) : 4 * j ≤ a := by
  apply cancel he
  linarith [mul_nonneg ha (sub_nonneg.mpr hae)]

/-- Cap bound combined with (6): `(c + a)(c - 2) v ≤ c³`. -/
theorem nn_v {c a s j v : ℤ} (hc : 32 ≤ c) (ha : 0 ≤ a) (hj : 0 ≤ j)
    (h6 : (2 * c + a - 2 * s) * (c + a) ≤ (2 * c + a) * (c - 1))
    (hcap : c * (c + j) + (c - 2) * v ≤ (c + 1) * (2 * c + a - 2 * s)) :
    (c + a) * (c - 2) * v ≤ c ^ 3 := by
  have h1 := mul_le_mul_of_nonneg_left hcap (by linarith : (0:ℤ) ≤ c + a)
  have h2 := mul_le_mul_of_nonneg_left h6 (by linarith : (0:ℤ) ≤ c + 1)
  have h3 : 0 ≤ c * j * (c + a) :=
    mul_nonneg (mul_nonneg (by linarith) hj) (by linarith)
  linarith [h1, h2, h3]

/-- `a ≥ 4c` is impossible. -/
theorem nn_a_lt {c a s e j v : ℤ} (hc : 32 ≤ c) (ha : 4 * c ≤ a) (hj : 0 ≤ j)
    (hj4 : 4 * j ≤ a) (hej : e + j = c + a) (hes : 2 * s ≤ e) (hv : 0 ≤ v)
    (hV : (c + a) * (c - 2) * v ≤ c ^ 3)
    (hrows : c * (c + j) * (e - s) ≤ (c + j) * (2 * c + a) + 2 * c * e * v) : False := by
  have hc0 : (0:ℤ) < c := by linarith
  have h5 : 5 * ((c - 2) * v) ≤ c ^ 2 := by
    apply cancel hc0
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ a - 4 * c)
      (mul_nonneg (by linarith : (0:ℤ) ≤ c - 2) hv)]
  have he : 0 < e := by linarith
  have hp : 0 < c + j := by linarith
  have hA : c * (c + j) ≤ 3 * (c + j) + 4 * c * v := by
    apply cancel he
    linarith [mul_nonneg (mul_nonneg hc0.le hp.le) (by linarith : (0:ℤ) ≤ 2 * (e - s) - e),
      mul_nonneg hp.le (by linarith : (0:ℤ) ≤ 3 * e - 2 * (2 * c + a))]
  have h3 : c - 3 ≤ 4 * v := by
    apply cancel hc0
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ c - 3) hj]
  linarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℤ) ≤ c - 2),
    mul_nonneg (by linarith : (0:ℤ) ≤ c - 32) hc0.le]

/-- From (4) with `L = 0`: `2 c² u ≤ v a²` when `a ≤ 4c`. -/
theorem nn_uv {c a e j v u : ℤ} (hc : 32 ≤ c) (ha : 0 ≤ a) (ha4 : a ≤ 4 * c) (hae : a ≤ e)
    (hce : c ≤ e) (hj : 0 ≤ j) (hej : e + j = c + a) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hcross : (2 * v + u) * (4 * e * j - a ^ 2) + 4 * c * e * u ≤ 0) :
    2 * c ^ 2 * u ≤ v * a ^ 2 := by
  obtain rfl : j = c + a - e := by linarith
  have he : 0 < e := by linarith
  have hq : a * a ≤ e * (c + a) := mul_le_mul hae (by linarith) ha (by linarith)
  have hq' : (0:ℤ) ≤ 4 * (e * (c + a)) - a * a := by
    linarith [mul_nonneg he.le (by linarith : (0:ℤ) ≤ c + a)]
  have hB1 : (a ^ 2 - 4 * e * (c + a - e)) * (c + a) ≤ a ^ 2 * e := by
    linarith [mul_nonneg hj hq']
  have hB2 : 4 * c * u * (c + a) ≤ (2 * v + u) * a ^ 2 := by
    apply cancel he
    have h1 := mul_le_mul_of_nonneg_right hcross (by linarith : (0:ℤ) ≤ c + a)
    have h2 := mul_le_mul_of_nonneg_left hB1 (by linarith : (0:ℤ) ≤ 2 * v + u)
    linarith [h1, h2]
  linarith [mul_nonneg (mul_nonneg hu ha) (by linarith : (0:ℤ) ≤ 4 * c - a)]

/-- First bound on `a`. -/
theorem nn_a19 {c a s v u : ℤ} (hc : 32 ≤ c) (ha : 0 ≤ a) (ha4 : a ≤ 4 * c)
    (h6 : (2 * c + a - 2 * s) * (c + a) ≤ (2 * c + a) * (c - 1))
    (hV : (c + a) * (c - 2) * v ≤ c ^ 3) (hU : 2 * c ^ 2 * u ≤ v * a ^ 2)
    (hsu : s - u ≤ 4) : a ≤ 19 := by
  have hc0 : (0:ℤ) < c := by linarith
  have hpos : 0 < (c + a) * (c - 2) := mul_pos (by linarith) (by linarith)
  have hB5 : 2 * u * (c + a) * (c - 2) ≤ a ^ 2 * c := by
    apply cancel (pow_pos hc0 2)
    have h1 := mul_le_mul_of_nonneg_left hU hpos.le
    have h2 := mul_le_mul_of_nonneg_right hV (sq_nonneg a)
    linarith [h1, h2]
  have hB6 : 75 * u ≤ 32 * a := by
    by_contra h
    have h' : 32 * a + 1 ≤ 75 * u := by omega
    have hQ : 0 ≤ 64 * ((c + a) * (c - 2)) - 75 * (a * c) := by
      linarith [mul_nonneg hc0.le (by linarith : (0:ℤ) ≤ 4 * c - a),
        mul_nonneg hc0.le (by linarith : (0:ℤ) ≤ c - 32)]
    linarith [mul_nonneg ha hQ, mul_le_mul_of_nonneg_right h' hpos.le]
  have hB7 : 3 * a + 3 ≤ 5 * s := by
    by_contra h
    have h' : 5 * s ≤ 3 * a + 2 := by omega
    linarith [mul_le_mul_of_nonneg_right h' (by linarith : (0:ℤ) ≤ c + a),
      mul_nonneg ha (by linarith : (0:ℤ) ≤ 4 * c - a)]
  omega

/-- Endgame for `0 ≤ a ≤ 19`. -/
theorem nn_fin {c a s e j v u : ℤ} (hc : 32 ≤ c) (ha : 0 ≤ a) (ha19 : a ≤ 19) (hce : c ≤ e)
    (hj : 0 ≤ j) (hs : 0 ≤ s) (hv : 0 ≤ v) (hu : 0 ≤ u) (hg : e - s = v + u)
    (h4 : 4 * e * j ≤ a ^ 2)
    (h6 : (2 * c + a - 2 * s) * (c + a) ≤ (2 * c + a) * (c - 1)) (hsu : s - u ≤ 4)
    (hcross : (2 * v + u) * (4 * e * j - a ^ 2) + 4 * c * e * u ≤ 0) : j = 0 ∧ u = 0 := by
  have he : 0 < e := by linarith
  have hcu : 2 * c * u ≤ a ^ 2 := by
    apply cancel he
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ 2 * v + u) (mul_nonneg he.le hj),
      mul_nonneg (by linarith : (0:ℤ) ≤ 2 * e - (2 * v + u)) (sq_nonneg a)]
  have h64 : 64 * u ≤ a ^ 2 := by
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ c - 32) hu]
  have h14 : 11 * a + 11 ≤ 14 * s := by
    by_contra h
    have h' : 14 * s ≤ 11 * a + 10 := by omega
    linarith [mul_le_mul_of_nonneg_right h' (by linarith : (0:ℤ) ≤ c + a),
      mul_nonneg ha (by linarith : (0:ℤ) ≤ 19 - a),
      mul_nonneg ha (by linarith : (0:ℤ) ≤ c - 32)]
  have ha4 : a ≤ 4 := by
    by_contra h
    have h' : 5 ≤ a := by omega
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ a - 5) (by linarith : (0:ℤ) ≤ 19 - a)]
  have ha16 : a ^ 2 ≤ 16 := by
    linarith [mul_nonneg ha (by linarith : (0:ℤ) ≤ 4 - a)]
  have hu0 : u = 0 := by linarith
  have hj0 : j = 0 := by
    have : j ≤ 0 := by
      by_contra h
      have h' : 1 ≤ j := by omega
      linarith [mul_nonneg (by linarith : (0:ℤ) ≤ e - 32) (by linarith : (0:ℤ) ≤ j - 1)]
    omega
  exact ⟨hj0, hu0⟩

theorem nonneg_case {c a s e j v u : ℤ} (hc : 32 ≤ c) (ha : 0 ≤ a) (hs1 : 1 ≤ s)
    (has : a ≤ 2 * s) (hj : 0 ≤ j) (hej : e + j = c + a) (hes : 2 * s ≤ e) (hce : c ≤ e)
    (h4 : 4 * e * j ≤ a ^ 2)
    (h6 : (2 * c + a - 2 * s) * (c + a) ≤ (2 * c + a) * (c - 1))
    (hv : 1 ≤ v) (hu : 0 ≤ u) (hg : e - s = v + u)
    (hcap : c * (c + j) + (c - 2) * v ≤ (c + 1) * (2 * c + a - 2 * s))
    (hrows : c * (c + j) * (e - s) ≤ (c + j) * (2 * c + a) + 2 * c * e * v)
    (hsu : s - u ≤ 4)
    (hcross : (2 * v + u) * (4 * e * j - a ^ 2) + 4 * c * e * u ≤ 0) : j = 0 ∧ u = 0 := by
  have he : 0 < e := by linarith
  have hj4 := nn_j4 ha (by linarith) he h4
  have hV := nn_v hc ha hj h6 hcap
  have ha4 : a ≤ 4 * c := by
    by_contra h
    exact nn_a_lt hc (by omega) hj hj4 hej hes (by linarith) hV hrows
  have hU := nn_uv hc ha ha4 (by linarith) hce hj hej (by linarith) hu hcross
  have ha19 := nn_a19 hc ha ha4 h6 hV hU hsu
  exact nn_fin hc ha ha19 hce hj (by linarith) (by linarith) hu hg h4 h6 hsu hcross

/-! ## Negative `a` (`d = -a`, `L = d + j`) -/

/-- The case `L ≤ e`. -/
theorem neg_A {c d s e j g u : ℤ} (hc : 32 ≤ c) (hd : 1 ≤ d) (hds : d ≤ s) (hes : 2 * s ≤ e)
    (hj : 0 ≤ j) (hej : e + j + d = c) (hg : g = e - s) (hu : 0 ≤ u) (hug : u + 1 ≤ g)
    (hsu : s - u ≤ 4) (hm : d + s + 3 ≤ c) (hL : d + j ≤ e)
    (h7a : (2 * g - u) * (4 * j * (e - d - j) - d ^ 2) + 4 * c * e * u ≤ 0)
    (h7b : 4 * (d + j) * (c * g - (c + j)) + 4 * c * e * u ≤ (2 * g - u) * (4 * e * d + d ^ 2)) :
    j = 0 ∧ u = 0 := by
  have he : 0 < e := by linarith
  have hcu : 2 * c * u ≤ d ^ 2 := by
    apply cancel he
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ 2 * g - u)
        (mul_nonneg hj (by linarith : (0:ℤ) ≤ e - d - j)),
      mul_nonneg (by linarith : (0:ℤ) ≤ 2 * e - (2 * g - u)) (sq_nonneg d)]
  have h4u : 4 * u ≤ d := by
    apply cancel (by linarith : (0:ℤ) < d)
    linarith [mul_nonneg hu (by linarith : (0:ℤ) ≤ c - 2 * d)]
  have hs5 : s ≤ 5 := by omega
  have hd5 : d ≤ 5 := by omega
  have hd25 : d ^ 2 ≤ 25 := by
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ 5 - d) (by linarith : (0:ℤ) ≤ 5 + d)]
  have hu0 : u = 0 := by
    linarith [mul_nonneg hu (by linarith : (0:ℤ) ≤ c - 32)]
  subst hu0
  refine ⟨?_, rfl⟩
  by_contra hj0
  have hj1 : 1 ≤ j := by omega
  have hg0 : 0 < g := by linarith
  have hX : 4 * j * (e - d - j) ≤ d ^ 2 := by
    by_contra h
    have h' := not_le.mp h
    linarith [mul_pos hg0 (sub_pos.mpr h')]
  have he6 : e - d - j ≤ 6 := by
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ j - 1) (by linarith : (0:ℤ) ≤ e - d - j)]
  subst hej
  have hL13 : 13 ≤ d + j := by linarith
  have hp8 : (e + j + d) + j ≤ 8 * g := by linarith
  have hY : 2 * ((d + j) * ((e + j + d) - 8)) ≤ 20 * e + 25 := by
    apply cancel hg0
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ d + j)
        (by linarith : (0:ℤ) ≤ 8 * g - ((e + j + d) + j)),
      mul_nonneg (mul_nonneg hg0.le he.le) (by linarith : (0:ℤ) ≤ 5 - d),
      mul_nonneg hg0.le (by linarith : (0:ℤ) ≤ 25 - d ^ 2)]
  linarith [mul_nonneg (by linarith : (0:ℤ) ≤ d + j - 13)
    (by linarith : (0:ℤ) ≤ (e + j + d) - 18)]

/-- The case `L > e` is impossible. -/
theorem neg_B {c d s e j g u : ℤ} (hc : 32 ≤ c) (hd : 1 ≤ d) (hds : d ≤ s) (hes : 2 * s ≤ e)
    (hej : e + j + d = c) (hg : g = e - s) (hg2 : 2 ≤ g) (hu : 0 ≤ u)
    (hug : u + 1 ≤ g) (hL : e + 1 ≤ d + j)
    (h7b : 4 * (d + j) * (c * g - (c + j)) + 4 * c * e * u ≤ (2 * g - u) * (4 * e * d + d ^ 2)) :
    False := by
  have he : 0 < e := by linarith
  have hd0 : (0:ℤ) ≤ d := by linarith
  subst hej
  have hc0 : (0:ℤ) < e + j + d := by linarith
  have hed : (0:ℤ) ≤ 4 * e * d + d ^ 2 := by
    linarith [mul_nonneg he.le hd0, sq_nonneg d]
  have hB0 : 2 * ((d + j) * ((e + j + d) * (g - 2) + e + d)) ≤ g * (d * (4 * e + d)) := by
    linarith [mul_nonneg hu hed, mul_nonneg (mul_nonneg hc0.le he.le) hu]
  have hT : 0 ≤ (e + j + d) * (g - 2) + e + d := by
    have := mul_nonneg hc0.le (by linarith : (0:ℤ) ≤ g - 2)
    linarith
  have hB1 : 4 * ((e + j + d) * (g - 2) + e + d) ≤ 9 * (g * d) := by
    apply cancel he
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ d + j - e) hT,
      mul_nonneg (mul_nonneg (by linarith : (0:ℤ) ≤ g) hd0) (by linarith : (0:ℤ) ≤ e - 2 * d)]
  have hc4 : 4 * d + 1 ≤ e + j + d := by linarith
  have hg4 : g ≤ 4 := by
    by_contra h
    have h' : 5 ≤ g := by omega
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ g) (by linarith : (0:ℤ) ≤ (e + j + d) - 4 * d),
      mul_pos hc0 (by linarith : (0:ℤ) < 7 * g - 32)]
  have hd4 : d ≤ 4 := by linarith
  have hg2' : g = 2 := by
    by_contra h
    have h' : 3 ≤ g := by omega
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ g) (by linarith : (0:ℤ) ≤ 4 - d),
      mul_nonneg (by linarith : (0:ℤ) ≤ (e + j + d) - 32) (by linarith : (0:ℤ) ≤ g - 2)]
  subst hg2'
  have hd2 : d ≤ 2 := by linarith
  have he4 : e ≤ 4 := by linarith
  linarith [mul_nonneg (by linarith : (0:ℤ) ≤ d + j - 28) (by linarith : (0:ℤ) ≤ e + d),
    mul_nonneg he.le (by linarith : (0:ℤ) ≤ 2 - d),
    mul_nonneg hd0 (by linarith : (0:ℤ) ≤ 2 - d)]

theorem neg_case {c d s e j g u E : ℤ} (hc : 32 ≤ c) (hd : 1 ≤ d) (hds : d ≤ s)
    (hes : 2 * s ≤ e) (hj : 0 ≤ j) (hej : e + j + d = c) (hg : g = e - s) (hg2 : 2 ≤ g)
    (hu : 0 ≤ u) (hug : u + 1 ≤ g) (hsu : s - u ≤ 4) (hm : d + s + 3 ≤ c)
    (hE1 : E ≤ (c + j) - c * g + e * (2 * g - u)) (hE3 : E ≤ (2 * g - u) * j)
    (hE4 : (2 * g - u) * (4 * e * j - d ^ 2) + 4 * c * e * u ≤ 4 * (d + j) * E) :
    j = 0 ∧ u = 0 := by
  have hL0 : 0 ≤ d + j := by linarith
  have h7a : (2 * g - u) * (4 * j * (e - d - j) - d ^ 2) + 4 * c * e * u ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left hE3 hL0]
  have h7b : 4 * (d + j) * (c * g - (c + j)) + 4 * c * e * u
      ≤ (2 * g - u) * (4 * e * d + d ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hE1 hL0]
  by_cases hL : d + j ≤ e
  · exact neg_A hc hd hds hes hj hej hg hu hug hsu hm hL h7a h7b
  · exact (neg_B hc hd hds hes hej hg hg2 hu hug (by omega) h7b).elim

end Large

/-- Proposition 6.4: the range `c ≥ 32`. -/
theorem tuple_large' {c k s p q : ℤ} (hc : 32 ≤ c) (T : Tuple c k s p q) :
    p = c ∧ (k - p - s) - (p - q) = 0 := by
  obtain ⟨E, _, hE1, _, hE3, hE4⟩ := T.cross
  have hpc := T.pc
  have hpD := T.pD
  have hqp := T.qp
  have hsu := T.su (by linarith)
  by_cases ha : 0 ≤ k - 2 * c
  · obtain ⟨hce, h4, h6⟩ := T.apos ha
    rw [max_eq_left (by linarith : c - (k - p) ≤ 0)] at hE4
    have h := Large.nonneg_case (c := c) (a := k - 2 * c) (s := s) (e := k - p) (j := p - c)
      (v := p - q) (u := (k - p - s) - (p - q)) hc ha T.s1 T.ahi (by linarith) (by ring)
      (by linarith) hce h4 (by linarith) (by linarith) T.u0 (by ring)
      (by linarith [T.cap]) (by linarith [T.rows]) hsu (by linarith)
    exact ⟨by linarith [h.1], h.2⟩
  · have ha' : k - 2 * c < 0 := not_le.mp ha
    rw [max_eq_right (by linarith : 0 ≤ c - (k - p))] at hE4
    have h := Large.neg_case (c := c) (d := 2 * c - k) (s := s) (e := k - p) (j := p - c)
      (g := k - p - s) (u := (k - p - s) - (p - q)) (E := E) hc (by linarith)
      (by linarith [T.alo]) (by linarith) (by linarith) (by ring) (by ring) T.g2 T.u0
      (by linarith) hsu (by linarith [T.m3]) (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith [h.1], h.2⟩

end W199

#print axioms W199.tuple_large'
