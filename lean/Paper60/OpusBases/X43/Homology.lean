import Paper60.OpusBases.X43.QuarticCert

/-! # Linear maps preserving the plane quartic of X₀(43)

Let `F = z⁴ + z²·q₂(x, y) + q₄(x, y)` (`Fq`, `Fq_eq`) and let `A ∈ GL₃(ℂ)` satisfy `F ∘ A = λF`
(`Preserves A`). Since `F` is even in `z`, the map `A · diag(1, 1, −1) · A⁻¹` is an involutive
homology preserving `F`, with centre the third column `P` of `A` and axis spanned by the first two
columns `U`, `V`. Comparing the coefficients of `z` and `z³` in `F(xU + yV + zP) = F(xU + yV − zP)`
gives `P · ∇F(w) = 0` and `w · ∇F(P) = 0` for `w` on the axis (`polar_one`, `polar_three`).

* `centre_of_polar`: the second condition makes `∇F(P)` a multiple of the axis `ℓ = U × V`, so the
  polar cubic of `P` vanishes on the polar line of `P`; by `centre_cert`, `P` is a multiple of
  `e₃`. So `diag(1, 1, −1)` is the only involutive homology preserving `F`.
* `diag_of_preserves`: then `A = diag(a, a, c)` with `a² = c² ≠ 0` (`block`: the upper block
  preserves `q₂` and `q₄` up to the scalars `c²`, `c⁴`, hence is scalar). -/

namespace Paper60.OpusBases.X43

open Matrix

/-- The quartic on vectors. -/
def Fv (x : Fin 3 → ℂ) : ℂ := Fq (x 0) (x 1) (x 2)

/-- `A` maps the quartic to a multiple of itself. -/
def Preserves (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ lam : ℂ, ∀ x : Fin 3 → ℂ, Fv (A *ᵥ x) = lam * Fv x

theorem mulVec_three (A : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ) (i : Fin 3) :
    (A *ᵥ x) i = A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem Preserves.scalar {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : Preserves A) :
    ∃ lam : ℂ, ∀ x y z : ℂ, Fq (A 0 0 * x + A 0 1 * y + A 0 2 * z)
      (A 1 0 * x + A 1 1 * y + A 1 2 * z) (A 2 0 * x + A 2 1 * y + A 2 2 * z) =
        lam * Fq x y z := by
  obtain ⟨lam, h⟩ := hA
  refine ⟨lam, fun x y z => ?_⟩
  have := h ![x, y, z]
  simpa [Fv, mulVec_three] using this

/-! ### The two polar conditions -/

theorem Fq_odd {R : Type*} [CommRing R] (w0 w1 w2 p0 p1 p2 z : R) :
    Fq (w0 + p0 * z) (w1 + p1 * z) (w2 + p2 * z) - Fq (w0 - p0 * z) (w1 - p1 * z) (w2 - p2 * z) =
      2 * z * (p0 * gF0 w0 w1 w2 + p1 * gF1 w0 w1 w2 + p2 * gF2 w0 w1 w2) +
        2 * z ^ 3 * (w0 * gF0 p0 p1 p2 + w1 * gF1 p0 p1 p2 + w2 * gF2 p0 p1 p2) := by
  simp only [Fq, gF0, gF1, gF2]
  ring

section Polar

variable {u0 u1 u2 v0 v1 v2 p0 p1 p2 lam : ℂ}
  (hP : ∀ x y z : ℂ, Fq (u0 * x + v0 * y + p0 * z) (u1 * x + v1 * y + p1 * z)
    (u2 * x + v2 * y + p2 * z) = lam * Fq x y z)
include hP

private theorem polar_aux (x y : ℂ) :
    (p0 * gF0 (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) +
        p1 * gF1 (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) +
        p2 * gF2 (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) = 0) ∧
      ((u0 * x + v0 * y) * gF0 p0 p1 p2 + (u1 * x + v1 * y) * gF1 p0 p1 p2 +
        (u2 * x + v2 * y) * gF2 p0 p1 p2 = 0) := by
  have o1 := Fq_odd (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) p0 p1 p2 1
  have o2 := Fq_odd (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) p0 p1 p2 2
  have a1 := hP x y 1
  have b1 := hP x y (-1)
  have a2 := hP x y 2
  have b2 := hP x y (-2)
  have s1 : Fq x y (-1) = Fq x y 1 := by simp only [Fq]; ring
  have s2 : Fq x y (-2) = Fq x y 2 := by simp only [Fq]; ring
  rw [s1] at b1
  rw [s2] at b2
  rw [show u0 * x + v0 * y + p0 * -1 = u0 * x + v0 * y - p0 * 1 by ring,
    show u1 * x + v1 * y + p1 * -1 = u1 * x + v1 * y - p1 * 1 by ring,
    show u2 * x + v2 * y + p2 * -1 = u2 * x + v2 * y - p2 * 1 by ring] at b1
  rw [show u0 * x + v0 * y + p0 * -2 = u0 * x + v0 * y - p0 * 2 by ring,
    show u1 * x + v1 * y + p1 * -2 = u1 * x + v1 * y - p1 * 2 by ring,
    show u2 * x + v2 * y + p2 * -2 = u2 * x + v2 * y - p2 * 2 by ring] at b2
  rw [a1, b1] at o1
  rw [a2, b2] at o2
  constructor
  · linear_combination (-(2 / 3 : ℂ)) * o1 + (1 / 12 : ℂ) * o2
  · linear_combination (1 / 6 : ℂ) * o1 - (1 / 12 : ℂ) * o2

/-- `P · ∇F(ℓ × e) = 0` for `ℓ = U × V`. -/
theorem polar_one (e0 e1 e2 : ℂ) :
    GI (u1 * v2 - u2 * v1) (u2 * v0 - u0 * v2) (u0 * v1 - u1 * v0) p0 p1 p2 e0 e1 e2 = 0 := by
  have h := (polar_aux hP (-(v0 * e0 + v1 * e1 + v2 * e2)) (u0 * e0 + u1 * e1 + u2 * e2)).1
  rw [GI,
    show (u2 * v0 - u0 * v2) * e2 - (u0 * v1 - u1 * v0) * e1 =
      u0 * -(v0 * e0 + v1 * e1 + v2 * e2) + v0 * (u0 * e0 + u1 * e1 + u2 * e2) by ring,
    show (u0 * v1 - u1 * v0) * e0 - (u1 * v2 - u2 * v1) * e2 =
      u1 * -(v0 * e0 + v1 * e1 + v2 * e2) + v1 * (u0 * e0 + u1 * e1 + u2 * e2) by ring,
    show (u1 * v2 - u2 * v1) * e1 - (u2 * v0 - u0 * v2) * e0 =
      u2 * -(v0 * e0 + v1 * e1 + v2 * e2) + v2 * (u0 * e0 + u1 * e1 + u2 * e2) by ring]
  exact h

/-- `U · ∇F(P) = 0` and `V · ∇F(P) = 0`. -/
theorem polar_three :
    u0 * gF0 p0 p1 p2 + u1 * gF1 p0 p1 p2 + u2 * gF2 p0 p1 p2 = 0 ∧
      v0 * gF0 p0 p1 p2 + v1 * gF1 p0 p1 p2 + v2 * gF2 p0 p1 p2 = 0 := by
  have h1 := (polar_aux hP 1 0).2
  have h2 := (polar_aux hP 0 1).2
  constructor
  · linear_combination h1
  · linear_combination h2

end Polar

/-! ### The only centre -/

/-- `P · ∇F(ℓ × e)` is homogeneous of degree three in `ℓ`. -/
theorem GI_smul (c l0 l1 l2 p0 p1 p2 e0 e1 e2 : ℂ) :
    GI (l0 * c) (l1 * c) (l2 * c) p0 p1 p2 e0 e1 e2 = c ^ 3 * GI l0 l1 l2 p0 p1 p2 e0 e1 e2 := by
  simp only [GI, gF0, gF1, gF2]
  ring

/-- **The centre of an involutive homology preserving `F` is `e₃`.** If `P · ∇F(ℓ × e) = 0` for
all `e`, `∇F(P) × ℓ = 0` and `ℓ · P ≠ 0`, then `p₀ = p₁ = 0`. -/
theorem centre_of_polar (l0 l1 l2 p0 p1 p2 : ℂ)
    (hI : ∀ e0 e1 e2 : ℂ, GI l0 l1 l2 p0 p1 p2 e0 e1 e2 = 0)
    (hII0 : gF1 p0 p1 p2 * l2 - gF2 p0 p1 p2 * l1 = 0)
    (hII1 : gF2 p0 p1 p2 * l0 - gF0 p0 p1 p2 * l2 = 0)
    (hII2 : gF0 p0 p1 p2 * l1 - gF1 p0 p1 p2 * l0 = 0)
    (hlp : l0 * p0 + l1 * p1 + l2 * p2 ≠ 0) : p0 = 0 ∧ p1 = 0 := by
  -- `∇F(P) · (ℓ · P) = ℓ · (∇F(P) · P)`
  have g0 : gF0 p0 p1 p2 * (l0 * p0 + l1 * p1 + l2 * p2) =
      l0 * (gF0 p0 p1 p2 * p0 + gF1 p0 p1 p2 * p1 + gF2 p0 p1 p2 * p2) := by
    linear_combination p1 * hII2 - p2 * hII1
  have g1 : gF1 p0 p1 p2 * (l0 * p0 + l1 * p1 + l2 * p2) =
      l1 * (gF0 p0 p1 p2 * p0 + gF1 p0 p1 p2 * p1 + gF2 p0 p1 p2 * p2) := by
    linear_combination p2 * hII0 - p0 * hII2
  have g2 : gF2 p0 p1 p2 * (l0 * p0 + l1 * p1 + l2 * p2) =
      l2 * (gF0 p0 p1 p2 * p0 + gF1 p0 p1 p2 * p1 + gF2 p0 p1 p2 * p2) := by
    linear_combination p0 * hII1 - p1 * hII0
  -- so the polar cubic of `P` vanishes on the polar line of `P`
  have hg : ∀ e0 e1 e2 : ℂ,
      GI (gF0 p0 p1 p2) (gF1 p0 p1 p2) (gF2 p0 p1 p2) p0 p1 p2 e0 e1 e2 = 0 := by
    intro e0 e1 e2
    have e := GI_smul (l0 * p0 + l1 * p1 + l2 * p2) (gF0 p0 p1 p2) (gF1 p0 p1 p2) (gF2 p0 p1 p2)
      p0 p1 p2 e0 e1 e2
    rw [g0, g1, g2, GI_smul, hI, mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 3 hlp)
  obtain ⟨h0, h1⟩ := centre_cert p0 p1 p2 hg
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp h0, pow_eq_zero_iff (by norm_num) |>.mp h1⟩

/-- **The third column of a map preserving `F` is a multiple of `e₃`.** -/
theorem col_of_preserves {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : Preserves A) (hd : A.det ≠ 0) :
    A 0 2 = 0 ∧ A 1 2 = 0 := by
  obtain ⟨lam, hP⟩ := hA.scalar
  obtain ⟨hU, hV⟩ := polar_three hP
  refine centre_of_polar _ _ _ _ _ _ (polar_one hP) ?_ ?_ ?_ ?_
  · linear_combination A 0 0 * hV - A 0 1 * hU
  · linear_combination A 1 0 * hV - A 1 1 * hU
  · linear_combination A 2 0 * hV - A 2 1 * hU
  · intro h
    apply hd
    rw [Matrix.det_fin_three]
    linear_combination h

set_option maxHeartbeats 1000000 in
/-- **A map preserving `F` is `diag(a, a, c)` with `a² = c² ≠ 0`.** -/
theorem diag_of_preserves {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Preserves M) (hd : M.det ≠ 0) :
    M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
      M 1 1 = M 0 0 ∧ M 0 0 ^ 2 = M 2 2 ^ 2 ∧ M 2 2 ≠ 0 := by
  obtain ⟨h02, h12⟩ := col_of_preserves hM hd
  obtain ⟨lam, hP⟩ := hM.scalar
  have hc : M 2 2 ≠ 0 := by
    intro hc
    apply hd
    rw [Matrix.det_fin_three, h02, h12, hc]
    ring
  have hc3 : (4 : ℂ) * M 2 2 ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hc)
  obtain ⟨hU, hV⟩ := polar_three hP
  rw [h02, h12] at hU hV
  have h20 : M 2 0 = 0 := by
    have : M 2 0 * (4 * M 2 2 ^ 3) = 0 := by
      simp only [gF0, gF1, gF2] at hU
      linear_combination hU
    exact (mul_eq_zero.mp this).resolve_right hc3
  have h21 : M 2 1 = 0 := by
    have : M 2 1 * (4 * M 2 2 ^ 3) = 0 := by
      simp only [gF0, gF1, gF2] at hV
      linear_combination hV
    exact (mul_eq_zero.mp this).resolve_right hc3
  have hlam : lam = M 2 2 ^ 4 := by
    have := hP 0 0 1
    rw [h02, h12] at this
    simp only [Fq] at this
    linear_combination -this
  have hB (x y z : ℂ) : Fq (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) (M 2 2 * z) =
      M 2 2 ^ 4 * Fq x y z := by
    have := hP x y z
    rw [h02, h12, h20, h21, hlam] at this
    rw [← this]
    congr 1 <;> ring
  -- the upper block preserves `q₄` and `q₂` up to `c⁴` and `c²`
  have h4 (x y : ℂ) : Q4 (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) = M 2 2 ^ 4 * Q4 x y := by
    have := hB x y 0
    rw [Fq_eq, Fq_eq] at this
    linear_combination this
  have hc2 : M 2 2 ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h2 (x y : ℂ) : Q2 (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) = M 2 2 ^ 2 * Q2 x y := by
    have e1 := hB x y 1
    rw [Fq_eq, Fq_eq, h4] at e1
    have : M 2 2 ^ 2 * (Q2 (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) -
        M 2 2 ^ 2 * Q2 x y) = 0 := by
      linear_combination e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc2)
  obtain ⟨hb, hg⟩ := block _ _ _ _ _ h2 h4
  have h01 : M 0 1 = 0 := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero 6 hc)
  have h10 : M 1 0 = 0 := (mul_eq_zero.mp hg).resolve_left (pow_ne_zero 6 hc)
  have ea := h2 1 0
  have eb := h2 0 1
  have ec := h2 1 1
  rw [h01, h10] at ea eb ec
  simp only [Q2] at ea eb ec
  have ha : M 0 0 ^ 2 = M 2 2 ^ 2 := by linear_combination (1 / 2 : ℂ) * ea
  have had : M 0 0 * (M 1 1 - M 0 0) = 0 := by
    linear_combination (1 / 8 : ℂ) * ec - (5 / 8 : ℂ) * ea - (1 / 8 : ℂ) * eb
  have ha0 : M 0 0 ≠ 0 := by
    intro h
    rw [h] at ha
    exact hc2 (by linear_combination -ha)
  refine ⟨h01, h02, h10, h12, h20, h21, ?_, ha, hc⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_left ha0)

end Paper60.OpusBases.X43

#print axioms Paper60.OpusBases.X43.centre_of_polar
#print axioms Paper60.OpusBases.X43.diag_of_preserves
