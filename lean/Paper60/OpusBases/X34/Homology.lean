import Paper60.OpusBases.X34.QuarticCert

/-! # Linear maps preserving the plane quartic of X₀(34)

Let `F = −x⁴ − 6x²y² + 8y⁴ − 8x²z² + 6y²z² + z⁴` (`Fq`) and let `A ∈ GL₃(ℂ)` satisfy
`F ∘ A = λF` (`Preserves A`). Since `F` is even in each variable, for every column `P` of `A`, with
`U`, `V` the two other columns in cyclic order, `F(xU + yV + zP) = F(xU + yV − zP)`: the map
`A · diag(…, −1, …) · A⁻¹` is an involutive homology preserving `F`, with centre `P` and axis
spanned by `U`, `V`. Comparing the coefficients of `z` and `z³` gives `P · ∇F(w) = 0` and
`w · ∇F(P) = 0` for `w` on the axis (`polar_one`, `polar_three`), as for X₀(43).

* `products_of_even`: the second condition makes `∇F(P)` a multiple of the axis `ℓ = U × V`, so
  the polar cubic of `P` vanishes on the polar line of `P`; by `centre_cert`, `P` is a multiple of
  a coordinate vector: `p₀p₁ = p₀p₂ = p₁p₂ = 0`. So the involutive homologies preserving `F` are
  the three sign changes, and every column of `A` has a single nonzero entry.
* `diag_of_preserves`: then `A` is a permutation matrix times a diagonal matrix, and
  `monomial_cert` excludes the five non-identity permutations; so `A = diag(a, b, c)`, and the
  coefficients of `x⁴, x²y², x²z²` give `b² = c² = a² ≠ 0`. -/

namespace Paper60.OpusBases.X34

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

theorem Fq_congr {a b c a' b' c' : ℂ} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    Fq a b c = Fq a' b' c' := by
  rw [h1, h2, h3]

/-! ### The two polar conditions -/

theorem Fq_odd {R : Type*} [CommRing R] (w0 w1 w2 p0 p1 p2 z : R) :
    Fq (w0 + p0 * z) (w1 + p1 * z) (w2 + p2 * z) - Fq (w0 - p0 * z) (w1 - p1 * z) (w2 - p2 * z) =
      2 * z * (p0 * gF0 w0 w1 w2 + p1 * gF1 w0 w1 w2 + p2 * gF2 w0 w1 w2) +
        2 * z ^ 3 * (w0 * gF0 p0 p1 p2 + w1 * gF1 p0 p1 p2 + w2 * gF2 p0 p1 p2) := by
  simp only [Fq, gF0, gF1, gF2]
  ring

section Polar

variable {u0 u1 u2 v0 v1 v2 p0 p1 p2 : ℂ}
  (hE : ∀ x y z : ℂ, Fq (u0 * x + v0 * y + p0 * z) (u1 * x + v1 * y + p1 * z)
    (u2 * x + v2 * y + p2 * z) =
      Fq (u0 * x + v0 * y - p0 * z) (u1 * x + v1 * y - p1 * z) (u2 * x + v2 * y - p2 * z))
include hE

private theorem polar_aux (x y : ℂ) :
    (p0 * gF0 (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) +
        p1 * gF1 (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) +
        p2 * gF2 (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) = 0) ∧
      ((u0 * x + v0 * y) * gF0 p0 p1 p2 + (u1 * x + v1 * y) * gF1 p0 p1 p2 +
        (u2 * x + v2 * y) * gF2 p0 p1 p2 = 0) := by
  have o1 := Fq_odd (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) p0 p1 p2 1
  have o2 := Fq_odd (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) p0 p1 p2 2
  rw [hE x y 1, sub_self] at o1
  rw [hE x y 2, sub_self] at o2
  constructor
  · linear_combination (-(2 / 3 : ℂ)) * o1 + (1 / 12 : ℂ) * o2
  · linear_combination (1 / 6 : ℂ) * o1 - (1 / 12 : ℂ) * o2

/-- `P · ∇F(ℓ × e) = 0` for `ℓ = U × V`. -/
theorem polar_one (e0 e1 e2 : ℂ) :
    GI (u1 * v2 - u2 * v1) (u2 * v0 - u0 * v2) (u0 * v1 - u1 * v0) p0 p1 p2 e0 e1 e2 = 0 := by
  have h := (polar_aux hE (-(v0 * e0 + v1 * e1 + v2 * e2)) (u0 * e0 + u1 * e1 + u2 * e2)).1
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
  have h1 := (polar_aux hE 1 0).2
  have h2 := (polar_aux hE 0 1).2
  constructor
  · linear_combination h1
  · linear_combination h2

end Polar

/-! ### The three centres -/

/-- `P · ∇F(ℓ × e)` is homogeneous of degree three in `ℓ`. -/
theorem GI_smul (c l0 l1 l2 p0 p1 p2 e0 e1 e2 : ℂ) :
    GI (l0 * c) (l1 * c) (l2 * c) p0 p1 p2 e0 e1 e2 = c ^ 3 * GI l0 l1 l2 p0 p1 p2 e0 e1 e2 := by
  simp only [GI, gF0, gF1, gF2]
  ring

/-- **The centre of an involutive homology preserving `F` is a coordinate vector.** If
`P · ∇F(ℓ × e) = 0` for all `e`, `∇F(P) × ℓ = 0` and `ℓ · P ≠ 0`, then
`p₀p₁ = p₀p₂ = p₁p₂ = 0`. -/
theorem centre_of_polar (l0 l1 l2 p0 p1 p2 : ℂ)
    (hI : ∀ e0 e1 e2 : ℂ, GI l0 l1 l2 p0 p1 p2 e0 e1 e2 = 0)
    (hII0 : gF1 p0 p1 p2 * l2 - gF2 p0 p1 p2 * l1 = 0)
    (hII1 : gF2 p0 p1 p2 * l0 - gF0 p0 p1 p2 * l2 = 0)
    (hII2 : gF0 p0 p1 p2 * l1 - gF1 p0 p1 p2 * l0 = 0)
    (hlp : l0 * p0 + l1 * p1 + l2 * p2 ≠ 0) : p0 * p1 = 0 ∧ p0 * p2 = 0 ∧ p1 * p2 = 0 := by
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
  obtain ⟨h01, h02, h12⟩ := centre_cert p0 p1 p2 hg
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp h01, pow_eq_zero_iff (by norm_num) |>.mp h02,
    pow_eq_zero_iff (by norm_num) |>.mp h12⟩

/-- **The centre `P` of the homology with axis `U, V`** has at most one nonzero coordinate. -/
theorem products_of_even {u0 u1 u2 v0 v1 v2 p0 p1 p2 : ℂ}
    (hE : ∀ x y z : ℂ, Fq (u0 * x + v0 * y + p0 * z) (u1 * x + v1 * y + p1 * z)
      (u2 * x + v2 * y + p2 * z) =
        Fq (u0 * x + v0 * y - p0 * z) (u1 * x + v1 * y - p1 * z) (u2 * x + v2 * y - p2 * z))
    (hd : (u1 * v2 - u2 * v1) * p0 + (u2 * v0 - u0 * v2) * p1 + (u0 * v1 - u1 * v0) * p2 ≠ 0) :
    p0 * p1 = 0 ∧ p0 * p2 = 0 ∧ p1 * p2 = 0 := by
  obtain ⟨hU, hV⟩ := polar_three hE
  refine centre_of_polar _ _ _ _ _ _ (polar_one hE) ?_ ?_ ?_ hd
  · linear_combination u0 * hV - v0 * hU
  · linear_combination u1 * hV - v1 * hU
  · linear_combination u2 * hV - v2 * hU

/-! ### The stabilizer -/

/-- `F` is even in each variable. -/
theorem Fq_neg0 (x y z : ℂ) : Fq (-x) y z = Fq x y z := by simp only [Fq]; ring
theorem Fq_neg1 (x y z : ℂ) : Fq x (-y) z = Fq x y z := by simp only [Fq]; ring
theorem Fq_neg2 (x y z : ℂ) : Fq x y (-z) = Fq x y z := by simp only [Fq]; ring

set_option maxHeartbeats 1000000 in
/-- **A map preserving `F` is `diag(a, b, c)` with `b² = c² = a² ≠ 0`.** -/
theorem diag_of_preserves {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Preserves M) (hd : M.det ≠ 0) :
    M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
      M 1 1 ^ 2 = M 0 0 ^ 2 ∧ M 2 2 ^ 2 = M 0 0 ^ 2 ∧ M 0 0 ≠ 0 := by
  obtain ⟨lam, hP⟩ := hM.scalar
  rw [Matrix.det_fin_three] at hd
  -- the three columns are centres
  have c0 : M 0 0 * M 1 0 = 0 ∧ M 0 0 * M 2 0 = 0 ∧ M 1 0 * M 2 0 = 0 := by
    refine products_of_even (u0 := M 0 1) (u1 := M 1 1) (u2 := M 2 1) (v0 := M 0 2)
      (v1 := M 1 2) (v2 := M 2 2) (fun x y z ↦ ?_) (fun h ↦ hd (by linear_combination h))
    calc _ = Fq (M 0 0 * z + M 0 1 * x + M 0 2 * y) (M 1 0 * z + M 1 1 * x + M 1 2 * y)
          (M 2 0 * z + M 2 1 * x + M 2 2 * y) := Fq_congr (by ring) (by ring) (by ring)
      _ = Fq (M 0 0 * -z + M 0 1 * x + M 0 2 * y) (M 1 0 * -z + M 1 1 * x + M 1 2 * y)
          (M 2 0 * -z + M 2 1 * x + M 2 2 * y) := by rw [hP, hP, Fq_neg0]
      _ = _ := Fq_congr (by ring) (by ring) (by ring)
  have c1 : M 0 1 * M 1 1 = 0 ∧ M 0 1 * M 2 1 = 0 ∧ M 1 1 * M 2 1 = 0 := by
    refine products_of_even (u0 := M 0 2) (u1 := M 1 2) (u2 := M 2 2) (v0 := M 0 0)
      (v1 := M 1 0) (v2 := M 2 0) (fun x y z ↦ ?_) (fun h ↦ hd (by linear_combination h))
    calc _ = Fq (M 0 0 * y + M 0 1 * z + M 0 2 * x) (M 1 0 * y + M 1 1 * z + M 1 2 * x)
          (M 2 0 * y + M 2 1 * z + M 2 2 * x) := Fq_congr (by ring) (by ring) (by ring)
      _ = Fq (M 0 0 * y + M 0 1 * -z + M 0 2 * x) (M 1 0 * y + M 1 1 * -z + M 1 2 * x)
          (M 2 0 * y + M 2 1 * -z + M 2 2 * x) := by rw [hP, hP, Fq_neg1]
      _ = _ := Fq_congr (by ring) (by ring) (by ring)
  have c2 : M 0 2 * M 1 2 = 0 ∧ M 0 2 * M 2 2 = 0 ∧ M 1 2 * M 2 2 = 0 := by
    refine products_of_even (u0 := M 0 0) (u1 := M 1 0) (u2 := M 2 0) (v0 := M 0 1)
      (v1 := M 1 1) (v2 := M 2 1) (fun x y z ↦ ?_) (fun h ↦ hd (by linear_combination h))
    calc _ = Fq (M 0 0 * x + M 0 1 * y + M 0 2 * -z) (M 1 0 * x + M 1 1 * y + M 1 2 * -z)
          (M 2 0 * x + M 2 1 * y + M 2 2 * -z) := by rw [hP, hP, Fq_neg2]
      _ = _ := Fq_congr (by ring) (by ring) (by ring)
  obtain ⟨h01, h02, h10, h12, h20, h21⟩ := monomial_cert _ _ _ _ _ _ _ _ _ lam c0 c1 c2 hd hP
  have ha : M 0 0 ≠ 0 := by
    intro h
    apply hd
    rw [h01, h02, h10, h12, h20, h21, h]
    ring
  have ha2 : M 0 0 ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have ea := hP 1 0 0
  have eb := hP 1 1 0
  have ec := hP 1 0 1
  have ed := hP 0 1 0
  have ee := hP 0 0 1
  rw [h01, h02, h10, h12, h20, h21] at ea eb ec ed ee
  simp only [Fq] at ea eb ec ed ee
  refine ⟨h01, h02, h10, h12, h20, h21, ?_, ?_, ha⟩
  · have : M 0 0 ^ 2 * (M 1 1 ^ 2 - M 0 0 ^ 2) = 0 := by
      linear_combination (-(1 / 6 : ℂ)) * eb + (7 / 6 : ℂ) * ea + (1 / 6 : ℂ) * ed
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha2)
  · have : M 0 0 ^ 2 * (M 2 2 ^ 2 - M 0 0 ^ 2) = 0 := by
      linear_combination (-(1 / 8 : ℂ)) * ec + (9 / 8 : ℂ) * ea + (1 / 8 : ℂ) * ee
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha2)

end Paper60.OpusBases.X34

#print axioms Paper60.OpusBases.X34.centre_of_polar
#print axioms Paper60.OpusBases.X34.diag_of_preserves
