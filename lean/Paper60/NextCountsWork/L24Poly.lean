import Paper60.NextCountsWork.L24Stab

/-! # The canonical quartic of `X_Δ(24)` as a smooth projective plane curve

`GP = 4X₀⁴ − 4X₀²X₁X₂ + i(X₁⁴ − X₂⁴)` (`L24Stab.Gq` as a polynomial): homogeneous of degree
four (`GP_isHomogeneous`) and nonsingular (`GP_smooth`), which are the hypotheses of the
Tau Ceti plane-curve theorems (genus, canonical class, Riemann–Roch space of the canonical
divisor). -/

namespace Paper60.L24

open MvPolynomial Complex

/-- The canonical quartic as a polynomial. -/
noncomputable def GP : MvPolynomial (Fin 3) ℂ :=
  C 4 * X 0 ^ 4 - C 4 * X 0 ^ 2 * X 1 * X 2 + C I * (X 1 ^ 4 - X 2 ^ 4)

theorem aeval_GP {S : Type*} [CommRing S] [Algebra ℂ S] (v : Fin 3 → S) :
    aeval v GP = algebraMap ℂ S 4 * v 0 ^ 4 - algebraMap ℂ S 4 * v 0 ^ 2 * v 1 * v 2 +
      algebraMap ℂ S I * (v 1 ^ 4 - v 2 ^ 4) := by
  simp [GP]

theorem eval_GP (v : Fin 3 → ℂ) : eval v GP = Gq v := by
  simp [GP, Gq]

private theorem hom_cast {p : MvPolynomial (Fin 3) ℂ} {m n : ℕ} (h : p.IsHomogeneous m)
    (e : m = n) : p.IsHomogeneous n := e ▸ h

theorem GP_isHomogeneous : GP.IsHomogeneous 4 := by
  have hX : ∀ i, (X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := fun i => isHomogeneous_X ℂ i
  have t1 : (C 4 * X 0 ^ 4 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((isHomogeneous_C _ _).mul ((hX 0).pow 4)) (by norm_num)
  have t2 : (C 4 * X 0 ^ 2 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((((isHomogeneous_C _ _).mul ((hX 0).pow 2)).mul (hX 1)).mul (hX 2)) (by norm_num)
  have a1 : (X 1 ^ 4 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((hX 1).pow 4) (by norm_num)
  have a2 : (X 2 ^ 4 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((hX 2).pow 4) (by norm_num)
  have t3 : (C I * (X 1 ^ 4 - X 2 ^ 4) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((isHomogeneous_C _ _).mul (a1.sub a2)) (by norm_num)
  exact (t1.sub t2).add t3

theorem aeval_pderiv_GP (b : Fin 3 → ℂ) :
    aeval b (pderiv 0 GP) = 16 * b 0 ^ 3 - 8 * b 0 * b 1 * b 2 ∧
    aeval b (pderiv 1 GP) = -4 * b 0 ^ 2 * b 2 + 4 * I * b 1 ^ 3 ∧
    aeval b (pderiv 2 GP) = -4 * b 0 ^ 2 * b 1 - 4 * I * b 2 ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [GP, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    ring

/-- **The quartic is nonsingular**: the partial derivatives have no common nonzero zero. -/
theorem GP_smooth (b : Fin 3 → ℂ) (hb : b ≠ 0) (_h : aeval b GP = 0) :
    ∃ l, aeval b (pderiv l GP) ≠ 0 := by
  obtain ⟨d0, d1, d2⟩ := aeval_pderiv_GP b
  by_contra hcon
  push Not at hcon
  have e0 := hcon 0
  have e1 := hcon 1
  have e2 := hcon 2
  rw [d0] at e0
  rw [d1] at e1
  rw [d2] at e2
  apply hb
  have hI2 := I_sq
  have hb0 : b 0 = 0 := by
    by_contra h0
    have hst : b 1 * b 2 = 2 * b 0 ^ 2 := by
      have : b 0 * (16 * b 0 ^ 2 - 8 * b 1 * b 2) = 0 := by linear_combination e0
      have := (mul_eq_zero.mp this).resolve_left h0
      linear_combination -this / 8
    have h6 : b 0 ^ 6 = 0 := by grind
    exact h0 (pow_eq_zero_iff (by norm_num) |>.mp h6)
  rw [hb0] at e1 e2
  have h1 : b 1 = 0 := by
    have : I * b 1 ^ 3 = 0 := by linear_combination e1 / 4
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left I_ne_zero)
  have h2 : b 2 = 0 := by
    have : I * b 2 ^ 3 = 0 := by linear_combination -e2 / 4
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left I_ne_zero)
  ext i
  fin_cases i <;> simp [hb0, h1, h2]

end Paper60.L24

#print axioms Paper60.L24.GP_isHomogeneous
#print axioms Paper60.L24.GP_smooth
