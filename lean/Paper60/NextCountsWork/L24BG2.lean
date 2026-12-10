import Paper60.NextCountsWork.L24BStab

/-! # The canonical quartic `G₂` of `X_Δ(24)`, `Δ = ⟨-1, 23, 5⟩`, as a smooth plane curve

`G2P = 12X₀⁴ − 12X₀²X₁X₂ + 4X₁²X₂² − X₁⁴ − X₂⁴` (`L24BStab.Gq` as a polynomial): homogeneous of
degree four and nonsingular, the hypotheses of the Tau Ceti plane-curve theorems. -/

namespace Paper60.L24B

open MvPolynomial

/-- The canonical quartic as a polynomial. -/
noncomputable def G2P : MvPolynomial (Fin 3) ℂ :=
  C 12 * X 0 ^ 4 - C 12 * X 0 ^ 2 * X 1 * X 2 + C 4 * X 1 ^ 2 * X 2 * X 2 - X 1 ^ 4 - X 2 ^ 4

theorem aeval_G2P {S : Type*} [CommRing S] [Algebra ℂ S] (v : Fin 3 → S) :
    aeval v G2P = 12 * v 0 ^ 4 - 12 * v 0 ^ 2 * v 1 * v 2 + 4 * v 1 ^ 2 * v 2 ^ 2 - v 1 ^ 4 -
      v 2 ^ 4 := by
  have h12 : algebraMap ℂ S 12 = 12 := map_ofNat _ 12
  have h4 : algebraMap ℂ S 4 = 4 := map_ofNat _ 4
  simp only [G2P, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, h12, h4]
  ring

theorem eval_G2P (v : Fin 3 → ℂ) : eval v G2P = Gq v := by
  simp only [G2P, Gq, map_sub, map_add, map_mul, map_pow, eval_X, eval_C]
  ring

private theorem hom_cast {p : MvPolynomial (Fin 3) ℂ} {m n : ℕ} (h : p.IsHomogeneous m)
    (e : m = n) : p.IsHomogeneous n := e ▸ h

theorem G2P_isHomogeneous : G2P.IsHomogeneous 4 := by
  have hX : ∀ i, (X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := fun i => isHomogeneous_X ℂ i
  have t1 : (C 12 * X 0 ^ 4 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((isHomogeneous_C _ _).mul ((hX 0).pow 4)) (by norm_num)
  have t2 : (C 12 * X 0 ^ 2 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((((isHomogeneous_C _ _).mul ((hX 0).pow 2)).mul (hX 1)).mul (hX 2)) (by norm_num)
  have t3 : (C 4 * X 1 ^ 2 * X 2 * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((((isHomogeneous_C _ _).mul ((hX 1).pow 2)).mul (hX 2)).mul (hX 2)) (by norm_num)
  have a1 : (X 1 ^ 4 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((hX 1).pow 4) (by norm_num)
  have a2 : (X 2 ^ 4 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 :=
    hom_cast ((hX 2).pow 4) (by norm_num)
  exact (((t1.sub t2).add t3).sub a1).sub a2

theorem G2P_coeff_s4 : G2P.coeff (Finsupp.single 1 4) = -1 := by
  have h0 : (Finsupp.single (0 : Fin 3) 4) ≠ Finsupp.single 1 4 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have h2 : (Finsupp.single (2 : Fin 3) 4) ≠ Finsupp.single 1 4 := by
    intro h; have := DFunLike.congr_fun h 2; simp at this
  simp [G2P, coeff_C_mul, coeff_X_pow, coeff_mul_X', h0, h2]

theorem aeval_pderiv_G2P (b : Fin 3 → ℂ) :
    aeval b (pderiv 0 G2P) = 48 * b 0 ^ 3 - 24 * b 0 * b 1 * b 2 ∧
    aeval b (pderiv 1 G2P) = -12 * b 0 ^ 2 * b 2 + 8 * b 1 * b 2 ^ 2 - 4 * b 1 ^ 3 ∧
    aeval b (pderiv 2 G2P) = -12 * b 0 ^ 2 * b 1 + 8 * b 1 ^ 2 * b 2 - 4 * b 2 ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [G2P, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    ring

theorem jacobian_certificate (a b c : ℂ) (e0 : 48 * a ^ 3 - 24 * a * b * c = 0)
    (e1 : -12 * a ^ 2 * c + 8 * b * c ^ 2 - 4 * b ^ 3 = 0)
    (e2 : -12 * a ^ 2 * b + 8 * b ^ 2 * c - 4 * c ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- **The quartic `G₂` is nonsingular.** -/
theorem G2P_smooth (b : Fin 3 → ℂ) (hb : b ≠ 0) (_h : aeval b G2P = 0) :
    ∃ l, aeval b (pderiv l G2P) ≠ 0 := by
  obtain ⟨d0, d1, d2⟩ := aeval_pderiv_G2P b
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h2⟩ := jacobian_certificate (b 0) (b 1) (b 2) (d0 ▸ hcon 0) (d1 ▸ hcon 1)
    (d2 ▸ hcon 2)
  apply hb
  ext i
  fin_cases i <;> simpa

end Paper60.L24B

#print axioms Paper60.L24B.G2P_isHomogeneous
#print axioms Paper60.L24B.G2P_coeff_s4
#print axioms Paper60.L24B.G2P_smooth
