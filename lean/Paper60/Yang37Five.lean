import Paper60.Yang37Picard

/-! # Five principal divisors under the small-order hypotheses of Remark 9.3

If `[R-P] = 5[Q-P]`, then the class of `aP + bQ - (a+b)R` is
`-(5a+4b)[Q-P]`. In each of the two small-order cases we exhibit five
such divisors with distinct coefficients at `P` and polar part at most `7R`.
-/

namespace Paper60.Yang37

open TauCeti.RiemannSurface MeromorphicFunction
open TauCeti.AlgebraicGeometry WeilDivisor
open Descent

attribute [local instance] compact

set_option autoImplicit false

private theorem three_point_identity {Y : Type*} (P Q R : WeilDivisor Y) (a b : ℕ) :
    a • P + b • Q - (a + b) • R =
      -((a + b) • ((R - P) - (5 : ℕ) • (Q - P)) + (5 * a + 4 * b) • (Q - P)) := by
  apply WeilDivisor.ext
  intro x
  simp only [coeff_add, coeff_sub, coeff_neg, coeff_nsmul]
  push_cast
  ring

/-- In either small-order case, five principal divisors give functions in
`L(7R)` with pairwise distinct orders at `P`. -/
theorem five_principal_divisors (P Q R : X delta37) (hpq : P ≠ Q) (hpr : P ≠ R)
    (hqr : Q ≠ R)
    (hrel : (orderSystem (X delta37)).divisorClass
      ((ofPoint R - ofPoint P) - (5 : ℕ) • (ofPoint Q - ofPoint P)) = 0)
    (hsmall : (3 : ℕ) • (orderSystem (X delta37)).divisorClass (ofPoint Q - ofPoint P) = 0 ∨
      (7 : ℕ) • (orderSystem (X delta37)).divisorClass (ofPoint Q - ofPoint P) = 0) :
    ∃ F : Fin 5 → WeilDivisor (X delta37),
      (∀ i, (orderSystem (X delta37)).divisorClass (F i) = 0) ∧
      (∀ i, 0 ≤ F i + (7 : ℕ) • ofPoint R) ∧ Function.Injective (fun i => coeff (F i) P) := by
  obtain ⟨n, hn, a, b, hd, hb, ha⟩ : ∃ n : ℕ,
      n • (orderSystem (X delta37)).divisorClass (ofPoint Q - ofPoint P) = 0 ∧
      ∃ a b : Fin 5 → ℕ, (∀ i, n ∣ 5 * a i + 4 * b i) ∧ (∀ i, a i + b i ≤ 7) ∧
        (∀ i j, a i = a j → i = j) := by
    rcases hsmall with h | h
    · exact ⟨3, h, ![0, 1, 2, 3, 4], ![0, 1, 2, 0, 1], by decide⟩
    · exact ⟨7, h, ![0, 1, 2, 4, 7], ![0, 4, 1, 2, 0], by decide⟩
  let F (i : Fin 5) := a i • ofPoint P + b i • ofPoint Q - (a i + b i) • ofPoint R
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i
    have hz : (5 * a i + 4 * b i) •
        (orderSystem (X delta37)).divisorClass (ofPoint Q - ofPoint P) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp
        ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn).trans (hd i))
    unfold F
    rw [three_point_identity, map_neg, map_add, map_nsmul, map_nsmul, hrel, hz,
      smul_zero, zero_add, neg_zero]
  · intro i
    apply (WeilDivisor.nonneg_iff _).mpr
    intro x
    by_cases hx : x = R
    · subst x
      simp [F, hpr.symm, hqr.symm]
      have := hb i
      omega
    · have hp := coeff_nonneg (ofPoint_nonneg P) x
      have hq := coeff_nonneg (ofPoint_nonneg Q) x
      simp [F, hx]
      positivity
  · intro i j hij
    apply ha i j
    simpa [F, hpq, hpr] using hij

end Paper60.Yang37
