import Paper60.CMBridgeWork.ThetaLevelSupport

/-! # Vanishing of the sum of translates of the theta series

Averaging over the translations by `j / p` removes all frequencies prime to
`p`. At any possible drop of the predicted level, the conductor forces
the remaining ideal coefficients to vanish.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms UpperHalfPlane
open scoped NumberField

/-- A nontrivial additive character sums to zero over the `p` translations. -/
theorem sum_qParam_pow_eq_zero {p n : ℕ} (_hp : p.Prime) (hn : ¬ p ∣ n) (τ : ℍ) :
    ∑ j ∈ Finset.range p, Function.Periodic.qParam 1
      (↑(((j : ℝ) / p) +ᵥ τ) : ℂ) ^ n = 0 := by
  have he (j : ℕ) : Function.Periodic.qParam 1 (↑(((j : ℝ) / p) +ᵥ τ) : ℂ) =
      Function.Periodic.qParam p j * Function.Periodic.qParam 1 τ := by
    simp only [coe_vadd, Function.Periodic.qParam, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_one, div_one, mul_add, ← mul_div_assoc, Complex.exp_add]
  simp_rw [he, mul_pow]
  rw [← Finset.sum_mul, TauCeti.Periodic.sum_qParam_natCast_pow, ite_eq_right hn, zero_mul]

/-- At a prime supported on all primes above it in the modulus, the sum
of the `p` real translates of the ideal theta series is identically zero. -/
theorem thetaFunction_sum_zero {D p : ℕ} {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {f : Ideal (𝓞 K)}
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) (hp : p.Prime)
    (hs : p ∣ absNorm f ∧ (DimensionBridge.splitType D p = .split → f ≤ span {(p : 𝓞 K)}))
    (τ : ℍ) : ∑ j ∈ Finset.range p, thetaFunction ξ (((j : ℝ) / p) +ᵥ τ) = 0 := by
  have hq (j : ℕ) : ‖Function.Periodic.qParam 1 (↑(((j : ℝ) / p) +ᵥ τ) : ℂ)‖ < 1 := by
    simpa using norm_qParam_lt_one 1 (((j : ℝ) / p) +ᵥ τ)
  unfold thetaFunction thetaIdealSum
  rw [← Summable.tsum_finsetSum (fun j _ => summable_thetaIdealSum hK hd ξ hf (hq j))]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro I
  rw [← Finset.mul_sum]
  by_cases hz : ξ.toFun I = 0
  · rw [hz, zero_mul]
  have hI : I ≠ ⊥ := fun h => hz (h ▸ ξ.map_bot)
  have hn : ¬ p ∣ absNorm I := fun h =>
    (norm_support hK hd hp hs h).1 ((ξ.ne_zero_iff I hI).mp hz)
  rw [sum_qParam_pow_eq_zero hp hn, mul_zero]

end Paper60.CMBridgeWork.IdealCharacters
