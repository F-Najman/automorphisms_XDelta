import Theorems.Thm_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Theorems.Thm_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero

namespace Paper60.OggAudit

open ModularCurve

#print axioms ModularCurve.genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd

#check @ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
#print axioms ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd

#check @ModularCurve.eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
#print axioms ModularCurve.eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero

/-- At a prime away from the level, the actual FLT reduction is injective
on the subgroup killed by any natural number prime to the residue characteristic. -/
theorem reductionQExpModL_gammaH_injOn_nsmul_eq_zero
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (m : ℕ) (hm : ¬ ℓ ∣ m) :
    Set.InjOn (reductionQExpModL A (CohCarrier.GammaH M H))
      {z : JH M H | m • z = 0} := by
  have inputs :=
    (exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd M H hℓM A hA).2
  intro x hx y hy hxy
  change JH M H at x y
  change m • x = 0 at hx
  change m • y = 0 at hy
  apply sub_eq_zero.mp
  apply eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
    M H hℓM A hA inputs m hm (x - y)
  · rw [nsmul_sub, hx, hy, sub_self]
  · let reduction : JH M H →+ _ := reductionQExpModL A (CohCarrier.GammaH M H)
    change reduction x = reduction y at hxy
    change reduction (x - y) = 0
    rw [map_sub, hxy, sub_self]

#print axioms reductionQExpModL_gammaH_injOn_nsmul_eq_zero

/-- The reduction is injective on the whole prime-to-`ℓ` torsion subset. -/
theorem reductionQExpModL_gammaH_injOn_primeToTorsion
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ) :
    Set.InjOn (reductionQExpModL A (CohCarrier.GammaH M H))
      {z : JH M H | ∃ m : ℕ, (¬ ℓ ∣ m) ∧ m • z = 0} := by
  intro x hx y hy hxy
  change JH M H at x y
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, hy⟩ := hy
  have hℓ : ℓ.Prime := Fact.out
  have hmn : ¬ ℓ ∣ m * n := fun h => (hℓ.dvd_mul.mp h).elim hm hn
  have hx' : (m * n) • x = 0 := by
    rw [mul_nsmul, hx, nsmul_zero]
  have hy' : (m * n) • y = 0 := by
    rw [Nat.mul_comm, mul_nsmul, hy, nsmul_zero]
  exact reductionQExpModL_gammaH_injOn_nsmul_eq_zero M H hℓM A hA (m * n) hmn hx' hy' hxy

#print axioms reductionQExpModL_gammaH_injOn_primeToTorsion

end Paper60.OggAudit
