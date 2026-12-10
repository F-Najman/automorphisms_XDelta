import Theorems.Thm_ModularCurve_frobeniusQuadratic_tateModule_jH
import Theorems.Thm_ModularCurve_heckeDiamondInputsHAll

set_option autoImplicit false

#check ModularCurve.frobeniusQuadratic_tateModule_jH
#check ModularCurve.heckeDiamondInputsHAll
#print axioms ModularCurve.frobeniusQuadratic_tateModule_jH
#print axioms ModularCurve.heckeDiamondInputsHAll

namespace Paper60.OggPort

/-- Arithmetic Frobenius on the Tate module of the intermediate modular Jacobian. -/
theorem frobeniusQuadratic_tateModule_jH (M p : ℕ) [NeZero M] [Fact p.Prime]
    (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (x : TateModule p (ModularCurve.JH M H)) :
    ModularCurve.tateGenOpH M H S p
        (CohCarrier.Gen.dia (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
        (ModularCurve.JH.tateGaloisRep M H p σ (ModularCurve.JH.tateGaloisRep M H p σ x))
      - ModularCurve.tateGenOpH M H S p (CohCarrier.Gen.T ℓ hℓ hℓS hℓM)
          (ModularCurve.JH.tateGaloisRep M H p σ x)
      + ℓ • x = 0 := by
  exact ModularCurve.frobeniusQuadratic_tateModule_jH M p H S
    (ModularCurve.heckeDiamondInputsHAll M H) hℓ hℓS hℓM hℓp A hA σ hσ x

#print axioms frobeniusQuadratic_tateModule_jH

end Paper60.OggPort
