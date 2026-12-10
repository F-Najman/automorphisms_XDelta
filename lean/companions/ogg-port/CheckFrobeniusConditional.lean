import CheckReductionInjectivity
import Definitions.Def_ModularCurve_XHOperators
import Theorems.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField
import Theorems.Thm_ModularCurve_galois_smul_genOpH_comm
import Theorems.Thm_ModularCurve_heckeDiamondInputsHAll
import Theorems.Thm_ModularCurve_reductionQExpModL_gammaH_heckeOperatorHAlong
import Theorems.Thm_ModularCurve_qExpFrobeniusPullbackModL_qExpFrobeniusPushforwardModL_of_transcendental
import Theorems.Thm_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Theorems.Thm_ValuationSubring_isAlgClosed_residueField

set_option autoImplicit false

namespace Paper60.OggFrobeniusAudit

open AlgebraicCurve IsLocalRing ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ

/-- The arithmetic Frobenius quadratic on the native intermediate-Jacobian Tate module,
given equality of the generic and special-fibre genera. -/
theorem frobeniusQuadratic_tateModule_jH_of_reduction
    (M p : ℕ) [NeZero M] [Fact p.Prime] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓS : ℓ ∉ S) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (hgenus : genusFF (ResidueField A) (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)) =
      genusFF ℚbar (xHFunctionFieldBar M H))
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ) (x : TateModule p (JH M H)) :
    tateGenOpH M H S p
        (CohCarrier.Gen.dia (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hℓM)))
        (JH.tateGaloisRep M H p σ (JH.tateGaloisRep M H p σ x)) -
      tateGenOpH M H S p (CohCarrier.Gen.T ℓ Fact.out hℓS hℓM)
        (JH.tateGaloisRep M H p σ x) + ℓ • x = 0 := by
  let d := ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hℓM)
  let D := diamondHBar M H d
  let T : JH M H →+ JH M H := heckeOperatorHAlong ℚbar M H ℓ
  have : CharP (ResidueField A) ℓ := A.charP_residueField_of_liesOverPrime_def Fact.out hA
  let red : JH M H →+ Pic0 (ResidueField A)
      (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)) :=
    reductionQExpModL A (CohCarrier.GammaH M H)
  let Frob := qExpFrobeniusPushforwardModL (ResidueField A) (CohCarrier.GammaH M H) ℓ
  let Ver := qExpFrobeniusPullbackModL (ResidueField A) (CohCarrier.GammaH M H) ℓ
  have : IsAlgClosed (ResidueField A) := A.isAlgClosed_residueField
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  have hred := OggReductionAudit.reductionInputs_of_genus_eq M H hℓM A hA hgenus
  obtain ⟨t, _, htrans, hfinite, _⟩ :=
    exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField
      ℚbar A (CohCarrier.GammaH M H) (translation_mem_GammaH M H)
  have hσred (z : JH M H) : red (σ • z) = Frob (red z) :=
    reductionQExpModL_gammaH_smul_of_isFrobeniusAt M H hℓM A hA hred σ hσ z
  have hT (z : JH M H) : red (T z) = Frob (red (D z)) + Ver (red z) :=
    reductionQExpModL_gammaH_heckeOperatorHAlong M H hℓM A hA
      (heckeDiamondInputsHAll M H) hred z
  have hVer (z : Pic0 (ResidueField A) (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H))) :
      Ver (Frob z) = ℓ • z :=
    qExpFrobeniusPullbackModL_qExpFrobeniusPushforwardModL_of_transcendental
      (ResidueField A) (CohCarrier.GammaH M H) ⟨t, htrans, hfinite⟩ z
  have hD (z : JH M H) : σ • D z = D (σ • z) :=
    galois_smul_genOpH_comm M H S σ (CohCarrier.Gen.dia d) z
  have hℓp' : ¬ ℓ ∣ p := fun hp =>
    hℓp ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mp hp)
  refine Subtype.ext (funext fun n => ?_)
  let z : JH M H := (x : ℕ → JH M H) n
  change genOpH M H S (CohCarrier.Gen.dia d) (σ • σ • z) -
    genOpH M H S (CohCarrier.Gen.T ℓ Fact.out hℓS hℓM) (σ • z) + ℓ • z = 0
  rw [genOpH_dia, genOpH_T]
  change D (σ • σ • z) - T (σ • z) + ℓ • z = 0
  let m := p ^ n
  have hz : m • z = 0 := by
    rw [← natCast_zsmul]
    exact TateModule.torsion x n
  have hm : ¬ ℓ ∣ m := fun h => hℓp' ((Fact.out : ℓ.Prime).dvd_of_dvd_pow h)
  refine OggReductionAudit.eq_zero_of_reduction_eq_zero_of_genus_eq M H A hA hred hgenus m hm _ ?_ ?_
  · have h0 : σ • (0 : JH M H) = 0 := smul_zero (A := JH M H) σ
    have h1 : m • D (σ • σ • z) = 0 := by
      rw [← map_nsmul, smul_comm, smul_comm m σ z, hz, h0, h0, map_zero]
    have h2 : m • T (σ • z) = 0 := by
      rw [← map_nsmul, smul_comm, hz, h0, map_zero]
    have h3 : m • (ℓ • z) = 0 := by
      rw [smul_comm, hz, smul_zero]
    rw [nsmul_add, nsmul_sub, h1, h2, h3, sub_zero, add_zero]
  · change red (D (σ • σ • z) - T (σ • z) + ℓ • z) = 0
    rw [map_add, map_sub, map_nsmul, ← hD, ← hD, hσred, hσred, hT, ← hD, hσred, hσred, hVer]
    abel

#check frobeniusQuadratic_tateModule_jH_of_reduction
#print axioms frobeniusQuadratic_tateModule_jH_of_reduction

end Paper60.OggFrobeniusAudit
