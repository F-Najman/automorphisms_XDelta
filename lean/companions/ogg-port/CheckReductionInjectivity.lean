import Theorems.Thm_AlgebraicCurve_ConstantReduction_eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_isAlgClosed
import Theorems.Thm_ModularCurve_exists_constantReduction_pic0Map_eq_reductionQExpModL
import Theorems.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_laurentBaseChange
import Theorems.Thm_ModularCurve_reductionInputsQExpModL_of_finrank_le_of_genusFF_eq
import Theorems.Thm_ModularCurve_finrank_gammaH_le_finrank_gammaH_residueField_of_not_dvd
import Definitions.Def_ModularCurve_XH
import Definitions.Def_WeierstrassCurve_ReductionMap

set_option autoImplicit false

namespace Paper60.OggReductionAudit

open AlgebraicCurve IsLocalRing ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ

/-- At a prime away from the level, genus equality supplies the q-expansion reduction inputs. -/
theorem reductionInputs_of_genus_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (hgenus : genusFF (ResidueField A) (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)) =
      genusFF ℚbar (xHFunctionFieldBar M H)) :
    ReductionInputsQExpModL A (CohCarrier.GammaH M H) := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  exact reductionInputsQExpModL_of_finrank_le_of_genusFF_eq (CohCarrier.GammaH M H)
    (translation_mem_GammaH M H) A
    (finrank_gammaH_le_finrank_gammaH_residueField_of_not_dvd M H hℓM A hA) hgenus

/-- The actual reduction map on the intermediate Jacobian has trivial prime-to-ℓ torsion
kernel whenever the q-expansion reduction inputs and genus equality hold. -/
theorem eq_zero_of_reduction_eq_zero_of_genus_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (hred : ReductionInputsQExpModL A (CohCarrier.GammaH M H))
    (hgenus : genusFF (ResidueField A) (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)) =
      genusFF ℚbar (xHFunctionFieldBar M H))
    (m : ℕ) (hm : ¬ ℓ ∣ m) (z : JH M H) (htors : m • z = 0)
    (hz : reductionQExpModL A (CohCarrier.GammaH M H) z = 0) : z = 0 := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  have : CharP (ResidueField A) ℓ :=
    ValuationSubring.charP_residueField_of_liesOverPrime_def Fact.out hA
  have hm' : (m : ResidueField A) ≠ 0 :=
    fun hm0 => hm ((CharP.cast_eq_zero_iff (ResidueField A) ℓ m).mp hm0)
  have hT := translation_mem_GammaH M H
  obtain ⟨R, _, hpic, _⟩ :=
    exists_constantReduction_pic0Map_eq_reductionQExpModL (CohCarrier.GammaH M H) hT A hred
  have hF := JOneES.exists_transcendental_finiteDimensional_laurentBaseChange
    ℚbar (CohCarrier.GammaH M H) hT
  exact R.eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_isAlgClosed A _ hF _
    ((R.isGood_iff).mpr hgenus) m hm' z htors (by rw [hpic]; exact hz)

/-- Away from the level, genus equality gives injectivity on the prime-to-ℓ m-torsion. -/
theorem reduction_injOn_torsion_of_genus_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (hgenus : genusFF (ResidueField A) (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)) =
      genusFF ℚbar (xHFunctionFieldBar M H))
    (m : ℕ) (hm : ¬ ℓ ∣ m) :
    Set.InjOn (reductionQExpModL A (CohCarrier.GammaH M H))
      {z : JH M H | m • z = 0} := by
  intro (x : JH M H) hx (y : JH M H) hy hxy
  change m • x = 0 at hx
  change m • y = 0 at hy
  apply sub_eq_zero.mp
  have hred := reductionInputs_of_genus_eq M H hℓM A hA hgenus
  apply eq_zero_of_reduction_eq_zero_of_genus_eq M H A hA hred hgenus m hm (x - y)
  · calc
      m • (x - y) = m • x - m • y := nsmul_sub x y m
      _ = 0 := by rw [hx, hy, sub_self]
  · exact (map_sub (reductionQExpModL A (CohCarrier.GammaH M H)) x y).trans (sub_eq_zero.mpr hxy)

#print axioms reductionInputs_of_genus_eq
#print axioms eq_zero_of_reduction_eq_zero_of_genus_eq
#print axioms reduction_injOn_torsion_of_genus_eq

end Paper60.OggReductionAudit
