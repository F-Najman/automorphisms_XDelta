import CheckPullPush
import Theorems.Thm_AlgebraicCurve_fundamentalIdentityAlong
import Theorems.Thm_AlgebraicCurve_normFormulaAlong
import Theorems.Thm_AlgebraicCurve_separableAlong_of_charZero
import Theorems.Thm_ModularCurve_JH_pullbackAlongHom_heckeOperatorHAlong_eq_heckeOperatorOneBar_and_pullbackAlongHom_diamondHBar_eq_diamondOneBar
import Theorems.Thm_ModularCurve_diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar
import Theorems.Thm_ModularCurve_finiteAlong_inclusion_xHFunctionFieldBar_x1FunctionFieldBar
import Theorems.Thm_ModularCurve_heckeDiamondInputsHAll

set_option autoImplicit false

namespace Paper60.OggJacobianAudit

open AlgebraicCurve ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

local instance : HasPrincipalDivisors ℚbar ↥(x1FunctionFieldBar M) :=
  (isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 ℚbar M).toHasPrincipalDivisors

/-- The canonical inclusion of the geometric intermediate Fourier field is finite. -/
theorem intermediateInclusion_finite : FiniteAlong ℚbar (intermediateInclusion M H) := by
  unfold intermediateInclusion inclusionBar
  exact finiteAlong_inclusion_xHFunctionFieldBar_x1FunctionFieldBar M H _

theorem intermediateInclusion_integral : (intermediateInclusion M H).toRingHom.IsIntegral := by
  let := algebraAlong (intermediateInclusion M H)
  have : Module.Finite ↥(xHFunctionFieldBar M H) ↥(x1FunctionFieldBar M) :=
    intermediateInclusion_finite M H
  exact fun x => Algebra.IsIntegral.isIntegral x

theorem intermediateInclusion_fundamentalIdentity :
    FundamentalIdentityAlong ℚbar (intermediateInclusion M H)
      (intermediateInclusion_integral M H) :=
  fundamentalIdentityAlong _ _ (intermediateInclusion_finite M H)
    (separableAlong_of_charZero _ (intermediateInclusion_integral M H))

theorem intermediateInclusion_normFormula :
    NormFormulaAlong ℚbar (intermediateInclusion M H) (intermediateInclusion_finite M H) :=
  normFormulaAlong _ _ (separableAlong_of_charZero _ (intermediateInclusion_integral M H))

/-- Pullback of degree-zero divisor classes along the canonical intermediate cover. -/
noncomputable abbrev intermediatePullback : JH M H →+ JOne M :=
  Pic0.pullbackAlongHom (intermediateInclusion M H) (intermediateInclusion_integral M H)
    (intermediateInclusion_fundamentalIdentity M H)

/-- The canonical pullback intertwines the good-prime Hecke and diamond operators. -/
theorem intermediatePullback_hecke_and_diamond :
    (∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ¬ ℓ ∣ M → ∀ x : JH M H,
      intermediatePullback M H
          (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩; heckeOperatorHAlong ℚbar M H ℓ x) =
        heckeOperatorOneBar M ⟨ℓ, hℓ⟩ (intermediatePullback M H x)) ∧
    (∀ (d : ℕ) (hd : d.Coprime M) (x : JH M H),
      intermediatePullback M H (diamondHBar M H (ZMod.unitOfCoprime d hd) x) =
        diamondOneBar M d (intermediatePullback M H x)) :=
  JH.pullbackAlongHom_heckeOperatorHAlong_eq_heckeOperatorOneBar_and_pullbackAlongHom_diamondHBar_eq_diamondOneBar
    M H (heckeDiamondInputsAll M) (heckeDiamondInputsHAll M H) (intermediateInclusion M H)
    (coe_inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H))
    (intermediateInclusion_integral M H) (intermediateInclusion_fundamentalIdentity M H)

/-- Coprime representatives of the same residue induce the same diamond on `JOne`. -/
theorem diamondOneBar_eq_of_natCast_eq {d e : ℕ} (hd : d.Coprime M) (he : e.Coprime M)
    (hde : (d : ZMod M) = (e : ZMod M)) : diamondOneBar M d = diamondOneBar M e := by
  have h := (diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar M).2.2.2.2.1 d e hd he hde
  rw [diamondOneBar, diamondOneBar, h]

#print axioms intermediateInclusion_finite
#print axioms intermediateInclusion_integral
#print axioms intermediateInclusion_fundamentalIdentity
#print axioms intermediateInclusion_normFormula
#print axioms intermediatePullback_hecke_and_diamond
#print axioms diamondOneBar_eq_of_natCast_eq

end Paper60.OggJacobianAudit
