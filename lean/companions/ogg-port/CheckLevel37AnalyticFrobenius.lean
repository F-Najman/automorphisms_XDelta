import CheckAnalyticFrobenius
import CheckAnalyticDiamond37
import CheckLevel37Frobenius

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve
  Paper60.GonalityBridge Paper60.Hecke Paper60.OggHecke
open scoped Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "X₃₇" => Analytic.Curve (gammaDelta 37 delta37)
local notation "Jₐ" => JH 37 delta37
local notation "Jₓ" => AnalyticPicZero X₃₇

local instance : CompactSpace X₃₇ :=
  (gammaDelta 37 delta37).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def diamondRepresentative37 : Gamma0 37 :=
  ⟨hecke37_diamondMatrix, hecke37_diamondMatrix_mem⟩

private theorem diamondRepresentative37_label :
    gamma0UnitMap 37 diamondRepresentative37 = primeDiamond hecke37_good :=
  Units.ext hecke37_diamondMatrix_label

abbrev analyticArithmeticPicard37 (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X₃₇) : Jₐ →+ Jₓ :=
  analyticArithmeticPicard 37 delta37 ι x₀

theorem analyticArithmeticPicard37_injective (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X₃₇) :
    Function.Injective (analyticArithmeticPicard37 ι x₀) :=
  analyticArithmeticPicard_injective 37 delta37 ι x₀

abbrev analyticArithmeticTate37 (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X₃₇) :
    TateModule 7 Jₐ →+ TateModule 7 Jₓ :=
  (analyticArithmeticTate 37 delta37 7 ι x₀).toAddMonoidHom

theorem analyticArithmeticTate37_injective (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X₃₇) :
    Function.Injective (analyticArithmeticTate37 ι x₀) :=
  analyticArithmeticTate_injective 37 delta37 7 ι x₀

abbrev analyticHecke37Tate : Module.End ℤ_[7] (TateModule 7 Jₓ) :=
  analyticHeckeTate 37 delta37 5 7 hecke37_good

abbrev analyticInverseDiamond37Tate : Module.End ℤ_[7] (TateModule 7 Jₓ) :=
  analyticInverseDiamondTate 37 delta37 7 diamondRepresentative37

theorem analyticHecke37_on_arithmetic (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X₃₇) (x : Jₐ) :
    picardAction 37 5 delta37 hecke37_good (analyticArithmeticPicard37 ι x₀ x) =
      analyticArithmeticPicard37 ι x₀ (inverseDiamondHecke delta37 hecke37_good x) :=
  analyticHecke_on_arithmetic 37 delta37 5 hecke37_good neg_one_mem_delta37 ι x₀ x

theorem analyticInverseDiamond37_on_arithmetic (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X₃₇) (x : Jₐ) :
    analyticBiholomorphPicZero analyticDiamond37.symm (analyticArithmeticPicard37 ι x₀ x) =
      analyticArithmeticPicard37 ι x₀ (diamondHBar 37 delta37 (primeDiamond hecke37_good)⁻¹ x) :=
  analyticInverseDiamond_on_arithmetic 37 delta37 5 hecke37_good diamondRepresentative37
    diamondRepresentative37_label ι x₀ x

/-- The arithmetic Frobenius formula at 5 for the level-37 pilot on the arithmetic image. -/
theorem analyticHecke37Tate_frobenius (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X₃₇)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime 5)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ 5) (x : TateModule 7 Jₐ) :
    analyticHecke37Tate (analyticArithmeticTate37 ι x₀ x) =
      analyticArithmeticTate37 ι x₀ (JH.tateGaloisRep 37 delta37 7 σ x) +
        5 • analyticInverseDiamond37Tate
          (analyticArithmeticTate37 ι x₀ (JH.tateGaloisRep 37 delta37 7 σ⁻¹ x)) :=
  analyticHeckeTate_frobenius_of_representative 37 delta37 5 7 hecke37_good neg_one_mem_delta37
    (by decide) diamondRepresentative37 diamondRepresentative37_label ι x₀ A hA σ hσ x

/-- The level-37 pilot holds on the entire analytic 7-adic Tate module, with the
diamond represented by the matrix with entries 15, 2, 37, 5. -/
theorem analyticHecke37Tate_eq_frobenius_add_inverse (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X₃₇)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime 5)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ 5) :
    analyticHecke37Tate =
      analyticTateGaloisRep 37 delta37 7 ι x₀ σ +
        5 • (analyticInverseDiamond37Tate * analyticTateGaloisRep 37 delta37 7 ι x₀ σ⁻¹) :=
  analyticHeckeTate_eq_frobenius_add_inverse_of_representative 37 delta37 5 7 hecke37_good
    neg_one_mem_delta37 (by decide) diamondRepresentative37 diamondRepresentative37_label
    ι x₀ A hA σ hσ

#print axioms analyticArithmeticTate37_injective
#print axioms analyticHecke37_on_arithmetic
#print axioms analyticInverseDiamond37_on_arithmetic
#print axioms analyticHecke37Tate_frobenius
#print axioms analyticHecke37Tate_eq_frobenius_add_inverse

end
end Paper60.OggPort
