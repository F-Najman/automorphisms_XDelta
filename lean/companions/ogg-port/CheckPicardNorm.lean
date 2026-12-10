import Definitions.Def_ModularCurve_XH
import Definitions.Def_ModularCurve_ShimuraCovering
import Theorems.Thm_AlgebraicCurve_Pic0_pushforwardAlongHom_smul

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve
open scoped ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ

private theorem intertwinesArithmetic (F₀ F₁ : IntermediateField ℚ (LaurentSeries ℚ))
    (ι : ↥(laurentBaseChange ℚbar F₀) →ₐ[ℚbar] ↥(laurentBaseChange ℚbar F₁))
    (hι : ∀ x : ↥(laurentBaseChange ℚbar F₀),
      (ι x : LaurentSeries ℚbar) = (x : LaurentSeries ℚbar))
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) :
    SemilinearAut.IntertwinesAlong ι.toRingHom (arithmeticGalois F₀ σ) (arithmeticGalois F₁ σ) := by
  intro x
  apply Subtype.ext
  have h₁ : ((arithmeticGalois F₁ σ • ι.toRingHom x :
      ↥(laurentBaseChange ℚbar F₁)) : LaurentSeries ℚbar) =
      coeffMap (σ : ℚbar →+* ℚbar) (ι.toRingHom x : LaurentSeries ℚbar) :=
    coe_arithmeticGalois_smul F₁ σ _
  have h₂ : (ι.toRingHom x : LaurentSeries ℚbar) = (x : LaurentSeries ℚbar) := hι x
  have h₃ : (ι.toRingHom (arithmeticGalois F₀ σ • x) : LaurentSeries ℚbar) =
      ((arithmeticGalois F₀ σ • x : ↥(laurentBaseChange ℚbar F₀)) : LaurentSeries ℚbar) := hι _
  rw [h₁, h₂, h₃, coe_arithmeticGalois_smul]

/-- The arithmetic Galois action commutes with the Picard norm from Γ₁ to Γ_H. -/
theorem intermediate_norm_galois (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ι : ↥(xHFunctionFieldBar M H) →ₐ[ℚbar] ↥(x1FunctionFieldBar M))
    (hι : ∀ x : ↥(xHFunctionFieldBar M H), (ι x : LaurentSeries ℚbar) = (x : LaurentSeries ℚbar))
    (hint : ι.toRingHom.IsIntegral) (hfin : FiniteAlong ℚbar ι)
    (hN : NormFormulaAlong ℚbar ι hfin)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (y : JOne M) :
    Pic0.pushforwardAlongHom ι hint hfin hN (σ • y) =
      σ • Pic0.pushforwardAlongHom ι hint hfin hN y := by
  rw [galois_smul_pic0_def, galois_smul_pic0_def]
  exact Pic0.pushforwardAlongHom_smul ι hint hfin hN
    (intertwinesArithmetic (xHFunctionField M H) (x1FunctionField M) ι hι σ) y

/-- The arithmetic Galois action commutes with the Picard norm along the canonical inclusion. -/
theorem intermediate_norm_galois_inclusion (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (hint : (inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H)).toRingHom.IsIntegral)
    (hfin : FiniteAlong ℚbar (inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H)))
    (hN : NormFormulaAlong ℚbar (inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H)) hfin)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (y : JOne M) :
    Pic0.pushforwardAlongHom (inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H)) hint hfin hN
        (σ • y) =
      σ • Pic0.pushforwardAlongHom (inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H)) hint hfin hN y :=
  intermediate_norm_galois M H _ (coe_inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H))
    hint hfin hN σ y

#print axioms AlgebraicCurve.Pic0.pushforwardAlongHom_smul
#print axioms intermediate_norm_galois
#print axioms intermediate_norm_galois_inclusion

end Paper60.OggPort
