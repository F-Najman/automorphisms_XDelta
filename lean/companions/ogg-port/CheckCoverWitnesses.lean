import Definitions.Def_ModularCurve_XH
import Definitions.Def_ModularCurve_ShimuraCovering
import Theorems.Thm_AlgebraicCurve_fundamentalIdentityAlong
import Theorems.Thm_AlgebraicCurve_normFormulaAlong

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ

private noncomputable abbrev ιbar (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ↥(xHFunctionFieldBar M H) →ₐ[ℚbar] ↥(x1FunctionFieldBar M) :=
  inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H)

/-- A finite inclusion gives integral, fundamental identity and norm witnesses. -/
theorem exists_cover_witnesses_of_finite (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    [HasPrincipalDivisors ℚbar ↥(x1FunctionFieldBar M)]
    (hfin : FiniteAlong ℚbar (ιbar M H)) :
    ∃ (hint : (ιbar M H).toRingHom.IsIntegral),
      FundamentalIdentityAlong ℚbar (ιbar M H) hint ∧ NormFormulaAlong ℚbar (ιbar M H) hfin := by
  letI := algebraAlong (ιbar M H)
  haveI : Module.Finite ↥(xHFunctionFieldBar M H) ↥(x1FunctionFieldBar M) := hfin
  have hint : (ιbar M H).toRingHom.IsIntegral := fun x => Algebra.IsIntegral.isIntegral x
  have hsep : SeparableAlong ℚbar (ιbar M H) := by
    show Algebra.IsSeparable ↥(xHFunctionFieldBar M H) ↥(x1FunctionFieldBar M)
    infer_instance
  exact ⟨hint, fundamentalIdentityAlong (ιbar M H) hint hfin hsep,
    normFormulaAlong (ιbar M H) hfin hsep⟩

#print axioms exists_cover_witnesses_of_finite

end Paper60.OggPort
