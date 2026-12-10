import CheckAnalyticFieldComparison
import Paper60.Level63FiniteAutomorphisms
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

set_option autoImplicit false

/-! The genus of the native complex Fourier function field of the intermediate curve. -/

namespace Paper60.OggPort

open TauCeti TauCeti.RiemannSurface

/-- The function-field genus of the native complex Fourier field agrees with the genus of
the compact intermediate modular curve. -/
theorem genus_complexFourierField_eq_analyticGenus
    (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    TauCeti.genus ℂ (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField N Δ)) =
      Analytic.genus (gammaDelta N Δ) := by
  let X := Analytic.Curve (gammaDelta N Δ)
  let : CompactSpace X :=
    (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let : FiniteCWType X :=
    (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
  let e := analyticFourierEquiv N Δ
  calc
    _ = TauCeti.genus ℂ (MeromorphicFunction X) :=
      TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl ℂ) e.toRingEquiv e.commutes
    _ = analyticGenus X := MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus
    _ = Analytic.genus (gammaDelta N Δ) := analyticGenus_eq_genus (X := X)

#print axioms genus_complexFourierField_eq_analyticGenus

end Paper60.OggPort
