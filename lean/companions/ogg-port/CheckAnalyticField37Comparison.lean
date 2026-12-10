import CheckAnalyticField37

set_option autoImplicit false

namespace Paper60.OggPort

open TauCeti TauCeti.RiemannSurface

noncomputable section

local notation "X" => Analytic.Curve group37
local notation "K" => ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField 37 delta37)

/-- The analytic and native Fourier fields have the same normalized Laurent image at level 37. -/
theorem analyticQExpansion37_fieldRange : analyticQExpansion37.fieldRange = K :=
  analyticQExpansion_fieldRange 37 delta37

/-- The canonical Fourier comparison for the compact intermediate curve at level 37. -/
def analyticFourierEquiv37 : MeromorphicFunction X ≃ₐ[ℂ] K :=
  analyticFourierEquiv 37 delta37

#print axioms analyticQExpansion37_fieldRange
#print axioms analyticFourierEquiv37

end
end Paper60.OggPort
