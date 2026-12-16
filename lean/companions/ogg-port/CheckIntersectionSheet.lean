import CheckIntersectionKernelForm

/-! # The expansion on one local sheet of a correspondence -/

set_option autoImplicit false

namespace Paper60.OggPort.Cauchy

open Filter TauCeti.RiemannSurface
open scoped Manifold Topology

noncomputable section

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [CompactSpace Y]

/-- In a chart at z the contribution of the sheet through q differs
from the elementary Cauchy term by a simple pole with coefficient r. -/
def HasSheetExpansion (a b A B : FiniteHolomorphicMap Y X) (z q : Y)
    (K : ℂ → Y → ℂ) (r : ℂ) : Prop :=
  let c := chartAt ℂ z
  let w := c z
  let g := incidenceCoordinate a b (A z) (B z)
  let v := fun s => g (B (c.symm s))
  ∃ H : ℂ → Y → ℂ, H w q = r ∧
    AnalyticAt ℂ (fun p : ℂ × ℂ => H p.1 ((chartAt ℂ q).symm p.2)) (w,chartAt ℂ q q) ∧
    ∀ᶠ p : ℂ × Y in 𝓝 (w,q), p.1 ≠ w → a p.2 = A (c.symm p.1) →
      K p.1 p.2 = deriv v p.1 / (v p.1 - g (b p.2)) + (p.1-w)⁻¹ * H p.1 p.2

end
end Paper60.OggPort.Cauchy
