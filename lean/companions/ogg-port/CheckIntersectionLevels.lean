import CheckIntersectionComplete
import CheckLargeLevelTests

/-! # The finite-intersection input to the large-level argument -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve

theorem strictTraceIntersection {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    StrictTraceIntersection Δ ι := by
  intro ℓ _ hg _ _ p _ _
  exact finiteHeckeIntersectionFormula N Δ ℓ hg hs ι p _

#print axioms strictTraceIntersection

end Paper60.OggPort
