import SectionEightEisenUnit

/-! # Boundary values for the rational Eisenstein basis at prime level -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

namespace Paper60.OggPort.Scan.Eisen
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open TauCeti.EisensteinSeries Matrix Complex ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane Real

noncomputable section

variable {N : ℕ} [NeZero N]

variable [Fact N.Prime]

def offset (k : ZMod N) : ℤ := if k = 0 then N else 2 * (k.val : ℤ)
def poly (i k : ZMod N) : ℤ := offset (k / i) - N

/-- Cyclic convolution of the two boundary polynomials. -/
def conv (f g : ZMod N → ℤ) (u : ZMod N) : ℤ := ∑ k, f k * g (u - k)

variable {s : ℕ}

structure Boundary (e : Fin s → Pair N) (w : Fin s → ℤ) : Prop where
  nonzero : ∀ t, (e t).1 ≠ 0 ∧ (e t).2 ≠ 0
  atInfinity : ∀ a : ZMod N, ∑ t, w t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0
  atZero : ∀ k : ZMod N, ∑ t, w t * conv (poly (e t).1) (poly (e t).2) k = 0

theorem quad_cusp {e : Fin s → Pair N} {w : Fin s → ℤ} (h : Boundary e w) :
    quad e w ∈ cuspFormSubmodule _ _ := by
  have per : UnitRow.Periods N := by
    intro c hc
    have hz : c = 0 := by simpa [isUnit_iff_ne_zero] using hc
    exact ⟨N, 1, fun x => by simp [hz, ZMod.card]⟩
  apply UnitRow.quad_cusp per
  refine ⟨?_, h.atInfinity, ?_⟩
  · intro t
    exact ⟨ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr (h.nonzero t).1),
      ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr (h.nonzero t).2)⟩
  · exact h.atZero

#print axioms quad_cusp

end
end Paper60.OggPort.Scan.Eisen
