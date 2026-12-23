import CheckLevel63HeckeComparison
import Theorems.Thm_ModularCurve_laurentBaseChange_mono

/-! # The Fourier fields of a forgetful map

The inclusion induced by enlarging the level subgroup is the identity on
Laurent series. We also record the group equivalence at the top subgroup
with the target written using Γ₀. -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve CongruenceSubgroup
open scoped MatrixGroups

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N : ℕ) {Δ Δ' : Subgroup (ZMod N)ˣ}

theorem fourierField_antitone (h : Δ ≤ Δ') :
    xHFunctionFieldBar N Δ' ≤ xHFunctionFieldBar N Δ :=
  laurentBaseChange_mono ℚbar (xHFunctionFieldC_antitone ℚ N h)

/-- Pullback of Fourier functions along the natural forgetful map. -/
def fourierForget (h : Δ ≤ Δ') :
    xHFunctionFieldBar N Δ' →ₐ[ℚbar] xHFunctionFieldBar N Δ :=
  IntermediateField.inclusion (fourierField_antitone N h)

theorem fourierForget_coe (h : Δ ≤ Δ') (f : xHFunctionFieldBar N Δ') :
    (fourierForget N h f : LaurentSeries ℚbar) = (f : LaurentSeries ℚbar) :=
  IntermediateField.coe_inclusion (fourierField_antitone N h) f

variable [NeZero N] (ι : ℚbar →ₐ[ℚ] ℂ)

/-- Write the target of the comparison using an equal subgroup of SL₂. -/
def fourierAutEquivOfEq (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    {Γ : Subgroup SL(2, ℤ)} (h : gammaDelta N Δ = Γ) :
    (xHFunctionFieldBar N Δ ≃ₐ[ℚbar] xHFunctionFieldBar N Δ) ≃* Analytic.Aut Γ :=
  Eq.ndrec (motive := fun Γ ↦ (xHFunctionFieldBar N Δ ≃ₐ[ℚbar] xHFunctionFieldBar N Δ) ≃*
    Analytic.Aut Γ) (fourierAutEquiv N Δ ι hg) h

theorem gammaDelta_top_eq (N : ℕ) : gammaDelta N ⊤ = Gamma0 N := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- The arithmetic automorphism group of the top subgroup compared with X₀(N). -/
def fourierAutEquivTop (hg : 2 ≤ Analytic.genus (gammaDelta N ⊤)) :
    (xHFunctionFieldBar N ⊤ ≃ₐ[ℚbar] xHFunctionFieldBar N ⊤) ≃* Analytic.Aut (Gamma0 N) :=
  fourierAutEquivOfEq N ι hg (gammaDelta_top_eq N)

#print axioms fourierField_antitone
#print axioms fourierForget
#print axioms fourierForget_coe
#print axioms fourierAutEquivOfEq
#print axioms fourierAutEquivTop

end
end Paper60.OggPort
