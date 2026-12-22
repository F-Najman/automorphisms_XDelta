import MF82Norm
import MF82Cross
import MF82Descent

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.Descent Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped MatrixGroups Classical

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "K" d:max => ↥(twistedInvariants N d κ)

/-- Lemma 8.2(a). The vanishing concerns homomorphisms of abelian varieties
on the geometric fibre. -/
theorem lemma82a (h : Δ < Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : Qbar →ₐ[ℚ] ℂ)
    (hg : 2 ≤ genusFF Qbar (B Δ')) (hv : CrossVanishes R Δ') :
    DescentConclusion h.le R S ι := by
  apply descent_of_normal h.le R S hs ι
  exact Images.normal_of_vanish (by rwa [genus_fixed h.le]) hv.vanish

#print axioms lemma82a

end Paper60.Forget
