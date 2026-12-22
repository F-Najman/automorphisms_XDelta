import MarkedAgreement

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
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

open P2MW.S_ModularCurve_heckeDiamondInputsHAll.A2HDIH
  (finiteAlong_of_exists isIntegral_of_finiteAlong)

variable (h : Δ ≤ Δ')

omit [NeZero N] in
theorem forget_comp (f : B Δ') :
    fourierForget N (Δ := ⊥) bot_le (fourierForget N h f) =
      fourierForget N (Δ := ⊥) (Δ' := Δ') bot_le f := by
  apply Subtype.ext
  rw [fourierForget_coe, fourierForget_coe, fourierForget_coe]

theorem forget_twist (r : Gal) (f : B Δ') :
    fourierForget N h (cyclotomicDiamondGalois N Δ' κ r • f) =
      cyclotomicDiamondGalois N Δ κ r • fourierForget N h f := by
  refine (show Function.Injective (fourierForget N (Δ := ⊥) (Δ' := Δ) bot_le) from
    (fourierForget N (Δ := ⊥) (Δ' := Δ) bot_le).injective) ?_
  rw [forget_comp, Weber.incl_twist, Weber.incl_twist, forget_comp]

theorem forget_diamond (d : (ZMod N)ˣ) (f : B Δ') :
    fourierForget N h (diamondAutHBar N Δ' d f) =
      diamondAutHBar N Δ d (fourierForget N h f) := by
  refine (show Function.Injective (fourierForget N (Δ := ⊥) (Δ' := Δ) bot_le) from
    (fourierForget N (Δ := ⊥) (Δ' := Δ) bot_le).injective) ?_
  rw [forget_comp, Weber.incl_diamond, Weber.incl_diamond, forget_comp]

/-- Pullback preserves the twisted rational structures at both levels. -/
theorem forget_fixed (f : K Δ') :
    fourierForget N h f.val ∈ twistedInvariants N Δ κ := by
  apply (mem_twistedInvariants_iff N Δ κ _).mpr
  intro r
  change cyclotomicDiamondGalois N Δ κ r • fourierForget N h f.val = _
  rw [← forget_twist]
  exact congrArg (fourierForget N h) ((mem_twistedInvariants_iff N Δ' κ f.val).mp f.property r)

variable (κ) in
def rationalForget : K Δ' →ₐ[ℚ] K Δ :=
  ((fourierForget N h).toRingHom.comp
    (twistedInvariants N Δ' κ).subtype |>.codRestrict (twistedInvariants N Δ κ)
     (forget_fixed h)).toRatAlgHom

theorem rationalForget_apply (f : K Δ') :
    (rationalForget κ h f).val = fourierForget N h f.val := rfl

theorem rationalForget_j : rationalForget κ h (rationalJ N Δ' κ) = rationalJ N Δ κ := by
  apply Subtype.ext
  rw [rationalForget_apply]
  change fourierForget N h (arithmeticJ N Δ') = arithmeticJ N Δ
  apply Subtype.ext
  rw [fourierForget_coe, arithmeticJ_eq, arithmeticJ_eq]

theorem finite_bar : FiniteAlong Qbar (fourierForget N h) :=
  finiteAlong_of_exists (intermediateFourierFieldGenerators N Δ).1
    ((intermediateFourierFieldGenerators N Δ').1.imp fun _ hx => hx.1) _

theorem integral_bar : (fourierForget N h).toRingHom.IsIntegral :=
  isIntegral_of_finiteAlong _ (finite_bar h)

variable (κ) in
theorem finite_rat : FiniteAlong ℚ (rationalForget κ h) :=
  finiteAlong_of_exists (twisted_generator N Δ κ)
    ((twisted_generator N Δ' κ).imp fun _ hx => hx.1) _

variable (κ) in
theorem integral_rat : (rationalForget κ h).toRingHom.IsIntegral :=
  isIntegral_of_finiteAlong _ (finite_rat κ h)

end Paper60.Forget
