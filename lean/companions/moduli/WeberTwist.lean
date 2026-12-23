import WeberConjugate
import WeberPull
import WeberDiamond

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weber

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open NeronModelInfra Paper60.Descent Paper60.Weighted
open OnePoint
open scoped Real OnePoint

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "X" => Analytic.Curve ΓΔ

local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Pa" => Place Qbar Fa
set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine

local notation "Fb" => xHFunctionFieldBar N ⊥
local notation "Pb" => Place Qbar Fb
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (exists_gamma0_diag gamma0Units_eq_of_entry)
open private exists_complexFourierPlaceLift_of_notMem from CheckPicardCoefficientExtension

local notation "incl" => fourierForget N (Δ := ⊥) (Δ' := Δ) bot_le

theorem incl_twist (r : Gal) (f : Fa) :
    incl (cyclotomicDiamondGalois N Δ κ r • f) =
      cyclotomicDiamondGalois N ⊥ κ r • incl f := by
  change incl (diamondAutHBar N Δ (levelCyclotomicCharacter N κ r)
    (arithmeticRingAut (xHFunctionField N Δ) r f)) = _
  rw [incl_diamond]
  have hi : incl (arithmeticRingAut (xHFunctionField N Δ) r f) =
      arithmeticRingAut (xHFunctionField N ⊥) r (incl f) := by
    apply Subtype.ext
    rw [fourierForget_coe]
    exact congrArg (coeffMap (r : Qbar →+* Qbar))
      (fourierForget_coe N (Δ := ⊥) (Δ' := Δ) bot_le f).symm
  rw [hi]
  rfl

open scoped Pointwise in
theorem forget_galois (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) (r : Gal) (P : Pa) (Q : Pb)
    (he : arithmeticPoint N Δ ι P = compactifiedQuotientMap bottom_le (arithmeticPoint N ⊥ ι Q)) :
    arithmeticPoint N Δ ι (cyclotomicDiamondGalois N Δ κ r • P) =
      compactifiedQuotientMap bottom_le
        (arithmeticPoint N ⊥ ι (cyclotomicDiamondGalois N ⊥ κ r • Q)) := by
  rw [← over_iff] at he ⊢
  intro f
  let g := cyclotomicDiamondGalois N Δ κ r
  let u := cyclotomicDiamondGalois N ⊥ κ r
  have hf : g • g⁻¹ • f = f := smul_inv_smul _ _
  have hi : incl (g • g⁻¹ • f) = u • incl (g⁻¹ • f) := incl_twist r _
  conv_lhs => rw [← hf, hi]
  conv_rhs => rw [← hf]
  change u • incl (g⁻¹ • f) ∈ u • Q.toValuationSubring ↔
    g • g⁻¹ • f ∈ g • P.toValuationSubring
  rw [ValuationSubring.smul_mem_pointwise_smul_iff,
    ValuationSubring.smul_mem_pointwise_smul_iff, he]

end Paper60.Weber
